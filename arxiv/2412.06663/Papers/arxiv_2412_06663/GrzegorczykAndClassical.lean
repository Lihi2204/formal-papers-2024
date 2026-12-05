module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Pietruszczak, "Different Theories
   of Parts", arXiv:2412.06663, https://arxiv.org/abs/2412.06663, DOI:
   https://doi.org/10.24425/pfns.2023.146786. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.PartialOrder.Mereology.LatticeCorrespondence
public import Mathlib.Topology.Sets.Closeds
public import Papers.arxiv_2412_06663.ExistentiallyInvolved

import Mathlib.ModelTheory.Skolem
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Grzegorczykian Mereology and Classical Mereological Structures

This module formalizes Sections 5.4 and 5.5 of Andrzej Pietruszczak, *"Different Theories of
Parts"* (`arXiv:2412.06663`):
1. **Grzegorczykian mereology (Section 5.4, `subsec:mtG`)**: `SatisfiesSSSP` (`\eqref{SSSP}`),
   unconditional binary sums `HasBinSum` (`\eqref{Es}`), hierarchy consequences, unique difference
   `mereoDiff`, redundancy of `HasCondProd` and the piecewise product formula
   `mereoProd_eq_piecewise`, unique sums of nonempty finite sets, correspondences with
   non-degenerate Grzegorczykian lattices (`GeneralizedBooleanAlgebra`) and Boolean algebras via
   `ZeroRemoved` and `WithBot`, unity and complements (`-x := 1 - x`), impossibility of adjoining a
   unity-free model (`withTopPart` and arbitrary top extensions), finite unity theorem, and a
   counterexample to the universal-quantifier typo printed in `\eqref{Es}` (`main.tex:519`).
2. **Classical (Leśniewskian) mereological structures (Section 5.5, `subsec:KSM-ML`)**:
   `HasArbitraryNonemptySum` (`\eqref{Esum}`), `IsClassicalMereology`, existence of unity,
   derivation of all earlier mereological principles, universe-polymorphic non-first-order
   axiomatizability in `FirstOrder.Language.strictOrder`, Tarski's complete Boolean algebra
   representation theorem, coincidence and `2^n - 1` classification in the finite case, and
   infinite separation from both `IsGrzegorczykMereology` (`NonemptyFinsetNat`) and
   `IsGrzegorczykMereologyWithUnity` (`TopologicalSpace.Clopens (ℕ → Bool)`).

## Main declarations

- Grzegorczykian mereology (Section 5.4):
  `Papers.arxiv_2412_06663.existsUnique_diff_of_sssp`,
  `Papers.arxiv_2412_06663.mereoProd_eq_piecewise`,
  `Papers.arxiv_2412_06663.grzegorczykMereology_entails_hierarchy`,
  `Papers.arxiv_2412_06663.isMereologicalStrictPartialOrder_of_isGrzegorczykMereology`,
  `Papers.arxiv_2412_06663.existsUnique_finsetSum_of_isGrzegorczykMereology`,
  `Papers.arxiv_2412_06663.isGrzegorczykMereology_nonemptyFinsetStrictSubset`,
  `Papers.arxiv_2412_06663.erratum_Es_forall_false`,
  `Papers.arxiv_2412_06663.grzegorczykLattice_correspondence`,
  `Papers.arxiv_2412_06663.unity_isSum_univ`,
  `Papers.arxiv_2412_06663.existsUnique_compl_of_isGrzegorczykMereologyWithUnity`,
  `Papers.arxiv_2412_06663.grzegorczykWithUnity_booleanAlgebra_correspondence`,
  `Papers.arxiv_2412_06663.not_isGrzegorczykMereology_of_topExtension`,
  `Papers.arxiv_2412_06663.not_isGrzegorczykMereology_withTop_of_not_hasUnity`,
  `Papers.arxiv_2412_06663.no_compl_withTopPart_of_not_hasUnity`,
  `Papers.arxiv_2412_06663.nonemptyFinsetStrictSubset_unityFree_separation`,
  `Papers.arxiv_2412_06663.hasUnity_of_finite_isGrzegorczykMereology`.
- Classical mereology (Section 5.5):
  `Papers.arxiv_2412_06663.hasUnity_and_isSum_univ_of_isClassicalMereology`,
  `Papers.arxiv_2412_06663.classicalMereology_entails_all_principles`,
  `Papers.arxiv_2412_06663.not_firstOrderAxiomatizable_isClassicalMereology`,
  `Papers.arxiv_2412_06663.tarski_completeBooleanAlgebra_correspondence`,
  `Papers.arxiv_2412_06663.isClassicalMereology_iff_isGrzegorczykMereology_of_finite`,
  `Papers.arxiv_2412_06663.finite_classicalMereology_classification`,
  `Papers.arxiv_2412_06663.grzegorczyk_vs_classical_infinite_separation`,
  `Papers.arxiv_2412_06663.clopensCantor_grzegorczykWithUnity_not_classical`.

## Source correspondence

- `main.tex` (`arXiv:2412.06663`, Sections 5.4–5.5):
  - Section 5.4 (`subsec:mtG`), `\eqref{SSSP}`, `\eqref{Es}`:
    `existsUnique_diff_of_sssp`, `mereoProd_eq_piecewise`,
    `grzegorczykMereology_entails_hierarchy`,
    `isMereologicalStrictPartialOrder_of_isGrzegorczykMereology`,
    `existsUnique_finsetSum_of_isGrzegorczykMereology`, `erratum_Es_forall_false`,
    `grzegorczykLattice_correspondence`, `unity_isSum_univ`,
    `existsUnique_compl_of_isGrzegorczykMereologyWithUnity`,
    `grzegorczykWithUnity_booleanAlgebra_correspondence`,
    `not_isGrzegorczykMereology_of_topExtension`,
    `not_isGrzegorczykMereology_withTop_of_not_hasUnity`, `no_compl_withTopPart_of_not_hasUnity`,
    `nonemptyFinsetStrictSubset_unityFree_separation`, `hasUnity_of_finite_isGrzegorczykMereology`.
  - Section 5.5 (`subsec:KSM-ML`), `\eqref{Esum}`:
    `hasUnity_and_isSum_univ_of_isClassicalMereology`, `classicalMereology_entails_all_principles`,
    `not_firstOrderAxiomatizable_isClassicalMereology`,
    `tarski_completeBooleanAlgebra_correspondence`,
    `isClassicalMereology_iff_isGrzegorczykMereology_of_finite`,
    `finite_classicalMereology_classification`, `grzegorczyk_vs_classical_infinite_separation`,
    `clopensCantor_grzegorczykWithUnity_not_classical`.

## Formalization Notes

- `main.tex:519` (Section 5.4, `\eqref{Es}`): printed `\Ko_{z\in U}\; z\Sum \{x, y\}`
  (`∀ z, IsPartSum P z {x, y}`) instead of `\Ks_{z\in U}\; z\Sum \{x, y\}`
  (`∃ z, IsPartSum P z {x, y}`); disproved on `NonemptyFinsetNat` in `erratum_Es_forall_false`.
-/

universe u

public section

namespace Papers.arxiv_2412_06663

open PaperLib.Mereology

section GrzegorczykMereology

variable {U : Type*}

/-! ### Section 5.4: Grzegorczykian mereology (`subsec:mtG`, `\eqref{SSSP}`, `\eqref{Es}`) -/

private lemma condProd_eq_left {P : U → U → Prop} (hant : IsAntisymmStrict P) (htr : IsTrans U P)
    (hcp : HasCondProd P) {x y : U} (hxy : ingrediens P x y) (hov : overlaps P x y) :
    condProd hcp hov = x :=
  have _ := htr
  (condProd_eq hant hcp hov fun _ ↦
    ⟨fun hux ↦ ⟨hux, ingrediens_trans hux hxy⟩, fun h ↦ h.1⟩).symm

private lemma condProd_eq_right {P : U → U → Prop} (hant : IsAntisymmStrict P) (htr : IsTrans U P)
    (hcp : HasCondProd P) {x y : U} (hyx : ingrediens P y x) (hov : overlaps P x y) :
    condProd hcp hov = y :=
  have _ := htr
  (condProd_eq hant hcp hov fun _ ↦
    ⟨fun huy ↦ ⟨ingrediens_trans huy hyx, huy⟩, fun h ↦ h.2⟩).symm

private lemma ingrediens_diff_diff_iff {P : U → U → Prop} (hspo : IsStrictOrder U P)
    (hsssp : SatisfiesSSSP P) {x y : U} (hov : overlaps P x y) (hnxy : ¬ ingrediens P x y)
    (u : U) :
    ingrediens P u
        (mereoDiff hsssp (not_ingrediens_mereoDiff_of_overlaps hspo.toIsTrans hsssp hov hnxy)) ↔
      ingrediens P u x ∧ ingrediens P u y := by
  have _ := hspo
  rw [ingrediens_mereoDiff_iff hspo hsssp
    (not_ingrediens_mereoDiff_of_overlaps hspo.toIsTrans hsssp hov hnxy) u]
  refine and_congr_right fun hux ↦ ⟨fun hud ↦ ?_, fun huy ↦ ?_⟩
  · by_contra hnuy
    rcases (satisfiesSSP_def P).1 hsssp.satisfiesSSP u y hnuy with ⟨v, hvu, hvy⟩
    exact (not_overlaps_iff_exterior P u _).2 hud
      ((overlaps_part_def P u _).2
        ⟨v, hvu, (mereoDiff_spec hsssp hnxy).2.2 v ⟨ingrediens_trans hvu hux, hvy⟩⟩)
  · exact exterior_symm (exterior_anti_right (mereoDiff_spec hsssp hnxy).2.1 huy)

/-- Under `IsStrictOrder U P` and `SatisfiesSSSP P`, whenever `¬ ingrediens P x y`, there exists a
unique mereological sum `mereoDiff hsssp hnxy` (`x - y`) of
`{u : U | ingrediens P u x ∧ exterior P u y}` (`main.tex:515`). -/
theorem existsUnique_diff_of_sssp {P : U → U → Prop} (hspo : IsStrictOrder U P)
    (hsssp : SatisfiesSSSP P) (x y : U) (hnxy : ¬ ingrediens P x y) :
    ∃! z, IsPartSum P z {u : U | ingrediens P u x ∧ exterior P u y} :=
  ⟨mereoDiff hsssp hnxy, isPartSum_mereoDiff hspo hsssp hnxy,
    fun _ hz ↦ mereoDiff_eq hspo hsssp hnxy hz⟩

/-- Piecewise definition of the mereological product `x ⊓ y` in terms of mereological difference in
a strict partial order satisfying `\eqref{SSSP}` (`main.tex:524–529`). -/
theorem mereoProd_eq_piecewise {P : U → U → Prop} (hspo : IsStrictOrder U P)
    (hsssp : SatisfiesSSSP P) {x y : U} (hxy : overlaps P x y) :
    (ingrediens P x y → condProd (hsssp.hasCondProd hspo) hxy = x) ∧
      (ingrediens P y x → condProd (hsssp.hasCondProd hspo) hxy = y) ∧
      (∀ (hcr : crosses P x y),
        condProd (hsssp.hasCondProd hspo) hxy =
          mereoDiff hsssp (not_ingrediens_mereoDiff_of_overlaps hspo.toIsTrans hsssp hxy
            ((crosses_iff_overlaps_and_not_ingrediens P x y).1 hcr).2.1)) := by
  have _ := hspo
  refine ⟨fun h1 ↦ condProd_eq_left isAntisymmStrict_of_isStrictOrder hspo.toIsTrans _ h1 hxy,
    fun h2 ↦ condProd_eq_right isAntisymmStrict_of_isStrictOrder hspo.toIsTrans _ h2 hxy,
    fun hcr ↦ ?_⟩
  exact (condProd_eq isAntisymmStrict_of_isStrictOrder (hsssp.hasCondProd hspo) hxy
    (ingrediens_diff_diff_iff hspo hsssp hxy
      ((crosses_iff_overlaps_and_not_ingrediens P x y).1 hcr).2.1)).symm

/-- Every Grzegorczykian mereology satisfies Strong Supplementation (`\eqref{SSP}`), agreement of
sums and nonempty suprema (`\ddag`), uniqueness of sums (`\eqref{fun-Sum}`), conditional binary
products (`\eqref{ax-B3}`), Minimal Extensional Mereology, Minimal Closure Mereology, and Weak
Mereological Strict Partial Order (`main.tex:513–523`). -/
theorem grzegorczykMereology_entails_hierarchy {P : U → U → Prop}
    (hgm : IsGrzegorczykMereology P) :
    SatisfiesSSP P ∧ SumEqNonemptySup P ∧ HasUniqueSum P ∧ HasCondProd P ∧
      IsMinimalExtensionalMereology P ∧ IsMinimalClosureMereology P ∧
      IsWeakMereologicalStrictPartialOrder P := by
  have _ := hgm.isStrictOrder
  have hssp := hgm.satisfiesSSSP.satisfiesSSP
  have hdd := hgm.satisfiesSSSP.sumEqNonemptySup hgm.isStrictOrder
  have hus := hssp.hasUniqueSum isAntisymmStrict_of_isStrictOrder hgm.isStrictOrder.toIsTrans
  have hcp := hgm.satisfiesSSSP.hasCondProd hgm.isStrictOrder
  have hmem : IsMinimalExtensionalMereology P :=
    (isMinimalExtensionalMereology_def P).2
      ⟨hgm.isStrictOrder.toIsTrans, hssp.satisfiesWSP inferInstance, hcp⟩
  have hmcm : IsMinimalClosureMereology P :=
    (isMinimalClosureMereology_def P).2 ⟨hmem, (hasCondBinSum_def P).2 fun x y _ ↦
      (hasBinSum_def P).1 hgm.hasBinSum x y⟩
  have hwmspo : IsWeakMereologicalStrictPartialOrder P :=
    (isWeakMereologicalStrictPartialOrder_def P).2 ⟨hgm.isStrictOrder, hdd⟩
  exact ⟨hssp, hdd, hus, hcp, hmem, hmcm, hwmspo⟩

/-- Every non-degenerate Grzegorczykian mereology is a mereological strict partial order
(`sum = sup`). -/
theorem isMereologicalStrictPartialOrder_of_isGrzegorczykMereology [Nontrivial U]
    {P : U → U → Prop} (hgm : IsGrzegorczykMereology P) :
    IsMereologicalStrictPartialOrder P :=
  (sumEqSup_iff_of_nontrivial hgm.isStrictOrder).2.2
    (grzegorczykMereology_entails_hierarchy hgm).2.2.2.2.2.2

/-- In every Grzegorczykian mereology, every nonempty finite set `s : Finset U` admits a unique
mereological sum (`main.tex:521`). -/
theorem existsUnique_finsetSum_of_isGrzegorczykMereology {P : U → U → Prop}
    (hgm : IsGrzegorczykMereology P) (s : Finset U) (hs : s.Nonempty) :
    ∃! z, IsPartSum P z (s : Set U) := by
  classical
  have _ := hgm.isStrictOrder
  have hdd := hgm.satisfiesSSSP.sumEqNonemptySup hgm.isStrictOrder
  have hex_sup : ∀ t : Finset U, t.Nonempty → ∃ z, IsSup P z (t : Set U) := by
    intro t
    refine Finset.induction_on t (fun ht ↦ (Finset.not_nonempty_empty ht).elim) ?_
    intro a r _ ih _
    rcases r.eq_empty_or_nonempty with rfl | hr
    · exact ⟨a, by simpa using isSup_singleton P a⟩
    · rcases ih hr with ⟨w, hw⟩
      let z := binSum hgm.hasBinSum a w
      have hz_sup : IsSup P z ({a, w} : Set U) :=
        (((sumEqNonemptySup_def P).1 hdd {a, w} z).1 (binSum_spec hgm.hasBinSum a w)).2
      refine ⟨z, (isSup_def P z _).2 ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩⟩
      · rcases Finset.mem_insert.1 hu with hua | hur
        · rw [hua]; exact ((isSup_def P z _).1 hz_sup).1 a (Set.mem_insert a {w})
        · exact ingrediens_trans (((isSup_def P w _).1 hw).1 u hur)
            (((isSup_def P z _).1 hz_sup).1 w (Set.mem_insert_of_mem a rfl))
      · refine ((isSup_def P z _).1 hz_sup).2 v fun u hu ↦ ?_
        rcases hu with hua | huw
        · rw [hua]; exact hv a (Finset.mem_insert_self a r)
        · rw [Set.mem_singleton_iff] at huw; rw [huw]
          exact ((isSup_def P w _).1 hw).2 v fun t htr ↦ hv t (Finset.mem_insert_of_mem htr)
  rcases hex_sup s hs with ⟨z, hz⟩
  have hsum := ((sumEqNonemptySup_def P).1 hdd (s : Set U) z).2 ⟨hs, hz⟩
  exact ⟨z, hsum, fun y hy ↦ (hasUniqueSum_def P).1
    (grzegorczykMereology_entails_hierarchy hgm).2.2.1 (s : Set U) y z hy hsum⟩

private lemma satisfiesSSSP_nonemptyFinsetStrictSubset :
    SatisfiesSSSP nonemptyFinsetStrictSubset := by
  classical
  rw [satisfiesSSSP_def]
  intro x y hnxy
  rw [ingrediens_nonemptyFinsetStrictSubset_iff, Finset.not_subset] at hnxy
  rcases hnxy with ⟨a, hax, hay⟩
  refine ⟨⟨x.1 \ y.1, ⟨a, Finset.mem_sdiff.2 ⟨hax, hay⟩⟩⟩,
    (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 Finset.sdiff_subset, ?_, ?_⟩
  · rw [exterior_def]
    rintro ⟨w, hwz, hwy⟩
    rw [ingrediens_nonemptyFinsetStrictSubset_iff] at hwz hwy
    rcases w.2 with ⟨b, hbw⟩
    exact (Finset.mem_sdiff.1 (hwz hbw)).2 (hwy hbw)
  · intro u ⟨hux, huy⟩
    rw [ingrediens_nonemptyFinsetStrictSubset_iff] at hux ⊢
    intro b hbu
    refine Finset.mem_sdiff.2 ⟨hux hbu, fun hby ↦ (exterior_def _ _ _).1 huy
      ⟨⟨{b}, Finset.singleton_nonempty b⟩, ?_, ?_⟩⟩
    · exact (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 (Finset.singleton_subset_iff.2 hbu)
    · exact (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 (Finset.singleton_subset_iff.2 hby)

/-- `NonemptyFinsetNat` under strict subset inclusion is a Grzegorczykian mereology. -/
theorem isGrzegorczykMereology_nonemptyFinsetStrictSubset :
    IsGrzegorczykMereology nonemptyFinsetStrictSubset := by
  classical
  have hbs : HasBinSum nonemptyFinsetStrictSubset := by
    rw [hasBinSum_def]
    intro x y
    refine ⟨⟨x.1 ∪ y.1, x.2.mono Finset.subset_union_left⟩, (isPartSum_def _ _ _).2 ⟨?_, ?_⟩⟩
    · intro s hs
      rw [ingrediens_nonemptyFinsetStrictSubset_iff]
      rcases hs with rfl | hsy
      · exact Finset.subset_union_left
      · rw [Set.mem_singleton_iff] at hsy; subst hsy; exact Finset.subset_union_right
    · intro u hux
      rw [ingrediens_nonemptyFinsetStrictSubset_iff] at hux
      rcases u.2 with ⟨a, hau⟩
      rcases Finset.mem_union.1 (hux hau) with hax | hay
      · exact ⟨x, Set.mem_insert x {y}, (overlaps_part_def _ _ _).2
          ⟨⟨{a}, Finset.singleton_nonempty a⟩,
            (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 (Finset.singleton_subset_iff.2 hax),
            (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 (Finset.singleton_subset_iff.2 hau)⟩⟩
      · exact ⟨y, Set.mem_insert_of_mem x rfl, (overlaps_part_def _ _ _).2
          ⟨⟨{a}, Finset.singleton_nonempty a⟩,
            (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 (Finset.singleton_subset_iff.2 hay),
            (ingrediens_nonemptyFinsetStrictSubset_iff _ _).2 (Finset.singleton_subset_iff.2 hau)⟩⟩
  exact (isGrzegorczykMereology_def _).2
    ⟨isStrictOrder_nonemptyFinsetStrictSubset, satisfiesSSSP_nonemptyFinsetStrictSubset, hbs⟩

/-- Counterexample to `main.tex:519` (`\eqref{Es}`): in `NonemptyFinsetNat` under strict subset
inclusion (which satisfies `IsGrzegorczykMereology`), `∀ x y z, IsPartSum P z {x, y}` fails (e.g.,
for `x = {0}`, `y = {1}`, `z = {0}`), refuting the printed `\forall z` in place of `\exists z`. -/
theorem erratum_Es_forall_false :
    IsGrzegorczykMereology nonemptyFinsetStrictSubset ∧
      ¬ (∀ x y z : NonemptyFinsetNat,
        IsPartSum nonemptyFinsetStrictSubset z ({x, y} : Set NonemptyFinsetNat)) := by
  refine ⟨isGrzegorczykMereology_nonemptyFinsetStrictSubset, fun h ↦ ?_⟩
  let x : NonemptyFinsetNat := ⟨{0}, Finset.singleton_nonempty 0⟩
  let y : NonemptyFinsetNat := ⟨{1}, Finset.singleton_nonempty 1⟩
  have hsum := (isPartSum_def _ _ _).1 (h x y x)
  have hyx := (ingrediens_nonemptyFinsetStrictSubset_iff y x).1
    (hsum.1 y (Set.mem_insert_of_mem x rfl))
  exact absurd (hyx (Finset.mem_singleton_self 1)) (by decide)

private lemma nonempty_zeroRemoved_of_nontrivial {L : Type*} [Bot L] [Nontrivial L] :
    Nonempty (ZeroRemoved L) := by
  rcases exists_pair_ne L with ⟨a, b, hab⟩
  by_cases ha : a = ⊥
  · exact ⟨⟨b, fun hb ↦ hab (ha.trans hb.symm)⟩⟩
  · exact ⟨⟨a, ha⟩⟩

/-- Correspondence between Grzegorczykian mereologies and non-degenerate Grzegorczykian lattices /
generalized Boolean algebras (`main.tex:531`):
1. A non-degenerate lattice with bottom is Grzegorczykian iff it extends to a
   `GeneralizedBooleanAlgebra` preserving the lattice structure and bottom element;
2. Zero-removal `ZeroRemoved L` sends every non-degenerate Grzegorczykian lattice to a nonempty
   Grzegorczykian mereology;
3. Zero-extension `WithBot U` sends every nonempty Grzegorczykian mereology to a non-degenerate
   Grzegorczykian lattice and `GeneralizedBooleanAlgebra` extending `withBotLattice hP` and
   `@WithBot.instLE`, and every nonempty Grzegorczykian mereology is isomorphic to `ZeroRemoved L`
   for a nontrivial `GeneralizedBooleanAlgebra L`. -/
theorem grzegorczykLattice_correspondence :
    (∀ (L : Type*) [instL : Lattice L] [instBot : OrderBot L] [Nontrivial L],
      IsGrzegorczykLattice L ↔
        ∃ gba : GeneralizedBooleanAlgebra L,
          gba.toLattice = instL ∧ gba.toBot = instBot.toBot) ∧
    (∀ (L : Type*) [Lattice L] [OrderBot L] [Nontrivial L],
      IsGrzegorczykLattice L →
        Nonempty (ZeroRemoved L) ∧ IsGrzegorczykMereology (zeroRemovedPart (L := L))) ∧
    (∀ (U : Type u) (P : U → U → Prop) [Nonempty U] (hP : IsGrzegorczykMereology P),
      Nontrivial (WithBot U) ∧
      @IsGrzegorczykLattice (WithBot U) (withBotLattice hP)
        (@WithBot.instOrderBot U (@partialOrderOfSO U P hP.isStrictOrder).toLE) ∧
      (∃ gba : GeneralizedBooleanAlgebra (WithBot U),
        gba.toLattice = withBotLattice hP ∧
        gba.toLE = @WithBot.instLE U (@partialOrderOfSO U P hP.isStrictOrder).toLE ∧
        gba.toBot = (@WithBot.instOrderBot U
          (@partialOrderOfSO U P hP.isStrictOrder).toLE).toBot) ∧
      ∃ (L : Type u) (_ : GeneralizedBooleanAlgebra L) (_ : Nontrivial L)
        (e : U ≃ ZeroRemoved L), ∀ x y : U, P x y ↔ zeroRemovedPart (e x) (e y)) := by
  refine ⟨fun L _ _ _ ↦ isGrzegorczykLattice_iff_exists_generalizedBooleanAlgebra L,
    fun L _ _ _ hL ↦ ⟨nonempty_zeroRemoved_of_nontrivial,
      isGrzegorczykMereology_zeroRemovedPart_of_isGrzegorczykLattice hL⟩,
    fun U P _ hP ↦ ⟨nontrivial_withBot, isGrzegorczykLatticeWithBot hP,
      ⟨generalizedBooleanAlgebraWithBot hP, generalizedBooleanAlgebraWithBot_toLattice hP,
        generalizedBooleanAlgebraWithBot_toLE hP, generalizedBooleanAlgebraWithBot_toBot hP⟩,
      exists_orderIso_zeroRemoved_of_isGrzegorczykMereology hP⟩⟩

/-- Every unity `one` in a strictly antisymmetric relation is the unique mereological sum of the
universe `Set.univ` (`main.tex:537`). -/
theorem unity_isSum_univ {P : U → U → Prop} (hant : IsAntisymmStrict P) {one : U}
    (hone : IsUnity P one) :
    IsPartSum P one Set.univ ∧ ∀ z, IsPartSum P z Set.univ → z = one :=
  ⟨isPartSum_univ_iff_isUnity.2 hone, fun _ hz ↦
    eq_of_isUnity hant (isPartSum_univ_iff_isUnity.1 hz) hone⟩

/-- In a Grzegorczykian mereology with unity `one`, every `x ≠ one` possesses a unique mereological
complement `-x := one - x`, which sums `{u | exterior P u x}`, is exterior to `x`, and sums with
`x` to `one` (`main.tex:537`). -/
theorem existsUnique_compl_of_isGrzegorczykMereologyWithUnity {P : U → U → Prop}
    (hgm : IsGrzegorczykMereology P) {one x : U} (hone : IsUnity P one) (hx : x ≠ one) :
    ∃! c, IsPartSum P c {u : U | exterior P u x} ∧
      exterior P x c ∧ binSum hgm.hasBinSum x c = one := by
  have _ := hgm.isStrictOrder
  let c := mereoCompl isAntisymmStrict_of_isStrictOrder hgm.satisfiesSSSP hone hx
  have hc_sum : IsPartSum P c {u : U | exterior P u x} :=
    isPartSum_mereoCompl hgm.isStrictOrder hgm.satisfiesSSSP hone hx
  refine ⟨c, ⟨hc_sum,
    (mereoCompl_spec isAntisymmStrict_of_isStrictOrder hgm.satisfiesSSSP hone hx).1,
    binSum_mereoCompl hgm hone hx⟩, fun c' ⟨hc'sum, _, _⟩ ↦ ?_⟩
  exact (hasUniqueSum_def P).1 (grzegorczykMereology_entails_hierarchy hgm).2.2.1
    {u : U | exterior P u x} c' c hc'sum hc_sum

/-- Correspondence between Grzegorczykian mereologies with unity and non-degenerate Boolean
algebras (`main.tex:539`):
1. A non-degenerate bounded lattice is Grzegorczykian iff it extends to a `BooleanAlgebra`
   preserving its lattice structure and bounds;
2. Zero-removal sends every nontrivial `BooleanAlgebra` to a nonempty
   `IsGrzegorczykMereologyWithUnity`;
3. Zero-extension `WithBot U` sends every nonempty `IsGrzegorczykMereologyWithUnity` to a
   nontrivial `BooleanAlgebra` preserving `withBotLattice`, `@WithBot.instLE`, unity as top, and
   `⊥`, whose `ZeroRemoved` recovers `(U, P)` up to isomorphism. -/
theorem grzegorczykWithUnity_booleanAlgebra_correspondence :
    (∀ (L : Type*) [instL : Lattice L] [instBO : BoundedOrder L] [Nontrivial L],
      IsGrzegorczykLattice L ↔
        ∃ ba : BooleanAlgebra L,
          ba.toLattice = instL ∧ ba.toTop = instBO.toTop ∧ ba.toBot = instBO.toBot) ∧
    (∀ (L : Type*) [BooleanAlgebra L] [Nontrivial L],
      Nonempty (ZeroRemoved L) ∧ IsGrzegorczykMereologyWithUnity (zeroRemovedPart (L := L))) ∧
    (∀ (U : Type u) (P : U → U → Prop) [Nonempty U] (hP : IsGrzegorczykMereologyWithUnity P),
      Nontrivial (WithBot U) ∧
      (∃ ba : BooleanAlgebra (WithBot U),
        ba.toLattice = withBotLattice hP.isGrzegorczykMereology ∧
        ba.toLE = @WithBot.instLE U
          (@partialOrderOfSO U P hP.isGrzegorczykMereology.isStrictOrder).toLE ∧
        ba.toTop = ⟨((unity hP.hasUnity : U) : WithBot U)⟩ ∧
        ba.toBot = (@WithBot.instOrderBot U
          (@partialOrderOfSO U P hP.isGrzegorczykMereology.isStrictOrder).toLE).toBot) ∧
      ∃ (L : Type u) (_ : BooleanAlgebra L) (_ : Nontrivial L)
        (e : U ≃ ZeroRemoved L), ∀ x y : U, P x y ↔ zeroRemovedPart (e x) (e y)) := by
  refine ⟨fun L _ _ _ ↦ isGrzegorczykLattice_iff_exists_booleanAlgebra L,
    fun L _ _ ↦
      ⟨nonempty_zeroRemoved_of_nontrivial, isGrzegorczykMereologyWithUnity_zeroRemovedPart⟩,
    fun U P _ hP ↦ ⟨nontrivial_withBot,
      ⟨booleanAlgebraWithBot hP, booleanAlgebraWithBot_toLattice hP,
        booleanAlgebraWithBot_toLE hP, booleanAlgebraWithBot_toTop hP,
        booleanAlgebraWithBot_toBot hP⟩,
      exists_orderIso_zeroRemoved_of_isGrzegorczykMereologyWithUnity hP⟩⟩

private lemma ingrediens_topExtension_iff {V : Type*} {Q : V → V → Prop} {P : U → U → Prop}
    (e : U ↪ V) (hrel : ∀ x y : U, Q (e x) (e y) ↔ P x y) (a b : U) :
    ingrediens Q (e a) (e b) ↔ ingrediens P a b := by
  rw [ingrediens_def, ingrediens_def, e.injective.eq_iff, hrel a b]

private lemma exterior_topExtension_iff {V : Type*} {Q : V → V → Prop} {P : U → U → Prop}
    (hasymQ : Std.Asymm Q) (e : U ↪ V) (t : V) (ht_not : ∀ x : U, e x ≠ t)
    (hsurj : ∀ v : V, v ≠ t → ∃ x : U, e x = v)
    (hrel : ∀ x y : U, Q (e x) (e y) ↔ P x y) (htop : ∀ v : V, v ≠ t → Q v t) (a b : U) :
    exterior Q (e a) (e b) ↔ exterior P a b := by
  rw [← not_overlaps_iff_exterior, ← not_overlaps_iff_exterior, not_iff_not,
    overlaps_part_def, overlaps_part_def]
  constructor
  · rintro ⟨v, hva, hvb⟩
    have hv_ne : v ≠ t := by
      intro hvt; rw [hvt] at hva
      rcases (ingrediens_def Q t (e a)).1 hva with heq | hta
      · exact ht_not a heq.symm
      · exact hasymQ.asymm t (e a) hta (htop (e a) (ht_not a))
    rcases hsurj v hv_ne with ⟨c, rfl⟩
    exact ⟨c, (ingrediens_topExtension_iff e hrel c a).1 hva,
      (ingrediens_topExtension_iff e hrel c b).1 hvb⟩
  · rintro ⟨c, hca, hcb⟩
    exact ⟨e c, (ingrediens_topExtension_iff e hrel c a).2 hca,
      (ingrediens_topExtension_iff e hrel c b).2 hcb⟩

/-- General impossibility theorem (`main.tex:541`): no one-element top extension `(V, Q)` of a
nonempty unity-free Grzegorczykian mereology `(U, P)` is a Grzegorczykian mereology. -/
theorem not_isGrzegorczykMereology_of_topExtension [Nonempty U] {P : U → U → Prop}
    (hgm : IsGrzegorczykMereology P) (hno : ¬ HasUnity P)
    {V : Type*} {Q : V → V → Prop} (e : U ↪ V) (t : V)
    (ht_not : ∀ x : U, e x ≠ t) (hsurj : ∀ v : V, v ≠ t → ∃ x : U, e x = v)
    (hrel : ∀ x y : U, Q (e x) (e y) ↔ P x y) (htop : ∀ v : V, v ≠ t → Q v t) :
    ¬ IsGrzegorczykMereology Q := by
  intro hgmQ
  have _ := hgm.isStrictOrder
  have _ := hgmQ.isStrictOrder
  have honeQ : IsUnity Q t := (isUnity_def Q t).2 fun v ↦ by
    by_cases hvt : v = t
    · exact hvt ▸ ingrediens_refl Q t
    · exact ingrediens_of_part (htop v hvt)
  let x₀ : U := Classical.arbitrary U
  have hnt : ¬ ingrediens Q t (e x₀) :=
    not_ingrediens_unity_of_ne isAntisymmStrict_of_isStrictOrder honeQ (ht_not x₀)
  rcases (satisfiesSSSP_def Q).1 hgmQ.satisfiesSSSP t (e x₀) hnt with ⟨y, _, hyx₀, hmax⟩
  have hy_ne : y ≠ t := fun hyt ↦ (not_overlaps_iff_exterior Q y (e x₀)).2 hyx₀
    ((overlaps_part_def Q y (e x₀)).2 ⟨e x₀,
      hyt ▸ ingrediens_of_part (htop (e x₀) (ht_not x₀)), ingrediens_refl Q (e x₀)⟩)
  rcases hsurj y hy_ne with ⟨y₀, rfl⟩
  let s : U := binSum hgm.hasBinSum x₀ y₀
  have hs_sum := (isPartSum_def P s ({x₀, y₀} : Set U)).1 (binSum_spec hgm.hasBinSum x₀ y₀)
  have hs_nunity : ¬ IsUnity P s := fun hs_uni ↦ hno ((hasUnity_def P).2 ⟨s, hs_uni⟩)
  rw [isUnity_def] at hs_nunity; push Not at hs_nunity
  rcases hs_nunity with ⟨w, hnws⟩
  rcases (satisfiesSSP_def P).1 hgm.satisfiesSSSP.satisfiesSSP w s hnws with ⟨z, _, hzs⟩
  have hzx₀ : exterior P z x₀ := exterior_anti_right hzs (hs_sum.1 x₀ (Set.mem_insert x₀ {y₀}))
  have hzy₀ : exterior P z y₀ :=
    exterior_anti_right hzs (hs_sum.1 y₀ (Set.mem_insert_of_mem x₀ rfl))
  have hzx₀Q := (exterior_topExtension_iff inferInstance e t ht_not hsurj hrel htop z x₀).2 hzx₀
  have hzy₀Q := (exterior_topExtension_iff inferInstance e t ht_not hsurj hrel htop z y₀).2 hzy₀
  exact (not_overlaps_iff_exterior Q (e z) (e y₀)).2 hzy₀Q
    (overlaps_of_ingrediens (hmax (e z) ⟨(isUnity_def Q t).1 honeQ (e z), hzx₀Q⟩))

/-- No unity-free nonempty Grzegorczykian mereology can become Grzegorczykian upon adjoining a
single top element `⊤` (`withTopPart`, `main.tex:541`). -/
theorem not_isGrzegorczykMereology_withTop_of_not_hasUnity [Nonempty U] {P : U → U → Prop}
    (hgm : IsGrzegorczykMereology P) (hno : ¬ HasUnity P) :
    ¬ IsGrzegorczykMereology (withTopPart P) :=
  not_isGrzegorczykMereology_of_topExtension hgm hno
    ⟨WithTop.some, WithTop.coe_injective⟩ (⊤ : WithTop U) (fun _ ↦ WithTop.coe_ne_top)
    (fun v hv ↦ by cases v with | top => exact (hv rfl).elim | coe a => exact ⟨a, rfl⟩)
    (fun x y ↦ withTopPart_coe_coe P x y)
    (fun v hv ↦ by
      cases v with | top => exact (hv rfl).elim | coe a => exact withTopPart_coe_top P a)

/-- In `WithTop U` for a unity-free Grzegorczykian mereology, no `x : U` admits a complement `y`
exterior to `x` summing with `x` to `⊤` (`main.tex:541`). -/
theorem no_compl_withTopPart_of_not_hasUnity {P : U → U → Prop}
    (hgm : IsGrzegorczykMereology P) (hno : ¬ HasUnity P) (x : U) :
    ¬ ∃ y : WithTop U, exterior (withTopPart P) y (x : WithTop U) ∧
      IsPartSum (withTopPart P) ⊤ {(x : WithTop U), y} := by
  rintro ⟨y, hyx, hsum⟩
  have _ := hgm.isStrictOrder
  cases y with
  | top =>
    exact (not_overlaps_iff_exterior _ ⊤ (x : WithTop U)).2 hyx
      ((overlaps_part_def _ _ _).2 ⟨(x : WithTop U), ingrediens_withTopPart_top P x,
        ingrediens_refl _ _⟩)
  | coe y₀ =>
    let s : U := binSum hgm.hasBinSum x y₀
    have hs_sum := (isPartSum_def P s ({x, y₀} : Set U)).1 (binSum_spec hgm.hasBinSum x y₀)
    have hs_nunity : ¬ IsUnity P s := fun hs_uni ↦ hno ((hasUnity_def P).2 ⟨s, hs_uni⟩)
    rw [isUnity_def] at hs_nunity; push Not at hs_nunity
    rcases hs_nunity with ⟨w, hnws⟩
    rcases (satisfiesSSP_def P).1 hgm.satisfiesSSSP.satisfiesSSP w s hnws with ⟨z, _, hzs⟩
    have hzx : exterior P z x := exterior_anti_right hzs (hs_sum.1 x (Set.mem_insert x {y₀}))
    have hzy₀ : exterior P z y₀ :=
      exterior_anti_right hzs (hs_sum.1 y₀ (Set.mem_insert_of_mem x rfl))
    rcases ((isPartSum_def _ _ _).1 hsum).2 (z : WithTop U) (ingrediens_withTopPart_top P z) with
      ⟨t, ht, htz⟩
    rcases ht with rfl | hty
    · exact (not_overlaps_iff_exterior _ _ _).2 ((exterior_withTopPart_coe_coe P z x).2 hzx)
        (overlaps_symm htz)
    · rw [Set.mem_singleton_iff] at hty; subst hty
      exact (not_overlaps_iff_exterior _ _ _).2 ((exterior_withTopPart_coe_coe P z y₀).2 hzy₀)
        (overlaps_symm htz)

/-- `NonemptyFinsetNat` strictly separates `IsGrzegorczykMereology` from
`IsGrzegorczykMereologyWithUnity`, and adjoining `⊤` to it fails to be Grzegorczykian. -/
theorem nonemptyFinsetStrictSubset_unityFree_separation :
    IsGrzegorczykMereology nonemptyFinsetStrictSubset ∧
      ¬ HasUnity nonemptyFinsetStrictSubset ∧
      ¬ IsGrzegorczykMereologyWithUnity nonemptyFinsetStrictSubset ∧
      ¬ IsGrzegorczykMereology (withTopPart nonemptyFinsetStrictSubset) :=
  have hnu : ¬ HasUnity nonemptyFinsetStrictSubset := fun h ↦
    not_exists_isUnity_nonemptyFinsetStrictSubset ((hasUnity_def _).1 h)
  ⟨isGrzegorczykMereology_nonemptyFinsetStrictSubset, hnu, fun h ↦ hnu h.hasUnity,
    have _ : Nonempty NonemptyFinsetNat := nontrivial_nonemptyFinsetNat.to_nonempty
    not_isGrzegorczykMereology_withTop_of_not_hasUnity
      isGrzegorczykMereology_nonemptyFinsetStrictSubset hnu⟩

/-- Every finite nonempty Grzegorczykian mereology possesses a unity (the sum of `Set.univ`),
and hence satisfies `IsGrzegorczykMereologyWithUnity` (`main.tex:543`). -/
theorem hasUnity_of_finite_isGrzegorczykMereology [Nonempty U] [Finite U] {P : U → U → Prop}
    (hgm : IsGrzegorczykMereology P) :
    HasUnity P ∧ IsGrzegorczykMereologyWithUnity P := by
  have hfin : (Set.univ : Set U).Finite := Set.toFinite Set.univ
  have hs_ne : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.2 Set.univ_nonempty
  rcases (existsUnique_finsetSum_of_isGrzegorczykMereology hgm hfin.toFinset hs_ne).exists with
    ⟨x, hx⟩
  rw [hfin.coe_toFinset, isPartSum_univ_iff_isUnity] at hx
  have hu : HasUnity P := (hasUnity_def P).2 ⟨x, hx⟩
  exact ⟨hu, (isGrzegorczykMereologyWithUnity_def P).2 ⟨hgm, hu⟩⟩

end GrzegorczykMereology

section ClassicalMereology

variable {U : Type*}

/-! ### Section 5.5: Classical mereological structures (`subsec:KSM-ML`, `\eqref{Esum}`) -/

/-- Every nonempty classical mereological structure has a unity `1` satisfying `1 \Sum U`
(`main.tex:553`). -/
theorem hasUnity_and_isSum_univ_of_isClassicalMereology [Nonempty U] {P : U → U → Prop}
    (h : IsClassicalMereology P) :
    ∃ one : U, IsUnity P one ∧ IsPartSum P one Set.univ := by
  rcases (hasUnity_def P).1 h.hasUnity with ⟨one, hone⟩
  exact ⟨one, hone, isPartSum_univ_iff_isUnity.2 hone⟩

/-- Every classical mereological structure satisfies all earlier mereological principles
(`SatisfiesSSP`, `SatisfiesSSSP`, `SumEqNonemptySup`, `HasCondProd`, `HasCondBinSum`,
`HasBinSum`, `IsMinimalExtensionalMereology`, `IsMinimalClosureMereology`,
`IsGrzegorczykMereology`, and `IsGrzegorczykMereologyWithUnity`; `main.tex:553`). -/
theorem classicalMereology_entails_all_principles [Nonempty U] {P : U → U → Prop}
    (h : IsClassicalMereology P) :
    SatisfiesSSP P ∧ SatisfiesSSSP P ∧ SumEqNonemptySup P ∧ HasCondProd P ∧
      HasCondBinSum P ∧ HasBinSum P ∧ IsMinimalExtensionalMereology P ∧
      IsMinimalClosureMereology P ∧ IsGrzegorczykMereology P ∧
      IsGrzegorczykMereologyWithUnity P :=
  have hh := grzegorczykMereology_entails_hierarchy h.isGrzegorczykMereology
  ⟨h.satisfiesSSP, h.satisfiesSSSP, h.sumEqNonemptySup, hh.2.2.2.1,
    (hasCondBinSum_def P).2 fun x y _ ↦ (hasBinSum_def P).1 h.hasBinSum x y,
    h.hasBinSum, hh.2.2.2.2.1, hh.2.2.2.2.2.1, h.isGrzegorczykMereology,
    h.isGrzegorczykMereologyWithUnity⟩

private lemma ingrediens_of_equiv {V : Type*} {P : U → U → Prop} {Q : V → V → Prop}
    (e : U ≃ V) (hrel : ∀ x y, P x y ↔ Q (e x) (e y)) (x y : U) :
    ingrediens P x y ↔ ingrediens Q (e x) (e y) := by
  rw [ingrediens_def, ingrediens_def, e.injective.eq_iff, hrel x y]

private lemma overlaps_of_equiv {V : Type*} {P : U → U → Prop} {Q : V → V → Prop}
    (e : U ≃ V) (hrel : ∀ x y, P x y ↔ Q (e x) (e y)) (x y : U) :
    overlaps P x y ↔ overlaps Q (e x) (e y) := by
  rw [overlaps_part_def, overlaps_part_def]
  constructor
  · rintro ⟨w, hwx, hwy⟩
    exact ⟨e w, (ingrediens_of_equiv e hrel w x).1 hwx, (ingrediens_of_equiv e hrel w y).1 hwy⟩
  · rintro ⟨w, hwx, hwy⟩
    refine ⟨e.symm w, (ingrediens_of_equiv e hrel _ x).2 ?_,
      (ingrediens_of_equiv e hrel _ y).2 ?_⟩ <;> simpa using ‹_›

private lemma isPartSum_of_equiv {V : Type*} {P : U → U → Prop} {Q : V → V → Prop}
    (e : U ≃ V) (hrel : ∀ x y, P x y ↔ Q (e x) (e y)) (x : U) (S : Set U) :
    IsPartSum P x S ↔ IsPartSum Q (e x) (e '' S) := by
  rw [isPartSum_def, isPartSum_def]
  constructor
  · rintro ⟨hsub, hov⟩
    refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact (ingrediens_of_equiv e hrel s x).1 (hsub s hs),
      fun u hux ↦ ?_⟩
    rcases hov (e.symm u) ((ingrediens_of_equiv e hrel (e.symm u) x).2 (by simpa using hux)) with
      ⟨s, hs, hsu⟩
    exact ⟨e s, ⟨s, hs, rfl⟩, by simpa using (overlaps_of_equiv e hrel s (e.symm u)).1 hsu⟩
  · rintro ⟨hsub, hov⟩
    refine ⟨fun s hs ↦ (ingrediens_of_equiv e hrel s x).2 (hsub (e s) ⟨s, hs, rfl⟩),
      fun u hux ↦ ?_⟩
    rcases hov (e u) ((ingrediens_of_equiv e hrel u x).1 hux) with ⟨_, ⟨s, hs, rfl⟩, hsu⟩
    exact ⟨s, hs, (overlaps_of_equiv e hrel s u).2 hsu⟩

private lemma isClassicalMereology_of_equiv {V : Type*} {P : U → U → Prop} {Q : V → V → Prop}
    (e : U ≃ V) (hrel : ∀ x y, P x y ↔ Q (e x) (e y)) (hQ : IsClassicalMereology Q) :
    IsClassicalMereology P := by
  have _ := hQ.isStrictOrder
  rw [isClassicalMereology_def, hasUniqueSum_def, hasArbitraryNonemptySum_def]
  refine ⟨{ irrefl := fun x hx ↦ irrefl_of Q (e x) ((hrel x x).1 hx)
            trans := fun x y z hxy hyz ↦ (hrel x z).2
              (trans_of Q ((hrel x y).1 hxy) ((hrel y z).1 hyz)) },
    fun S x y hx hy ↦ ?_, fun S hS ↦ ?_⟩
  · rw [isPartSum_of_equiv e hrel] at hx hy
    exact e.injective ((hasUniqueSum_def Q).1 hQ.hasUniqueSum (e '' S) (e x) (e y) hx hy)
  · rcases (hasArbitraryNonemptySum_def Q).1 hQ.hasArbitraryNonemptySum (e '' S) (hS.image e) with
      ⟨z, hz⟩
    refine ⟨e.symm z, (isPartSum_of_equiv e hrel (e.symm z) S).2 ?_⟩; simpa using hz

/-- Classical mereology is not axiomatizable by any first-order theory in
`FirstOrder.Language.strictOrder` (`main.tex:553`). -/
theorem not_firstOrderAxiomatizable_isClassicalMereology :
    ¬ ∃ T : FirstOrder.Language.strictOrder.Theory,
      ∀ (M : Type u) [Nonempty M] [FirstOrder.Language.strictOrder.Structure M],
        M ⊨ T ↔ IsClassicalMereology
          (fun x y : M ↦
            @FirstOrder.Language.Structure.RelMap FirstOrder.Language.strictOrder M _
              2 FirstOrder.Language.ltSymb ![x, y]) := by
  open FirstOrder FirstOrder.Language in
  rintro ⟨T, hT⟩
  let M₀ : Type u := ULift.{u} (ZeroRemoved (TopologicalSpace.RegularCloseds ℝ))
  let _ : Nonempty M₀ := ⟨⟨⟨⊤, top_ne_bot⟩⟩⟩
  let _ : LT M₀ := ⟨fun x y ↦ zeroRemovedPart x.down y.down⟩
  let _ : Language.strictOrder.Structure M₀ := Language.strictOrderStructure M₀
  have hM₀_cm : IsClassicalMereology
      (fun x y : M₀ ↦ @Structure.RelMap Language.strictOrder M₀ _ 2 ltSymb ![x, y]) :=
    isClassicalMereology_of_equiv Equiv.ulift (fun _ _ ↦ Iff.rfl)
      isClassicalMereology_zeroRemoved_regularCloseds_real
  have hM₀_T : M₀ ⊨ T := (hT M₀).2 hM₀_cm
  have hM₀_atomless : ∀ x : M₀, ∃ y : M₀,
      @Structure.RelMap Language.strictOrder M₀ _ 2 ltSymb ![y, x] := fun x ↦
    let ⟨y, hy⟩ := atomless_zeroRemovedPart_regularCloseds_real x.down; ⟨⟨y⟩, hy⟩
  have hM₀_card : Cardinal.lift.{u} ((2 : Cardinal.{0}) ^ Cardinal.aleph0) ≤ Cardinal.mk M₀ :=
    cardinal_ge_two_pow_aleph0_of_atomless_isClassicalMereology hM₀_cm hM₀_atomless
  have hlang_card :
      Cardinal.lift.{0} Language.strictOrder.card ≤ Cardinal.lift.{0} Cardinal.aleph0.{0} := by
    rw [Language.strictOrder.card_eq_one, Cardinal.lift_one, Cardinal.lift_id]
    exact Cardinal.one_le_aleph0
  have hle_card :
      Cardinal.lift.{u} Cardinal.aleph0.{0} ≤ Cardinal.lift.{0} (Cardinal.mk M₀) := by
    rw [Cardinal.lift_id'.{0, u}]
    exact (Cardinal.lift_le.2 (Cardinal.cantor Cardinal.aleph0).le).trans hM₀_card
  rcases Language.exists_elementarySubstructure_card_eq (L := Language.strictOrder)
    (∅ : Set M₀) Cardinal.aleph0.{0} le_rfl (by simp) hlang_card hle_card with ⟨S, _, hScard⟩
  rw [Cardinal.lift_id'.{0, u}] at hScard
  have hS_ne : Nonempty S := Cardinal.mk_ne_zero_iff.1 (by rw [hScard]; simp)
  have hS_T : S ⊨ T := (S.theory_model_iff T).2 hM₀_T
  have hS_cm : IsClassicalMereology
      (fun x y : S ↦ @Structure.RelMap Language.strictOrder S _ 2 ltSymb ![x, y]) :=
    (hT S).1 hS_T
  have hM₀_o6 : M₀ ⊨ Language.axiomO6 Language.strictOrder :=
    (Language.realize_axiomO6_iff (L := Language.strictOrder) (M := M₀)).2 ⟨hM₀_atomless⟩
  have hS_o6 : S ⊨ Language.axiomO6 Language.strictOrder :=
    (S.realize_sentence (Language.axiomO6 Language.strictOrder)).2 hM₀_o6
  let _ : LT S := Language.ltOfStructure Language.strictOrder S
  let _ : Language.strictOrder.StrictOrderedStructure S :=
    Language.strictOrderedStructure_ltOfStructure Language.strictOrder S
  have hS_nom : NoMinOrder S :=
    (Language.realize_axiomO6_iff (L := Language.strictOrder) (M := S)).1 hS_o6
  have hS_atomless : ∀ x : S,
      ∃ y : S, @Structure.RelMap Language.strictOrder S _ 2 ltSymb ![y, x] :=
    fun x ↦ hS_nom.exists_lt x
  have hS_ge : Cardinal.lift.{u} ((2 : Cardinal.{0}) ^ Cardinal.aleph0) ≤ Cardinal.mk S :=
    cardinal_ge_two_pow_aleph0_of_atomless_isClassicalMereology hS_cm hS_atomless
  rw [hScard, Cardinal.lift_le] at hS_ge
  exact not_le_of_gt (Cardinal.cantor Cardinal.aleph0) hS_ge

/-- Tarski's correspondence (`main.tex:556`):
1. Removing `⊥` from any nontrivial complete Boolean algebra yields a nonempty classical
   mereological structure;
2. Adjoining `⊥` to any nonempty classical mereological structure yields a nontrivial
   `CompleteBooleanAlgebra` preserving `withBotLattice`, `@WithBot.instLE`, unity as top, and `⊥`,
   whose suprema coincide with classical sums on nonempty subsets, and `(U, P)` is order-isomorphic
   to `ZeroRemoved L` for a nontrivial `CompleteBooleanAlgebra L`. -/
theorem tarski_completeBooleanAlgebra_correspondence :
    (∀ (L : Type*) [CompleteBooleanAlgebra L] [Nontrivial L],
      Nonempty (ZeroRemoved L) ∧ IsClassicalMereology (zeroRemovedPart (L := L))) ∧
    (∀ (U : Type u) (P : U → U → Prop) [Nonempty U] (hP : IsClassicalMereology P),
      Nontrivial (WithBot U) ∧
      (∃ cba : CompleteBooleanAlgebra (WithBot U),
        cba.toLattice = withBotLattice hP.isGrzegorczykMereology ∧
        cba.toLE = @WithBot.instLE U (@partialOrderOfSO U P hP.isStrictOrder).toLE ∧
        cba.toBot = (@WithBot.instOrderBot U (@partialOrderOfSO U P hP.isStrictOrder).toLE).toBot ∧
        @Top.top (WithBot U) cba.toTop = ((unity hP.hasUnity : U) : WithBot U)) ∧
      (∀ S : Set (WithBot U), S \ {⊥} = ∅ →
        @SupSet.sSup (WithBot U) (completeBooleanAlgebraWithBot hP).toSupSet S = ⊥) ∧
      (∀ S : Set (WithBot U), (S \ {⊥}).Nonempty →
        ∃ z : U,
          @SupSet.sSup (WithBot U) (completeBooleanAlgebraWithBot hP).toSupSet S =
            (z : WithBot U) ∧ IsPartSum P z {a : U | (a : WithBot U) ∈ S \ {⊥}}) ∧
      ∃ (L : Type u) (_ : CompleteBooleanAlgebra L) (_ : Nontrivial L)
        (e : U ≃ ZeroRemoved L), ∀ x y : U, P x y ↔ zeroRemovedPart (e x) (e y)) := by
  refine ⟨fun L _ _ ↦ ⟨nonempty_zeroRemoved_of_nontrivial, isClassicalMereology_zeroRemovedPart⟩,
    fun U P _ hP ↦ ⟨nontrivial_withBot,
      ⟨completeBooleanAlgebraWithBot hP, completeBooleanAlgebraWithBot_toLattice hP,
        completeBooleanAlgebraWithBot_toLE hP, completeBooleanAlgebraWithBot_toBot hP,
        completeBooleanAlgebraWithBot_top_of_nonempty hP⟩,
      fun S hS ↦ sSup_withBot_eq_bot hP hS, fun S hS ↦ sSup_withBot_eq_coe hP hS,
      exists_orderIso_zeroRemoved_of_isClassicalMereology hP⟩⟩

/-- On any finite nonempty universe, classical mereology coincides with both
`IsGrzegorczykMereologyWithUnity` and `IsGrzegorczykMereology` (`main.tex:558`). -/
theorem isClassicalMereology_iff_isGrzegorczykMereology_of_finite [Nonempty U] [Finite U]
    (P : U → U → Prop) :
    (IsClassicalMereology P ↔ IsGrzegorczykMereologyWithUnity P) ∧
      (IsClassicalMereology P ↔ IsGrzegorczykMereology P) := by
  have h2 : IsClassicalMereology P ↔ IsGrzegorczykMereology P := by
    refine ⟨IsClassicalMereology.isGrzegorczykMereology, fun hgm ↦ ?_⟩
    have _ := hgm.isStrictOrder
    refine (isClassicalMereology_def P).2 ⟨hgm.isStrictOrder,
      (grzegorczykMereology_entails_hierarchy hgm).2.2.1,
      (hasArbitraryNonemptySum_def P).2 fun S hS ↦ ?_⟩
    have hfin : S.Finite := Set.toFinite S
    rcases (existsUnique_finsetSum_of_isGrzegorczykMereology hgm hfin.toFinset
      (hfin.toFinset_nonempty.2 hS)).exists with ⟨z, hz⟩
    rw [hfin.coe_toFinset] at hz
    exact ⟨z, hz⟩
  exact ⟨h2.trans ⟨fun hgm ↦ (hasUnity_of_finite_isGrzegorczykMereology hgm).2,
    fun hwu ↦ hwu.isGrzegorczykMereology⟩, h2⟩

/-- Classification of finite nonempty classical mereological structures (`main.tex:558`): every
finite nonempty classical mereology is order-isomorphic to `{s : Finset (Fin n) // s ≠ ∅}` for
some `n ≥ 1` and has cardinality `2 ^ n - 1`. -/
theorem finite_classicalMereology_classification [Nonempty U] [Fintype U] {P : U → U → Prop}
    (hP : IsClassicalMereology P) :
    ∃ (n : ℕ) (_ : 1 ≤ n),
      Nonempty (@OrderIso U {s : Finset (Fin n) // s ≠ ∅}
        (@partialOrderOfSO U P hP.isStrictOrder).toLE Subtype.instLE) ∧
      Fintype.card U = 2 ^ n - 1 := by
  rcases exists_orderIso_nonemptyFinset_of_finite_isClassicalMereology hP with ⟨n, hn, ⟨e⟩⟩
  refine ⟨n, hn, ⟨e⟩, ?_⟩
  classical
  let eqv : Option {s : Finset (Fin n) // s ≠ ∅} ≃ Finset (Fin n) :=
    { toFun := fun o ↦ o.elim ∅ Subtype.val
      invFun := fun s ↦ if h : s = ∅ then none else some ⟨s, h⟩
      left_inv := fun o ↦ by cases o with | none => simp | some s => simp [s.2]
      right_inv := fun s ↦ by by_cases h : s = ∅ <;> simp [h] }
  have hcard := Fintype.card_congr eqv
  rw [Fintype.card_option, Fintype.card_finset, Fintype.card_fin,
    ← Fintype.card_congr e.toEquiv] at hcard
  omega

/-- On infinite universes, Grzegorczykian mereology without unity strictly separates from
classical mereology (`NonemptyFinsetNat` is Grzegorczykian yet not classical). -/
theorem grzegorczyk_vs_classical_infinite_separation :
    IsGrzegorczykMereology nonemptyFinsetStrictSubset ∧
      ¬ IsClassicalMereology nonemptyFinsetStrictSubset :=
  have _ : Nonempty NonemptyFinsetNat := nontrivial_nonemptyFinsetNat.to_nonempty
  ⟨isGrzegorczykMereology_nonemptyFinsetStrictSubset, fun hcm ↦
    not_exists_isUnity_nonemptyFinsetStrictSubset
      ((hasUnity_def _).1 hcm.isGrzegorczykMereologyWithUnity.hasUnity)⟩

private def bitClopen (k : ℕ) (b : Bool) : TopologicalSpace.Clopens (ℕ → Bool) :=
  ⟨{f | f k = b}, (isClopen_discrete {b}).preimage (continuous_apply k)⟩

private def cylClopen (n : ℕ) : TopologicalSpace.Clopens (ℕ → Bool) :=
  bitClopen n true ⊓ ((Finset.range n).sup (fun k ↦ bitClopen k true))ᶜ

private lemma mem_cylClopen_iff (n : ℕ) (f : ℕ → Bool) :
    f ∈ (cylClopen n : Set (ℕ → Bool)) ↔ f n = true ∧ ∀ k < n, f k = false := by
  simp only [cylClopen, bitClopen, TopologicalSpace.Clopens.coe_inf,
    TopologicalSpace.Clopens.coe_compl, TopologicalSpace.Clopens.coe_finset_sup, Set.mem_inter_iff,
    Set.mem_compl_iff, Set.mem_iUnion, SetLike.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨hn, hnot⟩
    refine ⟨hn, fun k hk ↦ ?_⟩
    cases hfk : f k
    · rfl
    · exact False.elim (hnot ⟨k, hk, hfk⟩)
  · rintro ⟨hn, hlt⟩
    refine ⟨hn, ?_⟩
    rintro ⟨k, hk, hfk⟩
    exact Bool.false_ne_true ((hlt k hk).symm.trans hfk)

private lemma cylClopen_ne_bot (n : ℕ) : cylClopen n ≠ ⊥ := by
  intro hbot
  have hmem : (fun k : ℕ ↦ decide (k = n)) ∈ (cylClopen n : Set (ℕ → Bool)) :=
    (mem_cylClopen_iff n _).2 ⟨by simp, fun k hk ↦ by simp [hk.ne]⟩
  rw [hbot] at hmem
  exact Set.notMem_empty _ hmem

private lemma cylClopen_disjoint {m n : ℕ} (hmn : m ≠ n) :
    cylClopen m ⊓ cylClopen n = ⊥ := by
  ext f
  simp only [TopologicalSpace.Clopens.coe_inf, TopologicalSpace.Clopens.coe_bot,
    Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hm hn
  rw [mem_cylClopen_iff] at hm hn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact Bool.false_ne_true ((hn.2 m hlt).symm.trans hm.1)
  · exact Bool.false_ne_true ((hm.2 n hgt).symm.trans hn.1)

/-- Even with unity (`IsGrzegorczykMereologyWithUnity`), Grzegorczykian mereology strictly differs
from classical mereology in the infinite case (`main.tex:558`): the clopen algebra of Cantor
space `ℕ → Bool` under `ZeroRemoved` satisfies `IsGrzegorczykMereologyWithUnity` yet fails
`HasArbitraryNonemptySum` (and hence fails `IsClassicalMereology`) on the countable even-cylinder
family. -/
theorem clopensCantor_grzegorczykWithUnity_not_classical :
    IsGrzegorczykMereologyWithUnity
        (zeroRemovedPart (L := TopologicalSpace.Clopens (ℕ → Bool))) ∧
      ¬ IsClassicalMereology
        (zeroRemovedPart (L := TopologicalSpace.Clopens (ℕ → Bool))) := by
  have _ : Nontrivial (TopologicalSpace.Clopens (ℕ → Bool)) := by
    refine ⟨⟨bitClopen 0 true, ⊥, fun heq ↦ ?_⟩⟩
    have hmem : (fun _ : ℕ ↦ true) ∈ (bitClopen 0 true : Set (ℕ → Bool)) := rfl
    rw [heq] at hmem
    exact Set.notMem_empty _ hmem
  refine ⟨isGrzegorczykMereologyWithUnity_zeroRemovedPart, fun hcm ↦ ?_⟩
  let S : Set (ZeroRemoved (TopologicalSpace.Clopens (ℕ → Bool))) :=
    {x | ∃ n : ℕ, x = ⟨cylClopen (2 * n), cylClopen_ne_bot (2 * n)⟩}
  have hS_ne : S.Nonempty := ⟨⟨cylClopen 0, cylClopen_ne_bot 0⟩, ⟨0, rfl⟩⟩
  rcases (hasArbitraryNonemptySum_def _).1 hcm.hasArbitraryNonemptySum S hS_ne with ⟨M, hM⟩
  rw [isPartSum_def] at hM
  let z₀ : ℕ → Bool := fun _ ↦ false
  have hz₀_mem : z₀ ∈ (M.1 : Set (ℕ → Bool)) := by
    refine M.1.isClosed.closure_subset (mem_closure_iff.2 fun U hU hz₀U ↦ ?_)
    rw [isOpen_pi_iff] at hU
    rcases hU z₀ hz₀U with ⟨I, t, ht_prop, htsub⟩
    let n : ℕ := I.sup id + 1
    let g : ℕ → Bool := fun k ↦ decide (k = 2 * n)
    have hg_U : g ∈ U := htsub fun i hi ↦ by
      have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
      have hgi : g i = z₀ i := by simp [g, z₀]; omega
      rw [hgi]
      exact (ht_prop i hi).2
    have hg_cyl : g ∈ (cylClopen (2 * n) : Set (ℕ → Bool)) :=
      (mem_cylClopen_iff (2 * n) g).2 ⟨by simp [g], fun k hk ↦ by simp [g, hk.ne]⟩
    have hg_M : g ∈ (M.1 : Set (ℕ → Bool)) :=
      (ingrediens_zeroRemovedPart_iff _ _).1 (hM.1 ⟨cylClopen (2 * n), cylClopen_ne_bot (2 * n)⟩
        ⟨n, rfl⟩) hg_cyl
    exact ⟨g, hg_U, hg_M⟩
  have hM_open := M.1.isOpen
  rw [isOpen_pi_iff] at hM_open
  rcases hM_open z₀ hz₀_mem with ⟨J, s, hs_prop, hJsub⟩
  let m : ℕ := J.sup id + 1
  let uClop : TopologicalSpace.Clopens (ℕ → Bool) := cylClopen (2 * m + 1) ⊓ M.1
  have huClop_ne : uClop ≠ ⊥ := by
    intro hbot
    let g' : ℕ → Bool := fun k ↦ decide (k = 2 * m + 1)
    have hg'_J : g' ∈ (J : Set ℕ).pi s := fun j hj ↦ by
      have hle : j ≤ J.sup id := Finset.le_sup (f := id) hj
      have hgj : g' j = z₀ j := by simp [g', z₀]; omega
      rw [hgj]
      exact (hs_prop j hj).2
    have hg'_mem : g' ∈ (uClop : Set (ℕ → Bool)) :=
      ⟨(mem_cylClopen_iff (2 * m + 1) g').2 ⟨by simp [g'], fun k hk ↦ by simp [g', hk.ne]⟩,
        hJsub hg'_J⟩
    rw [hbot] at hg'_mem
    exact Set.notMem_empty _ hg'_mem
  let u : ZeroRemoved (TopologicalSpace.Clopens (ℕ → Bool)) := ⟨uClop, huClop_ne⟩
  have huM : ingrediens zeroRemovedPart u M :=
    (ingrediens_zeroRemovedPart_iff u M).2 inf_le_right
  rcases hM.2 u huM with ⟨t, ⟨n, rfl⟩, hov⟩
  rw [overlaps_zeroRemovedPart_iff] at hov
  apply hov
  have hdisj := cylClopen_disjoint (show 2 * n ≠ 2 * m + 1 by omega)
  calc
    cylClopen (2 * n) ⊓ uClop = (cylClopen (2 * n) ⊓ cylClopen (2 * m + 1)) ⊓ M.1 := by
      simp [uClop, inf_assoc]
    _ = ⊥ ⊓ M.1 := by rw [hdisj]
    _ = ⊥ := bot_inf_eq _

end ClassicalMereology

end Papers.arxiv_2412_06663
