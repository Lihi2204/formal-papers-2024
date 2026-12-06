module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia S. Dergacheva and Anton A. Klyachko, "Forester's lattices and small non-Leighton
complexes", arXiv:2407.06680, https://arxiv.org/abs/2407.06680 (DOI: 10.1142/S1793525324500547).
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.PolygonalComplex.Realization.FiniteCover
public import PaperLib.Combinatorics.PolygonalComplex.Realization.Subdivision
public import Papers.arxiv_2407_06680.Commensurability
public import Papers.arxiv_2407_06680.Coverings

import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Factorization

/-!
# Main Theorem: Small Non-Leighton Polygonal Complexes with Common Universal Cover

This module completes the formalization of Natalia S. Dergacheva and Anton A. Klyachko,
*"Forester's lattices and small non-Leighton complexes"* (`arXiv:2407.06680`, Theorem 1 and
Fact (1)):

1. **Universal covering realizations**: We upgrade the combinatorial covering maps
   `covToK : PolygonalCoveringMap bsComplex24 complexK` and
   `covToL : PolygonalCoveringMap bsComplex24 complexL` to `TauCeti.PolygonalComplex.CoveringMap`,
   prove that `bsComplex24.Realization` is simply connected
   (`simplyConnectedSpace_bsComplex24Realization`), show that `covToKPoly.toRealization`,
   `covToLPoly.toRealization`, and `covToLTildePoly.toRealization` are topological covering maps,
   and lift `covToLPoly.toRealization` along `covToLTildePoly.toRealization` to obtain an
   explicit surjective topological covering map
   `covX24ToLTildeRealization : C(bsComplex24.Realization, complexLTilde.Realization)` (exhibiting
   $X_{2, 4}$ as a common universal cover of $K$, $L$, and $\tilde{L}$).
2. **Topological homeomorphisms $K \cong \bar{K}$ and $L \cong \bar{L}$**: Using face rotation
   (`rotateFace_realizationHomeomorph`), edge merging (`mergeFaces_realizationHomeomorph`), and
   combinatorial isomorphism (`Iso.toRealizationHomeomorph`), we construct explicit homeomorphisms
   `complexK.Realization ≃ₜ complexKBar.Realization` and
   `complexL.Realization ≃ₜ complexLBar.Realization`.
3. **Non-Leighton theorem (Theorem 1 & Fact (1))**: Combining the fundamental-group
   identifications on CW realizations (`fundamentalGroupRealizationEquiv`), the incommensurability
   of $\mathrm{BS}(2, 4)$ and $\mathrm{BS}(4, 16)$, and the finite-cover commensurability
   obstruction (`IsCoveringMap.not_exists_common_finiteCover_of_not_commensurable`), we prove that
   $(K, L)$, $(K, \tilde{L})$, and $(\bar{K}, \bar{L})$ admit no common finite cover (either
   topological or combinatorial).

## Main declarations

- `PolygonalCoveringMap.toCoveringMap`, `covToKPoly`, `covToLPoly`, `covToLTildePoly`:
  combinatorial covering maps on `TauCeti.PolygonalComplex`.
- `simplyConnectedSpace_bsComplex24Realization`, `covToK_isCoveringMap_realization`,
  `covToL_isCoveringMap_realization`, `covToLTilde_isFiniteCover_realization`,
  `covToLTilde_isCoveringMap_realization`, `covX24ToLTildeRealization`,
  `covX24ToLTilde_isCoveringMap_realization`, `covX24ToLTilde_surjective_realization`: simply
  connected universal cover $X_{2, 4}$ and topological covering maps onto $K$, $L$, and $\tilde{L}$.
- `complexKRealizationHomeomorphComplexKBar`,
  `complexLRealizationHomeomorphComplexLBar`: homeomorphisms between $K, L$ and the
  merged complexes $\bar{K}, \bar{L}$.
- `not_exists_common_finiteCover_K_L`, `not_exists_common_combinatorial_finiteCover_K_L`,
  `not_exists_common_finiteCover_K_LTilde`, `not_exists_common_combinatorial_finiteCover_K_LTilde`,
  `not_exists_common_finiteCover_KBar_LBar`, `theorem1_nonLeighton_K_L`,
  `fact1_nonLeighton_K_LTilde`: main non-Leighton theorems.

## Source correspondence

- `arXiv:2407.06680`, Section 1 (Theorem 1 and Fact (1)), Section 2 (homeomorphisms
  $K \cong \bar{K}$ and $L \cong \bar{L}$), and Section 4 (common universal cover $X_{2, 4}$).
-/

public section

namespace Papers.arxiv_2407_06680

open TauCeti TauCeti.PolygonalComplex

/-! ### 1. Topological Universal Coverings from $X_{2, 4}$ onto $K$, $L$, and $\tilde{L}$ -/

/-- Upgrade a `PolygonalCoveringMap` to `TauCeti.PolygonalComplex.CoveringMap`. -/
noncomputable def PolygonalCoveringMap.toCoveringMap
    {C₁ C₂ : PolygonalComplex.{0, 0, 0}} (φ : PolygonalCoveringMap C₁ C₂) :
    CoveringMap C₁ C₂ :=
  CoveringMap.ofCornerBijective φ.mapV φ.mapE φ.mapF φ.map_src φ.map_rev φ.map_sides
    (fun f' k ↦ φ.map_side f' k) φ.starBijective φ.cornerBijective

/-- Combinatorial covering map $X_{2, 4} \to K$ as a `TauCeti.PolygonalComplex.CoveringMap`. -/
noncomputable def covToKPoly : CoveringMap bsComplex24 complexK :=
  covToK.toCoveringMap

/-- Combinatorial covering map $X_{2, 4} \to L$ as a `TauCeti.PolygonalComplex.CoveringMap`. -/
noncomputable def covToLPoly : CoveringMap bsComplex24 complexL :=
  covToL.toCoveringMap

/-- Combinatorial $2$-sheeted covering map $\tilde{L} \to L$. -/
noncomputable def covToLTildePoly : CoveringMap complexLTilde complexL :=
  complexL.permCoverCoveringMap lDoubleCoverCocycle isCocycle1_lDoubleCoverCocycle

/-- The CW realization of the Baumslag--Solitar complex $X_{2, 4}$ is simply connected. -/
theorem simplyConnectedSpace_bsComplex24Realization :
    SimplyConnectedSpace bsComplex24.Realization :=
  simplyConnectedSpace_realization_of_isSimplyConnected bsComplex24 isSimplyConnected_bsComplex24

/-- The realized map $X_{2, 4} \to K$ is a topological covering map. -/
theorem covToK_isCoveringMap_realization :
    IsCoveringMap covToKPoly.toRealization :=
  covToKPoly.isCoveringMap_toRealization isPathConnected_complexK

/-- The realized map $X_{2, 4} \to K$ is surjective. -/
theorem covToK_surjective_realization :
    Function.Surjective covToKPoly.toRealization := by
  have _ : Nonempty bsComplex24.graph.V := ⟨(bsTreeRoot, 0)⟩
  exact covToKPoly.surjective_toRealization isPathConnected_complexK

/-- The realized map $X_{2, 4} \to L$ is a topological covering map. -/
theorem covToL_isCoveringMap_realization :
    IsCoveringMap covToLPoly.toRealization :=
  covToLPoly.isCoveringMap_toRealization isPathConnected_complexL

/-- The realized map $X_{2, 4} \to L$ is surjective. -/
theorem covToL_surjective_realization :
    Function.Surjective covToLPoly.toRealization := by
  have _ : Nonempty bsComplex24.graph.V := ⟨(bsTreeRoot, 0)⟩
  exact covToLPoly.surjective_toRealization isPathConnected_complexL

/-- The realized $2$-sheeted cover $\tilde{L} \to L$ is a genuine topological finite cover. -/
theorem covToLTilde_isFiniteCover_realization :
    TauCeti.IsFiniteCover covToLTildePoly.toRealization :=
  complexL.isFiniteCover_toRealization_permCover isPathConnected_complexL lDoubleCoverCocycle
    isCocycle1_lDoubleCoverCocycle

/-- The realized map $\tilde{L} \to L$ is a topological covering map. -/
theorem covToLTilde_isCoveringMap_realization :
    IsCoveringMap covToLTildePoly.toRealization :=
  covToLTilde_isFiniteCover_realization.isCoveringMap

private theorem exists_covX24ToLTildeRealization :
    ∃ F : C(bsComplex24.Realization, complexLTilde.Realization),
      (covToLTildePoly.toRealization : complexLTilde.Realization → complexL.Realization) ∘ F =
        covToLPoly.toRealization := by
  let y₀ : bsComplex24.Realization := bsComplex24.realizationVert (bsTreeRoot, 0)
  obtain ⟨z₀, hz₀⟩ :=
    covToLTilde_isFiniteCover_realization.surjective (covToLPoly.toRealization y₀)
  have _ : SimplyConnectedSpace bsComplex24.Realization :=
    simplyConnectedSpace_bsComplex24Realization
  have _ : PathConnectedSpace bsComplex24.Realization := inferInstance
  have _ : LocallyPathConnectedSpace bsComplex24.Realization := inferInstance
  have _ : Subsingleton (_root_.FundamentalGroup bsComplex24.Realization y₀) := inferInstance
  obtain ⟨F, ⟨_, hcomp⟩, -⟩ :=
    IsCoveringMap.existsUnique_continuousMap_lifts_of_subsingleton_fundamentalGroup
      covToLTilde_isCoveringMap_realization
      (A := bsComplex24.Realization) (f := covToLPoly.toRealization)
      (a₀ := y₀) (e₀ := z₀) hz₀
  exact ⟨F, hcomp⟩

/-- Topological covering map $|X_{2, 4}| \to |\tilde{L}|$ obtained by lifting the universal
covering $|X_{2, 4}| \to |L|$ along the $2$-sheeted cover $|\tilde{L}| \to |L|$. -/
noncomputable def covX24ToLTildeRealization :
    C(bsComplex24.Realization, complexLTilde.Realization) :=
  Classical.choose exists_covX24ToLTildeRealization

/-- Commutativity of the covering triangle $|X_{2, 4}| \to |\tilde{L}| \to |L|$. -/
theorem covX24ToLTildeRealization_comp :
    (covToLTildePoly.toRealization : complexLTilde.Realization → complexL.Realization) ∘
      covX24ToLTildeRealization = covToLPoly.toRealization :=
  Classical.choose_spec exists_covX24ToLTildeRealization

/-- The lifted map $|X_{2, 4}| \to |\tilde{L}|$ is a topological covering map. -/
theorem covX24ToLTilde_isCoveringMap_realization :
    IsCoveringMap
      (covX24ToLTildeRealization : bsComplex24.Realization → complexLTilde.Realization) :=
  IsCoveringMap.of_comp_eq covToL_isCoveringMap_realization
    covToLTilde_isCoveringMap_realization covX24ToLTildeRealization.continuous
    covX24ToLTildeRealization_comp

/-- The lifted covering map $|X_{2, 4}| \to |\tilde{L}|$ is surjective. -/
theorem covX24ToLTilde_surjective_realization :
    Function.Surjective
      (covX24ToLTildeRealization : bsComplex24.Realization → complexLTilde.Realization) := by
  have _ : PathConnectedSpace complexLTilde.Realization :=
    complexLTilde.pathConnectedSpace_realization isPathConnected_complexLTilde
  have _ : Nonempty bsComplex24.Realization :=
    ⟨bsComplex24.realizationVert (bsTreeRoot, 0)⟩
  exact IsCoveringMap.surjective covX24ToLTilde_isCoveringMap_realization

/-! ### 2. Homeomorphisms $K \cong \bar{K}$ and $L \cong \bar{L}$ -/

/-- Decidable equality on the faces of `complexK`. -/
local instance instDecEqComplexKFace : DecidableEq complexK.Face :=
  inferInstanceAs (DecidableEq KFace)

/-- Decidable equality on the faces of `complexL`. -/
local instance instDecEqComplexLFace : DecidableEq complexL.Face :=
  inferInstanceAs (DecidableEq LFace)

private noncomputable abbrev complexKRotated : PolygonalComplex.{0, 0, 0} :=
  complexK.rotateFace (KFace.face0 : complexK.Face) 2

private theorem isMergeable_complexKRotated :
    IsMergeableFacePair complexKRotated
      (KFace.face0 : complexKRotated.Face) (KFace.face1 : complexKRotated.Face) where
  ne := fun h ↦ by cases h
  two_le_sides₁ := by decide
  two_le_sides₂ := by decide
  side_zero_rev := rfl
  interior_edge f i h := by
    cases (f : KFace) with
    | face0 =>
        fin_cases i
        · exact Or.inl ⟨rfl, rfl⟩
        · rcases ((presentationGraph KGen).toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1
        · rcases ((presentationGraph KGen).toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1
        · rcases ((presentationGraph KGen).toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1
        · rcases ((presentationGraph KGen).toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1
    | face1 =>
        fin_cases i
        · exact Or.inr ⟨rfl, rfl⟩
        · rcases ((presentationGraph KGen).toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1
        · rcases ((presentationGraph KGen).toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1
        · rcases ((presentationGraph KGen).toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1
        · rcases ((presentationGraph KGen).toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1

private noncomputable abbrev complexKMergedRot : PolygonalComplex.{0, 0, 0} :=
  @rotateFace (complexKRotated.mergeFaces isMergeable_complexKRotated) (Classical.decEq _)
    none 2

private def dropZGen : KGen → KBarGen
  | .c => .c
  | .d => .d
  | .z => .c

private def liftKBarGen : KBarGen → KGen
  | .c => .c
  | .d => .d

private noncomputable def kRotDartToBar (d : complexKRotated.graph.E) : complexKBar.graph.E :=
  Sum.map dropZGen dropZGen d

private noncomputable def kBarDartToRot (e : complexKBar.graph.E) : complexKRotated.graph.E :=
  Sum.map liftKBarGen liftKBarGen e

private noncomputable abbrev kMergedDartEquiv :
    complexKMergedRot.graph.E ≃ complexKBar.graph.E where
  toFun d := kRotDartToBar d.1
  invFun e := ⟨kBarDartToRot e, fun h_eq ↦ by
    rcases (complexKRotated.graph.toGeomEdge_eq_toGeomEdge_iff.mp h_eq) with h1 | h1 <;>
      (rcases (e : KBarGen ⊕ KBarGen) with g | g <;> cases g <;> cases h1)⟩
  left_inv d := by
    rcases d with ⟨e, hd⟩
    apply Subtype.ext
    rcases (e : KGen ⊕ KGen) with g | g <;> cases g with
    | c | d => rfl
    | z =>
        exfalso
        have hside : complexKRotated.side KFace.face0 ⟨0, by decide⟩ =
            ((Sum.inl KGen.z : KGen ⊕ KGen) : complexKRotated.graph.E) := rfl
        rw [hside] at hd
        first
        | exact hd rfl
        | exact hd ((presentationGraph KGen).toGeomEdge_rev (Sum.inl KGen.z))
  right_inv e := by
    rcases (e : KBarGen ⊕ KBarGen) with g | g <;> cases g <;> rfl

private noncomputable abbrev kMergedFaceEquiv : complexKMergedRot.Face ≃ complexKBar.Face where
  toFun
    | none => (() : complexKBar.Face)
    | some ⟨g, h0, h1⟩ => by cases g <;> contradiction
  invFun _ := none
  left_inv f := by
    rcases f with _ | ⟨g, h0, h1⟩
    · rfl
    · cases g <;> contradiction
  right_inv u := by cases (u : Unit); rfl

private noncomputable def isoKMergedRotKBar : Iso complexKMergedRot complexKBar where
  mapV := Equiv.refl Unit
  mapE := kMergedDartEquiv
  mapF := kMergedFaceEquiv
  mapE_src _ := rfl
  mapE_rev d := by
    rcases d with ⟨e, _⟩
    rcases (e : KGen ⊕ KGen) with g | g <;> cases g <;> rfl
  sides_mapF f := by
    rcases f with _ | ⟨g, h0, h1⟩
    · rfl
    · cases g <;> contradiction
  side_mapF f k := by
    rcases f with _ | ⟨g, h0, h1⟩
    · trans (kMergedDartEquiv ((complexKRotated.mergeFaces isMergeable_complexKRotated).side
        none ⟨(k.1 + 2) % 8, by fin_cases k <;> decide⟩))
      · congr 1
        exact @rotateFace_side_eq (complexKRotated.mergeFaces isMergeable_complexKRotated)
          (Classical.decEq _) none 2 k
      · fin_cases k <;> (dsimp only; rfl)
    · cases g <;> contradiction

/-- The two-face subdivided complex $K$ and the one-face presentation complex $\bar{K}$ have
homeomorphic CW realizations. -/
noncomputable def complexKRealizationHomeomorphComplexKBar :
    complexK.Realization ≃ₜ complexKBar.Realization :=
  ((rotateFaceRealizationHomeomorph complexK (KFace.face0 : complexK.Face) 2).symm.trans
    (mergeFacesRealizationHomeomorph complexKRotated isMergeable_complexKRotated).symm).trans
    ((@rotateFaceRealizationHomeomorph (complexKRotated.mergeFaces isMergeable_complexKRotated)
      (Classical.decEq _) none 2).symm.trans isoKMergedRotKBar.toRealizationHomeomorph)

private noncomputable abbrev complexLRotated : PolygonalComplex.{0, 0, 0} :=
  complexL.rotateFace (LFace.D : complexL.Face) 2

private theorem isMergeable_complexLRotated :
    IsMergeableFacePair complexLRotated
      (LFace.C : complexLRotated.Face) (LFace.D : complexLRotated.Face) where
  ne := fun h ↦ by cases h
  two_le_sides₁ := by decide
  two_le_sides₂ := by decide
  side_zero_rev := rfl
  interior_edge f i h := by
    cases (f : LFace) with
    | A =>
        fin_cases i <;>
          (rcases (complexLRotated.graph.toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1)
    | B =>
        fin_cases i <;>
          (rcases (complexLRotated.graph.toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1)
    | C =>
        fin_cases i
        · exact Or.inl ⟨rfl, rfl⟩
        · rcases (complexLRotated.graph.toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1
        · rcases (complexLRotated.graph.toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1
        · rcases (complexLRotated.graph.toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1
        · rcases (complexLRotated.graph.toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1
    | D =>
        fin_cases i
        · exact Or.inr ⟨rfl, rfl⟩
        · rcases (complexLRotated.graph.toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1
        · rcases (complexLRotated.graph.toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1
        · rcases (complexLRotated.graph.toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1
        · rcases (complexLRotated.graph.toGeomEdge_eq_toGeomEdge_iff.mp h) with h1 | h1 <;>
            cases h1

private noncomputable abbrev complexLMergedRot : PolygonalComplex.{0, 0, 0} :=
  @rotateFace (complexLRotated.mergeFaces isMergeable_complexLRotated) (Classical.decEq _)
    none 6

private def dropT1Edge : LEdge → LBarEdge
  | .cBlack => .cBlack
  | .cWhite => .cWhite
  | .y => .y
  | .z => .z
  | .t => .t
  | .t1 => .cBlack

private def liftLBarEdge : LBarEdge → LEdge
  | .cBlack => .cBlack
  | .cWhite => .cWhite
  | .y => .y
  | .z => .z
  | .t => .t

private noncomputable abbrev lMergedDartEquiv :
    complexLMergedRot.graph.E ≃ complexLBar.graph.E where
  toFun d := ((dropT1Edge d.1.1, d.1.2) : complexLBar.graph.E)
  invFun p :=
    ⟨((liftLBarEdge p.1, p.2) : complexLRotated.graph.E), fun h_eq ↦ by
      rcases (complexLRotated.graph.toGeomEdge_eq_toGeomEdge_iff.mp h_eq) with h1 | h1 <;>
        (rcases (p : LBarEdge × Bool) with ⟨e, b⟩;
          cases e <;> cases b <;> cases h1)⟩
  left_inv d := by
    rcases d with ⟨eb, hd⟩
    apply Subtype.ext
    rcases (eb : LEdge × Bool) with ⟨e, b⟩
    cases e with
    | t1 =>
        cases b
        · have hside : complexLRotated.side LFace.C ⟨0, by decide⟩ = (LEdge.t1, true) := rfl
          rw [hside] at hd
          exact absurd (complexLRotated.graph.toGeomEdge_rev (LEdge.t1, false)).symm hd
        · exact absurd rfl hd
    | cBlack | cWhite | y | z | t =>
        cases b <;>
          (simp [dropT1Edge, liftLBarEdge]; rfl)
  right_inv p := by
    rcases (p : LBarEdge × Bool) with ⟨e, b⟩
    cases e <;> cases b <;> rfl

private noncomputable abbrev lMergedFaceEquiv : complexLMergedRot.Face ≃ complexLBar.Face where
  toFun
    | none => (LBarFace.CD : complexLBar.Face)
    | some ⟨.A, _, _⟩ => (LBarFace.A : complexLBar.Face)
    | some ⟨.B, _, _⟩ => (LBarFace.B : complexLBar.Face)
    | some ⟨.C, hC, _⟩ => absurd rfl hC
    | some ⟨.D, _, hD⟩ => absurd rfl hD
  invFun f := match (f : LBarFace) with
    | .A => some ⟨.A, ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩⟩
    | .B => some ⟨.B, ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩⟩
    | .CD => none
  left_inv f := by
    rcases f with _ | ⟨g, hC, hD⟩
    · rfl
    · cases g <;> first | rfl | contradiction
  right_inv f := by cases (f : LBarFace) <;> rfl

private noncomputable def isoLMergedRotLBar : Iso complexLMergedRot complexLBar where
  mapV := Equiv.refl LVertex
  mapE := lMergedDartEquiv
  mapF := lMergedFaceEquiv
  mapE_src d := by
    rcases d with ⟨eb, hd⟩
    rcases (eb : LEdge × Bool) with ⟨e, b⟩
    cases e with
    | t1 =>
        cases b
        · have hside : complexLRotated.side LFace.C ⟨0, by decide⟩ = (LEdge.t1, true) := rfl
          rw [hside] at hd
          exact absurd (complexLRotated.graph.toGeomEdge_rev (LEdge.t1, false)).symm hd
        · exact absurd rfl hd
    | cBlack | cWhite | y | z | t =>
        cases b <;> rfl
  mapE_rev d := by
    rcases d with ⟨eb, hd⟩
    rcases (eb : LEdge × Bool) with ⟨e, b⟩
    cases e <;> cases b <;> rfl
  sides_mapF f := by
    rcases f with _ | ⟨g, hC, hD⟩
    · rfl
    · cases g <;> first | rfl | contradiction
  side_mapF f k := by
    rcases f with _ | ⟨g, hC, hD⟩
    · trans (lMergedDartEquiv ((complexLRotated.mergeFaces isMergeable_complexLRotated).side
        none ⟨(k.1 + 6) % 8, by fin_cases k <;> decide⟩))
      · congr 1
        exact @rotateFace_side_eq (complexLRotated.mergeFaces isMergeable_complexLRotated)
          (Classical.decEq _) none 6 k
      · fin_cases k <;> (dsimp only; rfl)
    · cases g with
      | A =>
          trans (lMergedDartEquiv ((complexLRotated.mergeFaces isMergeable_complexLRotated).side
            (some ⟨LFace.A, hC, hD⟩) k))
          · congr 1
            exact @rotateFace_side_ne (complexLRotated.mergeFaces isMergeable_complexLRotated)
              (Classical.decEq _) none _ (Option.some_ne_none _) 6 k
          · fin_cases k <;> (dsimp only; rfl)
      | B =>
          trans (lMergedDartEquiv ((complexLRotated.mergeFaces isMergeable_complexLRotated).side
            (some ⟨LFace.B, hC, hD⟩) k))
          · congr 1
            exact @rotateFace_side_ne (complexLRotated.mergeFaces isMergeable_complexLRotated)
              (Classical.decEq _) none _ (Option.some_ne_none _) 6 k
          · fin_cases k <;> (dsimp only; rfl)
      | C => exact absurd rfl hC
      | D => exact absurd rfl hD

/-- The four-face complex $L$ and the three-face merged complex $\bar{L}$ have homeomorphic CW
realizations. -/
noncomputable def complexLRealizationHomeomorphComplexLBar :
    complexL.Realization ≃ₜ complexLBar.Realization :=
  ((rotateFaceRealizationHomeomorph complexL (LFace.D : complexL.Face) 2).symm.trans
    (mergeFacesRealizationHomeomorph complexLRotated isMergeable_complexLRotated).symm).trans
    ((@rotateFaceRealizationHomeomorph (complexLRotated.mergeFaces isMergeable_complexLRotated)
      (Classical.decEq _) none 6).symm.trans isoLMergedRotLBar.toRealizationHomeomorph)

/-! ### 3. Main Non-Leighton Theorems (Theorem 1 and Fact (1)) -/

private theorem isFiniteCover_comp_homeomorph
    {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    {p : E → X} (hp : TauCeti.IsFiniteCover p) (h : X ≃ₜ Y) :
    TauCeti.IsFiniteCover (h ∘ p) := by
  refine
    { isCoveringMap := ?_
      surjective := h.surjective.comp hp.surjective
      finite_fiber := fun y ↦ ?_ }
  · have hcov : IsCoveringMap (h : X → Y) := h.isCoveringMap
    exact hcov.comp hp.isCoveringMap fun y ↦
      (Set.finite_singleton (h.symm y)).subset fun x hx ↦
        h.injective (by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢; simpa using hx)
  · have hpre : (h ∘ p) ⁻¹' {y} = p ⁻¹' {h.symm y} := by
      ext e
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
      exact ⟨fun h1 ↦ h.injective (by simpa using h1), fun h2 ↦ by simp [h2]⟩
    rw [hpre]
    exact hp.finite_fiber (h.symm y)

/-- **Non-Leighton Theorem for $(K, L)$ (Theorem 1)**: no nonempty topological space admits
simultaneous finite covering maps onto `complexK.Realization` and `complexL.Realization`. -/
theorem not_exists_common_finiteCover_K_L :
    ¬ ∃ (E : Type) (_ : TopologicalSpace E) (_ : Nonempty E)
        (pK : E → complexK.Realization) (pL : E → complexL.Realization),
        TauCeti.IsFiniteCover pK ∧ TauCeti.IsFiniteCover pL := by
  have _ : PathConnectedSpace complexK.Realization :=
    complexK.pathConnectedSpace_realization isPathConnected_complexK
  have _ : PathConnectedSpace complexL.Realization :=
    complexL.pathConnectedSpace_realization isPathConnected_complexL
  refine IsCoveringMap.not_exists_common_finiteCover_of_not_commensurable
    (x₁ := complexK.realizationVert ()) (x₂ := complexL.realizationVert LVertex.white) ?_
  intro hcomm
  have hcomb : Group.IsAbstractlyCommensurable
      (complexK.FundamentalGroup ()) (complexL.FundamentalGroup LVertex.white) :=
    ((Group.IsAbstractlyCommensurable.of_mulEquiv
      (fundamentalGroupRealizationEquiv complexK isPathConnected_complexK ())).trans hcomm).trans
      (Group.IsAbstractlyCommensurable.of_mulEquiv
        (fundamentalGroupRealizationEquiv complexL isPathConnected_complexL LVertex.white).symm)
  exact not_isAbstractlyCommensurable_pi1K_pi1L hcomb

/-- **Combinatorial Non-Leighton Corollary for $(K, L)$**: no finite nonempty polygonal complex
admits simultaneous combinatorial covering maps onto `complexK` and `complexL`. -/
theorem not_exists_common_combinatorial_finiteCover_K_L :
    ¬ ∃ (C : PolygonalComplex.{0, 0, 0}) (_ : Nonempty C.graph.V) (_ : Finite C.graph.V),
        Nonempty (PolygonalCoveringMap C complexK) ∧
          Nonempty (PolygonalCoveringMap C complexL) := by
  rintro ⟨C, hV, hFinV, ⟨pK⟩, ⟨pL⟩⟩
  have hfinK : ∀ v : complexK.graph.V,
      Finite {v' : C.graph.V // pK.toCoveringMap.mapV v' = v} :=
    fun _ ↦ Subtype.finite
  have hfinL : ∀ v : complexL.graph.V,
      Finite {v' : C.graph.V // pL.toCoveringMap.mapV v' = v} :=
    fun _ ↦ Subtype.finite
  exact not_exists_common_finiteCover_K_L
    ⟨C.Realization, inferInstance, ⟨C.realizationVert hV.some⟩,
      pK.toCoveringMap.toRealization, pL.toCoveringMap.toRealization,
      pK.toCoveringMap.isFiniteCover_toRealization isPathConnected_complexK hfinK,
      pL.toCoveringMap.isFiniteCover_toRealization isPathConnected_complexL hfinL⟩

/-- **Non-Leighton Theorem for $(K, \tilde{L})$ (Fact (1))**: no nonempty topological space admits
simultaneous finite covering maps onto `complexK.Realization` and `complexLTilde.Realization`. -/
theorem not_exists_common_finiteCover_K_LTilde :
    ¬ ∃ (E : Type) (_ : TopologicalSpace E) (_ : Nonempty E)
        (pK : E → complexK.Realization) (pLTilde : E → complexLTilde.Realization),
        TauCeti.IsFiniteCover pK ∧ TauCeti.IsFiniteCover pLTilde := by
  have _ : PathConnectedSpace complexK.Realization :=
    complexK.pathConnectedSpace_realization isPathConnected_complexK
  have _ : PathConnectedSpace complexLTilde.Realization :=
    complexLTilde.pathConnectedSpace_realization isPathConnected_complexLTilde
  refine IsCoveringMap.not_exists_common_finiteCover_of_not_commensurable
    (x₁ := complexK.realizationVert ()) (x₂ := complexLTilde.realizationVert complexLTildeBase) ?_
  intro hcomm
  have hcomb : Group.IsAbstractlyCommensurable
      (complexK.FundamentalGroup ()) (complexLTilde.FundamentalGroup complexLTildeBase) :=
    ((Group.IsAbstractlyCommensurable.of_mulEquiv
      (fundamentalGroupRealizationEquiv complexK isPathConnected_complexK ())).trans hcomm).trans
      (Group.IsAbstractlyCommensurable.of_mulEquiv
        (fundamentalGroupRealizationEquiv complexLTilde isPathConnected_complexLTilde
          complexLTildeBase).symm)
  exact not_isAbstractlyCommensurable_pi1K_pi1LTilde hcomb

/-- **Combinatorial Non-Leighton Corollary for $(K, \tilde{L})$**: no finite nonempty polygonal
complex admits simultaneous combinatorial covering maps onto `complexK` and `complexLTilde`. -/
theorem not_exists_common_combinatorial_finiteCover_K_LTilde :
    ¬ ∃ (C : PolygonalComplex.{0, 0, 0}) (_ : Nonempty C.graph.V) (_ : Finite C.graph.V),
        Nonempty (PolygonalCoveringMap C complexK) ∧
          Nonempty (PolygonalCoveringMap C complexLTilde) := by
  rintro ⟨C, hV, hFinV, ⟨pK⟩, ⟨pLTilde⟩⟩
  have hfinK : ∀ v : complexK.graph.V,
      Finite {v' : C.graph.V // pK.toCoveringMap.mapV v' = v} :=
    fun _ ↦ Subtype.finite
  have hfinLTilde : ∀ v : complexLTilde.graph.V,
      Finite {v' : C.graph.V // pLTilde.toCoveringMap.mapV v' = v} :=
    fun _ ↦ Subtype.finite
  exact not_exists_common_finiteCover_K_LTilde
    ⟨C.Realization, inferInstance, ⟨C.realizationVert hV.some⟩,
      pK.toCoveringMap.toRealization, pLTilde.toCoveringMap.toRealization,
      pK.toCoveringMap.isFiniteCover_toRealization isPathConnected_complexK hfinK,
      pLTilde.toCoveringMap.isFiniteCover_toRealization isPathConnected_complexLTilde hfinLTilde⟩

/-- **Non-Leighton Theorem for $(\bar{K}, \bar{L})$**: the one-face presentation complex $\bar{K}$
and the three-face merged complex $\bar{L}$ likewise admit no common finite cover. -/
theorem not_exists_common_finiteCover_KBar_LBar :
    ¬ ∃ (E : Type) (_ : TopologicalSpace E) (_ : Nonempty E)
        (pKBar : E → complexKBar.Realization) (pLBar : E → complexLBar.Realization),
        TauCeti.IsFiniteCover pKBar ∧ TauCeti.IsFiniteCover pLBar := by
  rintro ⟨E, hTop, hNE, pKBar, pLBar, hpKBar, hpLBar⟩
  exact not_exists_common_finiteCover_K_L
    ⟨E, hTop, hNE,
      complexKRealizationHomeomorphComplexKBar.symm ∘ pKBar,
      complexLRealizationHomeomorphComplexLBar.symm ∘ pLBar,
      isFiniteCover_comp_homeomorph hpKBar complexKRealizationHomeomorphComplexKBar.symm,
      isFiniteCover_comp_homeomorph hpLBar complexLRealizationHomeomorphComplexLBar.symm⟩

/-- **Theorem 1 of `arXiv:2407.06680`**: the two finite two-dimensional polygonal complexes $K$
(`1` vertex, `3` edges, `2` faces) and $L$ (`2` vertices, `6` edges, `4` faces) are path-connected,
homeomorphic to $\bar{K}$ (`1` vertex, `2` edges, `1` face) and $\bar{L}$ (`2` vertices, `5` edges,
`3` faces), share the simply connected universal cover $X_{2, 4}$ via explicit covering maps, and
admit no common finite cover. -/
theorem theorem1_nonLeighton_K_L :
    (Nat.card complexK.graph.V = 1 ∧ Nat.card complexK.graph.GeomEdge = 3 ∧
      Nat.card complexK.Face = 2) ∧
    (Nat.card complexL.graph.V = 2 ∧ Nat.card complexL.graph.GeomEdge = 6 ∧
      Nat.card complexL.Face = 4) ∧
    (Nat.card complexKBar.graph.V = 1 ∧ Nat.card complexKBar.graph.GeomEdge = 2 ∧
      Nat.card complexKBar.Face = 1) ∧
    (Nat.card complexLBar.graph.V = 2 ∧ Nat.card complexLBar.graph.GeomEdge = 5 ∧
      Nat.card complexLBar.Face = 3) ∧
    Nonempty (complexK.Realization ≃ₜ complexKBar.Realization) ∧
    Nonempty (complexL.Realization ≃ₜ complexLBar.Realization) ∧
    SimplyConnectedSpace bsComplex24.Realization ∧
    IsCoveringMap covToKPoly.toRealization ∧
    IsCoveringMap covToLPoly.toRealization ∧
    (¬ ∃ (E : Type) (_ : TopologicalSpace E) (_ : Nonempty E)
        (pK : E → complexK.Realization) (pL : E → complexL.Realization),
        TauCeti.IsFiniteCover pK ∧ TauCeti.IsFiniteCover pL) :=
  ⟨⟨card_complexK_vertices, card_complexK_geomEdges, card_complexK_faces⟩,
   ⟨card_complexL_vertices, card_complexL_geomEdges, card_complexL_faces⟩,
   ⟨card_complexKBar_vertices, card_complexKBar_geomEdges, card_complexKBar_faces⟩,
   ⟨card_complexLBar_vertices, card_complexLBar_geomEdges, card_complexLBar_faces⟩,
   ⟨complexKRealizationHomeomorphComplexKBar⟩,
   ⟨complexLRealizationHomeomorphComplexLBar⟩,
   simplyConnectedSpace_bsComplex24Realization,
   covToK_isCoveringMap_realization,
   covToL_isCoveringMap_realization,
   not_exists_common_finiteCover_K_L⟩

/-- **Fact (1) of `arXiv:2407.06680`**: the complexes $K$ (`1` vertex, `3` edges, `2` faces) and
$\tilde{L}$ (`4` vertices, `12` edges, `8` faces, a $2$-sheeted cover of $L$) share the simply
connected universal cover $|X_{2, 4}|$ via surjective covering maps `covToKPoly.toRealization`
and `covX24ToLTildeRealization` and admit no common finite cover, while $\pi_1(K) \cong
\mathrm{BS}(2, 4)$ is a one-relator group and $\pi_1(\tilde{L})$ is an index-$4$ subgroup of
the one-relator group $\mathrm{BS}(4, 16)$. -/
theorem fact1_nonLeighton_K_LTilde :
    (Nat.card complexK.graph.V = 1 ∧ Nat.card complexK.graph.GeomEdge = 3 ∧
      Nat.card complexK.Face = 2) ∧
    (Nat.card complexLTilde.graph.V = 4 ∧ Nat.card complexLTilde.graph.GeomEdge = 12 ∧
      Nat.card complexLTilde.Face = 8) ∧
    TauCeti.IsFiniteCover covToLTildePoly.toRealization ∧
    Nonempty (complexK.FundamentalGroup () ≃* BaumslagSolitar 2 4) ∧
    Nonempty (complexLTilde.FundamentalGroup complexLTildeBase ≃* BaumslagSolitar.bs416KerFour) ∧
    BaumslagSolitar.bs416KerFour.index = 4 ∧
    SimplyConnectedSpace bsComplex24.Realization ∧
    IsCoveringMap covToKPoly.toRealization ∧
    Function.Surjective covToKPoly.toRealization ∧
    IsCoveringMap
      (covX24ToLTildeRealization : bsComplex24.Realization → complexLTilde.Realization) ∧
    Function.Surjective
      (covX24ToLTildeRealization : bsComplex24.Realization → complexLTilde.Realization) ∧
    (¬ ∃ (E : Type) (_ : TopologicalSpace E) (_ : Nonempty E)
        (pK : E → complexK.Realization) (pLTilde : E → complexLTilde.Realization),
        TauCeti.IsFiniteCover pK ∧ TauCeti.IsFiniteCover pLTilde) :=
  ⟨⟨card_complexK_vertices, card_complexK_geomEdges, card_complexK_faces⟩,
   ⟨card_complexLTilde_vertices, card_complexLTilde_geomEdges, card_complexLTilde_faces⟩,
   covToLTilde_isFiniteCover_realization,
   ⟨complexKFundamentalGroupEquiv⟩,
   ⟨complexLTildeFundamentalGroupEquiv⟩,
   BaumslagSolitar.bs416KerFour_index,
   simplyConnectedSpace_bsComplex24Realization,
   covToK_isCoveringMap_realization,
   covToK_surjective_realization,
   covX24ToLTilde_isCoveringMap_realization,
   covX24ToLTilde_surjective_realization,
   not_exists_common_finiteCover_K_LTilde⟩

end Papers.arxiv_2407_06680
