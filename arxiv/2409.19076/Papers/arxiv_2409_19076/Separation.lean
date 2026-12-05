module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier García-Martínez, Andrea Montoli,
   Diana Rodelo, Tim Van der Linden, "A comparison between weakly protomodular and protomodular
   objects in unital categories", arXiv:2409.19076, https://arxiv.org/abs/2409.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19076.Examples
public import Papers.arxiv_2409_19076.UnitalMagma
public import Papers.arxiv_2409_19076.WeaklyProtomodular

/-!
# Separation Theorems and Strict Hierarchy in `LPMCat` (`arXiv:2409.19076`, §2)

Formalization of the separation results and final strict-inclusion hierarchy of `arXiv:2409.19076`:
1. `NatLPM` is not weakly protomodular in `LPMCat`, hence `LPMCat` is not protomodular.
2. `IntWProtLPM` (as well as every member of the three-parameter family `GenIntWProtLPM i k j` for
   `1 ≤ i`, `2 ≤ k`, `1 ≤ j ≤ k - 1`) is weakly protomodular in `LPMCat`, yet `IntWProtLPM` fails
   to be protomodular because it contains `NatLPM` as a subalgebra
   (`\label{E: wproto, not proto}` and `Remark`, L466–508).
3. `NatProtLPM` is protomodular in `LPMCat` yet is not a left loop.
4. Strict inclusions `{left loops} ⊊ {protomodular objects} ⊊ {weakly protomodular objects}`
   in `LPMCat` (`L534–537`).

## Main declarations

- `Papers.arxiv_2409_19076.natLPM_not_isWeaklyProtomodularObj`,
  `Papers.arxiv_2409_19076.lpmCat_not_isProtomodular`,
  `Papers.arxiv_2409_19076.lpmCat_not_isProtomodular_univ`: `NatLPM` is not weakly protomodular
  and `LPMCat` is not protomodular.
- `Papers.arxiv_2409_19076.intWProtLPM_isWeaklyProtomodularObj`,
  `Papers.arxiv_2409_19076.intWProtLPM_not_isProtomodularObj`,
  `Papers.arxiv_2409_19076.genIntWProtLPM_isWeaklyProtomodularObj`: weakly protomodular
  non-protomodular objects on `ℤ`.
- `Papers.arxiv_2409_19076.natProtLPM_isProtomodularObj`,
  `Papers.arxiv_2409_19076.natProtLPM_not_leftLoop`: protomodular non-left-loop witness.
- `Papers.arxiv_2409_19076.IsLeftLoopObj`,
  `Papers.arxiv_2409_19076.leftLoopObj_subset_protomodularObj`,
  `Papers.arxiv_2409_19076.protomodularObj_subset_weaklyProtomodularObj`,
  `Papers.arxiv_2409_19076.leftLoopObj_ssubset_protomodularObj`,
  `Papers.arxiv_2409_19076.protomodularObj_ssubset_weaklyProtomodularObj`: strict class
  inclusions in `LPMCat`.

## Source correspondence

`Weakly_protomodular.tex` (`arXiv:2409.19076`):
- `\label{E:nwp}` (L358–359): `natLPM_not_isWeaklyProtomodularObj`, `lpmCat_not_isProtomodular`,
  `lpmCat_not_isProtomodular_univ`.
- `\label{E: wproto, not proto}` (L455–464): `intWProtLPM_isWeaklyProtomodularObj`,
  `intWProtLPM_not_isProtomodularObj`.
- `Remark` (L466–508): `genIntWProtLPM_isWeaklyProtomodularObj`.
- `\label{E:protnonloop}` (L528–532): `natProtLPM_isProtomodularObj`, `natProtLPM_not_leftLoop`.
- Strict inclusions (L534–537): `IsLeftLoopObj`, `leftLoopObj_subset_protomodularObj`,
  `protomodularObj_subset_weaklyProtomodularObj`, `leftLoopObj_ssubset_protomodularObj`,
  `protomodularObj_ssubset_weaklyProtomodularObj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19076

open CategoryTheory PaperLib.CategoryTheory
open scoped _root_.Papers.arxiv_2409_19076.LPMHom

universe u

/-! ### Non-Protomodularity of `LPMCat` -/

/-- `NatLPM` is not a weakly protomodular object in `LPMCat`. -/
theorem natLPM_not_isWeaklyProtomodularObj :
    ¬ IsWeaklyProtomodularObj (LPMCat.of NatLPM) := by
  rw [lpmCat_isWeaklyProtomodularObj_iff]
  push Not
  exact ⟨⟨1⟩, fun xs hxs ↦ NatLPM.not_exists_ldiv_chain (by decide) ⟨xs, hxs⟩⟩

/-- The category `LPMCat.{0}` is not protomodular. -/
theorem lpmCat_not_isProtomodular : ¬ IsProtomodular LPMCat.{0} := by
  intro hC
  exact natLPM_not_isWeaklyProtomodularObj
    (isProtomodular_iff_forall_isWeaklyProtomodularObj.mp hC (LPMCat.of NatLPM))

@[instance_reducible]
private def uliftLPM {X : Type} [LeftPseudocancellativeMagma X] :
    LeftPseudocancellativeMagma (ULift.{u} X) where
  one := ULift.up 1
  mul x y := ULift.up (x.down * y.down)
  ldiv x y := ULift.up (LeftPseudocancellativeMagma.ldiv x.down y.down)
  one_mul x := congrArg ULift.up (one_mul x.down)
  mul_one x := congrArg ULift.up (mul_one x.down)
  mul_ldiv_cancel x y :=
    congrArg ULift.up (LeftPseudocancellativeMagma.mul_ldiv_cancel x.down y.down)

private lemma uliftLPM_foldr_down {X : Type} [LeftPseudocancellativeMagma X] :
    have _inst : LeftPseudocancellativeMagma (ULift.{u} X) := uliftLPM.{u}
    ∀ (ys : List (ULift.{u} X)) (z : ULift.{u} X),
      (ys.foldr LeftPseudocancellativeMagma.ldiv z).down =
        (ys.map ULift.down).foldr LeftPseudocancellativeMagma.ldiv z.down := by
  intro _inst ys
  induction ys with
  | nil => intro _; rfl
  | cons a tl ih =>
    intro z
    simp only [List.foldr_cons, List.map_cons]
    exact congrArg (LeftPseudocancellativeMagma.ldiv a.down) (ih z)

/-- The category `LPMCat.{u}` is not protomodular in any universe `u`. -/
theorem lpmCat_not_isProtomodular_univ : ¬ IsProtomodular LPMCat.{u} := by
  intro hC
  let _inst : LeftPseudocancellativeMagma (ULift.{u} NatLPM) := uliftLPM.{u}
  have hW : IsWeaklyProtomodularObj (LPMCat.of (ULift.{u} NatLPM)) :=
    isProtomodular_iff_forall_isWeaklyProtomodularObj.mp hC (LPMCat.of (ULift.{u} NatLPM))
  obtain ⟨xs, hxs⟩ := lpmCat_isWeaklyProtomodularObj_iff.mp hW (ULift.up ⟨1⟩)
  have hchain : (xs.map ULift.down).foldr LeftPseudocancellativeMagma.ldiv ⟨1⟩ = (1 : NatLPM) :=
    (uliftLPM_foldr_down xs (ULift.up ⟨1⟩)).symm.trans (congrArg ULift.down hxs)
  exact NatLPM.not_exists_ldiv_chain (by decide) ⟨xs.map ULift.down, hchain⟩

/-! ### Weakly Protomodular Non-Protomodular Objects (`\label{E: wproto, not proto}` & `Remark`) -/

/-- `IntWProtLPM` is a weakly protomodular object in `LPMCat`. -/
theorem intWProtLPM_isWeaklyProtomodularObj :
    IsWeaklyProtomodularObj (LPMCat.of IntWProtLPM) :=
  lpmCat_isWeaklyProtomodularObj_iff.mpr IntWProtLPM.exists_ldiv_chain

/-- `IntWProtLPM` is not a protomodular object in `LPMCat`, since it contains `NatLPM` as a
non-weakly-protomodular subalgebra. -/
theorem intWProtLPM_not_isProtomodularObj :
    ¬ IsProtomodularObj (LPMCat.of IntWProtLPM) := by
  intro hProt
  have hSubWProt : IsWeaklyProtomodularObj (LPMCat.of NatLPM.subalgebra) :=
    lpmCat_isWeaklyProtomodularObj_subalgebra hProt NatLPM.subalgebra
  have hNatWProt : IsWeaklyProtomodularObj (LPMCat.of NatLPM) :=
    hSubWProt.of_iso NatLPM.subalgebraIso.symm
  exact natLPM_not_isWeaklyProtomodularObj hNatWProt

/-- Every member of the three-parameter family `GenIntWProtLPM i k j` (`1 ≤ i`, `2 ≤ k`,
`1 ≤ j ≤ k - 1`) is a weakly protomodular object in `LPMCat`. -/
theorem genIntWProtLPM_isWeaklyProtomodularObj {i k j : ℤ} (hi : 1 ≤ i) (hk : 2 ≤ k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    have _inst := GenIntWProtLPM.instLeftPseudocancellativeMagma hi hk hj1 hjk
    IsWeaklyProtomodularObj (LPMCat.of (GenIntWProtLPM i k j)) := by
  intro _inst
  exact lpmCat_isWeaklyProtomodularObj_iff.mpr
    (GenIntWProtLPM.exists_ldiv_chain hi hk hj1 hjk)

/-! ### Protomodular Non-Left-Loop Object -/

/-- `NatProtLPM` is a protomodular object in `LPMCat`. -/
theorem natProtLPM_isProtomodularObj :
    IsProtomodularObj (LPMCat.of NatProtLPM) :=
  lpmCat_isProtomodularObj_of_ldiv_self NatProtLPM.ldiv_self

/-- `NatProtLPM` is not a left loop: `ldiv 1 (1 * 2) = 0 ≠ 2`. -/
theorem natProtLPM_not_leftLoop :
    ¬ ∀ x y : NatProtLPM, LeftPseudocancellativeMagma.ldiv x (x * y) = y := by
  intro h
  exact NatProtLPM.not_leftLoop_witness (h ⟨1⟩ ⟨2⟩)

/-! ### Strict Inclusions `{left loops} ⊊ {protomodular} ⊊ {weakly protomodular}` -/

/-- Predicate expressing that an object `X : LPMCat.{u}` is a left loop, i.e., satisfies
`ldiv x (x * y) = y` for all `x, y : X`. -/
@[expose] def IsLeftLoopObj (X : LPMCat.{u}) : Prop :=
  ∀ x y : X, LeftPseudocancellativeMagma.ldiv x (x * y) = y

/-- Definitional unfolding of `IsLeftLoopObj`. -/
theorem isLeftLoopObj_def (X : LPMCat.{u}) :
    IsLeftLoopObj X = ∀ x y : X, LeftPseudocancellativeMagma.ldiv x (x * y) = y := rfl

/-- Characterization of `IsLeftLoopObj`. -/
@[simp] theorem isLeftLoopObj_iff (X : LPMCat.{u}) :
    IsLeftLoopObj X ↔ ∀ x y : X, LeftPseudocancellativeMagma.ldiv x (x * y) = y := Iff.rfl

/-- Every `LeftLoop` satisfies `IsLeftLoopObj`. -/
theorem isLeftLoopObj_of_leftLoop (Q : Type u) [LeftLoop Q] :
    IsLeftLoopObj (LPMCat.of Q) :=
  fun x y ↦ LeftQuasigroup.ldiv_mul_cancel x y

/-- Every left loop in `LPMCat` is a protomodular object. -/
theorem leftLoopObj_subset_protomodularObj :
    {X : LPMCat.{u} | IsLeftLoopObj X} ⊆ {X : LPMCat.{u} | IsProtomodularObj X} := by
  intro X hX
  exact lpmCat_isProtomodularObj_of_ldiv_self fun x ↦ by
    calc
      LeftPseudocancellativeMagma.ldiv x x = LeftPseudocancellativeMagma.ldiv x (x * 1) := by
        rw [mul_one]
      _ = 1 := hX x 1

/-- Every protomodular object in `LPMCat` is a weakly protomodular object. -/
theorem protomodularObj_subset_weaklyProtomodularObj :
    {X : LPMCat.{u} | IsProtomodularObj X} ⊆ {X : LPMCat.{u} | IsWeaklyProtomodularObj X} :=
  fun _ hX ↦ hX.isWeaklyProtomodularObj

/-- Strict inclusion `{left loops} ⊊ {protomodular objects}` in `LPMCat.{0}`. -/
theorem leftLoopObj_ssubset_protomodularObj :
    {X : LPMCat.{0} | IsLeftLoopObj X} ⊂ {X : LPMCat.{0} | IsProtomodularObj X} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨leftLoopObj_subset_protomodularObj, fun heq ↦ ?_⟩
  have hmem : LPMCat.of NatProtLPM ∈ {X : LPMCat.{0} | IsProtomodularObj X} :=
    natProtLPM_isProtomodularObj
  rw [← heq] at hmem
  exact natProtLPM_not_leftLoop hmem

/-- Strict inclusion `{protomodular objects} ⊊ {weakly protomodular objects}` in `LPMCat.{0}`. -/
theorem protomodularObj_ssubset_weaklyProtomodularObj :
    {X : LPMCat.{0} | IsProtomodularObj X} ⊂ {X : LPMCat.{0} | IsWeaklyProtomodularObj X} := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨protomodularObj_subset_weaklyProtomodularObj, fun heq ↦ ?_⟩
  have hmem : LPMCat.of IntWProtLPM ∈ {X : LPMCat.{0} | IsWeaklyProtomodularObj X} :=
    intWProtLPM_isWeaklyProtomodularObj
  rw [← heq] at hmem
  exact intWProtLPM_not_isProtomodularObj hmem

/-- Universe-polymorphic strict inclusion `{left loops} ⊊ {protomodular objects}` in
`LPMCat.{u}`. -/
theorem leftLoopObj_ssubset_protomodularObj_univ :
    {X : LPMCat.{u} | IsLeftLoopObj X} ⊂ {X : LPMCat.{u} | IsProtomodularObj X} := by
  let _inst : LeftPseudocancellativeMagma (ULift.{u} NatProtLPM) := uliftLPM.{u}
  refine Set.ssubset_iff_subset_ne.mpr ⟨leftLoopObj_subset_protomodularObj, fun heq ↦ ?_⟩
  have hmem : LPMCat.of (ULift.{u} NatProtLPM) ∈ {X : LPMCat.{u} | IsProtomodularObj X} :=
    lpmCat_isProtomodularObj_of_ldiv_self fun x ↦ congrArg ULift.up (NatProtLPM.ldiv_self x.down)
  rw [← heq] at hmem
  exact NatProtLPM.not_leftLoop_witness (congrArg ULift.down (hmem ⟨⟨1⟩⟩ ⟨⟨2⟩⟩))

/-- Universe-polymorphic strict inclusion `{protomodular objects} ⊊ {weakly protomodular objects}`
in `LPMCat.{u}`. -/
theorem protomodularObj_ssubset_weaklyProtomodularObj_univ :
    {X : LPMCat.{u} | IsProtomodularObj X} ⊂ {X : LPMCat.{u} | IsWeaklyProtomodularObj X} := by
  let _instInt : LeftPseudocancellativeMagma (ULift.{u} IntWProtLPM) := uliftLPM.{u}
  let _instNat : LeftPseudocancellativeMagma (ULift.{u} NatLPM) := uliftLPM.{u}
  refine Set.ssubset_iff_subset_ne.mpr ⟨protomodularObj_subset_weaklyProtomodularObj, fun heq ↦ ?_⟩
  have hmem :
      LPMCat.of (ULift.{u} IntWProtLPM) ∈ {X : LPMCat.{u} | IsWeaklyProtomodularObj X} := by
    refine lpmCat_isWeaklyProtomodularObj_iff.mpr fun x ↦ ?_
    obtain ⟨xs, hxs⟩ := IntWProtLPM.exists_ldiv_chain x.down
    refine ⟨xs.map ULift.up, ?_⟩
    have hdown : ((xs.map ULift.up).foldr LeftPseudocancellativeMagma.ldiv x).down = 1 := by
      rw [uliftLPM_foldr_down]
      have hmap_id : (xs.map ULift.up).map ULift.down = xs := by
        rw [List.map_map]
        exact List.map_id xs
      rw [hmap_id, hxs]
    exact ULift.ext hdown
  rw [← heq] at hmem
  let emb : LPMCat.of (ULift.{u} NatLPM) ⟶ LPMCat.of (ULift.{u} IntWProtLPM) :=
    LPMCat.ofHom
      { toFun := fun n ↦ ULift.up (NatLPM.toIntWProtLPM n.down)
        map_one' := rfl
        map_mul' := fun x y ↦ congrArg ULift.up (map_mul NatLPM.toIntWProtLPM x.down y.down)
        map_ldiv' := fun x y ↦
          congrArg ULift.up (LPMHom.map_ldiv NatLPM.toIntWProtLPM x.down y.down) }
  have hemb_mono : Mono emb := (LPMCat.mono_iff_injective emb).mpr fun x y h ↦
    ULift.ext (NatLPM.toIntWProtLPM_injective (congrArg ULift.down h))
  have hNatW : IsWeaklyProtomodularObj (LPMCat.of (ULift.{u} NatLPM)) :=
    lpmCat_isWeaklyProtomodularObj_of_mono emb hmem
  obtain ⟨xs, hxs⟩ := lpmCat_isWeaklyProtomodularObj_iff.mp hNatW (ULift.up ⟨1⟩)
  have hchain : (xs.map ULift.down).foldr LeftPseudocancellativeMagma.ldiv ⟨1⟩ = (1 : NatLPM) :=
    (uliftLPM_foldr_down xs (ULift.up ⟨1⟩)).symm.trans (congrArg ULift.down hxs)
  exact NatLPM.not_exists_ldiv_chain (by decide) ⟨xs.map ULift.down, hchain⟩

/-- Intended-domain witness: `(i, k, j) = (2, 5, 3)` yields a nontrivial weakly protomodular
member of `GenIntWProtLPM`. -/
theorem genIntWProtLPM_witness_isWeaklyProtomodular :
    have _inst := GenIntWProtLPM.instLeftPseudocancellativeMagma (i := 2) (k := 5) (j := 3)
      (by omega) (by omega) (by omega) (by omega)
    Nontrivial (GenIntWProtLPM 2 5 3) ∧
      IsWeaklyProtomodularObj (LPMCat.of (GenIntWProtLPM 2 5 3)) := by
  intro _inst
  exact ⟨inferInstance, genIntWProtLPM_isWeaklyProtomodularObj
    (i := 2) (k := 5) (j := 3) (by omega) (by omega) (by omega) (by omega)⟩

/-- Concrete non-associative loop witness: `Loop.CommLoop6` synthesizes `LeftLoop` and is
protomodular in `LPMCat`. -/
theorem commLoop6_isProtomodularObj :
    IsProtomodularObj (LPMCat.of Loop.CommLoop6) :=
  leftLoop_isProtomodularObj Loop.CommLoop6

/-- Concrete non-abelian group witness: `Equiv.Perm (Fin 3)` synthesizes `LeftLoop` and is
protomodular in `LPMCat` (contrasting with `unitalMagma_not_isWeaklyProtomodularObj_perm3` in
`UnitalMagmaCat`). -/
theorem perm3_isProtomodularObj :
    IsProtomodularObj (LPMCat.of (Equiv.Perm (Fin 3))) :=
  leftLoop_isProtomodularObj (Equiv.Perm (Fin 3))

end Papers.arxiv_2409_19076
