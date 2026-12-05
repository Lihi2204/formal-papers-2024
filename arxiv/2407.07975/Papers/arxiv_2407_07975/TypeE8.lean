module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Nicolaides, Peter Rowley, "The
   Bruhat Order of a Finite Coxeter Group and Elnitsky Tilings", arXiv:2407.07975,
   https://arxiv.org/abs/2407.07975v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Papers.arxiv_2407_07975.ParabolicEmbedding
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Combinatorics
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.DynkinType
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.NonVacuity
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.Datum
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.Cartan.Coxeter.Basic
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.ActsBy
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Length
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Type `E₈` Parabolic Embeddings and Elnitsky Tilings

Formalizes Section 4.3 of Robert Nicolaides and Peter Rowley, *The Bruhat Order of a Finite Coxeter
Group and Elnitsky Tilings* (`arXiv:2407.07975v1`):

1. Constructs the canonical Coxeter system `e8CoxeterSystem : CoxeterSystem CoxeterMatrix.E₈
   e8Datum.weylGroup` on `TauCeti.DynkinType.e8SimplyConnectedRootDatum` in Bourbaki /
   Geck–Pfeiffer numbering (`s₀ < s₁ < ⋯ < s₇`, corresponding to 1-indexed `s₁ < ⋯ < s₈`),
   identifying its Coxeter matrix with `CoxeterMatrix.E₈` and establishing finiteness of
   `e8Datum.weylGroup`.
2. Proves that the standard parabolic subgroup `W_J = E₇` attached to
   `e7Idx := {0, 1, 2, 3, 4, 5, 6}` is the stabilizer of the highest root / 8th fundamental weight
   `e8HighestRoot`, whose Weyl orbit is all `240` roots, hence `W_J` is core-free of index `240`
   (yielding Elnitsky polygons with `480` sides).
3. Proves that the Coxeter element `c = s₀ s₁ ⋯ s₇` has order `30`, that `ω₀ = c ^ 15` equals the
   longest element `e8Longest`, that the `120`-letter word `e8CoxeterPow15Word` is reduced, and that
   `e8CoxeterSystem.length e8Longest = 120`.
4. Defines the right-to-left lexicographic order on `List (Fin 8)` and proves existence and
   uniqueness of the right-to-left lexicographically least reduced word `e8LexLeastLongestWord` of
   `e8Longest`.
5. Instantiates Theorem 1.1 (`exists_elnitsky_tiling_of_core_free`) on `e8CoxeterSystem` and
   `e7Idx` to obtain a strong E-embedding `φ : e8Datum.weylGroup →* Equiv.Perm (Fin 240)` realizing
   valid Elnitsky tilings of the `480`-gon for both `c ^ 15` (Figure 7) and the right-to-left
   lexicographically least reduced word (Figure 8).

## Main declarations

* `e8Datum`, `e8Base`, `e8SupportEquiv`, `e8CoxeterSystem`, `reindex_coxeterMatrixOfBase_e8`,
  `finite_e8WeylGroup`.
* `e7Idx`, `e8HighestRoot`, `stabilizer_e8HighestRoot`, `orbit_e8HighestRoot`,
  `index_e7Parabolic_eq`, `normalCore_e7Parabolic_eq_bot`.
* `e8Longest`, `e8CoxeterWord`, `e8CoxeterElement`, `e8CoxeterPow15Word`,
  `orderOf_e8CoxeterElement`, `e8CoxeterElement_pow_fifteen_eq_longest`,
  `e8CoxeterPow15Word_isReduced`, `e8CoxeterSystem_length_e8Longest`.
* `revLexLt`, `revLexLe`, `revLexLinearOrder`, `e8LexLeastLongestWord`,
  `existsUnique_e8LexLeastLongestWord`, `e8LexLeastLongestWord_ne_e8CoxeterPow15Word`.
* `exists_strongEEmbedding_e8`, `exists_elnitsky_tiling_e8`,
  `exists_elnitsky_tiling_e8_pi_div_four`.

## Source correspondence

Section 4.3 (`main.tex`, lines 641–660; Figures 7–8).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_07975

open TauCeti

/-! ### Bourbaki / Geck–Pfeiffer `E₈` Coxeter System -/

section CoxeterSystemE8

/-- The pinned simply connected integral root datum of type `E₈`. -/
noncomputable abbrev e8Datum : RootDatum (Fin 240) (Fin 8 → ℤ) (Fin 8 → ℤ) :=
  DynkinType.e8SimplyConnectedRootDatum

/-- The canonical Bourbaki-numbered base of `e8Datum`. -/
noncomputable abbrev e8Base : e8Datum.Base :=
  DynkinType.e8SimplyConnectedBase

/-- Canonical Bourbaki numbering equivalence between `e8Base.support` and `Fin 8`
(`0 < 1 < ⋯ < 7`, corresponding to 1-indexed `s₁ < s₂ < ⋯ < s₈`). -/
def e8SupportEquiv : e8Base.support ≃ Fin 8 where
  toFun k := ⟨k.1.val, DynkinType.mem_support_e8SimplyConnectedBase.mp k.2⟩
  invFun i := ⟨DynkinType.e8SimpleIndex i,
    DynkinType.mem_support_e8SimplyConnectedBase.mpr (by
      rw [DynkinType.e8SimpleIndex_val]; exact i.isLt)⟩
  left_inv k := Subtype.ext (Fin.ext (by simp [DynkinType.e8SimpleIndex_val]))
  right_inv i := Fin.ext (by simp [DynkinType.e8SimpleIndex_val])

@[simp]
theorem e8SupportEquiv_apply_val (k : e8Base.support) :
    (e8SupportEquiv k : ℕ) = (k.1 : ℕ) := (rfl)

@[simp]
theorem e8SupportEquiv_symm_apply_coe (i : Fin 8) :
    ((e8SupportEquiv.symm i : e8Base.support) : Fin 240) = DynkinType.e8SimpleIndex i := (rfl)

private lemma eq_e8SimpleIndex {i : Fin 240} (hi : i ∈ e8Base.support) :
    i = DynkinType.e8SimpleIndex (e8SupportEquiv ⟨i, hi⟩) :=
  (congrArg Subtype.val (e8SupportEquiv.symm_apply_apply ⟨i, hi⟩)).symm.trans
    (e8SupportEquiv_symm_apply_coe _)

private theorem e8Base_cartanMatrix_eq (i j : e8Base.support) :
    e8Base.cartanMatrix i j = CartanMatrix.E 8 (e8SupportEquiv i) (e8SupportEquiv j) := by
  have hpair : e8Base.cartanMatrix i j = e8Datum.pairing (i : Fin 240) (j : Fin 240) := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      e8Base.algebraMap_cartanMatrixIn_apply (S := ℤ) i j
  rw [hpair, eq_e8SimpleIndex i.2, eq_e8SimpleIndex j.2]
  exact DynkinType.pairing_e8SimpleIndex (e8SupportEquiv i) (e8SupportEquiv j)

/-- Reindexing `coxeterMatrixOfBase e8Datum e8Base` along `e8SupportEquiv` recovers Mathlib's
Bourbaki / Geck–Pfeiffer `CoxeterMatrix.E₈`. -/
theorem reindex_coxeterMatrixOfBase_e8 :
    (coxeterMatrixOfBase e8Datum e8Base).reindex e8SupportEquiv = CoxeterMatrix.E₈ := by
  have h := coxeterMatrixOfBase_eq_coxeterMatrix_reindex (P := e8Datum) (b := e8Base)
    (t := .E8) e8SupportEquiv fun i j ↦ by
      rw [DynkinType.cartanMatrix_E8]
      exact e8Base_cartanMatrix_eq i j
  rw [DynkinType.coxeterMatrix_E8] at h
  ext i j
  change (coxeterMatrixOfBase e8Datum e8Base)
    (e8SupportEquiv.symm i) (e8SupportEquiv.symm j) = CoxeterMatrix.E₈ i j
  rw [h]
  simp [CoxeterMatrix.reindex_apply]

private noncomputable def coxeterGroupEquivOfEq {B : Type*} {M₁ M₂ : CoxeterMatrix B}
    (h : M₁ = M₂) : M₁.Group ≃* M₂.Group := by
  subst h; exact MulEquiv.refl _

private theorem coxeterGroupEquivOfEq_symm_simple {B : Type*} {M₁ M₂ : CoxeterMatrix B}
    (h : M₁ = M₂) (i : B) :
    (coxeterGroupEquivOfEq h).symm (M₂.simple i) = M₁.simple i := by
  subst h; rfl

/-- The canonical `E₈` Coxeter system on `e8Datum.weylGroup`, indexed directly by `Fin 8` in
Bourbaki / Geck–Pfeiffer numbering (`s₀ < s₁ < ⋯ < s₇`). -/
noncomputable def e8CoxeterSystem : CoxeterSystem CoxeterMatrix.E₈ e8Datum.weylGroup where
  mulEquiv := ((weylCoxeterSystem e8Datum e8Base).reindex e8SupportEquiv).mulEquiv.trans
    (coxeterGroupEquivOfEq reindex_coxeterMatrixOfBase_e8)

/-- The `i`-th simple reflection of `e8CoxeterSystem` is the reflection in the `i`-th Bourbaki
simple root of `e8Datum`. -/
@[simp]
theorem e8CoxeterSystem_simple (i : Fin 8) :
    e8CoxeterSystem.simple i =
      RootPairing.weylGroup.ofIdx e8Datum (DynkinType.e8SimpleIndex i) := by
  change (((weylCoxeterSystem e8Datum e8Base).reindex e8SupportEquiv).mulEquiv.trans
    (coxeterGroupEquivOfEq reindex_coxeterMatrixOfBase_e8)).symm (CoxeterMatrix.E₈.simple i) = _
  rw [MulEquiv.symm_trans_apply, coxeterGroupEquivOfEq_symm_simple]
  change ((weylCoxeterSystem e8Datum e8Base).reindex e8SupportEquiv).simple i = _
  rw [CoxeterSystem.reindex_simple, weylCoxeterSystem_simple, e8SupportEquiv_symm_apply_coe]

/-- Word products in `e8CoxeterSystem` agree with `TauCeti.wordProd` along `e8SupportEquiv.symm`.
-/
theorem e8CoxeterSystem_wordProd (ω : List (Fin 8)) :
    e8CoxeterSystem.wordProd ω = wordProd e8Datum e8Base (ω.map e8SupportEquiv.symm) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [CoxeterSystem.wordProd_cons, List.map_cons, wordProd_cons, e8CoxeterSystem_simple, ih,
      e8SupportEquiv_symm_apply_coe]

/-- Coxeter length in `e8CoxeterSystem` equals the root-inversion count `(inversions e8Datum
e8Base w).ncard`. -/
theorem e8CoxeterSystem_length (w : e8Datum.weylGroup) :
    e8CoxeterSystem.length w = (inversions e8Datum e8Base w).ncard := by
  let hreidx := (weylCoxeterSystem e8Datum e8Base).reindex e8SupportEquiv
  have h1 : e8CoxeterSystem.length w = hreidx.length w := le_antisymm
    (hreidx.length_apply_le_of_map_simple e8CoxeterSystem (.id _) id
      (fun i ↦ by simp [hreidx, e8CoxeterSystem_simple]) w)
    (e8CoxeterSystem.length_apply_le_of_map_simple hreidx (.id _) id
      (fun i ↦ by simp [hreidx, e8CoxeterSystem_simple]) w)
  rw [h1]
  change ((weylCoxeterSystem e8Datum e8Base).reindex e8SupportEquiv).length w = _
  rw [CoxeterSystem.length_reindex, length_weylCoxeterSystem_eq]

/-- A word in `Fin 8` is reduced for `e8CoxeterSystem` iff its inversion count equals its length.
-/
theorem e8CoxeterSystem_isReduced_iff (ω : List (Fin 8)) :
    e8CoxeterSystem.IsReduced ω ↔
      (inversions e8Datum e8Base (e8CoxeterSystem.wordProd ω)).ncard = ω.length := by
  rw [CoxeterSystem.IsReduced, e8CoxeterSystem_length]

/-- Finiteness of the Weyl group of `e8Datum`. -/
theorem finite_e8WeylGroup : Finite e8Datum.weylGroup :=
  e8Datum.finite_weylGroup_of_base e8Base

end CoxeterSystemE8

/-! ### Standard Parabolic Subgroup `E₇` is Core-Free of Index `240` -/

section ParabolicE7

/-- The subset `J = {0, 1, 2, 3, 4, 5, 6}` of `Fin 8` (1-indexed `{s₁, …, s₇}`), whose standard
parabolic subgroup has type `E₇`. -/
def e7Idx : Set (Fin 8) := {0, 1, 2, 3, 4, 5, 6}

@[simp]
theorem mem_e7Idx_iff (i : Fin 8) : i ∈ e7Idx ↔ i ≠ 7 := by
  rw [e7Idx]
  fin_cases i <;> decide

/-- Restricting `CoxeterMatrix.E₈` to the first seven generators produces `CoxeterMatrix.E₇`. -/
theorem coxeterMatrix_E8_submatrix_E7 :
    CoxeterMatrix.E₈.M.submatrix (Fin.castAdd 1) (Fin.castAdd 1) = CoxeterMatrix.E₇.M := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The highest root `e8HighestRoot` of `e8Datum` in the fundamental-weight basis, equal to the
8th fundamental weight `Pi.single 7 1`. -/
def e8HighestRoot : Fin 8 → ℤ := Pi.single (7 : Fin 8) (1 : ℤ)

/-- Root index `119` in `e8Datum` is `e8HighestRoot`. -/
theorem e8Datum_root_119 : e8Datum.root (119 : Fin 240) = e8HighestRoot := by
  rw [DynkinType.e8SimplyConnectedRootDatum_root, DynkinType.e8Root_apply,
    DynkinType.e8Coroot_apply_last_positive, e8HighestRoot]
  ext i
  fin_cases i <;> decide

private lemma e8HighestRoot_pairing_simple (j : Fin 8) :
    e8Datum.toLinearMap e8HighestRoot (e8Datum.coroot (DynkinType.e8SimpleIndex j)) =
      if j = 7 then 1 else 0 := by
  rw [DynkinType.e8SimplyConnectedRootDatum_toLinearMap_apply,
    DynkinType.e8SimplyConnectedRootDatum_coroot, DynkinType.coroot_e8SimpleIndex,
    dotProduct_single, mul_one, e8HighestRoot, Pi.single_apply]

/-- The highest root `e8HighestRoot` lies in the closed dominant chamber of `e8Base`. -/
theorem e8HighestRoot_mem_dominantChamber :
    e8HighestRoot ∈ RootPairing.dominantChamber e8Datum e8Base := by
  rw [RootPairing.mem_dominantChamber]
  intro i hi
  rw [eq_e8SimpleIndex hi]
  change 0 ≤ e8Datum.toLinearMap e8HighestRoot (e8Datum.coroot (DynkinType.e8SimpleIndex _))
  rw [e8HighestRoot_pairing_simple]
  split_ifs <;> omega

/-- The wall reflections of `e8HighestRoot` are precisely the simple reflections indexed by
`e7Idx`. -/
theorem wallReflections_e8HighestRoot :
    wallReflections e8Datum e8Base e8HighestRoot = e8CoxeterSystem.simple '' e7Idx := by
  ext w
  rw [mem_wallReflections, Set.mem_image]
  constructor
  · rintro ⟨i, hi, hzero, rfl⟩
    let j : Fin 8 := e8SupportEquiv ⟨i, hi⟩
    rw [eq_e8SimpleIndex hi] at hzero ⊢
    change e8Datum.toLinearMap e8HighestRoot (e8Datum.coroot (DynkinType.e8SimpleIndex j)) = 0
      at hzero
    rw [e8HighestRoot_pairing_simple] at hzero
    have hj : j ∈ e7Idx := (mem_e7Idx_iff j).mpr fun h7 ↦ by simp [h7] at hzero
    exact ⟨j, hj, e8CoxeterSystem_simple j⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨DynkinType.e8SimpleIndex j,
      DynkinType.mem_support_e8SimplyConnectedBase.mpr (by
        rw [DynkinType.e8SimpleIndex_val]; exact j.isLt), ?_,
      e8CoxeterSystem_simple j⟩
    change e8Datum.toLinearMap e8HighestRoot (e8Datum.coroot (DynkinType.e8SimpleIndex j)) = 0
    rw [e8HighestRoot_pairing_simple]
    simp [(mem_e7Idx_iff j).mp hj]

/-- The Weyl-group stabilizer of `e8HighestRoot` is the standard parabolic subgroup `E₇`. -/
theorem stabilizer_e8HighestRoot :
    MulAction.stabilizer e8Datum.weylGroup e8HighestRoot = e8CoxeterSystem.parabolic e7Idx := by
  rw [stabilizer_eq_closure_wallReflections e8Datum e8Base e8HighestRoot_mem_dominantChamber,
    wallReflections_e8HighestRoot]
  refine le_antisymm ?_ ?_
  · exact (Subgroup.closure_le _).mpr fun _ ⟨j, hj, h⟩ ↦ h ▸ e8CoxeterSystem.simple_mem_parabolic hj
  · rw [e8CoxeterSystem.parabolic_le_iff]
    exact fun j hj ↦ Subgroup.subset_closure ⟨j, hj, rfl⟩

private lemma orbit_e8SimpleIndex_eq_of_cartan {a b : Fin 8} (hab : CartanMatrix.E 8 a b = -1) :
    MulAction.orbit e8Datum.weylGroup (e8Datum.root (DynkinType.e8SimpleIndex a)) =
      MulAction.orbit e8Datum.weylGroup (e8Datum.root (DynkinType.e8SimpleIndex b)) := by
  let sa := RootPairing.weylGroup.ofIdx e8Datum (DynkinType.e8SimpleIndex a)
  let sb := RootPairing.weylGroup.ofIdx e8Datum (DynkinType.e8SimpleIndex b)
  have hba : CartanMatrix.E 8 b a = -1 := by rw [(CartanMatrix.E_isSymm 8).apply]; exact hab
  have hsa_self : sa • e8Datum.root (DynkinType.e8SimpleIndex a) =
      -e8Datum.root (DynkinType.e8SimpleIndex a) := by
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      RootPairing.reflection_apply_self]
  have hsa_b : sa • e8Datum.root (DynkinType.e8SimpleIndex b) =
      e8Datum.root (DynkinType.e8SimpleIndex b) + e8Datum.root (DynkinType.e8SimpleIndex a) := by
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      RootPairing.reflection_apply_root, (DynkinType.pairing_e8SimpleIndex b a).trans hba,
      neg_one_smul, sub_neg_eq_add]
  have hsb_a : sb • e8Datum.root (DynkinType.e8SimpleIndex a) =
      e8Datum.root (DynkinType.e8SimpleIndex a) + e8Datum.root (DynkinType.e8SimpleIndex b) := by
    rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      RootPairing.reflection_apply_root, (DynkinType.pairing_e8SimpleIndex a b).trans hab,
      neg_one_smul, sub_neg_eq_add]
  exact (MulAction.orbit_eq_iff.mpr ⟨sa * sb, by
    change (sa * sb) • _ = _; rw [mul_smul, hsb_a, smul_add, hsa_self, hsa_b]; abel⟩).symm

private lemma orbit_e8SimpleIndex_eq (a : Fin 8) :
    MulAction.orbit e8Datum.weylGroup (e8Datum.root (DynkinType.e8SimpleIndex a)) =
      MulAction.orbit e8Datum.weylGroup (e8Datum.root (DynkinType.e8SimpleIndex 0)) := by
  have h02 := orbit_e8SimpleIndex_eq_of_cartan (a := 0) (b := 2) (by decide)
  have h23 := orbit_e8SimpleIndex_eq_of_cartan (a := 2) (b := 3) (by decide)
  have h31 := orbit_e8SimpleIndex_eq_of_cartan (a := 3) (b := 1) (by decide)
  have h34 := orbit_e8SimpleIndex_eq_of_cartan (a := 3) (b := 4) (by decide)
  have h45 := orbit_e8SimpleIndex_eq_of_cartan (a := 4) (b := 5) (by decide)
  have h56 := orbit_e8SimpleIndex_eq_of_cartan (a := 5) (b := 6) (by decide)
  have h67 := orbit_e8SimpleIndex_eq_of_cartan (a := 6) (b := 7) (by decide)
  fin_cases a
  · rfl
  · exact (h31.symm.trans h23.symm).trans h02.symm
  · exact h02.symm
  · exact h23.symm.trans h02.symm
  · exact (h34.symm.trans h23.symm).trans h02.symm
  · exact ((h45.symm.trans h34.symm).trans h23.symm).trans h02.symm
  · exact (((h56.symm.trans h45.symm).trans h34.symm).trans h23.symm).trans h02.symm
  · exact ((((h67.symm.trans h56.symm).trans h45.symm).trans h34.symm).trans h23.symm).trans
      h02.symm

private lemma orbit_e8Root_eq_simple0 (k : Fin 240) :
    MulAction.orbit e8Datum.weylGroup (e8Datum.root k) =
      MulAction.orbit e8Datum.weylGroup (e8Datum.root (DynkinType.e8SimpleIndex 0)) := by
  obtain ⟨i, hi, w, rfl⟩ := exists_mem_support_weylGroupToPerm_eq e8Base k
  have horb : MulAction.orbit e8Datum.weylGroup (e8Datum.root (e8Datum.weylGroupToPerm w i)) =
      MulAction.orbit e8Datum.weylGroup (e8Datum.root i) :=
    MulAction.orbit_eq_iff.mpr ⟨w, by change w • _ = _; rw [e8Datum.weylGroup_apply_root]⟩
  rw [horb, eq_e8SimpleIndex hi]
  exact orbit_e8SimpleIndex_eq _

/-- The Weyl-group orbit of `e8HighestRoot` is the full set of `240` roots of `e8Datum`. -/
theorem orbit_e8HighestRoot :
    MulAction.orbit e8Datum.weylGroup e8HighestRoot = Set.range e8Datum.root := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    change w • e8HighestRoot ∈ Set.range e8Datum.root
    rw [← e8Datum_root_119, e8Datum.weylGroup_apply_root]
    exact Set.mem_range_self _
  · rintro ⟨i, rfl⟩
    have h119 := orbit_e8Root_eq_simple0 119
    rw [e8Datum_root_119] at h119
    exact MulAction.orbit_eq_iff.mp ((orbit_e8Root_eq_simple0 i).trans h119.symm)

/-- The standard parabolic subgroup `E₇` has index `240` in `E₈`, giving a `480`-gon. -/
theorem index_e7Parabolic_eq :
    (e8CoxeterSystem.parabolic e7Idx).index = 240 := by
  have e : Fin 240 ≃ e8Datum.weylGroup ⧸ e8CoxeterSystem.parabolic e7Idx :=
    ((Equiv.ofInjective e8Datum.root e8Datum.root.injective).trans
      (Equiv.subtypeEquivRight fun _ ↦ by rw [orbit_e8HighestRoot])).trans
      ((MulAction.orbitEquivQuotientStabilizer e8Datum.weylGroup e8HighestRoot).trans
        (Subgroup.quotientEquivOfEq stabilizer_e8HighestRoot))
  rw [Subgroup.index, ← Nat.card_congr e, Nat.card_fin]

/-- The standard parabolic subgroup `E₇` is core-free in `E₈`. -/
theorem normalCore_e7Parabolic_eq_bot :
    (e8CoxeterSystem.parabolic e7Idx).normalCore = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  refine RootPairing.weylGroup.eq_one_of_forall_smul_root_eq fun i ↦ ?_
  have hmem : e8Datum.root i ∈ MulAction.orbit e8Datum.weylGroup e8HighestRoot := by
    rw [orbit_e8HighestRoot]
    exact Set.mem_range_self i
  obtain ⟨g, hg⟩ := hmem
  change g • e8HighestRoot = e8Datum.root i at hg
  have hconj : g⁻¹ * w * g ∈ e8CoxeterSystem.parabolic e7Idx := by
    have h := hw g⁻¹
    simpa [mul_assoc] using h
  rw [← stabilizer_e8HighestRoot, MulAction.mem_stabilizer_iff] at hconj
  calc
    w • e8Datum.root i = w • (g • e8HighestRoot) := by rw [hg]
    _ = g • ((g⁻¹ * w * g) • e8HighestRoot) := by simp [mul_smul]
    _ = g • e8HighestRoot := by rw [hconj]
    _ = e8Datum.root i := hg

end ParabolicE7

/-! ### Longest Element `ω₀ = c ^ 15` and Reducedness -/

section LongestWord

/-- The longest element `ω₀` of `e8Datum.weylGroup`. -/
noncomputable abbrev e8Longest : e8Datum.weylGroup :=
  longestElement e8Datum e8Base

/-- The standard Coxeter word `[0, 1, 2, 3, 4, 5, 6, 7]` in `Fin 8`. -/
def e8CoxeterWord : List (Fin 8) := List.finRange 8

/-- The Coxeter element `c = s₀ s₁ s₂ s₃ s₄ s₅ s₆ s₇` (1-indexed `s₁ ⋯ s₈`) of `E₈`. -/
noncomputable def e8CoxeterElement : e8Datum.weylGroup :=
  e8CoxeterSystem.wordProd e8CoxeterWord

/-- The `120`-letter word `(c)^15 = (s₀ s₁ ⋯ s₇)^{15}` formed by concatenating 15 copies of
`e8CoxeterWord`. -/
def e8CoxeterPow15Word : List (Fin 8) := (List.replicate 15 e8CoxeterWord).flatten

@[simp]
theorem e8CoxeterPow15Word_length : e8CoxeterPow15Word.length = 120 := by
  decide

private theorem wordProd_flatten_replicate {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (n : ℕ) (w : List B) :
    cs.wordProd (List.replicate n w).flatten = (cs.wordProd w) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, cs.wordProd_append, ih, pow_succ']

/-- The Coxeter element `e8CoxeterElement` has order `30`. -/
theorem orderOf_e8CoxeterElement : orderOf e8CoxeterElement = 30 := by
  have hnd : (e8CoxeterWord.map e8SupportEquiv.symm).Nodup :=
    (List.nodup_finRange 8).map e8SupportEquiv.symm.injective
  have hall : ∀ i : e8Base.support, i ∈ e8CoxeterWord.map e8SupportEquiv.symm := fun i ↦
    List.mem_map.mpr ⟨e8SupportEquiv i, List.mem_finRange _, e8SupportEquiv.symm_apply_apply i⟩
  rw [e8CoxeterElement, e8CoxeterSystem_wordProd]
  exact TauCeti.Coxeter.orderOf_wordProd_e8SimplyConnectedRootDatum hnd hall

/-- The word `e8CoxeterPow15Word` spells `e8CoxeterElement ^ 15`. -/
theorem e8CoxeterSystem_wordProd_e8CoxeterPow15Word :
    e8CoxeterSystem.wordProd e8CoxeterPow15Word = e8CoxeterElement ^ 15 :=
  wordProd_flatten_replicate e8CoxeterSystem 15 e8CoxeterWord

private lemma coxeterElement_E8_pow_fifteen :
    Matrix.coxeterElement (CartanMatrix.E 8) ^ 15 = -1 := by
  decide +kernel

/-- The `15`-th power of the Coxeter element `c = s₀ s₁ ⋯ s₇` equals the longest element `ω₀`. -/
theorem e8CoxeterElement_pow_fifteen_eq_longest :
    e8CoxeterElement ^ 15 = e8Longest := by
  let C : Matrix (Fin 8) (Fin 8) ℤ := Matrix.coxeterElement (CartanMatrix.E 8)
  let C' : Matrix e8Base.support e8Base.support ℤ :=
    Matrix.reindexAlgEquiv ℤ ℤ e8SupportEquiv.symm C
  have hacts_c : e8Base.ActsBy e8CoxeterElement C' := by
    rw [e8CoxeterElement, e8CoxeterSystem_wordProd]
    have h1 := e8Base.actsBy_wordProd (e8CoxeterWord.map e8SupportEquiv.symm)
    have h2 : ((e8CoxeterWord.map e8SupportEquiv.symm).map
        (Matrix.reflMatrix e8Base.cartanMatrix)).prod = C' := by
      simpa [e8CoxeterWord, C', C] using
        e8Base.prod_reflMatrix_eq (CartanMatrix.E 8) e8SupportEquiv e8Base_cartanMatrix_eq
    rwa [h2] at h1
  have hpow : C' ^ 15 = -1 := by
    change (Matrix.reindexAlgEquiv ℤ ℤ e8SupportEquiv.symm C) ^ 15 = -1
    rw [← map_pow, coxeterElement_E8_pow_fifteen, map_neg, map_one]
  have hacts_15 : e8Base.ActsBy (e8CoxeterElement ^ 15) (-1) := by
    simpa [hpow] using hacts_c.pow 15
  have hneg : ∀ i ∈ e8Base.support,
      e8Datum.weylGroupToPerm (e8CoxeterElement ^ 15) i ∈ negRoots e8Datum e8Base := by
    intro i hi
    have hsmul : (e8CoxeterElement ^ 15) • e8Datum.root i = -e8Datum.root i := by
      have h := (RootPairing.Base.actsBy_iff.mp hacts_15) ⟨i, hi⟩
      simpa [Matrix.one_apply, ite_smul] using h
    have hidx : e8Datum.weylGroupToPerm (e8CoxeterElement ^ 15) i = e8Datum.reflectionPerm i i := by
      apply e8Datum.root.injective
      rw [← e8Datum.weylGroup_apply_root, hsmul, RootPairing.root_reflectionPerm,
        RootPairing.reflection_apply_self]
    rw [hidx, mem_negRoots]
    exact fun hpos ↦ (RootPairing.Base.IsPos.neg_iff_not e8Base i).mp
      (by rwa [RootPairing.indexNeg_neg]) (e8Base.isPos_of_mem_support hi)
  exact eq_longestElement_of_inversions_eq_posRoots
    ((inversions_eq_posRoots_iff e8Datum e8Base _).mpr
      (mapsTo_posRoots_negRoots_of_forall_mem_support hneg))

/-- The `120`-letter word `(s₀ s₁ ⋯ s₇)^{15}` spells `e8Longest`. -/
theorem e8CoxeterSystem_wordProd_e8CoxeterPow15Word_eq_longest :
    e8CoxeterSystem.wordProd e8CoxeterPow15Word = e8Longest :=
  e8CoxeterSystem_wordProd_e8CoxeterPow15Word.trans e8CoxeterElement_pow_fifteen_eq_longest

/-- The longest element `e8Longest` has Coxeter length `120`. -/
theorem e8CoxeterSystem_length_e8Longest :
    e8CoxeterSystem.length e8Longest = 120 := by
  rw [e8CoxeterSystem_length, ncard_inversions_longestElement,
    ncard_posRoots_eq_natCard_div_two, Nat.card_fin]

/-- `e8Longest` is a longest element in `e8CoxeterSystem`. -/
theorem e8CoxeterSystem_isLongest_e8Longest :
    e8CoxeterSystem.IsLongest e8Longest := by
  rw [CoxeterSystem.isLongest_iff]
  intro u
  have h := RootPairing.isLongest_longestElement e8Datum e8Base
  rw [CoxeterSystem.isLongest_iff] at h
  simpa only [e8CoxeterSystem_length, length_weylCoxeterSystem_eq] using h u

/-- `e8Longest` is not the identity. -/
theorem e8Longest_ne_one : e8Longest ≠ 1 := by
  intro h
  have hlen := e8CoxeterSystem_length_e8Longest
  rw [h, e8CoxeterSystem.length_one] at hlen
  omega

/-- The `120`-letter word `e8CoxeterPow15Word` is reduced in `e8CoxeterSystem`. -/
theorem e8CoxeterPow15Word_isReduced :
    e8CoxeterSystem.IsReduced e8CoxeterPow15Word := by
  rw [CoxeterSystem.IsReduced, e8CoxeterSystem_wordProd_e8CoxeterPow15Word_eq_longest,
    e8CoxeterSystem_length_e8Longest, e8CoxeterPow15Word_length]

end LongestWord

/-! ### Right-to-Left Lexicographically Least Reduced Word of `ω₀` -/

section LexLeastReducedWord

/-- Strict right-to-left lexicographic order on words in `List (Fin 8)`: `w₁` precedes `w₂` iff
`w₁.reverse` precedes `w₂.reverse` lexicographically. -/
def revLexLt (w₁ w₂ : List (Fin 8)) : Prop :=
  List.Lex (· < ·) w₁.reverse w₂.reverse

/-- Weak right-to-left lexicographic order on words in `List (Fin 8)`. -/
def revLexLe (w₁ w₂ : List (Fin 8)) : Prop :=
  w₁ = w₂ ∨ revLexLt w₁ w₂

theorem revLexLt_def (w₁ w₂ : List (Fin 8)) :
    revLexLt w₁ w₂ = List.Lex (· < ·) w₁.reverse w₂.reverse := (rfl)

theorem revLexLe_def (w₁ w₂ : List (Fin 8)) :
    revLexLe w₁ w₂ = (w₁ = w₂ ∨ revLexLt w₁ w₂) := (rfl)

@[simp]
theorem revLexLt_iff (w₁ w₂ : List (Fin 8)) :
    revLexLt w₁ w₂ ↔ List.Lex (· < ·) w₁.reverse w₂.reverse := Iff.rfl

@[simp]
theorem revLexLe_iff (w₁ w₂ : List (Fin 8)) :
    revLexLe w₁ w₂ ↔ w₁ = w₂ ∨ revLexLt w₁ w₂ := Iff.rfl

private theorem lex_iff_exists_first_lt {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.length = l₂.length →
      (List.Lex (· < ·) l₁ l₂ ↔
        ∃ j : ℕ, ∃ (hj1 : j < l₁.length) (hj2 : j < l₂.length),
          l₁[j] < l₂[j] ∧
            ∀ k : ℕ, k < j → ∀ (hk1 : k < l₁.length) (hk2 : k < l₂.length), l₁[k] = l₂[k])
  | [], [], _ => by simp
  | a :: t₁, b :: t₂, hlen => by
    have hlen' : t₁.length = t₂.length := by simpa using hlen
    have ih := lex_iff_exists_first_lt hlen'
    constructor
    · intro h
      cases h with
      | rel hab => exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, hab, fun _ hk _ _ ↦ by omega⟩
      | cons htail =>
        obtain ⟨j, hj1, hj2, hlt, heq⟩ := ih.mp htail
        refine ⟨j + 1, Nat.succ_lt_succ hj1, Nat.succ_lt_succ hj2, hlt, fun k hk hk1 hk2 ↦ ?_⟩
        cases k with
        | zero => rfl
        | succ k => exact heq k (Nat.lt_of_succ_lt_succ hk) _ _
    · rintro ⟨j, hj1, hj2, hlt, heq⟩
      cases j with
      | zero => exact List.Lex.rel hlt
      | succ j =>
        have hab : a = b := heq 0 (Nat.zero_lt_succ j) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        subst hab
        refine List.Lex.cons (ih.mpr ⟨j, Nat.lt_of_succ_lt_succ hj1,
          Nat.lt_of_succ_lt_succ hj2, hlt, fun k hk hk1 hk2 ↦ ?_⟩)
        exact heq (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2)

/-- For equal-length words, `revLexLt w₁ w₂` holds iff `w₁` has a strictly smaller letter than `w₂`
at the rightmost index where they differ. -/
theorem revLexLt_iff_exists_rightmost_of_length_eq {w₁ w₂ : List (Fin 8)}
    (hlen : w₁.length = w₂.length) :
    revLexLt w₁ w₂ ↔
      ∃ j : ℕ, ∃ (hj1 : j < w₁.length) (hj2 : j < w₂.length),
        w₁[j] < w₂[j] ∧
          ∀ k : ℕ, j < k → ∀ (hk1 : k < w₁.length) (hk2 : k < w₂.length), w₁[k] = w₂[k] := by
  have hrev : w₁.reverse.length = w₂.reverse.length := by simpa using hlen
  rw [revLexLt_iff, lex_iff_exists_first_lt hrev]
  constructor
  · rintro ⟨j, hj1, hj2, hlt, heq⟩
    refine ⟨w₁.length - 1 - j, by simp at hj1; omega, by simp at hj1; omega, ?_,
      fun k hk hk1 hk2 ↦ ?_⟩
    · simpa [List.getElem_reverse, ← hlen] using hlt
    · have heqk := heq (w₁.length - 1 - k) (by omega) (by simp; omega) (by simp; omega)
      have hi1 : w₁.length - 1 - (w₁.length - 1 - k) = k := by omega
      have hi2 : w₂.length - 1 - (w₁.length - 1 - k) = k := by omega
      simpa [List.getElem_reverse, hi1, hi2] using heqk
  · rintro ⟨j, hj1, hj2, hlt, heq⟩
    refine ⟨w₁.length - 1 - j, by simp; omega, by simp; omega, ?_, fun k hk hk1 hk2 ↦ ?_⟩
    · have hi1 : w₁.length - 1 - (w₁.length - 1 - j) = j := by omega
      have hi2 : w₂.length - 1 - (w₁.length - 1 - j) = j := by omega
      simpa [List.getElem_reverse, hi1, hi2] using hlt
    · simp only [List.getElem_reverse, ← hlen]
      exact heq (w₁.length - 1 - k) (by simp at hk1; omega) (by simp at hk1; omega)
        (by simp at hk2; omega)

/-- The right-to-left lexicographic `LinearOrder` on `List (Fin 8)` (not registered as a global
instance to avoid colliding with Mathlib's left-to-right `List` order). -/
@[instance_reducible]
noncomputable def revLexLinearOrder : LinearOrder (List (Fin 8)) :=
  LinearOrder.lift' List.reverse List.reverse_injective

@[simp]
theorem revLexLinearOrder_lt_iff (w₁ w₂ : List (Fin 8)) :
    revLexLinearOrder.lt w₁ w₂ ↔ revLexLt w₁ w₂ := Iff.rfl

@[simp]
theorem revLexLinearOrder_le_iff (w₁ w₂ : List (Fin 8)) :
    revLexLinearOrder.le w₁ w₂ ↔ revLexLe w₁ w₂ := by
  let : LinearOrder (List (Fin 8)) := revLexLinearOrder
  rw [le_iff_eq_or_lt, revLexLe_iff, revLexLinearOrder_lt_iff]

/-- The set of all reduced words in `List (Fin 8)` spelling `e8Longest`. -/
def e8LongestReducedWords : Set (List (Fin 8)) :=
  {ω : List (Fin 8) | e8CoxeterSystem.IsReduced ω ∧ e8CoxeterSystem.wordProd ω = e8Longest}

@[simp]
theorem mem_e8LongestReducedWords_iff (ω : List (Fin 8)) :
    ω ∈ e8LongestReducedWords ↔
      e8CoxeterSystem.IsReduced ω ∧ e8CoxeterSystem.wordProd ω = e8Longest := Iff.rfl

theorem e8LongestReducedWords_nonempty : e8LongestReducedWords.Nonempty :=
  ⟨e8CoxeterPow15Word, e8CoxeterPow15Word_isReduced,
    e8CoxeterSystem_wordProd_e8CoxeterPow15Word_eq_longest⟩

theorem e8LongestReducedWords_finite : e8LongestReducedWords.Finite := by
  have hlen : ∀ ω : e8LongestReducedWords, ω.1.length = 120 := fun ω ↦ by
    rw [← ω.2.1.eq, ω.2.2, e8CoxeterSystem_length_e8Longest]
  let toVec : e8LongestReducedWords → (Fin 120 → Fin 8) :=
    fun ω i ↦ ω.1[i.val]'(by rw [hlen ω]; exact i.isLt)
  have hinj : Function.Injective toVec := fun ω₁ ω₂ h ↦ Subtype.ext <|
    List.ext_getElem ((hlen ω₁).trans (hlen ω₂).symm) fun i hi1 _ ↦
      congrFun h ⟨i, (hlen ω₁) ▸ hi1⟩
  let : Finite e8LongestReducedWords := Finite.of_injective toVec hinj
  exact Set.toFinite _

private noncomputable def e8LongestReducedWordsFinset : Finset (List (Fin 8)) :=
  e8LongestReducedWords_finite.toFinset

private theorem mem_e8LongestReducedWordsFinset_iff (ω : List (Fin 8)) :
    ω ∈ e8LongestReducedWordsFinset ↔
      e8CoxeterSystem.IsReduced ω ∧ e8CoxeterSystem.wordProd ω = e8Longest :=
  Set.Finite.mem_toFinset _

private theorem e8LongestReducedWordsFinset_nonempty : e8LongestReducedWordsFinset.Nonempty :=
  let ⟨ω, hω⟩ := e8LongestReducedWords_nonempty
  ⟨ω, (mem_e8LongestReducedWordsFinset_iff ω).mpr hω⟩

/-- The unique right-to-left lexicographically least reduced word of `e8Longest`. -/
noncomputable def e8LexLeastLongestWord : List (Fin 8) :=
  @Finset.min' (List (Fin 8)) revLexLinearOrder e8LongestReducedWordsFinset
    e8LongestReducedWordsFinset_nonempty

private theorem e8LexLeastLongestWord_mem :
    e8CoxeterSystem.IsReduced e8LexLeastLongestWord ∧
      e8CoxeterSystem.wordProd e8LexLeastLongestWord = e8Longest :=
  (mem_e8LongestReducedWordsFinset_iff _).mp
    (@Finset.min'_mem (List (Fin 8)) revLexLinearOrder e8LongestReducedWordsFinset
      e8LongestReducedWordsFinset_nonempty)

theorem e8LexLeastLongestWord_isReduced :
    e8CoxeterSystem.IsReduced e8LexLeastLongestWord := e8LexLeastLongestWord_mem.1

theorem e8LexLeastLongestWord_wordProd :
    e8CoxeterSystem.wordProd e8LexLeastLongestWord = e8Longest := e8LexLeastLongestWord_mem.2

theorem e8LexLeastLongestWord_length :
    e8LexLeastLongestWord.length = 120 := by
  rw [← e8LexLeastLongestWord_isReduced.eq, e8LexLeastLongestWord_wordProd,
    e8CoxeterSystem_length_e8Longest]

theorem e8LexLeastLongestWord_le {ω : List (Fin 8)} (hred : e8CoxeterSystem.IsReduced ω)
    (hprod : e8CoxeterSystem.wordProd ω = e8Longest) :
    revLexLe e8LexLeastLongestWord ω := by
  rw [← revLexLinearOrder_le_iff]
  exact @Finset.min'_le (List (Fin 8)) revLexLinearOrder e8LongestReducedWordsFinset
    ω ((mem_e8LongestReducedWordsFinset_iff ω).mpr ⟨hred, hprod⟩)

/-- Existence and uniqueness of the right-to-left lexicographically least reduced word of
`e8Longest`. -/
theorem existsUnique_e8LexLeastLongestWord :
    ∃! ω : List (Fin 8),
      e8CoxeterSystem.IsReduced ω ∧
        e8CoxeterSystem.wordProd ω = e8Longest ∧
        ∀ ω' : List (Fin 8), e8CoxeterSystem.IsReduced ω' →
          e8CoxeterSystem.wordProd ω' = e8Longest → revLexLe ω ω' := by
  refine ⟨e8LexLeastLongestWord, ⟨e8LexLeastLongestWord_isReduced,
    e8LexLeastLongestWord_wordProd, fun ω' hred hprod ↦ e8LexLeastLongestWord_le hred hprod⟩, ?_⟩
  rintro ω ⟨hred, hprod, hmin⟩
  have h1 : revLexLinearOrder.le e8LexLeastLongestWord ω :=
    (revLexLinearOrder_le_iff _ _).mpr (e8LexLeastLongestWord_le hred hprod)
  have h2 : revLexLinearOrder.le ω e8LexLeastLongestWord :=
    (revLexLinearOrder_le_iff _ _).mpr
      (hmin e8LexLeastLongestWord e8LexLeastLongestWord_isReduced e8LexLeastLongestWord_wordProd)
  let : LinearOrder (List (Fin 8)) := revLexLinearOrder
  exact (le_antisymm h1 h2).symm

/-- `e8LexLeastLongestWord` differs from `e8CoxeterPow15Word` (Figures 7 and 8 come from two
distinct reduced words of `ω₀`), since `ω₀` admits a reduced word ending in `s₀` (`0 < 7`). -/
theorem e8LexLeastLongestWord_ne_e8CoxeterPow15Word :
    e8LexLeastLongestWord ≠ e8CoxeterPow15Word := by
  let s0 := e8CoxeterSystem.simple (0 : Fin 8)
  have hlen_sub : e8CoxeterSystem.length (e8Longest * s0) = 119 := by
    have hlong := (e8CoxeterSystem.isLongest_iff.mp e8CoxeterSystem_isLongest_e8Longest)
      (e8Longest * s0)
    have hcases := e8CoxeterSystem.length_mul_simple e8Longest 0
    change e8CoxeterSystem.length (e8Longest * s0) = _ ∨
      e8CoxeterSystem.length (e8Longest * s0) + 1 = _ at hcases
    rw [e8CoxeterSystem_length_e8Longest] at hlong hcases
    omega
  obtain ⟨u, hu_red, hu_prod⟩ := e8CoxeterSystem.exists_isReduced (e8Longest * s0)
  let ω := u ++ [0]
  have hω_prod : e8CoxeterSystem.wordProd ω = e8Longest := by
    dsimp [ω, s0]
    rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, ← hu_prod, mul_assoc,
      e8CoxeterSystem.simple_mul_simple_self, mul_one]
  have hω_red : e8CoxeterSystem.IsReduced ω := by
    rw [CoxeterSystem.IsReduced, hω_prod, e8CoxeterSystem_length_e8Longest]
    dsimp [ω]
    rw [List.length_append, List.length_singleton, ← hu_red.eq, ← hu_prod, hlen_sub]
  have hlt : revLexLinearOrder.lt ω e8CoxeterPow15Word := by
    rw [revLexLinearOrder_lt_iff, revLexLt_iff]
    have hsplit : e8CoxeterPow15Word = (List.replicate 14 e8CoxeterWord).flatten ++ e8CoxeterWord :=
      by rw [e8CoxeterPow15Word, show (15 : ℕ) = 14 + 1 by rfl, List.replicate_add,
        List.flatten_append, List.replicate_one, List.flatten_singleton]
    have hrev0 : ω.reverse = 0 :: u.reverse := by simp [ω]
    have hrevC : e8CoxeterWord.reverse = 7 :: [6, 5, 4, 3, 2, 1, 0] := by decide
    rw [hrev0, hsplit, List.reverse_append, hrevC, List.cons_append]
    exact List.Lex.rel (by decide)
  intro heq
  have hle : revLexLinearOrder.le e8LexLeastLongestWord ω :=
    (revLexLinearOrder_le_iff _ _).mpr (e8LexLeastLongestWord_le hω_red hω_prod)
  rw [heq] at hle
  let : LinearOrder (List (Fin 8)) := revLexLinearOrder
  exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)

end LexLeastReducedWord

/-! ### Elnitsky Tilings of the `480`-Gon for `E₈` (Figures 7 and 8) -/

section ElnitskyTilingsE8

/-- Existence of a strong E-embedding `φ : e8Datum.weylGroup →* Equiv.Perm (Fin 240)` induced by
the core-free parabolic subgroup `E₇` of index `240`. -/
theorem exists_strongEEmbedding_e8 :
    ∃ φ : e8Datum.weylGroup →* Equiv.Perm (Fin 240),
      IsStrongEEmbedding e8CoxeterSystem φ := by
  have : Finite e8Datum.weylGroup := finite_e8WeylGroup
  obtain ⟨φ₀, hφ₀⟩ := exists_strongEEmbedding_of_normalCore_eq_bot e8CoxeterSystem e7Idx
    normalCore_e7Parabolic_eq_bot
  refine ⟨(Equiv.permCongrHom (finCongr index_e7Parabolic_eq)).toMonoidHom.comp φ₀, ?_⟩
  exact (isStrongEEmbedding_permCongr_finCast e8CoxeterSystem index_e7Parabolic_eq).mpr hφ₀

/-- **Elnitsky tilings of the `480`-gon for `E₈` (Figures 7 and 8)**: for any angle
`α ∈ [π / 4, π / 2)`, there exists a strong E-embedding (hence E-embedding)
`φ : e8Datum.weylGroup →* Equiv.Perm (Fin 240)` such that both `c ^ 15` (`e8CoxeterPow15Word`,
Figure 7) and the right-to-left lexicographically least reduced word (`e8LexLeastLongestWord`,
Figure 8) produce valid Elnitsky tilings of the `480`-gon `Elnitsky.embStdPolygon φ α e8Longest`.
-/
theorem exists_elnitsky_tiling_e8 {α : ℝ} (hα : α ∈ Set.Ico (Real.pi / 4) (Real.pi / 2)) :
    ∃ φ : e8Datum.weylGroup →* Equiv.Perm (Fin 240),
      IsStrongEEmbedding e8CoxeterSystem φ ∧
        e8CoxeterSystem.IsEEmbedding φ ∧
        Elnitsky.IsWordTiling e8CoxeterSystem φ α e8CoxeterPow15Word ∧
        Elnitsky.wordTiling e8CoxeterSystem φ α e8CoxeterPow15Word ∈
          Elnitsky.tilingSet e8CoxeterSystem φ α e8Longest ∧
        Elnitsky.IsWordTiling e8CoxeterSystem φ α e8LexLeastLongestWord ∧
        Elnitsky.wordTiling e8CoxeterSystem φ α e8LexLeastLongestWord ∈
          Elnitsky.tilingSet e8CoxeterSystem φ α e8Longest := by
  obtain ⟨φ, hφ_strong⟩ := exists_strongEEmbedding_e8
  have hφ : e8CoxeterSystem.IsEEmbedding φ := hφ_strong.isEEmbedding
  exact ⟨φ, hφ_strong, hφ,
    hφ.isWordTiling_of_isReduced hα e8CoxeterPow15Word_isReduced,
    Elnitsky.wordTiling_mem_tilingSet hφ hα e8CoxeterPow15Word_isReduced
      e8CoxeterSystem_wordProd_e8CoxeterPow15Word_eq_longest,
    hφ.isWordTiling_of_isReduced hα e8LexLeastLongestWord_isReduced,
    Elnitsky.wordTiling_mem_tilingSet hφ hα e8LexLeastLongestWord_isReduced
      e8LexLeastLongestWord_wordProd⟩

/-- Specialization of `exists_elnitsky_tiling_e8` at the standard angle `α = π / 4`. -/
theorem exists_elnitsky_tiling_e8_pi_div_four :
    ∃ φ : e8Datum.weylGroup →* Equiv.Perm (Fin 240),
      IsStrongEEmbedding e8CoxeterSystem φ ∧
        e8CoxeterSystem.IsEEmbedding φ ∧
        Elnitsky.IsWordTiling e8CoxeterSystem φ (Real.pi / 4) e8CoxeterPow15Word ∧
        Elnitsky.wordTiling e8CoxeterSystem φ (Real.pi / 4) e8CoxeterPow15Word ∈
          Elnitsky.tilingSet e8CoxeterSystem φ (Real.pi / 4) e8Longest ∧
        Elnitsky.IsWordTiling e8CoxeterSystem φ (Real.pi / 4) e8LexLeastLongestWord ∧
        Elnitsky.wordTiling e8CoxeterSystem φ (Real.pi / 4) e8LexLeastLongestWord ∈
          Elnitsky.tilingSet e8CoxeterSystem φ (Real.pi / 4) e8Longest :=
  exists_elnitsky_tiling_e8 ⟨le_rfl, by linarith [Real.pi_pos]⟩

end ElnitskyTilingsE8

end Papers.arxiv_2407_07975
