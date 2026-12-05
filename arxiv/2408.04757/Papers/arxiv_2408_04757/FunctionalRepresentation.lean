module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Castaño, José Patricio Díaz Varela,
   Gabriel Savoy, "Strong standard completeness theorems for S5-modal Lukasiewicz logics",
   arXiv:2408.04757, https://arxiv.org/abs/2408.04757v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.FiniteEmbeddability
public import Papers.arxiv_2408_04757.MonadicMVAlgebra

import PaperLib.Algebra.MVAlgebra.ChainAmalgamation
import Mathlib.Order.Zorn

/-!
# Functional Representation of Finitely Subdirectly Irreducible Monadic MV-Algebras

Formalizes finite Łukasiewicz functional monadic MV-algebras together with their canonical domain
and standard unit-interval embeddings, general functional monadic MV-algebras over MV-chains with
supremum/infimum quantifiers and universal/existential witnesses, and the functional representation
theorem characterizing finitely subdirectly irreducible monadic MV-algebras up to isomorphism,
following Castaño, Díaz Varela, and Savoy (`arXiv:2408.04757v1`), proved completely under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04757.FiniteFunctionalMMV`,
  `Papers.arxiv_2408_04757.FunctionalMMV.instMonadicMVAlgebraLukasiewiczChain`,
  `Papers.arxiv_2408_04757.FunctionalMMV.congrLeftLukasiewicz`,
  `Papers.arxiv_2408_04757.FunctionalMMV.embedOfEmbeddingLukasiewicz`,
  `Papers.arxiv_2408_04757.FunctionalMMV.embedToUnitIntervalHom`,
  `Papers.arxiv_2408_04757.FunctionalMMV.embedToUnitIntervalHom_injective`: finite Łukasiewicz
  functional monadic MV-algebras `⟨L_m^X, ∃_∨, ∀_∧⟩` and their domain and `[0, 1]` embeddings.
- `Papers.arxiv_2408_04757.isSimpleMonadicMV_functionalMMV_lukasiewiczChain`,
  `Papers.arxiv_2408_04757.isMonadicFSI_functionalMMV_lukasiewiczChain`,
  `Papers.arxiv_2408_04757.MonadicMVEquiv.isMonadicFSI_iff`: simplicity, finite subdirect
  irreducibility, and isomorphism invariance of `IsMonadicFSI`.
- `Papers.arxiv_2408_04757.IsMVLUB`, `Papers.arxiv_2408_04757.IsMVGLB`,
  `Papers.arxiv_2408_04757.LFunctionalAlgebra`,
  `Papers.arxiv_2408_04757.LFunctionalAlgebra.HasForallWitnesses`,
  `Papers.arxiv_2408_04757.LFunctionalAlgebra.HasExistsWitnesses`,
  `Papers.arxiv_2408_04757.LFunctionalAlgebra.hasForallWitnesses_iff_hasExistsWitnesses`,
  `Papers.arxiv_2408_04757.IsLFunctionalAlgebra`,
  `Papers.arxiv_2408_04757.IsLFunctionalWithWitnesses`: concrete and abstract `ℒ`-functional
  monadic MV-algebras and witness predicates.
- `Papers.arxiv_2408_04757.LFunctionalAlgebra.isMonadicFSI`,
  `Papers.arxiv_2408_04757.IsLFunctionalAlgebra.isMonadicFSI`,
  `Papers.arxiv_2408_04757.fsi_iso_lFunctionalWithWitnesses`,
  `Papers.arxiv_2408_04757.IsMonadicFSI.isLFunctionalWithWitnesses`,
  `Papers.arxiv_2408_04757.isMonadicFSI_iff_isLFunctionalWithWitnesses`: functional representation
  of finitely subdirectly irreducible monadic MV-algebras via prime-ideal separation and wide
  MV-chain amalgamation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.04757v1`):
-  (`main.tex` lines 109–119, specifically line 118):
  `FiniteFunctionalMMV`, `FunctionalMMV.instMonadicMVAlgebraLukasiewiczChain`,
  `FunctionalMMV.congrLeftLukasiewicz`, `FunctionalMMV.embedOfEmbeddingLukasiewicz`,
  `FunctionalMMV.embedToUnitIntervalHom`, `FunctionalMMV.embedToUnitIntervalHom_injective`.
- Equation  and functional representation definitions (`main.tex` lines
  177–185): `IsMVLUB`, `IsMVGLB`, `LFunctionalAlgebra`, `LFunctionalAlgebra.isMonadicFSI`,
  `LFunctionalAlgebra.HasForallWitnesses`, `LFunctionalAlgebra.HasExistsWitnesses`,
  `LFunctionalAlgebra.hasForallWitnesses_iff_hasExistsWitnesses`, `IsLFunctionalAlgebra`,
  `IsLFunctionalWithWitnesses`, `isLFunctionalWithWitnesses_iff_exists_witness`.
-  (`main.tex` lines 186–192):
  `fsi_iso_lFunctionalWithWitnesses`, `IsMonadicFSI.isLFunctionalWithWitnesses`,
  `isMonadicFSI_iff_isLFunctionalWithWitnesses`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04757

open MVAlgebra MonadicMVAlgebra
open scoped MVAlgebra.LukasiewiczChain

/-! ### Section 1: Finite Łukasiewicz Functional Algebras and Canonical Embeddings -/

/-- Canonical finite Łukasiewicz functional monadic MV-algebra `L_m^n` over `Fin n`. -/
abbrev FiniteFunctionalMMV (m n : ℕ) : Type := FunctionalMMV (Fin n) (LukasiewiczChain m)

namespace FunctionalMMV

/-- Canonical equivalence between `FunctionalMMV X L` and functions `X → L`. -/
def equivFn (X L : Type*) : FunctionalMMV X L ≃ (X → L) :=
  ⟨FunctionalMMV.toFun, FunctionalMMV.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional formula for `FunctionalMMV.equivFn`. -/
theorem equivFn_def (X L : Type*) :
    equivFn X L = ⟨FunctionalMMV.toFun, FunctionalMMV.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Evaluation of `FunctionalMMV.equivFn` on an element of `FunctionalMMV X L`. -/
@[simp, grind =] theorem equivFn_apply {X L : Type*} (f : FunctionalMMV X L) :
    equivFn X L f = ⇑f := by rfl

/-- Evaluation of `(FunctionalMMV.equivFn X L).symm` on a function `X → L`. -/
@[simp, grind =] theorem equivFn_symm_apply {X L : Type*} (f : X → L) :
    (equivFn X L).symm f = ⟨f⟩ := by rfl

/-- `FunctionalMMV X L` is finite whenever `X` and `L` are finite. -/
instance instFinite {X L : Type*} [Finite X] [Finite L] : Finite (FunctionalMMV X L) :=
  Finite.of_equiv (X → L) (equivFn X L).symm

/-- `Fintype` instance on `FunctionalMMV X L` for finite `X` and `L`. -/
instance instFintype {X L : Type*} [DecidableEq X] [Fintype X] [Fintype L] :
    Fintype (FunctionalMMV X L) := Fintype.ofEquiv (X → L) (equivFn X L).symm

/-- Canonical `MonadicMVAlgebra` structure on `FunctionalMMV X (LukasiewiczChain m)` with
pointwise supremum and infimum quantifiers. -/
noncomputable instance instMonadicMVAlgebraLukasiewiczChain {X : Type*} {m : ℕ} :
    MonadicMVAlgebra (FunctionalMMV X (LukasiewiczChain m)) where
  toMVAlgebra := instMVAlgebra
  mExists f := ⟨fun _ ↦ ⨆ y : X, f y⟩
  mForall f := ⟨fun _ ↦ ⨅ y : X, f y⟩
  mForall_imp_self f := ext fun x ↦ by
    rw [mvImp_apply, mvOne_apply, ← mvLe_iff_mvImp_eq_one, mvLe_icc_iff]; exact iInf_le f x
  mForall_imp_mForall f g := ext fun _ ↦ by
    have himp_adj (u v w : LukasiewiczChain m) : u ≤ mvImp v w ↔ v ≤ mvImp u w := by
      rw [← mvLe_icc_iff, ← mvLe_mvMul_iff_mvLe_mvImp, mvMul_comm, mvLe_mvMul_iff_mvLe_mvImp,
        mvLe_icc_iff]
    let c : LukasiewiczChain m := ⨅ y : X, g y
    change (⨅ z : X, mvImp (f z) c) = mvImp (⨆ z : X, f z) c
    refine le_antisymm ?_ (le_iInf fun z ↦ mvLe_icc_iff.mp
      (mvAdd_mono (mvNeg_mvLe_mvNeg_iff.mpr (mvLe_icc_iff.mpr (le_iSup f z))) (mvLe_refl c)))
    rw [himp_adj, iSup_le_iff]; intro z; rw [← himp_adj]; exact iInf_le (fun w ↦ mvImp (f w) c) z
  mForall_mForall_imp f g := ext fun _ ↦ by
    have hmul_adj (u v w : LukasiewiczChain m) : mvMul u v ≤ w ↔ v ≤ mvImp u w := by
      rw [← mvLe_icc_iff, mvLe_mvMul_iff_mvLe_mvImp, mvLe_icc_iff]
    let c : LukasiewiczChain m := ⨅ y : X, f y
    change (⨅ z : X, mvImp c (g z)) = mvImp c (⨅ z : X, g z)
    refine le_antisymm ?_ (le_iInf fun z ↦ mvLe_icc_iff.mp
      (mvAdd_mono (mvLe_refl (mvNeg c)) (mvLe_icc_iff.mpr (iInf_le g z))))
    rw [← hmul_adj, le_iInf_iff]; intro z; rw [hmul_adj]; exact iInf_le (fun w ↦ mvImp c (g w)) z
  mForall_mExists_sup f g := ext fun _ ↦ by
    have hsup (a b : LukasiewiczChain m) : mvSup a b = a ⊔ b := le_antisymm
      (by rw [← mvLe_icc_iff, mvSup_le_iff, mvLe_icc_iff, mvLe_icc_iff]
          exact ⟨le_sup_left, le_sup_right⟩)
      (sup_le (mvLe_icc_iff.mp (mvLe_mvSup_left a b)) (mvLe_icc_iff.mp (mvLe_mvSup_right a b)))
    let c : LukasiewiczChain m := ⨆ y : X, f y
    change (⨅ z : X, mvSup c (g z)) = mvSup c (⨅ z : X, g z)
    rw [iInf_congr fun z ↦ hsup c (g z), hsup]
    refine le_antisymm ?_ (le_iInf fun z ↦ sup_le_sup_left (iInf_le g z) c)
    by_cases hall : ∀ z : X, c ≤ g z
    · exact (le_iInf fun z ↦ (iInf_le (fun w ↦ c ⊔ g w) z).trans
        (sup_eq_right.mpr (hall z)).le).trans le_sup_right
    · push Not at hall; obtain ⟨z₀, hz₀⟩ := hall
      exact (iInf_le (fun w ↦ c ⊔ g w) z₀).trans ((sup_eq_left.mpr hz₀.le).le.trans le_sup_left)
  mExists_mvMul_self f := ext fun _ ↦ by
    have hmul_adj (u v w : LukasiewiczChain m) : mvMul u v ≤ w ↔ v ≤ mvImp u w := by
      rw [← mvLe_icc_iff, mvLe_mvMul_iff_mvLe_mvImp, mvLe_icc_iff]
    change (⨆ z : X, mvMul (f z) (f z)) = mvMul (⨆ y : X, f y) (⨆ z : X, f z)
    refine le_antisymm (iSup_le fun z ↦ mvLe_icc_iff.mp
      (mvMul_mono (mvLe_icc_iff.mpr (le_iSup f z)) (mvLe_icc_iff.mpr (le_iSup f z)))) ?_
    rw [hmul_adj, iSup_le_iff]; intro z
    rw [← hmul_adj, mvMul_comm, hmul_adj, iSup_le_iff]; intro y; rw [← hmul_adj]
    rcases le_total (f z) (f y) with hzy | hyz
    · exact (mvLe_icc_iff.mp (mvMul_mono (mvLe_icc_iff.mpr hzy) (mvLe_refl _))).trans
        (le_iSup (fun w ↦ mvMul (f w) (f w)) y)
    · exact (mvLe_icc_iff.mp (mvMul_mono (mvLe_refl _) (mvLe_icc_iff.mpr hyz))).trans
        (le_iSup (fun w ↦ mvMul (f w) (f w)) z)

/-- Pointwise evaluation of `mExists` on `FunctionalMMV X (LukasiewiczChain m)`. -/
@[simp, grind =] theorem mExists_lukasiewiczChain_apply {X : Type*} {m : ℕ}
    (f : FunctionalMMV X (LukasiewiczChain m)) (x : X) : (mExists f) x = ⨆ y : X, f y := by rfl

/-- Pointwise evaluation of `mForall` on `FunctionalMMV X (LukasiewiczChain m)`. -/
@[simp, grind =] theorem mForall_lukasiewiczChain_apply {X : Type*} {m : ℕ}
    (f : FunctionalMMV X (LukasiewiczChain m)) (x : X) : (mForall f) x = ⨅ y : X, f y := by rfl

/-- Domain bijection `e : X ≃ Y` induces a monadic MV-isomorphism between
`FunctionalMMV X (LukasiewiczChain m)` and `FunctionalMMV Y (LukasiewiczChain m)`. -/
noncomputable def congrLeftLukasiewicz (m : ℕ) {X Y : Type*} (e : X ≃ Y) :
    MonadicMVEquiv (FunctionalMMV X (LukasiewiczChain m))
      (FunctionalMMV Y (LukasiewiczChain m)) where
  toFun f := ⟨fun y ↦ f (e.symm y)⟩
  invFun g := ⟨fun x ↦ g (e x)⟩
  left_inv f := ext fun x ↦ by simp
  right_inv g := ext fun y ↦ by simp
  map_mvZero' := rfl; map_mvNeg' _ := rfl; map_mvAdd' _ _ := rfl
  map_mExists' f := ext fun _ ↦ (Equiv.iSup_comp e.symm).symm
  map_mForall' f := ext fun _ ↦ (Equiv.iInf_comp e.symm).symm

/-- Definitional formula for `FunctionalMMV.congrLeftLukasiewicz`. -/
theorem congrLeftLukasiewicz_def (m : ℕ) {X Y : Type*} (e : X ≃ Y)
    (f : FunctionalMMV X (LukasiewiczChain m)) :
    congrLeftLukasiewicz m e f = ⟨fun y ↦ f (e.symm y)⟩ := by rfl

/-- Pointwise evaluation of `FunctionalMMV.congrLeftLukasiewicz`. -/
@[simp, grind =] theorem congrLeftLukasiewicz_apply (m : ℕ) {X Y : Type*} (e : X ≃ Y)
    (f : FunctionalMMV X (LukasiewiczChain m)) (y : Y) :
    congrLeftLukasiewicz m e f y = f (e.symm y) := by rfl

/-- Pointwise evaluation of `(FunctionalMMV.congrLeftLukasiewicz m e).symm`. -/
@[simp, grind =] theorem congrLeftLukasiewicz_symm_apply (m : ℕ) {X Y : Type*} (e : X ≃ Y)
    (g : FunctionalMMV Y (LukasiewiczChain m)) (x : X) :
    (congrLeftLukasiewicz m e).symm g x = g (e x) := by
  simpa only [congrLeftLukasiewicz_apply, Equiv.symm_apply_apply] using
    congrArg (fun k : FunctionalMMV Y (LukasiewiczChain m) ↦ k (e x))
      ((congrLeftLukasiewicz m e).apply_symm_apply g)

private noncomputable def extendIdxLuk {X Y : Type*} (x₀ : X) (ι : X ↪ Y) (y : Y) : X :=
  let _ := Classical.propDecidable; if h : ∃ x : X, ι x = y then Classical.choose h else x₀

private theorem extendIdxLuk_apply {X Y : Type*} (x₀ : X) (ι : X ↪ Y) (x : X) :
    extendIdxLuk x₀ ι (ι x) = x := by
  classical
  have hx : ∃ x' : X, ι x' = ι x := ⟨x, rfl⟩
  change (if h : ∃ x' : X, ι x' = ι x then Classical.choose h else x₀) = x
  simp only [hx, ↓reduceDIte]; exact ι.injective (Classical.choose_spec hx)

/-- For nonempty `X`, an embedding `ι : X ↪ Y` induces an injective monadic MV-homomorphism
`FunctionalMMV X (LukasiewiczChain m) → FunctionalMMV Y (LukasiewiczChain m)`. -/
noncomputable def embedOfEmbeddingLukasiewicz (m : ℕ) {X Y : Type*} [Nonempty X] (ι : X ↪ Y) :
    MonadicMVHom (FunctionalMMV X (LukasiewiczChain m))
      (FunctionalMMV Y (LukasiewiczChain m)) :=
  let x₀ : X := Classical.arbitrary X
  { toFun := fun f ↦ ⟨fun y ↦ f (extendIdxLuk x₀ ι y)⟩
    map_mvZero' := rfl, map_mvNeg' := fun _ ↦ rfl, map_mvAdd' := fun _ _ ↦ rfl
    map_mExists' := fun f ↦ ext fun _ ↦ le_antisymm
      (iSup_le fun x ↦ le_iSup_of_le (ι x)
        (congrArg (fun x' ↦ f x') (extendIdxLuk_apply x₀ ι x)).symm.le)
      (iSup_le fun y ↦ le_iSup f (extendIdxLuk x₀ ι y))
    map_mForall' := fun f ↦ ext fun _ ↦ le_antisymm
      (le_iInf fun y ↦ iInf_le f (extendIdxLuk x₀ ι y))
      (le_iInf fun x ↦ iInf_le_of_le (ι x)
        (congrArg (fun x' ↦ f x') (extendIdxLuk_apply x₀ ι x)).le) }

/-- Evaluation of `embedOfEmbeddingLukasiewicz` at an embedded point `ι x`. -/
@[simp, grind =] theorem embedOfEmbeddingLukasiewicz_apply_coe (m : ℕ) {X Y : Type*} [Nonempty X]
    (ι : X ↪ Y) (f : FunctionalMMV X (LukasiewiczChain m)) (x : X) :
    embedOfEmbeddingLukasiewicz m ι f (ι x) = f x :=
  congrArg (fun x' ↦ f x') (extendIdxLuk_apply (Classical.arbitrary X) ι x)

/-- The domain-extension homomorphism `embedOfEmbeddingLukasiewicz m ι` is injective. -/
theorem embedOfEmbeddingLukasiewicz_injective (m : ℕ) {X Y : Type*} [Nonempty X] (ι : X ↪ Y) :
    Function.Injective (embedOfEmbeddingLukasiewicz m ι) := fun _ _ hfg ↦
  ext fun x ↦ by
    simpa only [embedOfEmbeddingLukasiewicz_apply_coe] using
      congrArg (fun k : FunctionalMMV Y (LukasiewiczChain m) ↦ k (ι x)) hfg

private theorem monotone_toUnitIntervalHom {m : ℕ} (hm : 1 ≤ m) :
    let _ : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
    Monotone (LukasiewiczChain.toUnitIntervalHom m) := fun _ _ hab ↦
  let _ : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  mvLe_icc_iff.mp ((LukasiewiczChain.toUnitIntervalHom m).map_mvLe (mvLe_icc_iff.mpr hab))

/-- Canonical monadic MV-homomorphism embedding `FunctionalMMV X (LukasiewiczChain m)` (`1 ≤ m`)
pointwise into the standard functional algebra `StandardFunctionalMMV X` via `x ↦ x / m`. -/
noncomputable def embedToUnitIntervalHom {X : Type*} {m : ℕ} (hm : 1 ≤ m) :
    MonadicMVHom (FunctionalMMV X (LukasiewiczChain m)) (StandardFunctionalMMV X) :=
  let _ : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  { toFun := fun f ↦ ⟨fun x ↦ LukasiewiczChain.toUnitIntervalHom m (f x)⟩
    map_mvZero' := ext fun _ ↦ (LukasiewiczChain.toUnitIntervalHom m).map_mvZero
    map_mvNeg' := fun f ↦ ext fun x ↦ (LukasiewiczChain.toUnitIntervalHom m).map_mvNeg (f x)
    map_mvAdd' := fun f g ↦ ext fun x ↦
      (LukasiewiczChain.toUnitIntervalHom m).map_mvAdd (f x) (g x)
    map_mExists' := fun f ↦ ext fun x ↦ by
      let φ := LukasiewiczChain.toUnitIntervalHom m
      have hfin : (Set.range f).Finite := Set.toFinite (Set.range f)
      have hne : hfin.toFinset.Nonempty := ⟨f x, hfin.mem_toFinset.mpr ⟨x, rfl⟩⟩
      obtain ⟨y₀, hy₀_eq⟩ := hfin.mem_toFinset.mp (Finset.max'_mem hfin.toFinset hne)
      have hy₀ (y : X) : f y ≤ f y₀ :=
        hy₀_eq ▸ Finset.le_max' hfin.toFinset (f y) (hfin.mem_toFinset.mpr ⟨y, rfl⟩)
      have hsup₁ : (⨆ y : X, f y) = f y₀ := le_antisymm (iSup_le hy₀) (le_iSup f y₀)
      have hsup₂ : (⨆ y : X, φ (f y)) = φ (f y₀) :=
        le_antisymm (iSup_le fun y ↦ monotone_toUnitIntervalHom hm (hy₀ y))
          (le_iSup (fun y ↦ φ (f y)) y₀)
      rw [mk_apply, mExists_lukasiewiczChain_apply, mExists_unitInterval_apply]
      simpa only [mk_apply] using (congrArg φ hsup₁).trans hsup₂.symm
    map_mForall' := fun f ↦ ext fun x ↦ by
      let φ := LukasiewiczChain.toUnitIntervalHom m
      have hfin : (Set.range f).Finite := Set.toFinite (Set.range f)
      have hne : hfin.toFinset.Nonempty := ⟨f x, hfin.mem_toFinset.mpr ⟨x, rfl⟩⟩
      obtain ⟨y₀, hy₀_eq⟩ := hfin.mem_toFinset.mp (Finset.min'_mem hfin.toFinset hne)
      have hy₀ (y : X) : f y₀ ≤ f y :=
        hy₀_eq ▸ Finset.min'_le hfin.toFinset (f y) (hfin.mem_toFinset.mpr ⟨y, rfl⟩)
      have hinf₁ : (⨅ y : X, f y) = f y₀ := le_antisymm (iInf_le f y₀) (le_iInf hy₀)
      have hinf₂ : (⨅ y : X, φ (f y)) = φ (f y₀) :=
        le_antisymm (iInf_le (fun y ↦ φ (f y)) y₀)
          (le_iInf fun y ↦ monotone_toUnitIntervalHom hm (hy₀ y))
      rw [mk_apply, mForall_lukasiewiczChain_apply, mForall_unitInterval_apply]
      simpa only [mk_apply] using (congrArg φ hinf₁).trans hinf₂.symm }

/-- Definitional formula for `FunctionalMMV.embedToUnitIntervalHom`. -/
theorem embedToUnitIntervalHom_def {X : Type*} {m : ℕ} (hm : 1 ≤ m)
    (f : FunctionalMMV X (LukasiewiczChain m)) :
    embedToUnitIntervalHom hm f =
      ⟨fun x ↦ @LukasiewiczChain.toUnitIntervalHom m ⟨Nat.pos_iff_ne_zero.mp hm⟩ (f x)⟩ := by
  rfl

/-- Pointwise evaluation of `FunctionalMMV.embedToUnitIntervalHom`. -/
@[simp, grind =] theorem embedToUnitIntervalHom_apply {X : Type*} {m : ℕ} (hm : 1 ≤ m)
    (f : FunctionalMMV X (LukasiewiczChain m)) (x : X) :
    embedToUnitIntervalHom hm f x =
      @LukasiewiczChain.toUnitIntervalHom m ⟨Nat.pos_iff_ne_zero.mp hm⟩ (f x) := by rfl

/-- For `1 ≤ m`, `FunctionalMMV.embedToUnitIntervalHom hm` is injective. -/
theorem embedToUnitIntervalHom_injective {X : Type*} {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (embedToUnitIntervalHom (X := X) hm) := fun _ _ hfg ↦ by
  let _ : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  exact ext fun x ↦ LukasiewiczChain.toUnitIntervalHom_injective m <| by
    simpa only [embedToUnitIntervalHom_apply] using
      congrArg (fun k : StandardFunctionalMMV X ↦ k x) hfg

end FunctionalMMV

/-- For nonempty `X` and `1 ≤ m`, `FunctionalMMV X (LukasiewiczChain m)` is a simple monadic
MV-algebra. -/
theorem isSimpleMonadicMV_functionalMMV_lukasiewiczChain {X : Type*} [Nonempty X] {m : ℕ}
    (hm : 1 ≤ m) : IsSimpleMonadicMV (FunctionalMMV X (LukasiewiczChain m)) := by
  let _ : NeZero m := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  rw [isSimpleMonadicMV_iff_isSimple_existsSubalgebra, MVAlgebra.isSimple_iff_isMaximal_bot]
  let x₀ : X := Classical.arbitrary X
  let f : MVHom (existsSubalgebra (FunctionalMMV X (LukasiewiczChain m))) unitInterval :=
    (LukasiewiczChain.toUnitIntervalHom m).comp
      ((FunctionalMMV.evalMVHom x₀).comp
        (existsSubalgebra (FunctionalMMV X (LukasiewiczChain m))).subtype)
  have hinj : Function.Injective f := fun c₁ c₂ hc ↦ Subtype.ext (FunctionalMMV.ext fun x ↦ by
    have hconst {g : FunctionalMMV X (LukasiewiczChain m)}
        (hg : g ∈ existsSubalgebra (FunctionalMMV X (LukasiewiczChain m))) : g x = g x₀ := by
      have h := mExists_eq_self_of_mem_range (mem_existsSubalgebra.mp hg)
      calc g x = (mExists g) x := congrArg (· x) h.symm
        _ = (mExists g) x₀ := by simp
        _ = g x₀ := congrArg (· x₀) h
    have hx₀ : c₁.1 x₀ = c₂.1 x₀ :=
      LukasiewiczChain.toUnitIntervalHom_injective m (by simpa [f] using hc)
    exact (hconst c₁.2).trans (hx₀.trans (hconst c₂.2).symm))
  exact Ideal.ker_eq_bot_iff_injective f |>.mpr hinj ▸ MVAlgebra.isMaximal_ker_unitIntervalHom f

/-- For nonempty `X` and `1 ≤ m`, `FunctionalMMV X (LukasiewiczChain m)` is finitely subdirectly
irreducible. -/
theorem isMonadicFSI_functionalMMV_lukasiewiczChain {X : Type*} [Nonempty X] {m : ℕ}
    (hm : 1 ≤ m) : IsMonadicFSI (FunctionalMMV X (LukasiewiczChain m)) := by
  obtain ⟨hnt, hsim⟩ := isSimpleMonadicMV_iff.mp
    (isSimpleMonadicMV_functionalMMV_lukasiewiczChain (X := X) hm)
  refine isMonadicFSI_iff.mpr ⟨hnt, fun c₁ c₂ hinf ↦ ?_⟩
  rcases hsim c₁ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by simpa using hinf)

/-- Invariance of `IsMonadicFSI` under monadic MV-isomorphisms. -/
theorem MonadicMVEquiv.isMonadicFSI_iff {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (e : MonadicMVEquiv A B) : IsMonadicFSI A ↔ IsMonadicFSI B := by
  rw [isMonadicFSI_iff_isMVChain_existsSubalgebra, isMonadicFSI_iff_isMVChain_existsSubalgebra]
  let eSub : MVEquiv (existsSubalgebra A) (existsSubalgebra B) :=
    { toFun := fun c ↦ ⟨e c.1, mem_existsSubalgebra.mpr <| by
        rcases mem_existsSubalgebra.mp c.2 with ⟨x, hx⟩
        exact ⟨e x, by rw [← e.map_mExists, hx]⟩⟩
      invFun := fun d ↦ ⟨e.symm d.1, mem_existsSubalgebra.mpr <| by
        rcases mem_existsSubalgebra.mp d.2 with ⟨y, hy⟩
        exact ⟨e.symm y, by rw [← e.symm.map_mExists, hy]⟩⟩
      left_inv := fun c ↦ Subtype.ext (e.symm_apply_apply c.1)
      right_inv := fun d ↦ Subtype.ext (e.apply_symm_apply d.1)
      map_mvZero' := Subtype.ext e.map_mvZero
      map_mvNeg' := fun c ↦ Subtype.ext (e.map_mvNeg c.1)
      map_mvAdd' := fun c₁ c₂ ↦ Subtype.ext (e.map_mvAdd c₁.1 c₂.1) }
  rw [isMVChain_iff, isMVChain_iff]
  refine ⟨fun ⟨hnt, htot⟩ ↦ ⟨by let _ := hnt; exact eSub.symm.toEquiv.nontrivial, fun x y ↦ ?_⟩,
    fun ⟨hnt, htot⟩ ↦ ⟨by let _ := hnt; exact eSub.toEquiv.nontrivial, fun x y ↦ ?_⟩⟩
  · rcases htot (eSub.symm x) (eSub.symm y) with h | h
    · exact Or.inl (by simpa [eSub] using eSub.toMVHom.map_mvLe h)
    · exact Or.inr (by simpa [eSub] using eSub.toMVHom.map_mvLe h)
  · rcases htot (eSub x) (eSub y) with h | h
    · exact Or.inl (eSub.map_mvLe_iff.mp h)
    · exact Or.inr (eSub.map_mvLe_iff.mp h)

/-! ### Section 2: `ℒ`-Functional Algebras, Witnesses, and Functional Representation -/

/-- Least upper bound of `S : Set C` with respect to the natural MV-order `mvLe`. -/
def IsMVLUB {C : Type*} [MVAlgebra C] (S : Set C) (u : C) : Prop :=
  (∀ c ∈ S, mvLe c u) ∧ ∀ b : C, (∀ c ∈ S, mvLe c b) → mvLe u b

theorem isMVLUB_def {C : Type*} [MVAlgebra C] (S : Set C) (u : C) :
    IsMVLUB S u = ((∀ c ∈ S, mvLe c u) ∧ ∀ b : C, (∀ c ∈ S, mvLe c b) → mvLe u b) := by rfl
@[simp, grind =] theorem isMVLUB_iff {C : Type*} [MVAlgebra C] {S : Set C} {u : C} :
    IsMVLUB S u ↔ (∀ c ∈ S, mvLe c u) ∧ ∀ b : C, (∀ c ∈ S, mvLe c b) → mvLe u b := Iff.rfl

/-- Upper-bound projection of `IsMVLUB`. -/
theorem IsMVLUB.mvLe_of_mem {C : Type*} [MVAlgebra C] {S : Set C} {u : C}
    (h : IsMVLUB S u) {c : C} (hc : c ∈ S) : mvLe c u := (isMVLUB_iff.mp h).1 c hc
/-- Least-upper-bound projection of `IsMVLUB`. -/
theorem IsMVLUB.mvLe_of_forall {C : Type*} [MVAlgebra C] {S : Set C} {u : C}
    (h : IsMVLUB S u) {b : C} (hb : ∀ c ∈ S, mvLe c b) : mvLe u b := (isMVLUB_iff.mp h).2 b hb

/-- Greatest lower bound of `S : Set C` with respect to the natural MV-order `mvLe`. -/
def IsMVGLB {C : Type*} [MVAlgebra C] (S : Set C) (l : C) : Prop :=
  (∀ c ∈ S, mvLe l c) ∧ ∀ b : C, (∀ c ∈ S, mvLe b c) → mvLe b l

theorem isMVGLB_def {C : Type*} [MVAlgebra C] (S : Set C) (l : C) :
    IsMVGLB S l = ((∀ c ∈ S, mvLe l c) ∧ ∀ b : C, (∀ c ∈ S, mvLe b c) → mvLe b l) := by rfl
@[simp, grind =] theorem isMVGLB_iff {C : Type*} [MVAlgebra C] {S : Set C} {l : C} :
    IsMVGLB S l ↔ (∀ c ∈ S, mvLe l c) ∧ ∀ b : C, (∀ c ∈ S, mvLe b c) → mvLe b l := Iff.rfl

/-- Lower-bound projection of `IsMVGLB`. -/
theorem IsMVGLB.mvLe_of_mem {C : Type*} [MVAlgebra C] {S : Set C} {l : C}
    (h : IsMVGLB S l) {c : C} (hc : c ∈ S) : mvLe l c := (isMVGLB_iff.mp h).1 c hc
/-- Greatest-lower-bound projection of `IsMVGLB`. -/
theorem IsMVGLB.mvLe_of_forall {C : Type*} [MVAlgebra C] {S : Set C} {l : C}
    (h : IsMVGLB S l) {b : C} (hb : ∀ c ∈ S, mvLe b c) : mvLe b l := (isMVGLB_iff.mp h).2 b hb

/-- Uniqueness of least upper bounds with respect to `mvLe`. -/
theorem IsMVLUB.unique {C : Type*} [MVAlgebra C] {S : Set C} {u₁ u₂ : C}
    (h₁ : IsMVLUB S u₁) (h₂ : IsMVLUB S u₂) : u₁ = u₂ :=
  mvLe_antisymm
    (h₁.mvLe_of_forall fun _ hc ↦ h₂.mvLe_of_mem hc)
    (h₂.mvLe_of_forall fun _ hc ↦ h₁.mvLe_of_mem hc)

/-- Uniqueness of greatest lower bounds with respect to `mvLe`. -/
theorem IsMVGLB.unique {C : Type*} [MVAlgebra C] {S : Set C} {l₁ l₂ : C}
    (h₁ : IsMVGLB S l₁) (h₂ : IsMVGLB S l₂) : l₁ = l₂ :=
  mvLe_antisymm
    (h₂.mvLe_of_forall fun _ hc ↦ h₁.mvLe_of_mem hc)
    (h₁.mvLe_of_forall fun _ hc ↦ h₂.mvLe_of_mem hc)

private theorem isMVLUB_of_mem {C : Type*} [MVAlgebra C] {S : Set C} {u : C}
    (hu : u ∈ S) (hub : ∀ c ∈ S, mvLe c u) : IsMVLUB S u :=
  isMVLUB_iff.mpr ⟨hub, fun _ hb ↦ hb u hu⟩
private theorem isMVGLB_of_mem {C : Type*} [MVAlgebra C] {S : Set C} {l : C}
    (hl : l ∈ S) (hlb : ∀ c ∈ S, mvLe l c) : IsMVGLB S l :=
  isMVGLB_iff.mpr ⟨hlb, fun _ hb ↦ hb l hl⟩

/-- Concrete `ℒ`-functional algebra `⟨A, ∃, ∀⟩` over a nonempty domain `X` and an MV-chain `C`:
an MV-subalgebra `A ≤ C^X` equipped with unary operations `mExistsFun` and `mForallFun` computing
pointwise suprema and infima in `C`. -/
structure LFunctionalAlgebra (X C : Type*) [Nonempty X] [MVAlgebra C] where
  /-- Proof that `C` is an MV-chain. -/
  isMVChain : IsMVChain C
  /-- Underlying MV-subalgebra `A ≤ C^X`. -/
  toMVSubalgebra : MVSubalgebra (X → C)
  /-- Existential quantifier operation on `toMVSubalgebra`. -/
  mExistsFun : toMVSubalgebra → toMVSubalgebra
  /-- Universal quantifier operation on `toMVSubalgebra`. -/
  mForallFun : toMVSubalgebra → toMVSubalgebra
  /-- Supremum property `(∃ a)(x) = ⋁ {a(y) : y ∈ X}`. -/
  isMVLUB_mExists (a : toMVSubalgebra) (x : X) :
    IsMVLUB (Set.range (a.1 : X → C)) ((mExistsFun a).1 x)
  /-- Infimum property `(∀ a)(x) = ⋀ {a(y) : y ∈ X}`. -/
  isMVGLB_mForall (a : toMVSubalgebra) (x : X) :
    IsMVGLB (Set.range (a.1 : X → C)) ((mForallFun a).1 x)

namespace LFunctionalAlgebra

section CarrierAPI
variable {X C : Type*} [Nonempty X] [MVAlgebra C]

/-- Dedicated carrier type of an `LFunctionalAlgebra` so its induced `MonadicMVAlgebra` instance
does not collide with other structures on `MVSubalgebra (X → C)`. -/
structure Carrier (F : LFunctionalAlgebra X C) where
  /-- Underlying element of `F.toMVSubalgebra`. -/
  val : F.toMVSubalgebra

/-- Coercion of elements of `F.Carrier` to functions `X → C`. -/
instance instFunLikeCarrier {F : LFunctionalAlgebra X C} : FunLike F.Carrier X C where
  coe a := a.val.1
  coe_injective a b h := by cases a; cases b; congr; exact Subtype.ext h

@[ext] theorem Carrier.ext {F : LFunctionalAlgebra X C} {a b : F.Carrier}
    (h : ∀ x : X, a x = b x) : a = b := DFunLike.ext a b h
@[simp, grind =] theorem Carrier.coe_mk {F : LFunctionalAlgebra X C} (a : F.toMVSubalgebra)
    (x : X) : (Carrier.mk a : F.Carrier) x = a.1 x := by rfl

private theorem mvImp_mono_chain {x₁ x₂ y₁ y₂ : C} (hx : mvLe x₂ x₁) (hy : mvLe y₁ y₂) :
    mvLe (mvImp x₁ y₁) (mvImp x₂ y₂) := mvAdd_mono (mvNeg_mvLe_mvNeg_iff.mpr hx) hy
private theorem mExistsFun_const (F : LFunctionalAlgebra X C) (a : F.toMVSubalgebra) (x y : X) :
    (F.mExistsFun a).1 x = (F.mExistsFun a).1 y :=
  (F.isMVLUB_mExists a x).unique (F.isMVLUB_mExists a y)
private theorem mForallFun_const (F : LFunctionalAlgebra X C) (a : F.toMVSubalgebra) (x y : X) :
    (F.mForallFun a).1 x = (F.mForallFun a).1 y :=
  (F.isMVGLB_mForall a x).unique (F.isMVGLB_mForall a y)

/-- Pointwise `MVAlgebra` structure on `F.Carrier` inherited from `F.toMVSubalgebra ≤ C^X`. -/
instance instMVAlgebraCarrier {F : LFunctionalAlgebra X C} : MVAlgebra F.Carrier where
  mvZero := ⟨⟨mvZero, F.toMVSubalgebra.mvZero_mem⟩⟩
  mvNeg a := ⟨⟨mvNeg a.val.1, F.toMVSubalgebra.mvNeg_mem a.val.2⟩⟩
  mvAdd a b := ⟨⟨mvAdd a.val.1 b.val.1, F.toMVSubalgebra.mvAdd_mem a.val.2 b.val.2⟩⟩
  mvAdd_assoc a b d := Carrier.ext fun x ↦ mvAdd_assoc (a x) (b x) (d x)
  mvAdd_comm a b := Carrier.ext fun x ↦ mvAdd_comm (a x) (b x)
  mvAdd_zero a := Carrier.ext fun x ↦ mvAdd_zero (a x)
  mvNeg_neg a := Carrier.ext fun x ↦ mvNeg_neg (a x)
  mvAdd_neg_zero a := Carrier.ext fun x ↦ mvAdd_neg_zero (a x)
  lukasiewicz a b := Carrier.ext fun x ↦ lukasiewicz (a x) (b x)

@[simp, grind =] theorem Carrier.mvZero_apply {F : LFunctionalAlgebra X C} (x : X) :
    (mvZero : F.Carrier) x = mvZero := by rfl
@[simp, grind =] theorem Carrier.mvOne_apply {F : LFunctionalAlgebra X C} (x : X) :
    (mvOne : F.Carrier) x = mvOne := by rfl
@[simp, grind =] theorem Carrier.mvNeg_apply {F : LFunctionalAlgebra X C} (a : F.Carrier)
    (x : X) : (mvNeg a) x = mvNeg (a x) := by rfl
@[simp, grind =] theorem Carrier.mvAdd_apply {F : LFunctionalAlgebra X C} (a b : F.Carrier)
    (x : X) : (mvAdd a b) x = mvAdd (a x) (b x) := by rfl
@[simp, grind =] theorem Carrier.mvImp_apply {F : LFunctionalAlgebra X C} (a b : F.Carrier)
    (x : X) : (mvImp a b) x = mvImp (a x) (b x) := by rfl
@[simp, grind =] theorem Carrier.mvMul_apply {F : LFunctionalAlgebra X C} (a b : F.Carrier)
    (x : X) : (mvMul a b) x = mvMul (a x) (b x) := by rfl
@[simp, grind =] theorem Carrier.mvSup_apply {F : LFunctionalAlgebra X C} (a b : F.Carrier)
    (x : X) : (mvSup a b) x = mvSup (a x) (b x) := by rfl

/-- Every `ℒ`-functional algebra over an MV-chain satisfies the monadic identities `(M1)–(M5)` and
hence forms a `MonadicMVAlgebra`. -/
instance instMonadicMVAlgebraCarrier {F : LFunctionalAlgebra X C} :
    MonadicMVAlgebra F.Carrier where
  toMVAlgebra := instMVAlgebraCarrier
  mExists a := ⟨F.mExistsFun a.val⟩
  mForall a := ⟨F.mForallFun a.val⟩
  mForall_imp_self a := Carrier.ext fun x ↦ by
    rw [Carrier.mvImp_apply, Carrier.mvOne_apply]
    exact mvLe_iff_mvImp_eq_one.mp ((F.isMVGLB_mForall a.val x).mvLe_of_mem ⟨x, rfl⟩)
  mForall_imp_mForall a b := Carrier.ext fun x ↦ by
    let c : C := (F.mForallFun b.val).1 x
    have hc_eq (y : X) : (F.mForallFun b.val).1 y = c := F.mForallFun_const b.val y x
    have hglb := F.isMVGLB_mForall (mvImp a ⟨F.mForallFun b.val⟩).val x
    have hlub := F.isMVLUB_mExists a.val x
    refine hglb.unique (isMVGLB_iff.mpr ⟨?_, ?_⟩)
    · rintro _ ⟨y, rfl⟩
      rw [Carrier.mvImp_apply]
      change mvLe (mvImp ((F.mExistsFun a.val).1 x) c) (mvImp (a y) ((F.mForallFun b.val).1 y))
      rw [hc_eq y]; exact mvImp_mono_chain (hlub.mvLe_of_mem ⟨y, rfl⟩) (mvLe_refl c)
    · intro l hl
      have hadj (y : X) : mvLe (a y) (mvImp l c) := by
        have hy : mvLe l (mvImp (a y) c) := by
          simpa [c, hc_eq y] using hl (mvImp (a y) ((F.mForallFun b.val).1 y)) ⟨y, rfl⟩
        rwa [← mvLe_mvMul_iff_mvLe_mvImp, mvMul_comm, mvLe_mvMul_iff_mvLe_mvImp] at hy
      have hex := hlub.mvLe_of_forall (by rintro _ ⟨y, rfl⟩; exact hadj y)
      rw [Carrier.mvImp_apply]
      rwa [← mvLe_mvMul_iff_mvLe_mvImp, mvMul_comm, mvLe_mvMul_iff_mvLe_mvImp]
  mForall_mForall_imp a b := Carrier.ext fun x ↦ by
    let c : C := (F.mForallFun a.val).1 x
    have hc_eq (y : X) : (F.mForallFun a.val).1 y = c := F.mForallFun_const a.val y x
    have hglb := F.isMVGLB_mForall (mvImp ⟨F.mForallFun a.val⟩ b).val x
    have hglb_b := F.isMVGLB_mForall b.val x
    refine hglb.unique (isMVGLB_iff.mpr ⟨?_, ?_⟩)
    · rintro _ ⟨y, rfl⟩
      rw [Carrier.mvImp_apply]
      change mvLe (mvImp c ((F.mForallFun b.val).1 x)) (mvImp ((F.mForallFun a.val).1 y) (b y))
      rw [hc_eq y]; exact mvImp_mono_chain (mvLe_refl c) (hglb_b.mvLe_of_mem ⟨y, rfl⟩)
    · intro l hl
      have hadj (y : X) : mvLe (mvMul c l) (b y) := by
        rw [mvLe_mvMul_iff_mvLe_mvImp]
        simpa [c, hc_eq y] using hl (mvImp ((F.mForallFun a.val).1 y) (b y)) ⟨y, rfl⟩
      rw [Carrier.mvImp_apply, ← mvLe_mvMul_iff_mvLe_mvImp]
      exact hglb_b.mvLe_of_forall (by rintro _ ⟨y, rfl⟩; exact hadj y)
  mForall_mExists_sup a b := Carrier.ext fun x ↦ by
    let c : C := (F.mExistsFun a.val).1 x
    have hc_eq (y : X) : (F.mExistsFun a.val).1 y = c := F.mExistsFun_const a.val y x
    have hglb := F.isMVGLB_mForall (mvSup ⟨F.mExistsFun a.val⟩ b).val x
    have hglb_b := F.isMVGLB_mForall b.val x
    refine hglb.unique (isMVGLB_iff.mpr ⟨?_, ?_⟩)
    · rintro _ ⟨y, rfl⟩
      rw [Carrier.mvSup_apply]
      change mvLe (mvSup c ((F.mForallFun b.val).1 x)) (mvSup ((F.mExistsFun a.val).1 y) (b y))
      rw [hc_eq y]
      exact mvSup_le (mvLe_mvSup_left c (b y))
        (mvLe_trans (hglb_b.mvLe_of_mem ⟨y, rfl⟩) (mvLe_mvSup_right c (b y)))
    · intro l hl
      rw [Carrier.mvSup_apply]
      by_cases hall : ∀ y : X, mvLe c (b y)
      · have hlb : mvLe l ((F.mForallFun b.val).1 x) := hglb_b.mvLe_of_forall (by
          rintro _ ⟨y, rfl⟩
          have hy : mvLe l (mvSup c (b y)) := by
            simpa [c, hc_eq y] using hl (mvSup ((F.mExistsFun a.val).1 y) (b y)) ⟨y, rfl⟩
          rwa [mvSup_eq_right_of_mvLe (hall y)] at hy)
        exact mvLe_trans hlb (mvLe_mvSup_right c _)
      · push Not at hall; obtain ⟨y₀, hy₀⟩ := hall
        have hyc : mvLe (b y₀) c := (F.isMVChain.2 c (b y₀)).resolve_left hy₀
        have hy : mvLe l (mvSup c (b y₀)) := by
          simpa [c, hc_eq y₀] using hl (mvSup ((F.mExistsFun a.val).1 y₀) (b y₀)) ⟨y₀, rfl⟩
        rw [mvSup_comm c (b y₀), mvSup_eq_right_of_mvLe hyc] at hy
        exact mvLe_trans hy (mvLe_mvSup_left c _)
  mExists_mvMul_self a := Carrier.ext fun x ↦ by
    let e : C := (F.mExistsFun a.val).1 x
    have hlub := F.isMVLUB_mExists (mvMul a a).val x
    have hlub_a := F.isMVLUB_mExists a.val x
    refine hlub.unique (isMVLUB_iff.mpr ⟨?_, ?_⟩)
    · rintro _ ⟨y, rfl⟩
      rw [Carrier.mvMul_apply]
      exact mvMul_mono (hlub_a.mvLe_of_mem ⟨y, rfl⟩) (hlub_a.mvLe_of_mem ⟨y, rfl⟩)
    · intro u hu
      rw [Carrier.mvMul_apply, mvLe_mvMul_iff_mvLe_mvImp]
      refine hlub_a.mvLe_of_forall ?_
      rintro _ ⟨y, rfl⟩
      rw [← mvLe_mvMul_iff_mvLe_mvImp, mvMul_comm, mvLe_mvMul_iff_mvLe_mvImp]
      refine hlub_a.mvLe_of_forall ?_; rintro _ ⟨z, rfl⟩
      rw [← mvLe_mvMul_iff_mvLe_mvImp]
      rcases F.isMVChain.2 (a y) (a z) with hyz | hzy
      · exact mvLe_trans (mvMul_mono hyz (mvLe_refl (a z))) (hu (mvMul (a z) (a z)) ⟨z, rfl⟩)
      · exact mvLe_trans (mvMul_mono (mvLe_refl (a y)) hzy) (hu (mvMul (a y) (a y)) ⟨y, rfl⟩)

@[simp, grind =] theorem Carrier.mExists_apply {F : LFunctionalAlgebra X C} (a : F.Carrier)
    (x : X) : (mExists a) x = (F.mExistsFun a.val).1 x := by rfl
@[simp, grind =] theorem Carrier.mForall_apply {F : LFunctionalAlgebra X C} (a : F.Carrier)
    (x : X) : (mForall a) x = (F.mForallFun a.val).1 x := by rfl

/-- Canonical injective MV-homomorphism embedding `F.Carrier` into `X → C`. -/
def subtypeMVHom (F : LFunctionalAlgebra X C) : MVHom F.Carrier (X → C) :=
  ⟨fun a ↦ a.val.1, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem subtypeMVHom_def (F : LFunctionalAlgebra X C) (a : F.Carrier) :
    F.subtypeMVHom a = a.val.1 := by rfl
@[simp, grind =] theorem subtypeMVHom_apply (F : LFunctionalAlgebra X C) (a : F.Carrier) (x : X) :
    F.subtypeMVHom a x = a x := by rfl

/-- The ambient function-space inclusion `F.subtypeMVHom` is injective. -/
theorem subtypeMVHom_injective (F : LFunctionalAlgebra X C) :
    Function.Injective F.subtypeMVHom := fun _ _ h ↦ Carrier.ext (congrFun h)

/-- Every `ℒ`-functional algebra is a finitely subdirectly irreducible monadic MV-algebra. -/
theorem isMonadicFSI (F : LFunctionalAlgebra X C) : IsMonadicFSI F.Carrier := by
  rw [isMonadicFSI_iff_isMVChain_existsSubalgebra, isMVChain_iff]
  let x₀ : X := Classical.arbitrary X
  have h10 : (mvOne : F.Carrier) ≠ mvZero := fun h ↦
    (nontrivial_iff_mvOne_ne_mvZero.mp F.isMVChain.1)
      (by simpa using congrArg (fun a : F.Carrier ↦ a x₀) h)
  have hntF : Nontrivial F.Carrier := (nontrivial_iff_mvOne_ne_mvZero (A := F.Carrier)).mpr h10
  refine ⟨nontrivial_existsSubalgebra_iff.mpr hntF, fun c₁ c₂ ↦ ?_⟩
  have hconst {g : F.Carrier} (hg : g ∈ existsSubalgebra F.Carrier) (x : X) : g x = g x₀ := by
    have h := mExists_eq_self_of_mem_range (mem_existsSubalgebra.mp hg)
    calc g x = (mExists g) x := congrArg (· x) h.symm
      _ = (mExists g) x₀ := F.mExistsFun_const g.val x x₀
      _ = g x₀ := congrArg (· x₀) h
  rcases F.isMVChain.2 (c₁.1 x₀) (c₂.1 x₀) with hle | hle
  · refine Or.inl (Subtype.ext (Carrier.ext fun x ↦ ?_))
    change mvImp (c₁.1 x) (c₂.1 x) = mvOne
    rw [hconst c₁.2 x, hconst c₂.2 x]; exact mvLe_iff_mvImp_eq_one.mp hle
  · refine Or.inr (Subtype.ext (Carrier.ext fun x ↦ ?_))
    change mvImp (c₂.1 x) (c₁.1 x) = mvOne
    rw [hconst c₂.2 x, hconst c₁.2 x]; exact mvLe_iff_mvImp_eq_one.mp hle

/-- Universal-witness property on `F`: for every `a`, there exists `x_a ∈ X` such that
`(∀ a)(x) = a(x_a)` for all `x ∈ X`. -/
def HasForallWitnesses (F : LFunctionalAlgebra X C) : Prop :=
  ∀ a : F.Carrier, ∃ x_a : X, ∀ x : X, (mForall a) x = a x_a

theorem hasForallWitnesses_def (F : LFunctionalAlgebra X C) :
    F.HasForallWitnesses = (∀ a : F.Carrier, ∃ x_a : X, ∀ x : X, (mForall a) x = a x_a) := by rfl
@[simp, grind =] theorem hasForallWitnesses_iff {F : LFunctionalAlgebra X C} :
    F.HasForallWitnesses ↔ ∀ a : F.Carrier, ∃ x_a : X, ∀ x : X, (mForall a) x = a x_a := Iff.rfl

/-- Existential-witness property on `F`: for every `a`, there exists `x_a ∈ X` such that
`(∃ a)(x) = a(x_a)` for all `x ∈ X`. -/
def HasExistsWitnesses (F : LFunctionalAlgebra X C) : Prop :=
  ∀ a : F.Carrier, ∃ x_a : X, ∀ x : X, (mExists a) x = a x_a

theorem hasExistsWitnesses_def (F : LFunctionalAlgebra X C) :
    F.HasExistsWitnesses = (∀ a : F.Carrier, ∃ x_a : X, ∀ x : X, (mExists a) x = a x_a) := by rfl
@[simp, grind =] theorem hasExistsWitnesses_iff {F : LFunctionalAlgebra X C} :
    F.HasExistsWitnesses ↔ ∀ a : F.Carrier, ∃ x_a : X, ∀ x : X, (mExists a) x = a x_a := Iff.rfl

/-- Equivalence between `∀`-witnesses and `∃`-witnesses via `∃ x = ¬ ∀ ¬ x`. -/
theorem hasForallWitnesses_iff_hasExistsWitnesses (F : LFunctionalAlgebra X C) :
    F.HasForallWitnesses ↔ F.HasExistsWitnesses := by
  rw [hasForallWitnesses_iff, hasExistsWitnesses_iff]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := h (mvNeg a); refine ⟨x₀, fun x ↦ ?_⟩
    rw [mExists_eq_mvNeg_mForall_mvNeg, Carrier.mvNeg_apply, hx₀ x, Carrier.mvNeg_apply, mvNeg_neg]
  · obtain ⟨x₀, hx₀⟩ := h (mvNeg a); refine ⟨x₀, fun x ↦ ?_⟩
    rw [mForall_eq_mvNeg_mExists_mvNeg, Carrier.mvNeg_apply, hx₀ x, Carrier.mvNeg_apply, mvNeg_neg]

end CarrierAPI
end LFunctionalAlgebra

/-- Predicate characterizing monadic MV-algebras `A : Type u` isomorphic to an `ℒ`-functional
algebra over a nonempty domain `X : Type u` and MV-chain `C : Type u`. -/
def IsLFunctionalAlgebra.{u} (A : Type u) [MonadicMVAlgebra A] : Prop :=
  ∃ (X C : Type u) (_ : Nonempty X) (_ : MVAlgebra C), IsMVChain C ∧
    ∃ f : MVHom A (X → C), Function.Injective f ∧ ∀ (a : A) (x : X),
      IsMVLUB (Set.range (f a)) (f (mExists a) x) ∧ IsMVGLB (Set.range (f a)) (f (mForall a) x)

theorem isLFunctionalAlgebra_def.{u} (A : Type u) [MonadicMVAlgebra A] :
    IsLFunctionalAlgebra.{u} A = (∃ (X C : Type u) (_ : Nonempty X) (_ : MVAlgebra C),
      IsMVChain C ∧ ∃ f : MVHom A (X → C), Function.Injective f ∧ ∀ (a : A) (x : X),
        IsMVLUB (Set.range (f a)) (f (mExists a) x) ∧
          IsMVGLB (Set.range (f a)) (f (mForall a) x)) := by rfl
@[simp, grind =] theorem isLFunctionalAlgebra_iff.{u} {A : Type u} [MonadicMVAlgebra A] :
    IsLFunctionalAlgebra.{u} A ↔ ∃ (X C : Type u) (_ : Nonempty X) (_ : MVAlgebra C),
      IsMVChain C ∧ ∃ f : MVHom A (X → C), Function.Injective f ∧ ∀ (a : A) (x : X),
        IsMVLUB (Set.range (f a)) (f (mExists a) x) ∧
          IsMVGLB (Set.range (f a)) (f (mForall a) x) := Iff.rfl

/-- Predicate characterizing monadic MV-algebras `A : Type u` isomorphic to an `ℒ`-functional
algebra with witnesses over a nonempty domain `X : Type u` and MV-chain `C : Type u`. -/
def IsLFunctionalWithWitnesses.{u} (A : Type u) [MonadicMVAlgebra A] : Prop :=
  ∃ (X C : Type u) (_ : Nonempty X) (_ : MVAlgebra C), IsMVChain C ∧
    ∃ f : MVHom A (X → C), Function.Injective f ∧
      (∀ (a : A) (x : X),
        IsMVLUB (Set.range (f a)) (f (mExists a) x) ∧ IsMVGLB (Set.range (f a)) (f (mForall a) x)) ∧
      ∀ a : A, ∃ x_a : X, ∀ x : X, f (mForall a) x = f a x_a

theorem isLFunctionalWithWitnesses_def.{u} (A : Type u) [MonadicMVAlgebra A] :
    IsLFunctionalWithWitnesses.{u} A = (∃ (X C : Type u) (_ : Nonempty X) (_ : MVAlgebra C),
      IsMVChain C ∧ ∃ f : MVHom A (X → C), Function.Injective f ∧
        (∀ (a : A) (x : X), IsMVLUB (Set.range (f a)) (f (mExists a) x) ∧
          IsMVGLB (Set.range (f a)) (f (mForall a) x)) ∧
        ∀ a : A, ∃ x_a : X, ∀ x : X, f (mForall a) x = f a x_a) := by rfl
@[simp, grind =] theorem isLFunctionalWithWitnesses_iff.{u} {A : Type u} [MonadicMVAlgebra A] :
    IsLFunctionalWithWitnesses.{u} A ↔ ∃ (X C : Type u) (_ : Nonempty X) (_ : MVAlgebra C),
      IsMVChain C ∧ ∃ f : MVHom A (X → C), Function.Injective f ∧
        (∀ (a : A) (x : X), IsMVLUB (Set.range (f a)) (f (mExists a) x) ∧
          IsMVGLB (Set.range (f a)) (f (mForall a) x)) ∧
        ∀ a : A, ∃ x_a : X, ∀ x : X, f (mForall a) x = f a x_a := Iff.rfl

/-- Every `ℒ`-functional algebra with witnesses is an `ℒ`-functional algebra. -/
theorem IsLFunctionalWithWitnesses.isLFunctionalAlgebra.{u} {A : Type u} [MonadicMVAlgebra A]
    (h : IsLFunctionalWithWitnesses.{u} A) : IsLFunctionalAlgebra.{u} A := by
  obtain ⟨X, C, hX, instC, hC, f, hf, hlub, _⟩ := isLFunctionalWithWitnesses_iff.mp h
  exact isLFunctionalAlgebra_iff.mpr ⟨X, C, hX, instC, hC, f, hf, hlub⟩

/-- Equivalence between `∀`-witnesses and `∃`-witnesses in `IsLFunctionalWithWitnesses`. -/
theorem isLFunctionalWithWitnesses_iff_exists_witness.{u} {A : Type u} [MonadicMVAlgebra A] :
    IsLFunctionalWithWitnesses.{u} A ↔
      ∃ (X C : Type u) (_ : Nonempty X) (_ : MVAlgebra C), IsMVChain C ∧
        ∃ f : MVHom A (X → C), Function.Injective f ∧
          (∀ (a : A) (x : X), IsMVLUB (Set.range (f a)) (f (mExists a) x) ∧
            IsMVGLB (Set.range (f a)) (f (mForall a) x)) ∧
          ∀ a : A, ∃ x_a : X, ∀ x : X, f (mExists a) x = f a x_a := by
  rw [isLFunctionalWithWitnesses_iff]
  refine exists_congr fun X ↦ exists_congr fun C ↦ exists_congr fun _ ↦
    exists_congr fun instC ↦ and_congr_right fun _ ↦ exists_congr fun f ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · let _ := instC; obtain ⟨x₀, hx₀⟩ := h (mvNeg a); refine ⟨x₀, fun x ↦ ?_⟩
    have h1 := congrArg (fun g : X → C ↦ g x) (f.map_mvNeg (mForall (mvNeg a)))
    have h2 := congrArg (fun g : X → C ↦ g x₀) (f.map_mvNeg a)
    rw [mExists_eq_mvNeg_mForall_mvNeg]
    exact h1.trans ((congrArg mvNeg ((hx₀ x).trans h2)).trans (mvNeg_neg (f a x₀)))
  · let _ := instC; obtain ⟨x₀, hx₀⟩ := h (mvNeg a); refine ⟨x₀, fun x ↦ ?_⟩
    have h1 := congrArg (fun g : X → C ↦ g x) (f.map_mvNeg (mExists (mvNeg a)))
    have h2 := congrArg (fun g : X → C ↦ g x₀) (f.map_mvNeg a)
    rw [mForall_eq_mvNeg_mExists_mvNeg]
    exact h1.trans ((congrArg mvNeg ((hx₀ x).trans h2)).trans (mvNeg_neg (f a x₀)))

private noncomputable def lFunctionalEquivOfInjective {A X C : Type*} [MonadicMVAlgebra A]
    [Nonempty X] [MVAlgebra C] (hC : IsMVChain C) (f : MVHom A (X → C)) (hf : Function.Injective f)
    (hquant : ∀ (a : A) (x : X),
      IsMVLUB (Set.range (f a)) (f (mExists a) x) ∧ IsMVGLB (Set.range (f a)) (f (mForall a) x)) :
    Σ F : LFunctionalAlgebra X C,
      { iso : MonadicMVEquiv A F.Carrier // ∀ (b : A) (y : X), iso b y = f b y } := by
  classical
  let eRange : A ≃ f.range := Equiv.ofInjective f hf
  have heRange_val (b : A) : (eRange b).1 = f b :=
    congrArg Subtype.val (Equiv.ofInjective_apply f hf b)
  let F : LFunctionalAlgebra X C :=
    { isMVChain := hC, toMVSubalgebra := f.range
      mExistsFun := fun u ↦ ⟨f (mExists (eRange.symm u)), ⟨mExists (eRange.symm u), rfl⟩⟩
      mForallFun := fun u ↦ ⟨f (mForall (eRange.symm u)), ⟨mForall (eRange.symm u), rfl⟩⟩
      isMVLUB_mExists := fun u x ↦ by
        have hu : f (eRange.symm u) = u.1 :=
          (heRange_val _).symm.trans (congrArg Subtype.val (eRange.apply_symm_apply u))
        simpa [hu] using (hquant (eRange.symm u) x).1
      isMVGLB_mForall := fun u x ↦ by
        have hu : f (eRange.symm u) = u.1 :=
          (heRange_val _).symm.trans (congrArg Subtype.val (eRange.apply_symm_apply u))
        simpa [hu] using (hquant (eRange.symm u) x).2 }
  let iso : MonadicMVEquiv A F.Carrier :=
    { toFun := fun a ↦ ⟨eRange a⟩, invFun := fun u ↦ eRange.symm u.val
      left_inv := fun a ↦ eRange.symm_apply_apply a
      right_inv := fun ⟨u⟩ ↦ congrArg LFunctionalAlgebra.Carrier.mk (eRange.apply_symm_apply u)
      map_mvZero' := LFunctionalAlgebra.Carrier.ext fun x ↦ by
        change (eRange mvZero).1 x = mvZero
        rw [heRange_val]; exact congrArg (fun g : X → C ↦ g x) f.map_mvZero
      map_mvNeg' := fun a ↦ LFunctionalAlgebra.Carrier.ext fun x ↦ by
        change (eRange (mvNeg a)).1 x = mvNeg ((eRange a).1 x)
        rw [heRange_val, heRange_val]; exact congrArg (fun g : X → C ↦ g x) (f.map_mvNeg a)
      map_mvAdd' := fun a b ↦ LFunctionalAlgebra.Carrier.ext fun x ↦ by
        change (eRange (mvAdd a b)).1 x = mvAdd ((eRange a).1 x) ((eRange b).1 x)
        rw [heRange_val, heRange_val, heRange_val]
        exact congrArg (fun g : X → C ↦ g x) (f.map_mvAdd a b)
      map_mExists' := fun a ↦ LFunctionalAlgebra.Carrier.ext fun x ↦ by
        change (eRange (mExists a)).1 x = f (mExists (eRange.symm (eRange a))) x
        rw [heRange_val, eRange.symm_apply_apply]
      map_mForall' := fun a ↦ LFunctionalAlgebra.Carrier.ext fun x ↦ by
        change (eRange (mForall a)).1 x = f (mForall (eRange.symm (eRange a))) x
        rw [heRange_val, eRange.symm_apply_apply] }
  exact ⟨F, ⟨iso, fun b y ↦ congrFun (heRange_val b) y⟩⟩

/-- Every `A` satisfying `IsLFunctionalAlgebra A` is finitely subdirectly irreducible. -/
theorem IsLFunctionalAlgebra.isMonadicFSI.{u} {A : Type u} [MonadicMVAlgebra A]
    (h : IsLFunctionalAlgebra.{u} A) : IsMonadicFSI A := by
  obtain ⟨X, C, hX, instC, hC, f, hf, hquant⟩ := isLFunctionalAlgebra_iff.mp h
  let _ := hX; let _ := instC
  obtain ⟨F, ⟨iso, _⟩⟩ := lFunctionalEquivOfInjective hC f hf hquant
  exact iso.isMonadicFSI_iff.mpr F.isMonadicFSI

private theorem mvInf_eq_left_of_mvLe' {A : Type*} [MVAlgebra A] {x y : A} (h : mvLe x y) :
    mvInf x y = x := by
  rw [mvInf_def, mvSup_comm, mvSup_eq_right_of_mvLe (mvNeg_mvLe_mvNeg_iff.mpr h), mvNeg_neg]

private theorem exists_prime_ideal_mForall_witness {A : Type*} [MonadicMVAlgebra A]
    (hA : IsMonadicFSI A) (a : A) :
    ∃ P : Ideal A, P.IsPrime ∧ mvSub a (mForall a) ∈ P ∧
      ∀ c ∈ existsSubalgebra A, c ∈ P → c = mvZero := by
  have hChain₀ : IsMVChain (existsSubalgebra A) :=
    isMonadicFSI_iff_isMVChain_existsSubalgebra.mp hA
  let w : A := mvSub a (mForall a)
  have hw_disj : ∀ c ∈ existsSubalgebra A, c ∈ Ideal.principal w → c = mvZero := by
    intro c hc hcw
    obtain ⟨n, hn⟩ := Ideal.mem_principal_iff.mp hcw
    have hneg : mvLe (mvPow (mvImp a (mForall a)) n) (mvNeg c) := by
      have h := mvNeg_mvLe_mvNeg_iff.mpr hn; rwa [mvNeg_mvNSMul, mvNeg_mvSub] at h
    have himp_eq : mvImp a (mForall a) = mvImp (mExists (mvNeg a)) (mvNeg a) := by
      rw [mvImp_def, mvImp_def, mForall_eq_mvNeg_mExists_mvNeg, mvAdd_comm]
    have hex_one : mExists (mvPow (mvImp a (mForall a)) n) = mvOne := by
      rw [himp_eq, mExists_mvPow, mExists_mvImp_mExists_self, mvOne_mvPow]
    have hnc_mem : mvNeg c ∈ existsSubalgebra A := (existsSubalgebra A).mvNeg_mem hc
    have hone_le : mvLe mvOne (mvNeg c) := by
      have hm := mExists_mono hneg
      rwa [hex_one, mExists_eq_self_of_mem_range (mem_existsSubalgebra.mp hnc_mem)] at hm
    rw [← mvNeg_neg c, one_mvLe_iff.mp hone_le, mvNeg_one]
  let S : Set (Ideal A) :=
    {J : Ideal A | w ∈ J ∧ ∀ c ∈ existsSubalgebra A, c ∈ J → c = mvZero}
  obtain ⟨P, _, hmax⟩ := zorn_le_nonempty₀ S (fun C hCS hchain J₀ hJ₀ ↦ by
    refine ⟨sSup C, ⟨Ideal.mem_sSup_of_directedOn ⟨J₀, hJ₀⟩ hchain.directedOn |>.mpr
      ⟨J₀, hJ₀, (hCS hJ₀).1⟩, fun c hc hcSup ↦ ?_⟩, fun J hJC ↦ le_sSup hJC⟩
    obtain ⟨J, hJC, hcJ⟩ :=
      (Ideal.mem_sSup_of_directedOn ⟨J₀, hJ₀⟩ hchain.directedOn).mp hcSup
    exact (hCS hJC).2 c hc hcJ) (Ideal.principal w) ⟨Ideal.mem_principal_self w, hw_disj⟩
  obtain ⟨hwP, hPdisj⟩ := hmax.prop
  have hP_ne_top : P ≠ ⊤ := fun htop ↦
    (nontrivial_iff_mvOne_ne_mvZero.mp (isMonadicFSI_iff.mp hA).1)
      (hPdisj mvOne (existsSubalgebra A).mvOne_mem (htop ▸ Ideal.mem_top mvOne))
  have hP_prime : P.IsPrime := by
    rw [P.isPrime_iff_of_mvInf_eq_zero]
    refine ⟨hP_ne_top, fun {u v} huv ↦ ?_⟩
    by_contra! hnot; obtain ⟨huP, hvP⟩ := hnot
    have hex_c {z : A} (hz : z ∉ P) :
        ∃ c ∈ existsSubalgebra A, c ∈ P ⊔ Ideal.principal z ∧ c ≠ mvZero := by
      by_contra! hall
      have hEq : P = P ⊔ Ideal.principal z := hmax.eq_of_le
        ⟨(le_sup_left : P ≤ P ⊔ Ideal.principal z) hwP, hall⟩ le_sup_left
      exact hz (hEq ▸ (le_sup_right : Ideal.principal z ≤ P ⊔ Ideal.principal z)
        (Ideal.mem_principal_self z))
    obtain ⟨c₁, hc₁E, hc₁J, hc₁0⟩ := hex_c huP
    obtain ⟨c₂, hc₂E, hc₂J, hc₂0⟩ := hex_c hvP
    let c₀ : A := mvInf c₁ c₂
    have hc₀E : c₀ ∈ existsSubalgebra A := (existsSubalgebra A).mvInf_mem hc₁E hc₂E
    have hc₀0 : c₀ ≠ mvZero := by
      rcases hChain₀.2 ⟨c₁, hc₁E⟩ ⟨c₂, hc₂E⟩ with h12 | h21
      · rwa [show c₀ = c₁ from mvInf_eq_left_of_mvLe' (Subtype.ext_iff.mp h12)]
      · have hcomm : mvInf c₁ c₂ = mvInf c₂ c₁ := by rw [mvInf_def, mvSup_comm, ← mvInf_def]
        rwa [show c₀ = c₂ from hcomm.trans (mvInf_eq_left_of_mvLe' (Subtype.ext_iff.mp h21))]
    have hc₀_both : c₀ ∈ (P ⊔ Ideal.principal u) ⊓ (P ⊔ Ideal.principal v) :=
      ⟨(P ⊔ Ideal.principal u).mem_of_mvLe (mvInf_le_left c₁ c₂) hc₁J,
       (P ⊔ Ideal.principal v).mem_of_mvLe (mvInf_le_right c₁ c₂) hc₂J⟩
    have hframe : (P ⊔ Ideal.principal u) ⊓ (P ⊔ Ideal.principal v) = P := by
      rw [← sup_inf_left, Ideal.principal_inf, huv, Ideal.principal_mvZero, sup_bot_eq]
    rw [hframe] at hc₀_both; exact hc₀0 (hPdisj c₀ hc₀E hc₀_both)
  exact ⟨P, hP_prime, hwP, hPdisj⟩

/-- Every finitely subdirectly irreducible monadic MV-algebra `A : Type u` is isomorphic
(`MonadicMVEquiv`) to a concrete `ℒ`-functional algebra with witnesses in `Type u`. -/
theorem fsi_iso_lFunctionalWithWitnesses.{u} {A : Type u} [MonadicMVAlgebra A]
    (hA : IsMonadicFSI A) :
    ∃ (X C : Type u) (hX : Nonempty X) (instC : MVAlgebra C)
      (F : @LFunctionalAlgebra X C hX instC),
      F.HasForallWitnesses ∧ Nonempty (MonadicMVEquiv A F.Carrier) := by
  have hChain₀ : IsMVChain (existsSubalgebra A) :=
    isMonadicFSI_iff_isMVChain_existsSubalgebra.mp hA
  have hneA : Nonempty A := (isMonadicFSI_iff.mp hA).1.to_nonempty
  choose P hP_prime hwP hP_disj using exists_prime_ideal_mForall_witness hA
  have hQ_chain : ∀ x : A, IsMVChain (P x).Quotient :=
    fun x ↦ ((P x).isMVChain_quotient_iff_isPrime).mpr (hP_prime x)
  let eFam (x : A) : MVHom (existsSubalgebra A) (P x).Quotient :=
    (P x).quotientMkHom.comp (existsSubalgebra A).subtype
  have heFam_inj (x : A) : Function.Injective (eFam x) := by
    rw [MVHom.injective_iff_eq_zero]
    exact fun c hc ↦ Subtype.ext (hP_disj x c.1 c.2 ((P x).quotientMk_eq_zero_iff.mp hc))
  have hwit_quot (a : A) : (P a).quotientMk a = (P a).quotientMk (mForall a) :=
    mvLe_antisymm ((P a).quotientMk_mvLe_iff.mpr (hwP a))
      ((P a).quotientMkHom.map_mvLe (mForall_mvLe a))
  obtain ⟨C, instC, hC_chain, β, hβ_inj, hβ_amalg⟩ :=
    IsMVChain.exists_wide_amalgamation hChain₀ hQ_chain eFam heFam_inj
  let _ : MVAlgebra C := instC
  let β₀ : MVHom (existsSubalgebra A) C := (β mvZero).comp (eFam mvZero)
  have hβ₀_inj : Function.Injective β₀ := (hβ_inj mvZero).comp (heFam_inj mvZero)
  let Φ : MVHom A (A → C) :=
    { toFun := fun a x ↦ β x ((P x).quotientMk a)
      map_mvZero' := funext fun x ↦ (β x).map_mvZero
      map_mvNeg' := fun a ↦ funext fun x ↦ (β x).map_mvNeg ((P x).quotientMk a)
      map_mvAdd' := fun a b ↦ funext fun x ↦
        (β x).map_mvAdd ((P x).quotientMk a) ((P x).quotientMk b) }
  have hΦ_const (c : existsSubalgebra A) (x : A) : Φ c.1 x = β₀ c :=
    DFunLike.congr_fun (hβ_amalg x mvZero) c
  have hΦ_forall (a x : A) : Φ (mForall a) x = Φ a a := by
    have hco : (mForallElem a : A) = mForall a := by rw [mForallElem_def]
    have h1 : Φ (mForall a) x = β₀ (mForallElem a) := hco ▸ hΦ_const (mForallElem a) x
    have h2 : Φ a a = β₀ (mForallElem a) := by
      change β a ((P a).quotientMk a) = β₀ (mForallElem a)
      rw [hwit_quot a]; exact hco ▸ hΦ_const (mForallElem a) a
    exact h1.trans h2.symm
  have hΦ_exists (a x : A) : Φ (mExists a) x = Φ a (mvNeg a) := by
    rw [mExists_eq_mvNeg_mForall_mvNeg]
    exact (congrFun (Φ.map_mvNeg _) x).trans
      ((congrArg mvNeg (hΦ_forall (mvNeg a) x)).trans
        ((congrArg mvNeg (congrFun (Φ.map_mvNeg a) (mvNeg a))).trans (mvNeg_neg _)))
  have hΦ_inj : Function.Injective Φ := by
    rw [Φ.injective_iff_eq_zero]; intro a ha0
    have hco : (mExistsElem a : A) = mExists a := by rw [mExistsElem_def]
    have h1 : Φ (mExists a) mvZero = β₀ (mExistsElem a) := hco ▸ hΦ_const (mExistsElem a) mvZero
    have h2 : Φ (mExists a) mvZero = mvZero :=
      (hΦ_exists a mvZero).trans ((congrFun ha0 (mvNeg a)).trans (mvZero_pi_apply _))
    have hm0 : mExistsElem a = mvZero := hβ₀_inj ((h1.symm.trans h2).trans β₀.map_mvZero.symm)
    have hma0 : mExists a = mvZero := hco ▸ congrArg Subtype.val hm0
    exact mvLe_zero_iff.mp (hma0 ▸ mvLe_mExists a)
  have hΦ_quant (a x : A) :
      IsMVLUB (Set.range (Φ a)) (Φ (mExists a) x) ∧
      IsMVGLB (Set.range (Φ a)) (Φ (mForall a) x) := by
    refine ⟨isMVLUB_of_mem ⟨mvNeg a, (hΦ_exists a x).symm⟩ ?_,
      isMVGLB_of_mem ⟨a, (hΦ_forall a x).symm⟩ ?_⟩
    · rintro _ ⟨y, rfl⟩; rw [hΦ_exists a x, ← hΦ_exists a y]
      exact mvLe_pi_iff.mp (Φ.map_mvLe (mvLe_mExists a)) y
    · rintro _ ⟨y, rfl⟩; rw [hΦ_forall a x, ← hΦ_forall a y]
      exact mvLe_pi_iff.mp (Φ.map_mvLe (mForall_mvLe a)) y
  obtain ⟨F, ⟨iso, hiso⟩⟩ := lFunctionalEquivOfInjective hC_chain Φ hΦ_inj hΦ_quant
  refine ⟨A, C, hneA, instC, F, LFunctionalAlgebra.hasForallWitnesses_iff.mpr fun u ↦ ?_, ⟨iso⟩⟩
  let a : A := iso.symm u; refine ⟨a, fun x ↦ ?_⟩
  have hu : iso a = u := iso.apply_symm_apply u
  have hfa : iso (mForall a) = mForall u := by rw [← hu, iso.map_mForall]
  rw [← hfa, ← hu, hiso, hiso]; exact hΦ_forall a x

/-- Every FSI monadic MV-algebra satisfies `IsLFunctionalWithWitnesses`. -/
theorem IsMonadicFSI.isLFunctionalWithWitnesses.{u} {A : Type u} [MonadicMVAlgebra A]
    (hA : IsMonadicFSI A) : IsLFunctionalWithWitnesses.{u} A := by
  obtain ⟨X, C, hX, instC, F, hF, ⟨iso⟩⟩ := fsi_iso_lFunctionalWithWitnesses hA
  let _ := hX; let _ := instC
  let f : MVHom A (X → C) := F.subtypeMVHom.comp iso.toMVEquiv.toMVHom
  have hf_apply (b : A) : f b = ⇑(iso b) := rfl
  refine isLFunctionalWithWitnesses_iff.mpr
    ⟨X, C, hX, instC, F.isMVChain, f,
      F.subtypeMVHom_injective.comp iso.toMVEquiv.toEquiv.injective, fun a x ↦ ?_, fun a ↦ ?_⟩
  · rw [hf_apply a, hf_apply (mExists a), hf_apply (mForall a), iso.map_mExists, iso.map_mForall]
    exact ⟨F.isMVLUB_mExists (iso a).val x, F.isMVGLB_mForall (iso a).val x⟩
  · obtain ⟨x_a, hx_a⟩ := LFunctionalAlgebra.hasForallWitnesses_iff.mp hF (iso a)
    refine ⟨x_a, fun x ↦ ?_⟩
    rw [hf_apply (mForall a), hf_apply a, iso.map_mForall]
    exact hx_a x

/-- Exact equivalence between `IsMonadicFSI` and `IsLFunctionalWithWitnesses`. -/
theorem isMonadicFSI_iff_isLFunctionalWithWitnesses.{u} {A : Type u} [MonadicMVAlgebra A] :
    IsMonadicFSI A ↔ IsLFunctionalWithWitnesses.{u} A :=
  ⟨IsMonadicFSI.isLFunctionalWithWitnesses, fun h ↦ h.isLFunctionalAlgebra.isMonadicFSI⟩

/-- For `1 ≤ m` and `1 ≤ n`, `FiniteFunctionalMMV m n` satisfies `IsLFunctionalWithWitnesses`. -/
theorem isLFunctionalWithWitnesses_finiteFunctionalMMV {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsLFunctionalWithWitnesses (FiniteFunctionalMMV m n) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact (isMonadicFSI_functionalMMV_lukasiewiczChain hm).isLFunctionalWithWitnesses

end Papers.arxiv_2408_04757
