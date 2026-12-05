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

public import PaperLib.AlgebraicGeometry.FlagVarieties.GrassmannianCell
public import Papers.arxiv_2411_11663.SpinModule
public import Papers.arxiv_2411_11663.SpinHighestWeight
public import TauCeti.Algebra.Lie.Submodule.DirectSum

import Mathlib.Algebra.Lie.Matrix
import TauCeti.Algebra.Lie.GeneralLinear.Carrier
import TauCeti.Algebra.Lie.GeneralLinear.CompleteReducibility
import TauCeti.Algebra.Lie.GeneralLinear.Twist
import TauCeti.Algebra.Lie.GeneralLinear.Uniqueness
import TauCeti.Algebra.Lie.Matrix.Single
import TauCeti.Algebra.Lie.Schur
import TauCeti.Algebra.Lie.UniversalEnveloping.Multiplicity
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Dimension

/-!
# Irreducibility and Structure of Cyclic Spin Components

This module proves that each cyclic `𝔨`-component `spinComponent hk lam ⊆ S` is irreducible of
type `V_{λ₁, …, λ_k} ⊠ V_{-λ'_{n-k}, …, -λ'_1}` (shifted by `∓(n-k)/2, ±k/2`), that distinct
shapes yield non-isomorphic `𝔨`-modules, and that `dim_ℂ E_λ = |SSYT_k(λ)| · |SSYT_{n-k}(λᵀ)|`.

## Main declarations

- `Papers.arxiv_2411_11663.isIrreducible_spinComponent`,
  `Papers.arxiv_2411_11663.isEmpty_spinComponent_equiv_of_ne`,
  `Papers.arxiv_2411_11663.finrank_spinComponent`.

## Source correspondence

- `arXiv:2411.11663v1`, Section 2 (`\label{s:prelims}`, lines 677–695: irreducibility, distinctness,
  and Weyl-dimension formula for the cyclic `𝔨`-components `E_λ ⊆ S`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_11663

open Matrix Module CliffordAlgebra
open scoped DirectSum
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isGlDominantIntegral_spinRowWeight (n k : ℕ)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    TauCeti.IsGlDominantIntegral (spinRowWeight n k lam) := by
  have heq : spinRowWeight n k lam =
      fun r : Fin k ↦ (lam.1.rowLen r : ℂ) + (-(((n - k : ℕ) : ℂ) / 2)) :=
    funext fun r ↦ by rw [spinRowWeight_apply, sub_eq_add_neg]
  rw [heq]
  exact (TauCeti.isGlDominantIntegral_rowLen (R := ℂ) (n := k) lam.1).add_const _

private def spinColDominantWeight {k m : ℕ} (lam : YoungDiagram.BoxDiagram k m) :
    TauCeti.DominantWeight m :=
  ⟨fun p : Fin m ↦ -(lam.1.colLen (m - 1 - (p : ℕ)) : ℤ), fun p q hpq ↦
    neg_le_neg (Nat.cast_le.mpr (lam.1.colLen_anti _ _ (by omega)))⟩

private theorem isGlDominantIntegral_spinColWeight (n k : ℕ)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    TauCeti.IsGlDominantIntegral (spinColWeight n k lam) := by
  have heq : spinColWeight n k lam =
      fun p : Fin (n - k) ↦ ((spinColDominantWeight lam).1 p : ℂ) + (k : ℂ) / 2 := by
    funext p; simp [spinColDominantWeight, sub_eq_neg_add]
  rw [heq]
  exact (TauCeti.isGlDominantIntegral_intCast
    (R := ℂ) (spinColDominantWeight lam).antitone).add_const _

private theorem finrank_glIrreducible_add_const {N : ℕ} {mu : Fin N → ℂ}
    (hmu : TauCeti.IsGlDominantIntegral mu) (c : ℂ) :
    Module.finrank ℂ (TauCeti.glIrreducible N fun i ↦ mu i + c) =
      Module.finrank ℂ (TauCeti.glIrreducible N mu) := by
  apply le_antisymm
  · have hv := TauCeti.isGlHighestWeightVector_toTwist (c := c)
      (TauCeti.isGlHighestWeightVector_glIrreducibleGenerator hmu)
    exact (TauCeti.finrank_glIrreducible_le hv).trans_eq
      (TauCeti.GlTraceTwist.linearEquiv (Fin N) c (TauCeti.glIrreducible N mu)).finrank_eq
  · have hmu' : TauCeti.IsGlDominantIntegral (fun i ↦ mu i + c) := hmu.add_const c
    have hv := TauCeti.isGlHighestWeightVector_toTwist (c := -c)
      (TauCeti.isGlHighestWeightVector_glIrreducibleGenerator hmu')
    have hcancel : (fun i ↦ (mu i + c) + -c) = mu := funext fun i ↦ by ring
    rw [hcancel] at hv
    exact (TauCeti.finrank_glIrreducible_le hv).trans_eq
      (TauCeti.GlTraceTwist.linearEquiv (Fin N) (-c) _).finrank_eq

private theorem finrank_glIrreducible_spinRowWeight (n k : ℕ)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    Module.finrank ℂ (TauCeti.glIrreducible k (spinRowWeight n k lam)) =
      Nat.card (TauCeti.BoundedSSYT k lam.1) := by
  have heq : spinRowWeight n k lam =
      fun r : Fin k ↦ (lam.1.rowLen r : ℂ) + (-(((n - k : ℕ) : ℂ) / 2)) :=
    funext fun r ↦ by rw [spinRowWeight_apply, sub_eq_add_neg]
  rw [heq, finrank_glIrreducible_add_const (TauCeti.isGlDominantIntegral_rowLen lam.1)]
  let _ : AddCommGroup (TauCeti.weylModuleOfShape ℂ k lam.1).toSubmodule := inferInstance
  let _ := LieRingModule.compLieHom (TauCeti.weylModuleOfShape ℂ k lam.1).toSubmodule
    (TauCeti.isPolynomialRep_weylRepOfShape k lam.1).isRationalRep.differential
  obtain ⟨e⟩ := TauCeti.nonempty_lieModuleEquiv_weylRepOfShape_glIrreducible lam.colLen_zero_le
  rw [← e.toLinearEquiv.finrank_eq, TauCeti.finrank_weylModuleOfShape]

private theorem weylDimension_spinColDominantWeight {k m : ℕ}
    (lam : YoungDiagram.BoxDiagram k m) :
    TauCeti.weylDimension (spinColDominantWeight lam) =
      Nat.card (TauCeti.BoundedSSYT m lam.1.transpose) := by
  have htr : lam.1.transpose.colLen 0 ≤ m := by
    rw [YoungDiagram.colLen_transpose]; exact lam.rowLen_le 0
  rw [← TauCeti.finrank_weylModuleOfShape ℂ m lam.1.transpose,
    TauCeti.finrank_weylModuleOfShape_eq_weylDimension ℂ m htr,
    ← Nat.cast_inj (R := ℚ),
    TauCeti.weylDimension_eq_prod_prod_div (spinColDominantWeight lam),
    TauCeti.weylDimension_eq_prod_prod_div (TauCeti.weightOfShape m lam.1.transpose)]
  have hprod :
      (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
        (((spinColDominantWeight lam).1 p.1 - (spinColDominantWeight lam).1 p.2 : ℤ) +
          ((p.2 : ℚ) - (p.1 : ℚ))) / ((p.2 : ℚ) - (p.1 : ℚ))) =
      ∏ q ∈ Finset.univ.filter (fun q : Fin m × Fin m ↦ q.1 < q.2),
        (((TauCeti.weightOfShape m lam.1.transpose).1 q.1 -
            (TauCeti.weightOfShape m lam.1.transpose).1 q.2 : ℤ) +
          ((q.2 : ℚ) - (q.1 : ℚ))) / ((q.2 : ℚ) - (q.1 : ℚ)) := by
    refine Finset.prod_bij (fun p _ ↦ (p.2.rev, p.1.rev)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact Fin.rev_lt_rev.mpr hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Fin.rev_injective (Prod.mk.inj h).2) (Fin.rev_injective (Prod.mk.inj h).1)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2.rev, q.1.rev), by simp [Fin.rev_lt_rev.mpr hq],
        Prod.ext (Fin.rev_rev q.1) (Fin.rev_rev q.2)⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp1 := p.1.isLt; have hp2 := p.2.isLt
      have hdiff : ((p.1.rev : ℕ) : ℚ) - (p.2.rev : ℕ) = (p.2 : ℕ) - (p.1 : ℕ) := by
        have hnat : (p.1.rev : ℕ) - (p.2.rev : ℕ) = (p.2 : ℕ) - (p.1 : ℕ) := by
          simp only [Fin.val_rev]; omega
        have hle1 : (p.2.rev : ℕ) ≤ (p.1.rev : ℕ) := (Fin.rev_lt_rev.mpr hp).le
        have hle2 : (p.1 : ℕ) ≤ (p.2 : ℕ) := hp.le
        have hq : ((p.1.rev - p.2.rev : ℕ) : ℚ) = ((p.2 - p.1 : ℕ) : ℚ) := congrArg Nat.cast hnat
        rw [Nat.cast_sub hle1, Nat.cast_sub hle2] at hq; exact hq
      have hw (q : Fin m) :
          (TauCeti.weightOfShape m lam.1.transpose).1 q.rev =
            (lam.1.colLen (m - 1 - (q : ℕ)) : ℤ) := by
        rw [TauCeti.weightOfShape_apply, Fin.val_rev, YoungDiagram.rowLen_transpose]
        congr 2; omega
      rw [hdiff, hw p.1, hw p.2]
      simp only [spinColDominantWeight]
      push_cast; ring
  have h1 (l : TauCeti.DominantWeight m) :
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
        (((l.1 i : ℚ) - l.1 j + ((j : ℚ) - i)) / ((j : ℚ) - i))) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
        (((l.1 p.1 - l.1 p.2 : ℤ) + ((p.2 : ℚ) - (p.1 : ℚ))) / ((p.2 : ℚ) - (p.1 : ℚ))) := by
    rw [Finset.prod_sigma' Finset.univ (fun i : Fin m ↦ Finset.Ioi i)
      (fun i j ↦ (((l.1 i : ℚ) - l.1 j + ((j : ℚ) - i)) / ((j : ℚ) - i)))]
    refine Finset.prod_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
      have hi : i₁ = i₂ := (Prod.mk.inj h).1; subst hi
      have hj : j₁ = j₂ := (Prod.mk.inj h).2; subst hj; rfl
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨⟨q.1, q.2⟩, by simp [hq], rfl⟩
    · intro p _; push_cast; rfl
  rw [h1, h1, hprod]

private theorem finrank_glIrreducible_spinColWeight (n k : ℕ)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    Module.finrank ℂ (TauCeti.glIrreducible (n - k) (spinColWeight n k lam)) =
      Nat.card (TauCeti.BoundedSSYT (n - k) lam.1.transpose) := by
  have heq : spinColWeight n k lam =
      fun p : Fin (n - k) ↦ ((spinColDominantWeight lam).1 p : ℂ) + (k : ℂ) / 2 := by
    funext p; simp [spinColDominantWeight, sub_eq_neg_add]
  rw [heq, finrank_glIrreducible_add_const
    (TauCeti.isGlDominantIntegral_intCast (spinColDominantWeight lam).antitone)]
  let l := spinColDominantWeight lam
  let _ : AddCommGroup (TauCeti.weylModuleOfShape ℂ (n - k) l.detShiftShape).toSubmodule :=
    inferInstance
  let _ := LieRingModule.compLieHom
    (TauCeti.weylModuleOfShape ℂ (n - k) l.detShiftShape).toSubmodule
    (TauCeti.isRationalRep_rationalWeylRep (n - k) l).differential
  obtain ⟨e⟩ := TauCeti.nonempty_lieModuleEquiv_rationalWeylRep_glIrreducible l
  rw [← e.toLinearEquiv.finrank_eq,
    TauCeti.finrank_weylModuleOfShape_eq_weylDimension ℂ (n - k) l.colLen_zero_detShiftShape_le,
    TauCeti.DominantWeight.weightOfShape_detShiftShape, TauCeti.weylDimension_shift,
    weylDimension_spinColDominantWeight]

private theorem isIrreducible_lieSpan_of_isGlHighestWeightVector {N : ℕ}
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (Matrix (Fin N) (Fin N) ℂ) M] [LieModule ℂ (Matrix (Fin N) (Fin N) ℂ) M]
    [FiniteDimensional ℂ M] {c : ℂ}
    (hc : ∀ m : M, ⁅(1 : Matrix (Fin N) (Fin N) ℂ), m⁆ = c • m)
    {mu : Fin N → ℂ} {v : M} (hv : TauCeti.IsGlHighestWeightVector mu v) :
    LieModule.IsIrreducible ℂ (Matrix (Fin N) (Fin N) ℂ)
      (LieSubmodule.lieSpan ℂ (Matrix (Fin N) (Fin N) ℂ) {v}) := by
  set W := LieSubmodule.lieSpan ℂ (Matrix (Fin N) (Fin N) ℂ) {v}
  have hcW : ∀ w : W, ⁅(1 : Matrix (Fin N) (Fin N) ℂ), w⁆ = c • w := fun w ↦
    Subtype.ext (hc w.1)
  let _ : ComplementedLattice (LieSubmodule ℂ (Matrix (Fin N) (Fin N) ℂ) W) :=
    TauCeti.complementedLattice_lieSubmodule_gl_of_forall_one_lie_eq_smul ℂ (Fin N) W hcW
  let vW : W := ⟨v, LieSubmodule.mem_lieSpan.mpr fun _ hN ↦ hN (Set.mem_singleton _)⟩
  have hvW : TauCeti.IsGlHighestWeightVector mu vW :=
    TauCeti.isGlHighestWeightVector_coe_iff.mp hv
  have hspanW : LieSubmodule.lieSpan ℂ (Matrix (Fin N) (Fin N) ℂ) {vW} = ⊤ := by
    apply le_antisymm le_top
    intro w _
    have hw : w.1 ∈ W := w.2
    rw [LieSubmodule.mem_lieSpan] at hw ⊢
    intro K hK
    have hmap : v ∈ K.map W.incl := ⟨vW, hK (Set.mem_singleton _), rfl⟩
    obtain ⟨w', hw', hweq⟩ := hw (K.map W.incl) (Set.singleton_subset_iff.mpr hmap)
    exact Subtype.ext hweq ▸ hw'
  have hneW : Nontrivial W :=
    ⟨⟨0, vW, fun h ↦ hvW.ne_zero (Subtype.ext (congrArg Subtype.val h).symm)⟩⟩
  refine LieModule.IsIrreducible.mk fun P hPbot ↦ ?_
  by_contra hPtop
  obtain ⟨Q, hPQ⟩ := exists_isCompl P
  have hsup : vW ∈ P ⊔ Q := hPQ.sup_eq_top.symm ▸ LieSubmodule.mem_top vW
  rw [LieSubmodule.mem_sup] at hsup
  obtain ⟨p, hp, q, hq, hpq⟩ := hsup
  have hq0 : q ≠ 0 := by
    intro hq0; subst hq0; rw [add_zero] at hpq
    have hvP : vW ∈ P := hpq ▸ hp
    exact hPtop (top_unique (hspanW ▸ LieSubmodule.lieSpan_le.mpr
      (Set.singleton_subset_iff.mpr hvP)))
  have hvq : TauCeti.IsGlHighestWeightVector mu q := by
    refine TauCeti.isGlHighestWeightVector_iff.mpr ⟨hq0, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hlie := hvW.lie_single_self_eq_smul i
      rw [← hpq, lie_add, smul_add] at hlie
      have hmemP : ⁅Matrix.single i i (1 : ℂ), p⁆ - mu i • p ∈ P :=
        sub_mem (P.lie_mem hp) (P.smul_mem _ hp)
      have hmemQ : mu i • q - ⁅Matrix.single i i (1 : ℂ), q⁆ ∈ Q :=
        sub_mem (Q.smul_mem _ hq) (Q.lie_mem hq)
      have heq : ⁅Matrix.single i i (1 : ℂ), p⁆ - mu i • p =
          mu i • q - ⁅Matrix.single i i (1 : ℂ), q⁆ := by
        rw [sub_eq_sub_iff_add_eq_add, add_comm (mu i • q), ← hlie, add_comm]
      have hzero : mu i • q - ⁅Matrix.single i i (1 : ℂ), q⁆ ∈ P ⊓ Q :=
        ⟨heq ▸ hmemP, hmemQ⟩
      rw [hPQ.inf_eq_bot, LieSubmodule.mem_bot] at hzero
      exact (sub_eq_zero.mp hzero).symm
    · have hlie := hvW.lie_single_eq_zero hij
      rw [← hpq, lie_add] at hlie
      have heq : ⁅Matrix.single i j (1 : ℂ), q⁆ = -⁅Matrix.single i j (1 : ℂ), p⁆ :=
        eq_neg_of_add_eq_zero_right hlie
      have hzero : ⁅Matrix.single i j (1 : ℂ), q⁆ ∈ P ⊓ Q :=
        ⟨heq ▸ neg_mem (P.lie_mem hp), Q.lie_mem hq⟩
      rwa [hPQ.inf_eq_bot, LieSubmodule.mem_bot] at hzero
  obtain ⟨a, ha⟩ := TauCeti.exists_eq_smul_of_isGlHighestWeightVector_of_mem_lieSpan hvW
    (hspanW.symm ▸ LieSubmodule.mem_top q) hvq.lie_single_self_eq_smul
  have ha0 : a ≠ 0 := by rintro rfl; exact hq0 (by simp [ha])
  have hvQ : vW ∈ Q := by
    have h1 : a⁻¹ • q = vW := by rw [ha, inv_smul_smul₀ ha0]
    exact h1 ▸ Q.smul_mem _ hq
  have hQtop : Q = ⊤ := top_unique (hspanW ▸ LieSubmodule.lieSpan_le.mpr
    (Set.singleton_subset_iff.mpr hvQ))
  rw [hQtop] at hPQ
  exact hPbot <| eq_bot_iff.mpr fun x hx ↦ by
    have hx' : x ∈ P ⊓ ⊤ := ⟨hx, LieSubmodule.mem_top x⟩
    rwa [hPQ.inf_eq_bot] at hx'

private def inlLeviHom {n k : ℕ} (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) ℂ →ₗ⁅ℂ⁆ leviSubalgebra n k where
  toFun A := leviEquivProd hk (A, 0)
  map_add' A B := by rw [← map_add]; simp
  map_smul' c A := by rw [← map_smul]; simp
  map_lie' {A B} := by
    rw [← LieEquiv.map_lie]
    congr 1; ext <;> simp

private def inrLeviHom {n k : ℕ} (hk : k ≤ n) :
    Matrix (Fin (n - k)) (Fin (n - k)) ℂ →ₗ⁅ℂ⁆ leviSubalgebra n k where
  toFun D := leviEquivProd hk (0, D)
  map_add' D₁ D₂ := by rw [← map_add]; simp
  map_smul' c D := by rw [← map_smul]; simp
  map_lie' {D₁ D₂} := by
    rw [← LieEquiv.map_lie]
    congr 1; ext <;> simp

private theorem inlLeviHom_lie_inrLeviHom {n k : ℕ} (hk : k ≤ n)
    (A : Matrix (Fin k) (Fin k) ℂ) (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) :
    ⁅inlLeviHom hk A, inrLeviHom hk D⁆ = 0 := by
  change ⁅leviEquivProd hk (A, 0), leviEquivProd hk (0, D)⁆ = 0
  rw [← LieEquiv.map_lie]
  have h0 : ⁅(A, (0 : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)),
      ((0 : Matrix (Fin k) (Fin k) ℂ), D)⁆ = 0 := by
    change (⁅A, 0⁆, ⁅(0 : Matrix (Fin (n - k)) (Fin (n - k)) ℂ), D⁆) = 0
    simp
  rw [h0, map_zero]

/-- Wrapper equipping any `𝔨`-module `M` with its restricted `𝔤𝔩ₖ(ℂ)`-action via `inlLeviHom`. -/
private structure LeftSpinMod (n k : ℕ) (hk : k ≤ n) (M : Type*) where
  ofVal ::
  val : M

private theorem LeftSpinMod.ext {n k : ℕ} {hk : k ≤ n} {M : Type*}
    {a b : LeftSpinMod n k hk M} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

private noncomputable instance instAddCommGroupLeftSpinMod {n k : ℕ} {hk : k ≤ n} {M : Type*}
    [AddCommGroup M] : AddCommGroup (LeftSpinMod n k hk M) :=
  { add := fun a b ↦ ⟨a.1 + b.1⟩
    zero := ⟨0⟩
    neg := fun a ↦ ⟨-a.1⟩
    sub := fun a b ↦ ⟨a.1 - b.1⟩
    nsmul := fun m a ↦ ⟨m • a.1⟩
    zsmul := fun m a ↦ ⟨m • a.1⟩
    add_assoc := fun _ _ _ ↦ congrArg LeftSpinMod.ofVal (add_assoc _ _ _)
    zero_add := fun _ ↦ congrArg LeftSpinMod.ofVal (zero_add _)
    add_zero := fun _ ↦ congrArg LeftSpinMod.ofVal (add_zero _)
    neg_add_cancel := fun _ ↦ congrArg LeftSpinMod.ofVal (neg_add_cancel _)
    add_comm := fun _ _ ↦ congrArg LeftSpinMod.ofVal (add_comm _ _)
    sub_eq_add_neg := fun _ _ ↦ congrArg LeftSpinMod.ofVal (sub_eq_add_neg _ _)
    nsmul_zero := fun _ ↦ congrArg LeftSpinMod.ofVal (zero_smul ℕ _)
    nsmul_succ := fun m a ↦ congrArg LeftSpinMod.ofVal (succ_nsmul a.1 m)
    zsmul_zero' := fun _ ↦ congrArg LeftSpinMod.ofVal (zero_smul ℤ _)
    zsmul_succ' := fun m a ↦ congrArg LeftSpinMod.ofVal (SubNegMonoid.zsmul_succ' m a.1)
    zsmul_neg' := fun m a ↦ congrArg LeftSpinMod.ofVal (SubNegMonoid.zsmul_neg' m a.1) }

private noncomputable instance instModuleLeftSpinMod {n k : ℕ} {hk : k ≤ n} {M : Type*}
    [AddCommGroup M] [Module ℂ M] : Module ℂ (LeftSpinMod n k hk M) where
  smul c a := ⟨c • a.1⟩
  one_smul _ := congrArg LeftSpinMod.ofVal (one_smul _ _)
  mul_smul _ _ _ := congrArg LeftSpinMod.ofVal (mul_smul _ _ _)
  smul_zero _ := congrArg LeftSpinMod.ofVal (smul_zero _)
  smul_add _ _ _ := congrArg LeftSpinMod.ofVal (smul_add _ _ _)
  add_smul _ _ _ := congrArg LeftSpinMod.ofVal (add_smul _ _ _)
  zero_smul _ := congrArg LeftSpinMod.ofVal (zero_smul _ _)

private def leftSpinModLinearEquiv {n k : ℕ} (hk : k ≤ n) (M : Type*)
    [AddCommGroup M] [Module ℂ M] :
    LeftSpinMod n k hk M ≃ₗ[ℂ] M where
  toFun := LeftSpinMod.val
  invFun := LeftSpinMod.ofVal
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable instance {n k : ℕ} {hk : k ≤ n} {M : Type*}
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] :
    FiniteDimensional ℂ (LeftSpinMod n k hk M) :=
  Module.Finite.equiv (leftSpinModLinearEquiv hk M).symm

private noncomputable def leftSpinRep {n k : ℕ} (hk : k ≤ n)
    (M : Type*) [AddCommGroup M] [Module ℂ M]
    [LieRingModule (leviSubalgebra n k) M] [LieModule ℂ (leviSubalgebra n k) M] :
    Matrix (Fin k) (Fin k) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (LeftSpinMod n k hk M) where
  toFun A :=
    { toFun := fun x ↦ ⟨⁅inlLeviHom hk A, x.1⁆⟩
      map_add' := fun x y ↦ congrArg LeftSpinMod.ofVal (lie_add _ x.1 y.1)
      map_smul' := fun c x ↦ congrArg LeftSpinMod.ofVal (lie_smul c _ x.1) }
  map_add' A B := LinearMap.ext fun x ↦
    congrArg LeftSpinMod.ofVal (by rw [map_add, add_lie]; rfl)
  map_smul' c A := LinearMap.ext fun x ↦
    congrArg LeftSpinMod.ofVal (by rw [map_smul, smul_lie]; rfl)
  map_lie' {A B} := LinearMap.ext fun x ↦
    congrArg LeftSpinMod.ofVal (by
      rw [LieHom.map_lie]
      change ⁅⁅inlLeviHom hk A, inlLeviHom hk B⁆, x.1⁆ =
        ⁅inlLeviHom hk A, ⁅inlLeviHom hk B, x.1⁆⁆ - ⁅inlLeviHom hk B, ⁅inlLeviHom hk A, x.1⁆⁆
      rw [lie_lie])

private noncomputable instance instLieRingModuleLeftSpinMod {n k : ℕ} {hk : k ≤ n}
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (leviSubalgebra n k) M] [LieModule ℂ (leviSubalgebra n k) M] :
    LieRingModule (Matrix (Fin k) (Fin k) ℂ) (LeftSpinMod n k hk M) :=
  LieRingModule.compLieHom (LeftSpinMod n k hk M) (leftSpinRep hk M)

private noncomputable instance instLieModuleLeftSpinMod {n k : ℕ} {hk : k ≤ n}
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (leviSubalgebra n k) M] [LieModule ℂ (leviSubalgebra n k) M] :
    LieModule ℂ (Matrix (Fin k) (Fin k) ℂ) (LeftSpinMod n k hk M) :=
  LieModule.compLieHom (LeftSpinMod n k hk M) (leftSpinRep hk M)

private theorem leftSpinMod_bracket {n k : ℕ} {hk : k ≤ n} {M : Type*} [AddCommGroup M]
    [Module ℂ M] [LieRingModule (leviSubalgebra n k) M] [LieModule ℂ (leviSubalgebra n k) M]
    (A : Matrix (Fin k) (Fin k) ℂ) (x : LeftSpinMod n k hk M) :
    ⁅A, x⁆ = ⟨⁅inlLeviHom hk A, x.1⁆⟩ := rfl

private abbrev SpinCompLeft {n k : ℕ} (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) :=
  LeftSpinMod n k hk (spinComponent hk lam)

private abbrev SpinLeftHom {n k : ℕ} (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) :=
  TauCeti.glIrreducible k (spinRowWeight n k lam) →ₗ⁅ℂ,Matrix (Fin k) (Fin k) ℂ⁆
    SpinCompLeft hk lam

private noncomputable def rightHomAction {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k))
    (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (φ : SpinLeftHom hk lam) :
    SpinLeftHom hk lam where
  toFun x := ⟨⁅inrLeviHom hk D, (φ x).1⁆⟩
  map_add' x y := congrArg LeftSpinMod.ofVal (by rw [map_add]; exact lie_add _ _ _)
  map_smul' c x := congrArg LeftSpinMod.ofVal (by rw [map_smul]; exact lie_smul _ _ _)
  map_lie' {A x} := congrArg LeftSpinMod.ofVal <| by
    have hcomm : ⁅inlLeviHom hk A, inrLeviHom hk D⁆ = 0 := inlLeviHom_lie_inrLeviHom hk A D
    have hφ : (φ ⁅A, x⁆).1 = ⁅inlLeviHom hk A, (φ x).1⁆ :=
      congrArg LeftSpinMod.val (φ.map_lie (x := A) (m := x))
    change ⁅inrLeviHom hk D, (φ ⁅A, x⁆).1⁆ =
      ⁅inlLeviHom hk A, ⁅inrLeviHom hk D, (φ x).1⁆⁆
    rw [hφ, leibniz_lie (inrLeviHom hk D) (inlLeviHom hk A),
      ← lie_skew (inrLeviHom hk D) (inlLeviHom hk A), hcomm, neg_zero, zero_lie, zero_add]

private noncomputable def rightHomEnd {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k))
    (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) : Module.End ℂ (SpinLeftHom hk lam) where
  toFun := rightHomAction hk lam D
  map_add' φ ψ := LieModuleHom.ext fun x ↦
    congrArg LeftSpinMod.ofVal (lie_add _ (φ x).1 (ψ x).1)
  map_smul' c φ := LieModuleHom.ext fun x ↦
    congrArg LeftSpinMod.ofVal (lie_smul c _ (φ x).1)

private noncomputable def rightHomRep {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    Matrix (Fin (n - k)) (Fin (n - k)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (SpinLeftHom hk lam) where
  toFun := rightHomEnd hk lam
  map_add' D₁ D₂ := LinearMap.ext fun φ ↦ LieModuleHom.ext fun x ↦ by
    change (⟨⁅inrLeviHom hk (D₁ + D₂), (φ x).1⁆⟩ : SpinCompLeft hk lam) =
      ⟨⁅inrLeviHom hk D₁, (φ x).1⁆⟩ + ⟨⁅inrLeviHom hk D₂, (φ x).1⁆⟩
    apply LeftSpinMod.ext
    rw [map_add, add_lie]
    rfl
  map_smul' c D := LinearMap.ext fun φ ↦ LieModuleHom.ext fun x ↦ by
    change (⟨⁅inrLeviHom hk (c • D), (φ x).1⁆⟩ : SpinCompLeft hk lam) =
      c • ⟨⁅inrLeviHom hk D, (φ x).1⁆⟩
    apply LeftSpinMod.ext
    rw [map_smul, smul_lie]
    rfl
  map_lie' {D₁ D₂} := LinearMap.ext fun φ ↦ LieModuleHom.ext fun x ↦ by
    change (⟨⁅inrLeviHom hk ⁅D₁, D₂⁆, (φ x).1⁆⟩ : SpinCompLeft hk lam) =
      ⟨⁅inrLeviHom hk D₁, ⁅inrLeviHom hk D₂, (φ x).1⁆⁆⟩ -
        ⟨⁅inrLeviHom hk D₂, ⁅inrLeviHom hk D₁, (φ x).1⁆⁆⟩
    apply LeftSpinMod.ext
    rw [LieHom.map_lie, lie_lie]
    rfl

private noncomputable instance instLieRingModuleSpinLeftHom {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    LieRingModule (Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (SpinLeftHom hk lam) :=
  LieRingModule.compLieHom (SpinLeftHom hk lam) (rightHomRep hk lam)

private noncomputable instance instLieModuleSpinLeftHom {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    LieModule ℂ (Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (SpinLeftHom hk lam) :=
  LieModule.compLieHom (SpinLeftHom hk lam) (rightHomRep hk lam)

private theorem spinLeftHom_bracket {n k : ℕ} {hk : k ≤ n} {lam : YoungDiagram.BoxDiagram k (n - k)}
    (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (φ : SpinLeftHom hk lam)
    (x : TauCeti.glIrreducible k (spinRowWeight n k lam)) :
    (⁅D, φ⁆ x).1 = ⁅inrLeviHom hk D, (φ x).1⁆ :=
  congrArg (fun z : SpinCompLeft hk lam ↦ z.1)
    (congrArg (fun ψ : SpinLeftHom hk lam ↦ ψ x)
      (LieRingModule.compLieHom_apply (M := SpinLeftHom hk lam) (f := rightHomRep hk lam) D φ))

private noncomputable instance {n k : ℕ} (hk : k ≤ n) (lam : YoungDiagram.BoxDiagram k (n - k)) :
    FiniteDimensional ℂ (SpinLeftHom hk lam) :=
  Module.Finite.of_injective
    ({ toFun := fun (φ : SpinLeftHom hk lam) ↦ φ.toLinearMap
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      SpinLeftHom hk lam →ₗ[ℂ]
        (TauCeti.glIrreducible k (spinRowWeight n k lam) →ₗ[ℂ] SpinCompLeft hk lam))
    fun _ _ h ↦ LieModuleHom.ext fun x ↦ LinearMap.congr_fun h x

private noncomputable instance instLieRingModuleFinFun {ι N : Type*} [DecidableEq N] [Fintype N]
    {M : Type*} [AddCommGroup M] [LieRingModule (Matrix N N ℂ) M] :
    LieRingModule (Matrix N N ℂ) (ι → M) where
  bracket A f i := ⁅A, f i⁆
  add_lie _ _ _ := funext fun _ ↦ add_lie _ _ _
  lie_add _ _ _ := funext fun _ ↦ lie_add _ _ _
  leibniz_lie _ _ _ := funext fun _ ↦ leibniz_lie _ _ _

private noncomputable instance instLieModuleFinFun {ι N : Type*} [DecidableEq N] [Fintype N]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule (Matrix N N ℂ) M]
    [LieModule ℂ (Matrix N N ℂ) M] :
    LieModule ℂ (Matrix N N ℂ) (ι → M) where
  smul_lie _ _ _ := funext fun _ ↦ smul_lie _ _ _
  lie_smul _ _ _ := funext fun _ ↦ lie_smul _ _ _

private theorem spinLeftHom_sum_apply {n k : ℕ} {hk : k ≤ n}
    {lam : YoungDiagram.BoxDiagram k (n - k)} {ι : Type*} (s : Finset ι)
    (f : ι → SpinLeftHom hk lam) (x : TauCeti.glIrreducible k (spinRowWeight n k lam)) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private theorem spinLeftHom_val_sum {n k : ℕ} {hk : k ≤ n}
    {lam : YoungDiagram.BoxDiagram k (n - k)} {ι : Type*} (s : Finset ι)
    (f : ι → SpinCompLeft hk lam) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact congrArg (· + _) rfl |>.trans (congrArg ((f a).1 + ·) ih)

private theorem spinLeftHom_coe_sum {n k : ℕ} {hk : k ≤ n}
    {lam : YoungDiagram.BoxDiagram k (n - k)}
    (W₂ : LieSubmodule ℂ (Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (SpinLeftHom hk lam))
    {ι : Type*} (s : Finset ι) (f : ι → W₂) :
    ((∑ i ∈ s, f i : W₂) : SpinLeftHom hk lam) = ∑ i ∈ s, (f i : SpinLeftHom hk lam) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, LieSubmodule.coe_add, ih]

private theorem spinLeftHom_smul_val {n k : ℕ} {hk : k ≤ n}
    {lam : YoungDiagram.BoxDiagram k (n - k)} (c : ℂ) (φ : SpinLeftHom hk lam)
    (x : TauCeti.glIrreducible k (spinRowWeight n k lam)) :
    ((c • φ) x).1 = c • (φ x).1 := rfl

private noncomputable def evalLeftW₂ {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k))
    (W₂ : LieSubmodule ℂ (Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (SpinLeftHom hk lam))
    (x : TauCeti.glIrreducible k (spinRowWeight n k lam)) :
    W₂ →ₗ[ℂ] spinComponent hk lam where
  toFun w := (w.1 x).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def evalLeftMod {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k))
    (φ : SpinLeftHom hk lam) :
    TauCeti.glIrreducible k (spinRowWeight n k lam) →ₗ[ℂ] spinComponent hk lam where
  toFun x := (φ x).1
  map_add' x y := congrArg LeftSpinMod.val (map_add φ x y)
  map_smul' c x := congrArg LeftSpinMod.val (map_smul φ c x)

private theorem spinLeftHom_inr_sum_eq {n k : ℕ} {hk : k ≤ n}
    {lam : YoungDiagram.BoxDiagram k (n - k)}
    (W₂ : LieSubmodule ℂ (Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (SpinLeftHom hk lam))
    (b₂ : Basis (Fin (Module.finrank ℂ W₂)) ℂ W₂)
    (D : Matrix (Fin (n - k)) (Fin (n - k)) ℂ)
    (f : Fin (Module.finrank ℂ W₂) → TauCeti.glIrreducible k (spinRowWeight n k lam)) :
    ⁅inrLeviHom hk D, (∑ i, (b₂ i).1 (f i)).1⁆ =
      (∑ j, (b₂ j).1 (∑ i, b₂.repr ⁅D, b₂ i⁆ j • f i)).1 := by
  have stepL : ⁅inrLeviHom hk D, (∑ i, (b₂ i).1 (f i)).1⁆ =
      ∑ i, (⁅D, (b₂ i).1⁆ (f i)).1 := by
    rw [spinLeftHom_val_sum, lie_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (spinLeftHom_bracket D (b₂ i).1 (f i)).symm
  have stepM (i : Fin (Module.finrank ℂ W₂)) :
      (⁅D, (b₂ i).1⁆ (f i)).1 = ∑ j, b₂.repr ⁅D, b₂ i⁆ j • ((b₂ j).1 (f i)).1 := by
    let F := evalLeftW₂ hk lam W₂ (f i)
    have hr := congrArg F (b₂.sum_repr ⁅D, b₂ i⁆).symm
    change (⁅D, (b₂ i).1⁆ (f i)).1 = F (∑ j, b₂.repr ⁅D, b₂ i⁆ j • b₂ j) at hr
    rw [map_sum] at hr
    refine hr.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    exact map_smul F (b₂.repr ⁅D, b₂ i⁆ j) (b₂ j)
  have stepR (j : Fin (Module.finrank ℂ W₂)) :
      ((b₂ j).1 (∑ i, b₂.repr ⁅D, b₂ i⁆ j • f i)).1 =
        ∑ i, b₂.repr ⁅D, b₂ i⁆ j • ((b₂ j).1 (f i)).1 := by
    let G := evalLeftMod hk lam (b₂ j).1
    change G (∑ i, b₂.repr ⁅D, b₂ i⁆ j • f i) = ∑ i, b₂.repr ⁅D, b₂ i⁆ j • G (f i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact map_smul G (b₂.repr ⁅D, b₂ i⁆ j) (f i)
  have hcomm : (∑ i : Fin (Module.finrank ℂ W₂), ∑ j : Fin (Module.finrank ℂ W₂),
        b₂.repr ⁅D, b₂ i⁆ j • ((b₂ j).1 (f i)).1) =
      ∑ j : Fin (Module.finrank ℂ W₂), ∑ i : Fin (Module.finrank ℂ W₂),
        b₂.repr ⁅D, b₂ i⁆ j • ((b₂ j).1 (f i)).1 :=
    Finset.sum_comm
  have stepL2 : (∑ i, (⁅D, (b₂ i).1⁆ (f i)).1) =
      ∑ i, ∑ j, b₂.repr ⁅D, b₂ i⁆ j • ((b₂ j).1 (f i)).1 :=
    Finset.sum_congr rfl fun i _ ↦ stepM i
  have stepR2 : (∑ j, ((b₂ j).1 (∑ i, b₂.repr ⁅D, b₂ i⁆ j • f i)).1) =
      ∑ j, ∑ i, b₂.repr ⁅D, b₂ i⁆ j • ((b₂ j).1 (f i)).1 :=
    Finset.sum_congr rfl fun j _ ↦ stepR j
  exact stepL.trans (stepL2.trans (hcomm.trans (stepR2.symm.trans (spinLeftHom_val_sum _ _).symm)))

private theorem spinCompLeft_surjective {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k))
    (φ₀ : SpinLeftHom hk lam)
    (hφ₀_v : (φ₀ (TauCeti.glIrreducibleGenerator k (spinRowWeight n k lam))).1.1 =
      spinHighestWeightVector hk lam)
    (W₂ : LieSubmodule ℂ (Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (SpinLeftHom hk lam))
    (hφ₀W₂ : φ₀ ∈ W₂)
    (b₂ : Basis (Fin (Module.finrank ℂ W₂)) ℂ W₂)
    (Φ : (Fin (Module.finrank ℂ W₂) → TauCeti.glIrreducible k (spinRowWeight n k lam))
        →ₗ⁅ℂ,Matrix (Fin k) (Fin k) ℂ⁆ SpinCompLeft hk lam)
    (hΦ_def : ∀ f, Φ f = ∑ i, (b₂ i).1 (f i)) :
    Function.Surjective Φ := by
  let g₁ := TauCeti.glIrreducibleGenerator k (spinRowWeight n k lam)
  let φW₂ : W₂ := ⟨φ₀, hφ₀W₂⟩
  let v₀ : SpinCompLeft hk lam :=
    ⟨⟨spinHighestWeightVector hk lam, spinHighestWeightVector_mem_spinComponent hk lam⟩⟩
  have hφ₀_apply : φ₀ g₁ = v₀ := LeftSpinMod.ext (Subtype.ext hφ₀_v)
  let R : LieSubmodule ℂ (leviSubalgebra n k) (spinComponent hk lam) :=
    { toSubmodule := Submodule.map (leftSpinModLinearEquiv hk (spinComponent hk lam)).toLinearMap
        (LinearMap.range Φ.toLinearMap)
      lie_mem := by
        intro X y hy
        obtain ⟨z, ⟨f, rfl⟩, hyz⟩ := hy
        have hy' : y = (Φ f).1 := by
          simpa [leftSpinModLinearEquiv] using hyz.symm
        obtain ⟨⟨A, D⟩, rfl⟩ := (leviEquivProd hk).surjective X
        have hsplit : (leviEquivProd hk).toLieHom (A, D) = inlLeviHom hk A + inrLeviHom hk D := by
          change leviEquivProd hk (A, D) = leviEquivProd hk (A, 0) + leviEquivProd hk (0, D)
          rw [← map_add]; simp
        rw [hsplit, add_lie]
        have hL : ∃ f₁, (Φ f₁).1 = ⁅inlLeviHom hk A, y⁆ :=
          ⟨⁅A, f⁆, by rw [Φ.map_lie, hy']; rfl⟩
        have hR : ∃ f₂, (Φ f₂).1 = ⁅inrLeviHom hk D, y⁆ :=
          ⟨fun j ↦ ∑ i, b₂.repr ⁅D, b₂ i⁆ j • f i, by
            rw [hy', hΦ_def, hΦ_def]
            exact (spinLeftHom_inr_sum_eq W₂ b₂ D f).symm⟩
        obtain ⟨f₁, hf₁⟩ := hL; obtain ⟨f₂, hf₂⟩ := hR
        refine ⟨Φ (f₁ + f₂), ⟨f₁ + f₂, rfl⟩, ?_⟩
        change (Φ (f₁ + f₂)).1 = ⁅inlLeviHom hk A, y⁆ + ⁅inrLeviHom hk D, y⁆
        rw [map_add]
        have hadd : (Φ f₁ + Φ f₂).1 = (Φ f₁).1 + (Φ f₂).1 := rfl
        rw [hadd, hf₁, hf₂] }
  have hvR : (⟨spinHighestWeightVector hk lam,
      spinHighestWeightVector_mem_spinComponent hk lam⟩ : spinComponent hk lam) ∈ R := by
    refine ⟨Φ (fun j ↦ b₂.repr φW₂ j • g₁), ⟨_, rfl⟩, ?_⟩
    change (Φ (fun j ↦ b₂.repr φW₂ j • g₁)).1 = _
    have hrep : (∑ j, b₂.repr φW₂ j • (b₂ j).1) = φ₀ := by
      have hval := congrArg (fun w : W₂ ↦ (w : SpinLeftHom hk lam)) (b₂.sum_repr φW₂)
      rwa [spinLeftHom_coe_sum] at hval
    have h1 : Φ (fun j ↦ b₂.repr φW₂ j • g₁) = v₀ := by
      have hstep : (∑ j, (b₂ j).1 (b₂.repr φW₂ j • g₁)) =
          ∑ j, (b₂.repr φW₂ j • (b₂ j).1) g₁ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact map_smul (b₂ j).1 _ _
      have hsum_eq : (∑ j, (b₂.repr φW₂ j • (b₂ j).1) g₁) =
          (∑ j, b₂.repr φW₂ j • (b₂ j).1) g₁ :=
        (spinLeftHom_sum_apply Finset.univ (fun j ↦ b₂.repr φW₂ j • (b₂ j).1) g₁).symm
      rw [hΦ_def, hstep, hsum_eq, hrep, hφ₀_apply]
    exact congrArg LeftSpinMod.val h1
  have hRtop : R = ⊤ := by
    apply top_unique; intro y _
    have hy : (y : SpinModule hk) ∈
        LieSubmodule.lieSpan ℂ (leviSubalgebra n k) {spinHighestWeightVector hk lam} := by
      rw [← spinComponent_def hk lam]
      exact y.2
    rw [LieSubmodule.mem_lieSpan] at hy
    have hmap : spinHighestWeightVector hk lam ∈ R.map (spinComponent hk lam).incl :=
      ⟨_, hvR, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hy (R.map (spinComponent hk lam).incl)
      (Set.singleton_subset_iff.mpr hmap)
    exact Subtype.ext hzy ▸ hz
  intro x
  have hxR : x.1 ∈ R := by
    rw [hRtop]
    exact LieSubmodule.mem_top x.1
  obtain ⟨z, ⟨f, rfl⟩, hzx⟩ := hxR
  exact ⟨f, LeftSpinMod.ext hzx⟩

private theorem spinComponent_structure {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    (∃ φ₀ : SpinLeftHom hk lam,
      (φ₀ (TauCeti.glIrreducibleGenerator k (spinRowWeight n k lam))).1.1 =
        spinHighestWeightVector hk lam ∧
      TauCeti.IsGlHighestWeightVector (spinColWeight n k lam) φ₀) ∧
    LieModule.IsIrreducible ℂ (Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (SpinLeftHom hk lam) ∧
    Module.finrank ℂ (spinComponent hk lam) =
      Module.finrank ℂ (TauCeti.glIrreducible k (spinRowWeight n k lam)) *
        Module.finrank ℂ (TauCeti.glIrreducible (n - k) (spinColWeight n k lam)) ∧
    Nonempty ((Fin (Module.finrank ℂ (SpinLeftHom hk lam)) →
        TauCeti.glIrreducible k (spinRowWeight n k lam)) ≃ₗ⁅ℂ,Matrix (Fin k) (Fin k) ℂ⁆
      SpinCompLeft hk lam) := by
  have hdom₁ := isGlDominantIntegral_spinRowWeight n k lam
  have hdom₂ := isGlDominantIntegral_spinColWeight n k lam
  let _ := TauCeti.isIrreducible_glIrreducible hdom₁
  let _ := TauCeti.isIrreducible_glIrreducible hdom₂
  let v₀ : SpinCompLeft hk lam :=
    ⟨⟨spinHighestWeightVector hk lam, spinHighestWeightVector_mem_spinComponent hk lam⟩⟩
  have hv₀ : TauCeti.IsGlHighestWeightVector (spinRowWeight n k lam) v₀ := by
    refine TauCeti.isGlHighestWeightVector_iff.mpr ⟨?_, fun r ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩
    · intro h
      exact spinHighestWeightVector_ne_zero hk lam
        (congrArg (fun z : SpinCompLeft hk lam ↦ z.1.1) h)
    · rw [leftSpinMod_bracket]
      exact congrArg LeftSpinMod.ofVal <| Subtype.ext <|
        lie_leviEquivProd_single_left_self_spinHighestWeightVector hk lam r
    · rw [leftSpinMod_bracket]
      exact congrArg LeftSpinMod.ofVal <| Subtype.ext <|
        lie_leviEquivProd_single_left_spinHighestWeightVector_eq_zero_of_lt hk lam hr
  have hc₁ : ∀ x : SpinCompLeft hk lam,
      ⁅(1 : Matrix (Fin k) (Fin k) ℂ), x⁆ =
        ((lam.1.card : ℂ) - (k : ℂ) * ((n - k : ℕ) : ℂ) / 2) • x := fun x ↦ by
    rw [leftSpinMod_bracket]
    exact congrArg LeftSpinMod.ofVal <| Subtype.ext <|
      lie_one_left_mem_exteriorPower hk lam.1.card (spinComponent_le_exteriorPower hk lam x.1.2)
  set W₁ := LieSubmodule.lieSpan ℂ (Matrix (Fin k) (Fin k) ℂ) {v₀}
  let _ := isIrreducible_lieSpan_of_isGlHighestWeightVector hc₁ hv₀
  let vW₁ : W₁ := ⟨v₀, LieSubmodule.mem_lieSpan.mpr fun _ hN ↦ hN (Set.mem_singleton _)⟩
  have hvW₁ : TauCeti.IsGlHighestWeightVector (spinRowWeight n k lam) vW₁ :=
    TauCeti.isGlHighestWeightVector_coe_iff.mp hv₀
  obtain ⟨e₁⟩ := TauCeti.nonempty_lieModuleEquiv_glIrreducible hdom₁ hvW₁
  let g₁ := TauCeti.glIrreducibleGenerator k (spinRowWeight n k lam)
  have hg₁ : TauCeti.IsGlHighestWeightVector (spinRowWeight n k lam) (e₁.symm g₁) :=
    (TauCeti.isGlHighestWeightVector_glIrreducibleGenerator hdom₁).congr e₁.symm
  have hspanW₁ : LieSubmodule.lieSpan ℂ (Matrix (Fin k) (Fin k) ℂ) {vW₁} = ⊤ := by
    let P := LieSubmodule.lieSpan ℂ (Matrix (Fin k) (Fin k) ℂ) {vW₁}
    have _ : Nontrivial P :=
      ⟨⟨0, ⟨vW₁, LieSubmodule.mem_lieSpan.mpr fun _ hN ↦ hN (Set.mem_singleton _)⟩,
        fun h ↦ hvW₁.ne_zero (congrArg Subtype.val h).symm⟩⟩
    exact LieSubmodule.eq_top_of_isIrreducible ℂ (Matrix (Fin k) (Fin k) ℂ) W₁ P
  obtain ⟨a, ha⟩ := TauCeti.exists_eq_smul_of_isGlHighestWeightVector_of_mem_lieSpan hvW₁
    (hspanW₁.symm ▸ LieSubmodule.mem_top (e₁.symm g₁)) hg₁.lie_single_self_eq_smul
  have ha0 : a ≠ 0 := by rintro rfl; exact hg₁.ne_zero (by simp [ha])
  let φ₀ : SpinLeftHom hk lam := a⁻¹ • (W₁.incl.comp (e₁.symm : _ →ₗ⁅ℂ,_⁆ W₁))
  have hφ₀_apply : φ₀ g₁ = v₀ := by
    change a⁻¹ • (e₁.symm g₁ : SpinCompLeft hk lam) = v₀
    have hv_coe : (e₁.symm g₁ : SpinCompLeft hk lam) = a • v₀ := congrArg Subtype.val ha
    rw [hv_coe, inv_smul_smul₀ ha0]
  have hφ₀_hwv : TauCeti.IsGlHighestWeightVector (spinColWeight n k lam) φ₀ := by
    have hspan_g₁ := TauCeti.lieSpan_glIrreducibleGenerator_eq_top (K := ℂ) hdom₁
    have hhom_ext {ψ₁ ψ₂ : SpinLeftHom hk lam} (hg : ψ₁ g₁ = ψ₂ g₁) : ψ₁ = ψ₂ := by
      have hle : (⊤ : LieSubmodule ℂ _ _) ≤ (ψ₁ - ψ₂).ker := by
        rw [← hspan_g₁, LieSubmodule.lieSpan_le, Set.singleton_subset_iff]
        change (ψ₁ - ψ₂) g₁ = 0
        rw [sub_apply, sub_eq_zero, hg]
      ext x
      have hx : (ψ₁ - ψ₂) x = 0 := hle (LieSubmodule.mem_top x)
      rw [sub_apply, sub_eq_zero] at hx
      exact hx
    refine TauCeti.isGlHighestWeightVector_iff.mpr ⟨?_, fun p ↦ ?_, fun p₁ p₂ hp ↦ ?_⟩
    · intro h0; exact hv₀.ne_zero (by rw [← hφ₀_apply, h0]; rfl)
    · apply hhom_ext
      apply LeftSpinMod.ext
      rw [spinLeftHom_bracket, hφ₀_apply]
      change (⟨⁅inrLeviHom hk (Matrix.single p p 1), v₀.1⁆⟩ : SpinCompLeft hk lam).1 =
        ((spinColWeight n k lam p • φ₀) g₁).1
      have hsm : ((spinColWeight n k lam p • φ₀) g₁).1 =
          spinColWeight n k lam p • (φ₀ g₁).1 := rfl
      rw [hsm, hφ₀_apply]
      exact Subtype.ext <| lie_leviEquivProd_single_right_self_spinHighestWeightVector hk lam p
    · apply hhom_ext
      apply LeftSpinMod.ext
      rw [spinLeftHom_bracket, hφ₀_apply]
      have hz : ((0 : SpinLeftHom hk lam) g₁).1 = (0 : spinComponent hk lam) := rfl
      rw [hz]
      exact Subtype.ext <|
        lie_leviEquivProd_single_right_spinHighestWeightVector_eq_zero_of_lt hk lam hp
  have hc₂ : ∀ φ : SpinLeftHom hk lam,
      ⁅(1 : Matrix (Fin (n - k)) (Fin (n - k)) ℂ), φ⁆ =
        (-(lam.1.card : ℂ) + ((n - k : ℕ) : ℂ) * (k : ℂ) / 2) • φ := fun φ ↦
    LieModuleHom.ext fun x ↦ by
      apply LeftSpinMod.ext
      rw [spinLeftHom_bracket]
      exact Subtype.ext <| lie_one_right_mem_exteriorPower hk lam.1.card
        (spinComponent_le_exteriorPower hk lam (φ x).1.2)
  set W₂ := LieSubmodule.lieSpan ℂ (Matrix (Fin (n - k)) (Fin (n - k)) ℂ) {φ₀}
  have hIrrW₂ := isIrreducible_lieSpan_of_isGlHighestWeightVector hc₂ hφ₀_hwv
  let φW₂ : W₂ := ⟨φ₀, LieSubmodule.mem_lieSpan.mpr fun _ hN ↦ hN (Set.mem_singleton _)⟩
  have hφW₂ : TauCeti.IsGlHighestWeightVector (spinColWeight n k lam) φW₂ :=
    TauCeti.isGlHighestWeightVector_coe_iff.mp hφ₀_hwv
  obtain ⟨e₂⟩ :=
    let _ := hIrrW₂; TauCeti.nonempty_lieModuleEquiv_glIrreducible hdom₂ hφW₂
  have hdimW₂ : Module.finrank ℂ W₂ =
      Module.finrank ℂ (TauCeti.glIrreducible (n - k) (spinColWeight n k lam)) :=
    e₂.toLinearEquiv.finrank_eq
  let b₂ := Module.finBasis ℂ W₂
  let Φ : (Fin (Module.finrank ℂ W₂) → TauCeti.glIrreducible k (spinRowWeight n k lam)) →ₗ⁅ℂ,
      Matrix (Fin k) (Fin k) ℂ⁆ SpinCompLeft hk lam :=
    { toFun := fun f ↦ ∑ i, (b₂ i).1 (f i)
      map_add' := fun f g ↦ by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
      map_lie' := fun {A f} ↦ by
        change ∑ i, (b₂ i).1 ⁅A, f i⁆ = ⁅A, ∑ i, (b₂ i).1 (f i)⁆
        simp only [LieModuleHom.map_lie, lie_sum] }
  have hsurj : Function.Surjective Φ :=
    spinCompLeft_surjective hk lam φ₀ (by rw [hφ₀_apply]) W₂ φW₂.2 b₂ Φ (fun _ ↦ rfl)
  have hle_dom : Module.finrank ℂ (SpinCompLeft hk lam) ≤
      Module.finrank ℂ W₂ *
        Module.finrank ℂ (TauCeti.glIrreducible k (spinRowWeight n k lam)) := by
    have hle := LinearMap.finrank_le_finrank_of_surjective (f := Φ.toLinearMap) hsurj
    have hpi : Module.finrank ℂ (Fin (Module.finrank ℂ W₂) →
        TauCeti.glIrreducible k (spinRowWeight n k lam)) =
        Module.finrank ℂ W₂ *
          Module.finrank ℂ (TauCeti.glIrreducible k (spinRowWeight n k lam)) := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    exact hle.trans_eq hpi
  have hiso := LieModule.finrank_isotypicComponent (K := ℂ) (L := Matrix (Fin k) (Fin k) ℂ)
    (M := SpinCompLeft hk lam) (TauCeti.glIrreducible k (spinRowWeight n k lam))
  have hmult : LieModule.isotypicMultiplicity ℂ (Matrix (Fin k) (Fin k) ℂ)
      (SpinCompLeft hk lam) (TauCeti.glIrreducible k (spinRowWeight n k lam)) =
      Module.finrank ℂ (SpinLeftHom hk lam) :=
    LieModule.isotypicMultiplicity_def _ _ _ _
  have hW₂_le : Module.finrank ℂ W₂ ≤ Module.finrank ℂ (SpinLeftHom hk lam) :=
    Submodule.finrank_le W₂.toSubmodule
  have hS₁_pos : 0 < Module.finrank ℂ (TauCeti.glIrreducible k (spinRowWeight n k lam)) :=
    have _ : Nontrivial (TauCeti.glIrreducible k (spinRowWeight n k lam)) :=
      LieModule.nontrivial_of_isIrreducible ℂ (Matrix (Fin k) (Fin k) ℂ)
        (TauCeti.glIrreducible k (spinRowWeight n k lam))
    Module.finrank_pos
  have hiso_le : Module.finrank ℂ (SpinLeftHom hk lam) *
      Module.finrank ℂ (TauCeti.glIrreducible k (spinRowWeight n k lam)) ≤
      Module.finrank ℂ (SpinCompLeft hk lam) := by
    rw [← hmult, ← hiso]
    exact Submodule.finrank_le _
  have hW₂_eq_dim : Module.finrank ℂ W₂ = Module.finrank ℂ (SpinLeftHom hk lam) := by
    have hmul_le : Module.finrank ℂ (SpinLeftHom hk lam) *
        Module.finrank ℂ (TauCeti.glIrreducible k (spinRowWeight n k lam)) ≤
        Module.finrank ℂ W₂ *
          Module.finrank ℂ (TauCeti.glIrreducible k (spinRowWeight n k lam)) :=
      hiso_le.trans hle_dom
    exact le_antisymm hW₂_le (Nat.le_of_mul_le_mul_right hmul_le hS₁_pos)
  have hW₂_top : W₂ = ⊤ :=
    LieSubmodule.toSubmodule_injective (Submodule.eq_top_of_finrank_eq hW₂_eq_dim)
  have hIrrHom : LieModule.IsIrreducible ℂ (Matrix (Fin (n - k)) (Fin (n - k)) ℂ)
      (SpinLeftHom hk lam) := by
    let _ := hIrrW₂
    have _ : Nontrivial W₂ :=
      LieModule.nontrivial_of_isIrreducible ℂ (Matrix (Fin (n - k)) (Fin (n - k)) ℂ) W₂
    have _ : Nontrivial (SpinLeftHom hk lam) :=
      ⟨⟨0, φ₀, fun h ↦ hv₀.ne_zero (by rw [← hφ₀_apply, ← h]; rfl)⟩⟩
    refine LieModule.IsIrreducible.mk fun N hNbot ↦ ?_
    have hNW₂_bot : N.comap W₂.incl ≠ ⊥ := by
      intro hbot
      apply hNbot
      ext x
      have hxW₂ : x ∈ W₂ := hW₂_top ▸ LieSubmodule.mem_top x
      have hmem : (⟨x, hxW₂⟩ : W₂) ∈ N.comap W₂.incl ↔ x ∈ N := Iff.rfl
      rw [hbot, LieSubmodule.mem_bot] at hmem
      have hz : (⟨x, hxW₂⟩ : W₂) = 0 ↔ x = 0 := Subtype.ext_iff
      rw [LieSubmodule.mem_bot]
      exact hmem.symm.trans hz
    have hNW₂_top : N.comap W₂.incl = ⊤ := (hIrrW₂.2 _).resolve_left hNW₂_bot
    ext x
    have hxW₂ : x ∈ W₂ := hW₂_top ▸ LieSubmodule.mem_top x
    have hxmem : (⟨x, hxW₂⟩ : W₂) ∈ N.comap W₂.incl := hNW₂_top ▸ LieSubmodule.mem_top _
    exact ⟨fun _ ↦ LieSubmodule.mem_top x, fun _ ↦ hxmem⟩
  have hdim_eq : Module.finrank ℂ (SpinCompLeft hk lam) =
      Module.finrank ℂ (TauCeti.glIrreducible k (spinRowWeight n k lam)) *
        Module.finrank ℂ (TauCeti.glIrreducible (n - k) (spinColWeight n k lam)) := by
    have hle1 : Module.finrank ℂ (SpinCompLeft hk lam) ≤
        Module.finrank ℂ (TauCeti.glIrreducible k (spinRowWeight n k lam)) *
          Module.finrank ℂ (TauCeti.glIrreducible (n - k) (spinColWeight n k lam)) := by
      rw [hdimW₂, mul_comm] at hle_dom
      exact hle_dom
    have hle2 : Module.finrank ℂ (TauCeti.glIrreducible k (spinRowWeight n k lam)) *
        Module.finrank ℂ (TauCeti.glIrreducible (n - k) (spinColWeight n k lam)) ≤
        Module.finrank ℂ (SpinCompLeft hk lam) := by
      rw [← hW₂_eq_dim, hdimW₂, mul_comm] at hiso_le
      exact hiso_le
    exact le_antisymm hle1 hle2
  have hfin_dom : Module.finrank ℂ
      (Fin (Module.finrank ℂ W₂) → TauCeti.glIrreducible k (spinRowWeight n k lam)) =
      Module.finrank ℂ (SpinCompLeft hk lam) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hdimW₂, hdim_eq, mul_comm]
  have hΦ_bij : Function.Bijective Φ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_dom).mpr hsurj, hsurj⟩
  let eIdx : (Fin (Module.finrank ℂ (SpinLeftHom hk lam)) →
      TauCeti.glIrreducible k (spinRowWeight n k lam)) ≃ₗ⁅ℂ,Matrix (Fin k) (Fin k) ℂ⁆
      (Fin (Module.finrank ℂ W₂) → TauCeti.glIrreducible k (spinRowWeight n k lam)) :=
    { toFun := fun f i ↦ f (finCongr hW₂_eq_dim i)
      invFun := fun g j ↦ g (finCongr hW₂_eq_dim.symm j)
      left_inv := fun f ↦ funext fun j ↦ by simp
      right_inv := fun g ↦ funext fun i ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl }
  let Φ' : (Fin (Module.finrank ℂ (SpinLeftHom hk lam)) →
      TauCeti.glIrreducible k (spinRowWeight n k lam)) ≃ₗ⁅ℂ,Matrix (Fin k) (Fin k) ℂ⁆
      SpinCompLeft hk lam :=
    eIdx.trans (TauCeti.LieModuleEquiv.ofBijective Φ hΦ_bij)
  refine ⟨⟨φ₀, by rw [hφ₀_apply], hφ₀_hwv⟩, hIrrHom, ?_, ⟨Φ'⟩⟩
  rwa [(leftSpinModLinearEquiv hk (spinComponent hk lam)).finrank_eq] at hdim_eq

/-- Each cyclic component `spinComponent hk lam` is an irreducible `𝔨`-module. -/
theorem isIrreducible_spinComponent {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    LieModule.IsIrreducible ℂ (leviSubalgebra n k) (spinComponent hk lam) := by
  obtain ⟨_, hIrrHom, _, ⟨Φ⟩⟩ := spinComponent_structure hk lam
  have hdom₁ := isGlDominantIntegral_spinRowWeight n k lam
  let _ := TauCeti.isIrreducible_glIrreducible hdom₁
  let _ := hIrrHom
  have hne : Nontrivial (spinComponent hk lam) :=
    ⟨⟨0, ⟨spinHighestWeightVector hk lam, spinHighestWeightVector_mem_spinComponent hk lam⟩,
      fun h ↦ spinHighestWeightVector_ne_zero hk lam (congrArg Subtype.val h).symm⟩⟩
  refine LieModule.IsIrreducible.mk fun N hNbot ↦ ?_
  let NL : LieSubmodule ℂ (Matrix (Fin k) (Fin k) ℂ) (SpinCompLeft hk lam) :=
    { carrier := {x | x.1 ∈ N}
      add_mem' := fun hx hy ↦ N.add_mem hx hy
      zero_mem' := N.zero_mem
      smul_mem' := fun c _ hx ↦ N.smul_mem c hx
      lie_mem := fun {A x} hx ↦ by rw [leftSpinMod_bracket]; exact N.lie_mem hx }
  have hc₁ : ∀ x : SpinCompLeft hk lam,
      ⁅(1 : Matrix (Fin k) (Fin k) ℂ), x⁆ =
        ((lam.1.card : ℂ) - (k : ℂ) * ((n - k : ℕ) : ℂ) / 2) • x := fun x ↦ by
    rw [leftSpinMod_bracket]
    exact congrArg LeftSpinMod.ofVal <| Subtype.ext <|
      lie_one_left_mem_exteriorPower hk lam.1.card
        (spinComponent_le_exteriorPower hk lam x.1.2)
  let _ : ComplementedLattice
      (LieSubmodule ℂ (Matrix (Fin k) (Fin k) ℂ) (SpinCompLeft hk lam)) :=
    TauCeti.complementedLattice_lieSubmodule_gl_of_forall_one_lie_eq_smul ℂ (Fin k) _ hc₁
  obtain ⟨QL, hCompl⟩ := exists_isCompl NL
  have hInt2 : DirectSum.IsInternal (fun b : Bool ↦ (if b then QL else NL).toSubmodule) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨?_, ?_⟩
    · rw [iSupIndep_pair Bool.false_ne_true (fun b ↦ Bool.dichotomy b)]
      simpa using hCompl.disjoint.mono_left le_rfl
    · rw [iSup_bool_eq, ← LieSubmodule.sup_toSubmodule]
      change (QL ⊔ NL).toSubmodule = ⊤
      rw [sup_comm, hCompl.sup_eq_top, LieSubmodule.top_toSubmodule]
  let πN : SpinCompLeft hk lam →ₗ⁅ℂ,Matrix (Fin k) (Fin k) ℂ⁆ SpinCompLeft hk lam :=
    hInt2.lieModuleProjection false
  have hNL_ne : NL.toSubmodule ≠ ⊥ := by
    intro hbot
    apply hNbot
    have hNL_bot : NL = ⊥ := LieSubmodule.toSubmodule_injective hbot
    obtain ⟨y, hyN, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h ↦ hNbot (LieSubmodule.toSubmodule_injective h))
    have hyNL : (⟨y⟩ : SpinCompLeft hk lam) ∈ NL := hyN
    rw [hNL_bot, LieSubmodule.mem_bot] at hyNL
    exact absurd (congrArg LeftSpinMod.val hyNL) hy0
  have hπN_ne : πN ≠ 0 := by
    obtain ⟨y, hyN, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNL_ne
    intro h0
    have hy : πN y = y := hInt2.lieModuleProjection_apply_of_mem false hyN
    rw [h0, zero_apply] at hy
    exact hy0 hy.symm
  let K : LieSubmodule ℂ (Matrix (Fin (n - k)) (Fin (n - k)) ℂ) (SpinLeftHom hk lam) :=
    { carrier := {φ | ∀ x, (φ x).1 ∈ N}
      add_mem' := fun hφ hψ x ↦ N.add_mem (hφ x) (hψ x)
      zero_mem' := fun _ ↦ N.zero_mem
      smul_mem' := fun c _ hφ x ↦ N.smul_mem c (hφ x)
      lie_mem := fun {D φ} hφ x ↦ N.lie_mem (hφ x) }
  let ι_fn (i : Fin (Module.finrank ℂ (SpinLeftHom hk lam))) :
      TauCeti.glIrreducible k (spinRowWeight n k lam) →ₗ⁅ℂ,Matrix (Fin k) (Fin k) ℂ⁆
        (Fin (Module.finrank ℂ (SpinLeftHom hk lam)) →
          TauCeti.glIrreducible k (spinRowWeight n k lam)) :=
    { toFun := fun x j ↦ if j = i then x else 0
      map_add' := fun a b ↦ funext fun j ↦ by
        change (if j = i then a + b else 0) = (if j = i then a else 0) + (if j = i then b else 0)
        split_ifs <;> simp
      map_smul' := fun c a ↦ funext fun j ↦ by
        change (if j = i then c • a else 0) = c • (if j = i then a else 0)
        split_ifs <;> simp
      map_lie' := fun {A a} ↦ funext fun j ↦ by
        change (if j = i then ⁅A, a⁆ else 0) = ⁅A, if j = i then a else 0⁆
        split_ifs <;> simp }
  have hKne : K ≠ ⊥ := by
    intro hKbot
    apply hπN_ne
    ext x
    obtain ⟨f, rfl⟩ := Φ.surjective x
    have hfsum : f = ∑ i, ι_fn i (f i) := by
      ext j
      rw [Finset.sum_apply]
      change f j = ∑ i, (if j = i then f i else 0)
      simp
    have hmap : Φ f = ∑ i, Φ (ι_fn i (f i)) := by
      conv_lhs => rw [hfsum]
      exact map_sum Φ _ Finset.univ
    rw [hmap, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let ψ_i : SpinLeftHom hk lam := πN.comp (Φ.toLieModuleHom.comp (ι_fn i))
    have hψK : ψ_i ∈ K := fun z ↦ by
      have hrange : ψ_i z ∈ πN.range := ⟨_, rfl⟩
      rwa [hInt2.lieModuleProjection_range false] at hrange
    rw [hKbot, LieSubmodule.mem_bot] at hψK
    exact congrArg (fun g : SpinLeftHom hk lam ↦ g (f i)) hψK
  have hKtop : K = ⊤ := (hIrrHom.2 K).resolve_left hKne
  apply top_unique; intro y _
  obtain ⟨f, hf⟩ := Φ.surjective ⟨y⟩
  have hfsum : f = ∑ i, ι_fn i (f i) := by
    ext j
    rw [Finset.sum_apply]
    change f j = ∑ i, (if j = i then f i else 0)
    simp
  have hy : (⟨y⟩ : SpinCompLeft hk lam) = ∑ i, Φ (ι_fn i (f i)) := by
    rw [← hf]
    conv_lhs => rw [hfsum]
    exact map_sum Φ _ Finset.univ
  have hy_val (s : Finset (Fin (Module.finrank ℂ (SpinLeftHom hk lam))))
      (g : Fin (Module.finrank ℂ (SpinLeftHom hk lam)) → SpinCompLeft hk lam) :
      (∑ i ∈ s, g i).1 = ∑ i ∈ s, (g i).1 := by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg ((g a).1 + ·) ih
  have hy' : y = ∑ i, (Φ (ι_fn i (f i))).1 :=
    (congrArg LeftSpinMod.val hy).trans (hy_val Finset.univ fun i ↦ Φ (ι_fn i (f i)))
  rw [hy']
  refine N.sum_mem fun i _ ↦ ?_
  have hmem : Φ.toLieModuleHom.comp (ι_fn i) ∈ K := hKtop.symm ▸ LieSubmodule.mem_top _
  exact hmem (f i)

/-- Distinct shapes in `BoxDiagram k (n - k)` yield non-isomorphic `𝔨`-submodules of `S`. -/
theorem isEmpty_spinComponent_equiv_of_ne {n k : ℕ} (hk : k ≤ n)
    {lam mu : YoungDiagram.BoxDiagram k (n - k)} (h : lam ≠ mu) :
    IsEmpty (spinComponent hk lam ≃ₗ⁅ℂ,leviSubalgebra n k⁆ spinComponent hk mu) := by
  refine ⟨fun e ↦ h ?_⟩
  obtain ⟨⟨φ₀, hφ₀_v, _⟩, _, _, _⟩ := spinComponent_structure hk lam
  obtain ⟨_, _, _, ⟨Φ_mu⟩⟩ := spinComponent_structure hk mu
  have hdom_lam := isGlDominantIntegral_spinRowWeight n k lam
  have hdom_mu := isGlDominantIntegral_spinRowWeight n k mu
  let _ := TauCeti.isIrreducible_glIrreducible hdom_lam
  let _ := TauCeti.isIrreducible_glIrreducible hdom_mu
  let eL : SpinCompLeft hk lam →ₗ⁅ℂ,Matrix (Fin k) (Fin k) ℂ⁆ SpinCompLeft hk mu :=
    { toFun := fun x ↦ ⟨e x.1⟩
      map_add' := fun x y ↦ congrArg LeftSpinMod.ofVal (map_add e x.1 y.1)
      map_smul' := fun c x ↦ congrArg LeftSpinMod.ofVal (map_smul e c x.1)
      map_lie' := fun {A x} ↦ by
        rw [leftSpinMod_bracket, leftSpinMod_bracket]
        exact congrArg LeftSpinMod.ofVal (e.map_lie (inlLeviHom hk A) x.1) }
  let ψ := Φ_mu.symm.toLieModuleHom.comp (eL.comp φ₀)
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hg := congrArg
      (fun f ↦ Φ_mu (f (TauCeti.glIrreducibleGenerator k (spinRowWeight n k lam)))) h0
    simp only [ψ, LieModuleHom.comp_apply, LieModuleEquiv.coe_toLieModuleHom,
      LieModuleEquiv.apply_symm_apply, zero_apply, map_zero] at hg
    have hv : e ⟨spinHighestWeightVector hk lam, spinHighestWeightVector_mem_spinComponent hk lam⟩ =
        0 := by
      have hv' := congrArg LeftSpinMod.val hg
      have heL : ∀ z : SpinCompLeft hk lam, (eL z).1 = e z.1 := fun _ ↦ rfl
      have hphi : (φ₀ (TauCeti.glIrreducibleGenerator k (spinRowWeight n k lam))).1 =
          ⟨spinHighestWeightVector hk lam, spinHighestWeightVector_mem_spinComponent hk lam⟩ :=
        Subtype.ext hφ₀_v
      rw [heL, hphi] at hv'
      exact hv'
    exact spinHighestWeightVector_ne_zero hk lam
      (congrArg Subtype.val (e.injective (hv.trans (map_zero e).symm)))
  have hex : ∃ i, (fun x ↦ ψ x i) ≠ 0 := by
    by_contra! hall
    exact hψ_ne (LieModuleHom.ext fun x ↦ funext fun i ↦ congrFun (hall i) x)
  obtain ⟨i, hi⟩ := hex
  let π_i : (Fin (Module.finrank ℂ (SpinLeftHom hk mu)) →
      TauCeti.glIrreducible k (spinRowWeight n k mu)) →ₗ⁅ℂ,Matrix (Fin k) (Fin k) ℂ⁆
      TauCeti.glIrreducible k (spinRowWeight n k mu) :=
    { toFun := fun f ↦ f i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  have hhom_ne : π_i.comp ψ ≠ 0 := fun h0 ↦ hi (funext fun x ↦ congrArg (fun f ↦ f x) h0)
  have hequiv := TauCeti.LieModule.nonempty_lieModuleEquiv_of_ne_zero hhom_ne
  have hw_eq := (TauCeti.nonempty_lieModuleEquiv_glIrreducible_iff hdom_lam hdom_mu).mp hequiv
  apply Subtype.ext; apply YoungDiagram.rowLen_injective; funext r
  by_cases hr : r < k
  · have hr' := congrFun hw_eq ⟨r, hr⟩
    simp only [spinRowWeight_apply, sub_left_inj, Nat.cast_inj] at hr'
    exact hr'
  · have h1 : lam.1.rowLen r = 0 :=
      lam.1.rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans (not_lt.mp hr))
    have h2 : mu.1.rowLen r = 0 :=
      mu.1.rowLen_eq_zero_of_colLen_le (mu.colLen_zero_le.trans (not_lt.mp hr))
    rw [h1, h2]

/-- Dimension of `spinComponent hk lam`:
`dim_ℂ E_λ = |SSYT_k(λ)| · |SSYT_{n - k}(λᵀ)|`. -/
@[simp] theorem finrank_spinComponent {n k : ℕ} (hk : k ≤ n)
    (lam : YoungDiagram.BoxDiagram k (n - k)) :
    Module.finrank ℂ (spinComponent hk lam) =
      Nat.card (TauCeti.BoundedSSYT k lam.1) *
        Nat.card (TauCeti.BoundedSSYT (n - k) lam.1.transpose) := by
  obtain ⟨_, _, hdim, _⟩ := spinComponent_structure hk lam
  rw [hdim, finrank_glIrreducible_spinRowWeight, finrank_glIrreducible_spinColWeight]

end Papers.arxiv_2411_11663
