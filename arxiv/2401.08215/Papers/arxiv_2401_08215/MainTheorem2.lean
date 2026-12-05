module

/- Source paper attribution (adapted work):
   Adapted from: Hongsheng Hu, "On exterior powers of reflection representations, II",
   arXiv:2401.08215, https://arxiv.org/abs/2401.08215 (also published in Canadian Journal of
   Mathematics, 2025, DOI: https://doi.org/10.4153/s0008414x25000215).
   Copyright (c) 2025 Hongsheng Hu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RepresentationTheory.Irreducible
public import Papers.arxiv_2401_08215.ConcreteModels
public import Papers.arxiv_2401_08215.DigraphCoincidence
public import Papers.arxiv_2401_08215.ExteriorPowers
public import Papers.arxiv_2401_08215.MainTheorem1
public import Papers.arxiv_2401_08215.Preliminaries
public import Papers.arxiv_2401_08215.WalkWeights

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Reconstruction of Reflection Representations, Theorem 1.3, Corollary 1.5, and Applications

This module formalizes Section 5.5, Theorem 1.3,
Corollary 1.5, and the Section 1.2 affine Weyl group `\widetilde{A}_n` exterior-power family
application of Hongsheng Hu, "On exterior powers of reflection representations, II"
(`arXiv:2401.08215`):

1. **Equivariance on basis generators (Proposition 5.13)**:
   `Papers.arxiv_2401_08215.reconstructedLinearEquiv_comm_mem` proves that
   `reconstructedLinearEquiv` commutes with every generator `h ∈ I` on every basis vector `α_i`
   (`i ∈ I`).
2. **Coordinate-ratio identity (Lemma 5.15)**:
   `Papers.arxiv_2401_08215.isoRatioCoeff_mul_repr_eq` proves `ζ_{j, f} a_j = ζ_{h, f} b_j` for
   `h ∉ I`, `j ∈ I` with `a_j ≠ 0`, and any `(d - 1)`-tuple `f` in `I \ {j}`.
3. **Equivariance on remaining generators (Proposition 5.14)**:
   `Papers.arxiv_2401_08215.reconstructedLinearEquiv_comm_notMem` proves Equation
   `\eqref{eq-W-map-2}` and deduces commutation with `ρ₁ h` for all `h ∈ S \ I`.
4. **Full representation equivalence and Theorem 1.3**:
   `Papers.arxiv_2401_08215.reconstructedEquiv : ρ₁.Equiv ρ₂` (for
   `2 ≤ d ≤ Module.finrank F V₁ - 1`) and `Papers.arxiv_2401_08215.mainTheorem2` (for
   `1 ≤ dᵢ ≤ Module.finrank F Vᵢ - 1`, over an arbitrary field `F`).
5. **Corollary 1.5 and Section 1.2 application**:
   over a characteristic-zero field `F`,
   `Papers.arxiv_2401_08215.exteriorPower_family_isIrreducible_and_equiv_iff` and
   `Papers.arxiv_2401_08215.corollary1_5` combine Theorems 1.2 and 1.3;
   `Papers.arxiv_2401_08215.affineAnExtRep_isIrreducible_and_pairwise_noniso` instantiates
   Corollary 1.5 on the affine Weyl group `\widetilde{A}_n` family
   `{⋀^d V_x | 1 ≤ d ≤ n, x ∈ Fˣ \ {1}} ∪ {⋀^d (V_1 / U) | 1 ≤ d ≤ n - 1}`;
   `Papers.arxiv_2401_08215.uncountable_affineAnExtParam_complex` and
   `Papers.arxiv_2401_08215.affineAnExtRep_uncountable_simple_complex` specialize to `ℂ`
   to give uncountably many simple `AffineAnGroup n`-modules; and
   `Papers.arxiv_2401_08215.affineAn_rank2_nonvacuity` provides an explicit intended-domain
   non-vacuity witness at `n = 2`, `d = 2` over `ℚ`.

## Main declarations

- `Papers.arxiv_2401_08215.reconstructedLinearEquiv_comm_mem`
- `Papers.arxiv_2401_08215.isoRatioCoeff_mul_repr_eq`
- `Papers.arxiv_2401_08215.reconstructedLinearEquiv_comm_notMem`
- `Papers.arxiv_2401_08215.reconstructedEquiv`
- `Papers.arxiv_2401_08215.mainTheorem2`
- `Papers.arxiv_2401_08215.exteriorPower_family_isIrreducible_and_equiv_iff`
- `Papers.arxiv_2401_08215.corollary1_5`
- `Papers.arxiv_2401_08215.AffineAnExtParam`, `Papers.arxiv_2401_08215.affineAnExtCarrier`,
  `Papers.arxiv_2401_08215.affineAnExtRep`,
  `Papers.arxiv_2401_08215.affineAnExtRep_isIrreducible_and_pairwise_noniso`,
  `Papers.arxiv_2401_08215.uncountable_affineAnExtParam_complex`,
  `Papers.arxiv_2401_08215.affineAnExtRep_uncountable_simple_complex`
- `Papers.arxiv_2401_08215.affineAn_rank2_nonvacuity`

## Source correspondence

- `ext-powers-II.tex`:
  - `\label{prop-W-map-1}`: `Papers.arxiv_2401_08215.reconstructedLinearEquiv_comm_mem`.
  - `\label{lem-W-map}`: `Papers.arxiv_2401_08215.isoRatioCoeff_mul_repr_eq`.
  - `\label{prop-W-map-2}` and `\eqref{eq-W-map-2}`:
    `Papers.arxiv_2401_08215.reconstructedLinearEquiv_comm_notMem`.
  - `\label{thm-main2}`: `Papers.arxiv_2401_08215.mainTheorem2`.
  - Section 1.1, Corollary after `\label{thm-main2}` (lines 157–162):
    `Papers.arxiv_2401_08215.exteriorPower_family_isIrreducible_and_equiv_iff`,
    `Papers.arxiv_2401_08215.corollary1_5`.
  - Section 1.2 (lines 190–191): `Papers.arxiv_2401_08215.AffineAnExtParam`,
    `Papers.arxiv_2401_08215.affineAnExtRep`,
    `Papers.arxiv_2401_08215.affineAnExtRep_isIrreducible_and_pairwise_noniso`,
    `Papers.arxiv_2401_08215.uncountable_affineAnExtParam_complex`,
    `Papers.arxiv_2401_08215.affineAnExtRep_uncountable_simple_complex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08215

section PrivateHelpers

private lemma cons_injective_fin {α : Type*} {m : ℕ} {x : α} {f : Fin m → α}
    (hf : Function.Injective f) (hxf : ∀ k, f k ≠ x) :
    Function.Injective (Fin.cons x f : Fin (m + 1) → α) := by
  intro a b
  refine Fin.cases ?_ (fun k₁ ↦ ?_) a <;> refine Fin.cases ?_ (fun k₂ ↦ ?_) b <;> intro h <;>
    simp only [Fin.cons_zero, Fin.cons_succ] at h
  · rfl
  · exact absurd h.symm (hxf k₂)
  · exact absurd h (hxf k₁)
  · exact congrArg Fin.succ (hf h)

private lemma linearIndependent_cons_of_basis_fin {F V S : Type*} [Field F] [AddCommGroup V]
    [Module F V] {α : S → V} {I : Finset S}
    (hind : LinearIndependent F fun i : I ↦ α i.1)
    {m : ℕ} {u : I} {f : Fin m → I} (hf : Function.Injective f) (hfu : ∀ k, f k ≠ u) :
    LinearIndependent F (α ∘ Fin.cons u.1 (Subtype.val ∘ f)) := by
  have hcomp : (α ∘ Fin.cons u.1 (Subtype.val ∘ f)) =
      (fun i : I ↦ α i.1) ∘ (Fin.cons u f : Fin (m + 1) → I) := by
    ext r; refine Fin.cases rfl (fun _ ↦ rfl) r
  rw [hcomp]
  exact hind.comp _ (cons_injective_fin hf hfu)

private lemma linearIndependent_cons_of_repr_ne_zero {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Finite ι] (b : Module.Basis ι F V) {v : V} {j : ι}
    (hj : b.repr v j ≠ 0) {m : ℕ} {f : Fin m → ι}
    (hf : Function.Injective f) (hfj : ∀ k, f k ≠ j) :
    LinearIndependent F (Fin.cons v (b ∘ f) : Fin (m + 1) → V) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ x : ι,
      (b.coord x) (∑ r : Fin (m + 1), g r • (Fin.cons v (b ∘ f) : Fin (m + 1) → V) r) = 0 := by
    intro x; rw [hg, map_zero]
  have h0 : g 0 = 0 := by
    have hxj := hcoord j
    rw [Fin.sum_univ_succ, map_add, map_smul, map_sum, Fin.cons_zero, smul_eq_mul,
      Module.Basis.coord_apply] at hxj
    have htail : ∑ k : Fin m,
        (b.coord j) (g k.succ • (Fin.cons v (b ∘ f) : Fin (m + 1) → V) k.succ) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [Fin.cons_succ, Function.comp_apply, map_smul, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne (hfj k).symm, smul_zero]
    rw [htail, add_zero] at hxj
    exact (mul_eq_zero.mp hxj).resolve_right hj
  refine fun r ↦ Fin.cases h0 (fun k ↦ ?_) r
  have hxk := hcoord (f k)
  rw [Fin.sum_univ_succ, Fin.cons_zero, h0, zero_smul, zero_add, map_sum,
    Finset.sum_eq_single k (fun k' _ hk' ↦ by
      rw [Fin.cons_succ, Function.comp_apply, map_smul, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne (fun h ↦ hk' (hf h.symm)), smul_zero])
    (fun hk ↦ absurd (Finset.mem_univ k) hk),
    Fin.cons_succ, Function.comp_apply, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hxk
  exact hxk

private lemma linearIndependent_cons_cons_of_repr_ne_zero {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Finite ι] (b : Module.Basis ι F V) {v : V} {i j : ι}
    (hij : i ≠ j) (hj : b.repr v j ≠ 0) {m : ℕ} {f : Fin m → ι}
    (hf : Function.Injective f) (hfi : ∀ k, f k ≠ i) (hfj : ∀ k, f k ≠ j) :
    LinearIndependent F (Fin.cons v (Fin.cons (b i) (b ∘ f)) : Fin (m + 2) → V) := by
  have hf' : Function.Injective (Fin.cons i f : Fin (m + 1) → ι) := cons_injective_fin hf hfi
  have hf'j : ∀ r : Fin (m + 1), (Fin.cons i f : Fin (m + 1) → ι) r ≠ j :=
    fun r ↦ Fin.cases hij hfj r
  have hcomp : (Fin.cons v (Fin.cons (b i) (b ∘ f)) : Fin (m + 2) → V) =
      Fin.cons v (b ∘ Fin.cons i f) := by
    ext r; refine Fin.cases rfl (fun r₁ ↦ Fin.cases rfl (fun _ ↦ rfl) r₁) r
  rw [hcomp]
  exact linearIndependent_cons_of_repr_ne_zero b hj hf' hf'j

private lemma linearIndependent_cons_h_swap_of_repr_ne_zero {F V S : Type*} [Field F]
    [AddCommGroup V] [Module F V] {α : S → V} {I : Finset S}
    (hind : LinearIndependent F fun l : I ↦ α l.1)
    (hspan : Submodule.span F (Set.range fun l : I ↦ α l.1) = ⊤)
    {h : S} {i j : I} (hij : i ≠ j)
    (haj : (basisOfWeaklyConnectedSubset hind hspan).repr (α h) j ≠ 0)
    {d' : ℕ} {f : Fin d' → I} (hf : Function.Injective f)
    (hfi : ∀ k, f k ≠ i) (hfj : ∀ k, f k ≠ j) :
    LinearIndependent F (α ∘ Fin.cons i.1 (Fin.cons h (Subtype.val ∘ f))) := by
  let b₁ := basisOfWeaklyConnectedSubset hind hspan
  have hli := linearIndependent_cons_cons_of_repr_ne_zero b₁ hij haj hf hfi hfj
  let τ : Equiv.Perm (Fin (d' + 2)) := Equiv.swap 0 (Fin.succ 0)
  have hcomp : (α ∘ Fin.cons i.1 (Fin.cons h (Subtype.val ∘ f))) =
      (Fin.cons (α h) (Fin.cons (b₁ i) (b₁ ∘ f)) : Fin (d' + 2) → V) ∘ τ := by
    ext r; refine Fin.cases (by simp [τ, b₁]) (fun r₁ ↦ Fin.cases (by simp [τ]) (fun k ↦ ?_) r₁) r
    have hfix : τ k.succ.succ = k.succ.succ :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun heq ↦ Fin.succ_ne_zero k (Fin.succ_injective _ heq))
    change α (f k).1 =
      (Fin.cons (α h) (Fin.cons (b₁ i) (b₁ ∘ f)) : Fin (d' + 2) → V) (τ k.succ.succ)
    rw [hfix]; simp [b₁]
  rw [hcomp]; exact hli.comp τ τ.injective

private lemma ιMulti_cons_sum {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {m : ℕ} {κ : Type*} (s : Finset κ) (c : κ → F) (u : κ → V) (g : Fin m → V) :
    exteriorPower.ιMulti F (m + 1) (Fin.cons (∑ l ∈ s, c l • u l) g) =
      ∑ l ∈ s, c l • exteriorPower.ιMulti F (m + 1) (Fin.cons (u l) g) := by
  have hcons : ∀ x : V, (Fin.cons x g : Fin (m + 1) → V) =
      Function.update (Fin.cons 0 g) 0 x := fun x ↦ by
    ext r; refine Fin.cases ?_ (fun k ↦ ?_) r <;> simp
  rw [hcons]
  have hsum : exteriorPower.ιMulti F (m + 1)
      (Function.update (Fin.cons 0 g) 0 (∑ l ∈ s, c l • u l)) =
      ∑ l ∈ s, exteriorPower.ιMulti F (m + 1) (Function.update (Fin.cons 0 g) 0 (c l • u l)) :=
    map_sum ((exteriorPower.ιMulti F (m + 1)).toMultilinearMap.toLinearMap (Fin.cons 0 g) 0)
      (fun l ↦ c l • u l) s
  rw [hsum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [AlternatingMap.map_update_smul, ← hcons]

private noncomputable def powersetCardOrderEquivFin {ι : Type*} [LinearOrder ι] {d : ℕ}
    (K : Set.powersetCard ι d) : Fin d ≃ K.val :=
  let emb : Fin d ↪o ι := Set.powersetCard.ofFinEmbEquiv.symm K
  let f : Fin d → K.val := fun k ↦
    ⟨emb k, (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem K (emb k)).mp ⟨k, rfl⟩⟩
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h ↦ emb.injective (congrArg Subtype.val h),
     by rw [Fintype.card_fin, Fintype.card_coe, K.prop]⟩

private lemma ιMulti_eq_sign_smul_ιMulti_family_fin {F V ι : Type*} [Field F]
    [AddCommGroup V] [Module F V] [LinearOrder ι] {d : ℕ}
    (v : ι → V) (K : Set.powersetCard ι d) (eK : Fin d ≃ K.val) :
    ∃ u : ℤˣ, exteriorPower.ιMulti F d (fun k : Fin d ↦ v (eK k).1) =
        u • exteriorPower.ιMulti_family F d v K := by
  let eOrd : Fin d ≃ K.val := powersetCardOrderEquivFin K
  let σ : Equiv.Perm (Fin d) := eK.trans eOrd.symm
  have hcomp : (fun k : Fin d ↦ v (eK k).1) =
      (fun k : Fin d ↦ v (Set.powersetCard.ofFinEmbEquiv.symm K k)) ∘ σ := by
    ext k; change v (eK k).1 = v (eOrd (eOrd.symm (eK k))).1; rw [Equiv.apply_symm_apply]
  exact ⟨Equiv.Perm.sign σ, by rw [hcomp, AlternatingMap.map_perm]; rfl⟩

private lemma ιMulti_cons_eq_zero_of_mem_image {F V S : Type*} [Field F] [AddCommGroup V]
    [Module F V] [DecidableEq S] {I : Finset S} {d' : ℕ} (f : Fin d' → I) (γ : S → V) {l : I}
    (hl : l ∈ Finset.univ.image f) :
    exteriorPower.ιMulti F (d' + 1) (Fin.cons (γ l.1) (γ ∘ Subtype.val ∘ f)) = 0 := by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hl
  exact (exteriorPower.ιMulti F (d' + 1)).map_eq_zero_of_eq _ (i := 0) (j := k.succ)
    (by simp) (Fin.succ_ne_zero k).symm

private lemma inter_subgrp_eq_top {F W V₁ V₂ : Type*} [Field F] [Group W]
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
    {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ₁ : Representation F W V₁} {ρ₂ : Representation F W V₂} (f : V₁ ≃ₗ[F] V₂)
    (hcomm_gen : ∀ s ∈ S, f.toLinearMap.comp (ρ₁ s) = (ρ₂ s).comp f.toLinearMap) (w : W) :
    f.toLinearMap.comp (ρ₁ w) = (ρ₂ w).comp f.toLinearMap := by
  let H : Subgroup W :=
    { carrier := {g : W | f.toLinearMap.comp (ρ₁ g) = (ρ₂ g).comp f.toLinearMap}
      one_mem' := by ext; simp
      mul_mem' := fun {a b} ha hb ↦ by
        change f.toLinearMap.comp (ρ₁ (a * b)) = (ρ₂ (a * b)).comp f.toLinearMap
        rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]
      inv_mem' := fun {g} hg ↦ by
        ext v
        have hv := LinearMap.congr_fun hg (ρ₁ g⁻¹ v)
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at hv ⊢
        have h1 : ρ₁ g (ρ₁ g⁻¹ v) = v := by
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
        rw [h1] at hv
        have h2 := congrArg (ρ₂ g⁻¹) hv
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h2
        exact h2.symm }
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← hS_gen, Subgroup.closure_le]
    intro s hs; exact hcomm_gen s hs
  have hw : w ∈ H := by rw [htop]; trivial
  exact hw

private lemma linearEquiv_comp_eq_of_apply_alpha {F V₁ V₂ S : Type*} [Field F]
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂] {α : S → V₁} {I : Finset S}
    (hind : LinearIndependent F fun i : I ↦ α i.1)
    (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤)
    (f : V₁ ≃ₗ[F] V₂) (T₁ : V₁ →ₗ[F] V₁) (T₂ : V₂ →ₗ[F] V₂)
    (h : ∀ i : I, f (T₁ (α i.1)) = T₂ (f (α i.1))) :
    f.toLinearMap.comp T₁ = T₂.comp f.toLinearMap :=
  (basisOfWeaklyConnectedSubset hind hspan).ext fun i ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      basisOfWeaklyConnectedSubset_apply]; exact h i

private lemma repr_ne_zero_iff_linearIndependent_replace {F V S : Type*} [Field F]
    [AddCommGroup V] [Module F V] [DecidableEq S] {I : Finset S}
    {γ : S → V} (hγ_ind : LinearIndependent F fun l : I ↦ γ l.1)
    (hγ_span : Submodule.span F (Set.range fun l : I ↦ γ l.1) = ⊤) (h : S) (j : I) :
    (basisOfWeaklyConnectedSubset hγ_ind hγ_span).repr (γ h) j ≠ 0 ↔
      LinearIndependent F (γ ∘ fun l : I ↦ if l = j then h else l.1) := by
  let b := basisOfWeaklyConnectedSubset hγ_ind hγ_span
  constructor
  · intro hne
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcoord : ∀ x : I, (b.coord x) (∑ l : I, g l • γ (if l = j then h else l.1)) = 0 := by
      intro x
      change (b.coord x) (∑ l : I, g l • (γ ∘ fun l : I ↦ if l = j then h else l.1) l) = 0
      rw [hg, map_zero]
    have hgj : g j = 0 := by
      have hcj := hcoord j
      rw [map_sum, Finset.sum_eq_single j] at hcj
      · rw [ite_eq_left rfl, map_smul, Module.Basis.coord_apply, smul_eq_mul] at hcj
        exact (mul_eq_zero.mp hcj).resolve_right hne
      · intro l _ hlj
        have hbl : γ l.1 = b l := (basisOfWeaklyConnectedSubset_apply hγ_ind hγ_span l).symm
        rw [ite_eq_right hlj, map_smul, hbl, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne (Ne.symm hlj), smul_zero]
      · intro hj_not; exact absurd (Finset.mem_univ j) hj_not
    intro l
    by_cases hlj : l = j
    · exact hlj ▸ hgj
    · have hcl := hcoord l
      rw [map_sum, Finset.sum_eq_single l] at hcl
      · have hbl : γ l.1 = b l := (basisOfWeaklyConnectedSubset_apply hγ_ind hγ_span l).symm
        rw [ite_eq_right hlj, map_smul, hbl, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcl
        exact hcl
      · intro l' _ hl'l
        by_cases hl'j : l' = j
        · subst hl'j; rw [hgj, zero_smul, map_zero]
        · have hbl' : γ l'.1 = b l' :=
            (basisOfWeaklyConnectedSubset_apply hγ_ind hγ_span l').symm
          rw [ite_eq_right hl'j, map_smul, hbl', Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm hl'l), smul_zero]
      · intro hl_not; exact absurd (Finset.mem_univ l) hl_not
  · intro hli hzero
    have hdecomp : γ h = ∑ l ∈ Finset.univ.erase j, b.repr (γ h) l • γ l.1 := by
      conv_lhs => rw [← b.sum_repr (γ h)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hzero, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [basisOfWeaklyConnectedSubset_apply]
    let g : I → F := fun l ↦ if l = j then 1 else -b.repr (γ h) l
    have hsum : ∑ l : I, g l • (γ ∘ fun l : I ↦ if l = j then h else l.1) l = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have htail : ∑ l ∈ Finset.univ.erase j,
          g l • (γ ∘ fun l : I ↦ if l = j then h else l.1) l =
          - ∑ l ∈ Finset.univ.erase j, b.repr (γ h) l • γ l.1 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        simp [g, hlj]
      rw [htail, ← hdecomp]
      simp [g]
    have h10 : (1 : F) = 0 := by simpa [g] using Fintype.linearIndependent_iff.mp hli g hsum j
    exact one_ne_zero h10

end PrivateHelpers

/-! ### Section 5.5: Equivariance of `reconstructedLinearEquiv` -/

section ReconstructionEquivariance

variable {F W V₁ V₂ : Type*} [Field F] [Group W]
variable [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
variable [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
variable {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
variable {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible]
variable {ρ₂ : Representation F W V₂} [ρ₂.IsIrreducible]
variable (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
variable {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
variable {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
variable {d : ℕ} (hd_lo : 2 ≤ d) (hd_hi : d ≤ Module.finrank F V₁ - 1)
variable (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d))
variable {I : Finset S}
variable (hI_conn : IsWeaklyConnected
  ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)))
variable (hind : LinearIndependent F fun i : I ↦ α i.1)
variable (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤)

include hS_gen hd_lo hd_hi ψ hI_conn hind hspan in
/-- Proposition 5.13: `reconstructedLinearEquiv` commutes with `ρ₁ h` and
`ρ₂ h` on every basis vector `α i` for all `h, i ∈ I`. -/
theorem reconstructedLinearEquiv_comm_mem (i₀ h i : I) :
    reconstructedLinearEquiv hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan i₀
        (ρ₁ h.1.1 (α i.1)) =
      ρ₂ h.1.1
        (reconstructedLinearEquiv hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan i₀
          (α i.1)) := by
  rw [apply_eq_add_reflCoeff_smul hρ₁ hα i.1 h.1, map_add, map_smul,
    reconstructedLinearEquiv_apply_alpha, reconstructedLinearEquiv_apply_alpha,
    map_smul, apply_eq_add_reflCoeff_smul hρ₂ hβ i.1 h.1, smul_add, smul_smul, smul_smul,
    reflCoeff_mul_vertexRatio_eq hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan i₀ i h]

include hS_gen in
private lemma isoRatioCoeff_mul_repr_eq_succ
    {d' : ℕ} (hd'_hi : d' + 1 ≤ Module.finrank F V₁ - 1)
    (ψ' : (ρ₁.exteriorPower (d' + 1)).Equiv (ρ₂.exteriorPower (d' + 1)))
    (h : S) (j : I)
    {f : Fin d' → I} (hf : Function.Injective f) (hfj : ∀ k, f k ≠ j) :
    isoRatioCoeff α β ψ' (Fin.cons j.1 (Subtype.val ∘ f)) *
        (basisOfWeaklyConnectedSubset hind hspan).repr (α h) j =
      isoRatioCoeff α β ψ' (Fin.cons h (Subtype.val ∘ f)) *
        (basisOfWeaklyConnectedSubset
          (basis_right_of_basis_left hρ₁ hρ₂ hα hβ (Nat.succ_pos d') hd'_hi ψ' hind hspan).1
          (basis_right_of_basis_left hρ₁ hρ₂ hα hβ (Nat.succ_pos d') hd'_hi ψ' hind hspan).2).repr
          (β h) j := by
  classical
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  have hd'_lo : 1 ≤ d' + 1 := Nat.succ_pos d'
  let b₁ : Module.Basis I F V₁ := basisOfWeaklyConnectedSubset hind hspan
  let h₂ := basis_right_of_basis_left hρ₁ hρ₂ hα hβ hd'_lo hd'_hi ψ' hind hspan
  let b₂ : Module.Basis I F V₂ := basisOfWeaklyConnectedSubset h₂.1 h₂.2
  let a : I → F := fun l ↦ b₁.repr (α h) l
  let b : I → F := fun l ↦ b₂.repr (β h) l
  let Fset : Finset I := Finset.univ.image f
  let R : Finset I := Finset.univ \ Fset
  have hjR : j ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by
    simp only [Fset, Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hfj⟩
  have hαh : α h = ∑ l : I, a l • α l.1 := by
    simpa [a, b₁, basisOfWeaklyConnectedSubset_apply] using (b₁.sum_repr (α h)).symm
  have hβh : β h = ∑ l : I, b l • β l.1 := by
    simpa [b, b₂, basisOfWeaklyConnectedSubset_apply] using (b₂.sum_repr (β h)).symm
  have hcomp_α : ∀ x : S, (α ∘ Fin.cons x (Subtype.val ∘ f)) =
      Fin.cons (α x) (α ∘ Subtype.val ∘ f) := fun _ ↦ Fin.cases rfl (fun _ ↦ rfl) |> funext
  have hcomp_β : ∀ x : S, (β ∘ Fin.cons x (Subtype.val ∘ f)) =
      Fin.cons (β x) (β ∘ Subtype.val ∘ f) := fun _ ↦ Fin.cases rfl (fun _ ↦ rfl) |> funext
  have hlhs : ψ' (exteriorPower.ιMulti F (d' + 1) (α ∘ Fin.cons h (Subtype.val ∘ f))) =
      ∑ l ∈ R, (isoRatioCoeff α β ψ' (Fin.cons h (Subtype.val ∘ f)) * b l) •
        exteriorPower.ιMulti F (d' + 1) (β ∘ Fin.cons l.1 (Subtype.val ∘ f)) := by
    rw [apply_ιMulti_eq_isoRatioCoeff_smul hS_gen hρ₁ hρ₂ hα hβ hd'_lo hd'_hi ψ',
      hcomp_β h, hβh, ιMulti_cons_sum, Finset.smul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ R) (fun l _ hlR ↦ by
      have hlF : l ∈ Fset := by
        by_contra hnot; exact hlR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, hnot⟩)
      rw [ιMulti_cons_eq_zero_of_mem_image f β hlF, smul_zero, smul_zero])]
    refine Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul, hcomp_β l.1]
  have hrhs : ψ' (exteriorPower.ιMulti F (d' + 1) (α ∘ Fin.cons h (Subtype.val ∘ f))) =
      ∑ l ∈ R, (isoRatioCoeff α β ψ' (Fin.cons l.1 (Subtype.val ∘ f)) * a l) •
        exteriorPower.ιMulti F (d' + 1) (β ∘ Fin.cons l.1 (Subtype.val ∘ f)) := by
    rw [hcomp_α h, hαh, ιMulti_cons_sum, map_sum]
    rw [← Finset.sum_subset (Finset.subset_univ R) (fun l _ hlR ↦ by
      have hlF : l ∈ Fset := by
        by_contra hnot; exact hlR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, hnot⟩)
      rw [ιMulti_cons_eq_zero_of_mem_image f α hlF, smul_zero, map_zero])]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, ← hcomp_α l.1,
      apply_ιMulti_eq_isoRatioCoeff_smul hS_gen hρ₁ hρ₂ hα hβ hd'_lo hd'_hi ψ',
      smul_smul, mul_comm]
  have hsum_eq :
      ∑ l ∈ R, (isoRatioCoeff α β ψ' (Fin.cons l.1 (Subtype.val ∘ f)) * a l) •
        exteriorPower.ιMulti F (d' + 1) (β ∘ Fin.cons l.1 (Subtype.val ∘ f)) =
      ∑ l ∈ R, (isoRatioCoeff α β ψ' (Fin.cons h (Subtype.val ∘ f)) * b l) •
        exteriorPower.ιMulti F (d' + 1) (β ∘ Fin.cons l.1 (Subtype.val ∘ f)) :=
    hrhs.symm.trans hlhs
  have hF_card : Fset.card = d' := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let K : R → Set.powersetCard I (d' + 1) := fun l ↦
    ⟨insert l.1 Fset, Set.powersetCard.mem_iff.mpr (by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp l.2).2, hF_card])⟩
  have hK_inj : Function.Injective K := by
    intro l₁ l₂ hEq
    have hset : insert l₁.1 Fset = insert l₂.1 Fset := congrArg Subtype.val hEq
    have hmem : l₁.1 ∈ insert l₂.1 Fset := hset ▸ Finset.mem_insert_self l₁.1 Fset
    exact Subtype.ext ((Finset.mem_insert.mp hmem).resolve_right (Finset.mem_sdiff.mp l₁.2).2)
  have hsign_ex : ∀ l : R, ∃ sgn : ℤˣ,
      exteriorPower.ιMulti F (d' + 1) (β ∘ Fin.cons l.1.1 (Subtype.val ∘ f)) =
        sgn • exteriorPower.ιMulti_family F (d' + 1) (fun x : I ↦ β x.1) (K l) := by
    intro l
    have hfl : ∀ k, f k ≠ l.1 := fun k heq ↦
      (Finset.mem_sdiff.mp l.2).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, heq⟩)
    let phi : Fin (d' + 1) → (K l).val := fun r ↦
      ⟨(Fin.cons l.1 f : Fin (d' + 1) → I) r, by
        refine Fin.cases (Finset.mem_insert_self l.1 Fset) (fun k ↦ ?_) r
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ k))⟩
    let hphi_inj : Function.Injective phi := fun r₁ r₂ hEq ↦
      cons_injective_fin hf hfl (congrArg Subtype.val hEq)
    let el : Fin (d' + 1) ≃ (K l).val :=
      Equiv.ofBijective phi ((Fintype.bijective_iff_injective_and_card phi).mpr
        ⟨hphi_inj, by rw [Fintype.card_fin, Fintype.card_coe, (K l).prop]⟩)
    have hel_eq : (fun r : Fin (d' + 1) ↦ β (el r).1.1) =
        β ∘ Fin.cons l.1.1 (Subtype.val ∘ f) := by
      ext r; refine Fin.cases rfl (fun _ ↦ rfl) r
    rw [← hel_eq]
    exact ιMulti_eq_sign_smul_ιMulti_family_fin (fun x : I ↦ β x.1) (K l) el
  choose sgn hsgn using hsign_ex
  have hli : LinearIndependent F
      (fun l : R ↦ exteriorPower.ιMulti_family F (d' + 1) (fun x : I ↦ β x.1) (K l)) :=
    (exteriorPower.ιMulti_family_linearIndependent_field (n := d' + 1) h₂.1).comp K hK_inj
  have hsum_zero : ∑ l : R,
      ((isoRatioCoeff α β ψ' (Fin.cons l.1.1 (Subtype.val ∘ f)) * a l.1 -
          isoRatioCoeff α β ψ' (Fin.cons h (Subtype.val ∘ f)) * b l.1) *
        ((sgn l : ℤ) : F)) •
      exteriorPower.ιMulti_family F (d' + 1) (fun x : I ↦ β x.1) (K l) = 0 := by
    have hdiff : ∑ l : R,
        (isoRatioCoeff α β ψ' (Fin.cons l.1.1 (Subtype.val ∘ f)) * a l.1 -
          isoRatioCoeff α β ψ' (Fin.cons h (Subtype.val ∘ f)) * b l.1) •
        exteriorPower.ιMulti F (d' + 1) (β ∘ Fin.cons l.1.1 (Subtype.val ∘ f)) = 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach (s := R) (f := fun x : I ↦
        (isoRatioCoeff α β ψ' (Fin.cons x.1 (Subtype.val ∘ f)) * a x -
          isoRatioCoeff α β ψ' (Fin.cons h (Subtype.val ∘ f)) * b x) •
        exteriorPower.ιMulti F (d' + 1) (β ∘ Fin.cons x.1 (Subtype.val ∘ f)))]
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hsum_eq
    rw [← hdiff]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hsgn l, Units.smul_def, ← Int.cast_smul_eq_zsmul F, smul_smul]
  have hcoeff := Fintype.linearIndependent_iff.mp hli _ hsum_zero ⟨j, hjR⟩
  have hunit : ((sgn ⟨j, hjR⟩ : ℤ) : F) ≠ 0 := by
    rcases Int.units_eq_one_or (sgn ⟨j, hjR⟩) with hu | hu <;> rw [hu] <;> simp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_right hunit)

include hS_gen hd_lo hd_hi ψ in
/-- For any `h : S`, `j ∈ I`, and any injective `(d - 1)`-tuple `f` in `I \ {j}`, the
`j`-coordinates of `α h` and `β h` in the respective `I`-bases satisfy
`ζ_{j, f} * a_j = ζ_{h, f} * b_j`. -/
theorem isoRatioCoeff_mul_repr_eq (h : S) (j : I)
    {f : Fin (d - 1) → I} (hf : Function.Injective f) (hfj : ∀ k, f k ≠ j) :
    let h₂ := basis_right_of_basis_left hρ₁ hρ₂ hα hβ (by omega) hd_hi ψ hind hspan
    isoRatioCoeff α β ψ (Fin.cons j.1 (Subtype.val ∘ f) ∘
          finCongr (by omega : d = (d - 1) + 1)) *
        (basisOfWeaklyConnectedSubset hind hspan).repr (α h) j =
      isoRatioCoeff α β ψ (Fin.cons h (Subtype.val ∘ f) ∘
          finCongr (by omega : d = (d - 1) + 1)) *
        (basisOfWeaklyConnectedSubset h₂.1 h₂.2).repr (β h) j := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simpa using isoRatioCoeff_mul_repr_eq_succ hS_gen hρ₁ hρ₂ hα hβ hind hspan hd_hi ψ h j hf hfj

include hS_gen hd_lo hd_hi ψ hind hspan in
private lemma repr_eq_zero_iff_repr_eq_zero
    {h : S} {j : I} :
    let h₂ := basis_right_of_basis_left hρ₁ hρ₂ hα hβ (by omega) hd_hi ψ hind hspan
    (basisOfWeaklyConnectedSubset hind hspan).repr (α h) j = 0 ↔
      (basisOfWeaklyConnectedSubset h₂.1 h₂.2).repr (β h) j = 0 := by
  classical
  have hd_lo1 : 1 ≤ d := by omega
  let h₂ := basis_right_of_basis_left hρ₁ hρ₂ hα hβ hd_lo1 hd_hi ψ hind hspan
  refine not_iff_not.mp ?_
  change (basisOfWeaklyConnectedSubset hind hspan).repr (α h) j ≠ 0 ↔
    (basisOfWeaklyConnectedSubset h₂.1 h₂.2).repr (β h) j ≠ 0
  rw [repr_ne_zero_iff_linearIndependent_replace hind hspan h j,
    repr_ne_zero_iff_linearIndependent_replace h₂.1 h₂.2 h j]
  exact linearIndependent_iff_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo1 hd_hi ψ
    (fun l : I ↦ if l = j then h else l.1)

include hS_gen hd_lo hd_hi ψ hI_conn hind hspan in
private lemma eq_W_map_2
    (i₀ i j : I) (h : S) :
    let h₂ := basis_right_of_basis_left hρ₁ hρ₂ hα hβ (by omega) hd_hi ψ hind hspan
    reflCoeff hρ₁ hα i.1 h * (basisOfWeaklyConnectedSubset hind hspan).repr (α h) j *
        vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ j =
      reflCoeff hρ₂ hβ i.1 h * (basisOfWeaklyConnectedSubset h₂.1 h₂.2).repr (β h) j *
        vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i := by
  classical
  have hd_lo1 : 1 ≤ d := by omega
  let b₁ := basisOfWeaklyConnectedSubset hind hspan
  let h₂ := basis_right_of_basis_left hρ₁ hρ₂ hα hβ hd_lo1 hd_hi ψ hind hspan
  let b₂ := basisOfWeaklyConnectedSubset h₂.1 h₂.2
  have hI_card : I.card = Module.finrank F V₁ := card_eq_finrank_of_basis_subset hind hspan
  by_cases haj : b₁.repr (α h) j = 0
  · have hbj : b₂.repr (β h) j = 0 :=
      (repr_eq_zero_iff_repr_eq_zero hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hind hspan).mp haj
    change reflCoeff hρ₁ hα i.1 h * b₁.repr (α h) j * vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ j =
      reflCoeff hρ₂ hβ i.1 h * b₂.repr (β h) j * vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i
    rw [haj, hbj, mul_zero, zero_mul, mul_zero, zero_mul]
  · by_cases hji : j = i
    · subst hji
      change reflCoeff hρ₁ hα j.1 h * b₁.repr (α h) j * vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ j =
        reflCoeff hρ₂ hβ j.1 h * b₂.repr (β h) j * vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ j
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have hex_f : ∃ f : Fin d' → I, Function.Injective f ∧ (∀ k, f k ≠ j) ∧
          (LinearIndependent F ![α j.1, α h] →
            LinearIndependent F (α ∘ Fin.cons j.1 (Fin.cons h (Subtype.val ∘ f)))) := by
        by_cases hpair : LinearIndependent F ![α j.1, α h]
        · have hex_j' : ∃ j' : I, j' ≠ j ∧ b₁.repr (α h) j' ≠ 0 := by
            by_contra hall; push Not at hall
            have hcol : α h = b₁.repr (α h) j • α j.1 := by
              conv_lhs => rw [← b₁.sum_repr (α h)]
              rw [Finset.sum_eq_single j (fun l _ hlj ↦ by rw [hall l hlj, zero_smul])
                (fun hm ↦ absurd (Finset.mem_univ j) hm), basisOfWeaklyConnectedSubset_apply]
            have hrel0 : b₁.repr (α h) j • (![α j.1, α h] : Fin 2 → V₁) 0 +
                (-1 : F) • (![α j.1, α h] : Fin 2 → V₁) 1 = 0 := by
              change b₁.repr (α h) j • α j.1 + (-1 : F) • α h = 0
              nth_rw 2 [hcol]
              rw [neg_one_smul, add_neg_cancel]
            exact neg_ne_zero.mpr one_ne_zero (Fintype.linearIndependent_iff.mp hpair
              ![b₁.repr (α h) j, -1] (by rw [Fin.sum_univ_two]; exact hrel0) 1)
          obtain ⟨j', hj'j, haj'⟩ := hex_j'
          have hcard : d' ≤ ((Finset.univ : Finset I) \ {j, j'}).card := by
            have hsub := Finset.card_sdiff_add_card_eq_card
              (Finset.subset_univ ({j, j'} : Finset I))
            rw [Finset.card_pair hj'j.symm, Finset.card_univ, Fintype.card_coe, hI_card] at hsub
            omega
          obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hcard
          let eL : Fin d' ≃ L :=
            (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL_card])).symm
          let f : Fin d' → I := fun k ↦ (eL k).1
          have hf_inj : Function.Injective f := fun _ _ heq ↦ eL.injective (Subtype.ext heq)
          have hfj : ∀ k, f k ≠ j := fun k heq ↦
            (Finset.mem_sdiff.mp (hL_sub (eL k).2)).2
              (by change f k ∈ ({j, j'} : Finset I); rw [heq]; exact Finset.mem_insert_self j {j'})
          have hfj' : ∀ k, f k ≠ j' := fun k heq ↦
            (Finset.mem_sdiff.mp (hL_sub (eL k).2)).2 (by
              change f k ∈ ({j, j'} : Finset I)
              rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j'))
          exact ⟨f, hf_inj, hfj, fun _ ↦ linearIndependent_cons_h_swap_of_repr_ne_zero hind hspan
            hj'j.symm haj' hf_inj hfj hfj'⟩
        · have hcard : d' ≤ ((Finset.univ : Finset I).erase j).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_coe,
              hI_card]; omega
          obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hcard
          let eL : Fin d' ≃ L :=
            (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL_card])).symm
          let f : Fin d' → I := fun k ↦ (eL k).1
          exact ⟨f, fun _ _ heq ↦ eL.injective (Subtype.ext heq),
            fun k ↦ (Finset.mem_erase.mp (hL_sub (eL k).2)).1, fun hp ↦ absurd hp hpair⟩
      obtain ⟨f, hf_inj, hfj, h1⟩ := hex_f
      have h2 : ¬ LinearIndependent F ![α j.1, α h] →
          LinearIndependent F (α ∘ Fin.cons j.1 (Subtype.val ∘ f)) :=
        fun _ ↦ linearIndependent_cons_of_basis_fin hind hf_inj hfj
      have hratio := isoRatioCoeff_mul_reflCoeff_eq hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ h1 h2
      have hrepr : isoRatioCoeff α β ψ (Fin.cons j.1 (Subtype.val ∘ f)) * b₁.repr (α h) j =
          isoRatioCoeff α β ψ (Fin.cons h (Subtype.val ∘ f)) * b₂.repr (β h) j :=
        isoRatioCoeff_mul_repr_eq_succ hS_gen hρ₁ hρ₂ hα hβ hind hspan hd_hi ψ h j hf_inj hfj
      have hζj := isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo1 hd_hi ψ
        (linearIndependent_cons_of_basis_fin hind hf_inj hfj)
      have hζh := isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo1 hd_hi ψ (by
        have hcomp : (α ∘ Fin.cons h (Subtype.val ∘ f)) = Fin.cons (α h) (b₁ ∘ f) := by
          ext r; refine Fin.cases rfl (fun k ↦ by simp [b₁]) r
        rw [hcomp]; exact linearIndependent_cons_of_repr_ne_zero b₁ haj hf_inj hfj)
      have hcore : reflCoeff hρ₁ hα j.1 h * b₁.repr (α h) j =
          reflCoeff hρ₂ hβ j.1 h * b₂.repr (β h) j := by
        apply mul_left_cancel₀ hζh; apply mul_left_cancel₀ hζj
        linear_combination -b₁.repr (α h) j * isoRatioCoeff α β ψ (Fin.cons j.1 (Subtype.val ∘ f)) *
            hratio +
          reflCoeff hρ₂ hβ j.1 h * isoRatioCoeff α β ψ (Fin.cons j.1 (Subtype.val ∘ f)) * hrepr
      rw [hcore]
    · by_cases hx : reflCoeff hρ₁ hα i.1 h = 0
      · have hy : reflCoeff hρ₂ hβ i.1 h = 0 :=
          (reflCoeff_eq_zero_iff hS_gen hρ₁ hρ₂ hα hβ hd_lo1 hd_hi ψ i.1 h).mp hx
        change reflCoeff hρ₁ hα i.1 h * b₁.repr (α h) j * vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ j =
          reflCoeff hρ₂ hβ i.1 h * b₂.repr (β h) j * vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i
        rw [hx, hy, zero_mul, zero_mul, zero_mul, zero_mul]
      · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        have hcard : d' ≤ ((Finset.univ : Finset I) \ {i, j}).card := by
          have hsub := Finset.card_sdiff_add_card_eq_card
            (Finset.subset_univ ({i, j} : Finset I))
          rw [Finset.card_pair (Ne.symm hji), Finset.card_univ, Fintype.card_coe, hI_card] at hsub
          omega
        obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hcard
        let eL : Fin d' ≃ L :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL_card])).symm
        let f : Fin d' → I := fun k ↦ (eL k).1
        have hf_inj : Function.Injective f := fun _ _ heq ↦ eL.injective (Subtype.ext heq)
        have hfi : ∀ k, f k ≠ i := fun k heq ↦
          (Finset.mem_sdiff.mp (hL_sub (eL k).2)).2
            (by change f k ∈ ({i, j} : Finset I); rw [heq]; exact Finset.mem_insert_self i {j})
        have hfj : ∀ k, f k ≠ j := fun k heq ↦
          (Finset.mem_sdiff.mp (hL_sub (eL k).2)).2 (by
            change f k ∈ ({i, j} : Finset I)
            rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
        obtain ⟨p₁⟩ := hI_conn.preconnected i₀ i
        obtain ⟨q⟩ := hI_conn.preconnected i j
        have hζi := isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo1 hd_hi ψ
          (linearIndependent_cons_of_basis_fin hind hf_inj hfi)
        have hζj := isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo1 hd_hi ψ
          (linearIndependent_cons_of_basis_fin hind hf_inj hfj)
        have hζh := isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo1 hd_hi ψ
          (by
            have hcomp : (α ∘ Fin.cons h (Subtype.val ∘ f)) = Fin.cons (α h) (b₁ ∘ f) := by
              ext r; refine Fin.cases rfl (fun k ↦ by simp [b₁]) r
            rw [hcomp]; exact linearIndependent_cons_of_repr_ne_zero b₁ haj hf_inj hfj)
        have hzi_ne := vertexRatio_ne_zero hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn i₀ i
        have hz_eq : vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ j *
            isoRatioCoeff α β ψ (Fin.cons i.1 (Subtype.val ∘ f)) =
            isoRatioCoeff α β ψ (Fin.cons j.1 (Subtype.val ∘ f)) *
              vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i := by
          have hz_rel : vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ j /
              vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i =
              isoRatioCoeff α β ψ (Fin.cons j.1 (Subtype.val ∘ f)) /
                isoRatioCoeff α β ψ (Fin.cons i.1 (Subtype.val ∘ f)) := by
            have hzi :=
              vertexRatio_eq_walkRatio hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan p₁
            have hzj :=
              vertexRatio_eq_walkRatio hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan
                (p₁.append q)
            have hq_eq : walkRatio hρ₁ hρ₂ hα hβ I q =
                isoRatioCoeff α β ψ (Fin.cons j.1 (Subtype.val ∘ f)) /
                  isoRatioCoeff α β ψ (Fin.cons i.1 (Subtype.val ∘ f)) := by
              simpa using walkRatio_eq_div_isoRatioCoeff hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hind
                hspan q hf_inj hfi hfj
            rw [hzj, walkRatio_append, ← hzi, mul_div_cancel_left₀ _ hzi_ne, hq_eq]
          field_simp [hzi_ne, hζi] at hz_rel
          linear_combination hz_rel
        have h1 : LinearIndependent F ![α i.1, α h] →
            LinearIndependent F (α ∘ Fin.cons i.1 (Fin.cons h (Subtype.val ∘ f))) :=
          fun _ ↦ linearIndependent_cons_h_swap_of_repr_ne_zero hind hspan (Ne.symm hji) haj
            hf_inj hfi hfj
        have h2 : ¬ LinearIndependent F ![α i.1, α h] →
            LinearIndependent F (α ∘ Fin.cons i.1 (Subtype.val ∘ f)) :=
          fun _ ↦ linearIndependent_cons_of_basis_fin hind hf_inj hfi
        have hratio := isoRatioCoeff_mul_reflCoeff_eq hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ h1 h2
        have hrepr : isoRatioCoeff α β ψ (Fin.cons j.1 (Subtype.val ∘ f)) * b₁.repr (α h) j =
            isoRatioCoeff α β ψ (Fin.cons h (Subtype.val ∘ f)) * b₂.repr (β h) j :=
          isoRatioCoeff_mul_repr_eq_succ hS_gen hρ₁ hρ₂ hα hβ hind hspan hd_hi ψ h j hf_inj hfj
        change reflCoeff hρ₁ hα i.1 h * b₁.repr (α h) j *
            vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ j =
          reflCoeff hρ₂ hβ i.1 h * b₂.repr (β h) j *
            vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i
        apply mul_left_cancel₀ hζh; apply mul_left_cancel₀ hζj; apply mul_left_cancel₀ hζi
        linear_combination
          -b₁.repr (α h) j * vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ j *
            isoRatioCoeff α β ψ (Fin.cons i.1 (Subtype.val ∘ f)) *
            isoRatioCoeff α β ψ (Fin.cons j.1 (Subtype.val ∘ f)) * hratio +
          reflCoeff hρ₂ hβ i.1 h * vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ j *
            isoRatioCoeff α β ψ (Fin.cons i.1 (Subtype.val ∘ f)) *
            isoRatioCoeff α β ψ (Fin.cons i.1 (Subtype.val ∘ f)) * hrepr +
          reflCoeff hρ₂ hβ i.1 h * b₂.repr (β h) j *
            isoRatioCoeff α β ψ (Fin.cons i.1 (Subtype.val ∘ f)) *
            isoRatioCoeff α β ψ (Fin.cons h (Subtype.val ∘ f)) * hz_eq

include hS_gen hd_lo hd_hi ψ hI_conn hind hspan in
/-- The linear isomorphism `reconstructedLinearEquiv` commutes with `ρ₁ h` and `ρ₂ h` on every
basis vector `α i` (`i ∈ I`) for every generator `h : S` (in particular for `h ∈ S \ I`). -/
theorem reconstructedLinearEquiv_comm_notMem (i₀ i : I) (h : S) :
    reconstructedLinearEquiv hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan i₀
        (ρ₁ h.1 (α i.1)) =
      ρ₂ h.1
        (reconstructedLinearEquiv hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan i₀
          (α i.1)) := by
  let b₁ := basisOfWeaklyConnectedSubset hind hspan
  let h₂ := basis_right_of_basis_left hρ₁ hρ₂ hα hβ (by omega) hd_hi ψ hind hspan
  let b₂ := basisOfWeaklyConnectedSubset h₂.1 h₂.2
  have hαh : α h = ∑ j : I, b₁.repr (α h) j • α j.1 := by
    simpa [b₁, basisOfWeaklyConnectedSubset_apply] using (b₁.sum_repr (α h)).symm
  have hβh : β h = ∑ j : I, b₂.repr (β h) j • β j.1 := by
    simpa [b₂, basisOfWeaklyConnectedSubset_apply] using (b₂.sum_repr (β h)).symm
  rw [apply_eq_add_reflCoeff_smul hρ₁ hα i.1 h, map_add, map_smul,
    reconstructedLinearEquiv_apply_alpha, map_smul, apply_eq_add_reflCoeff_smul hρ₂ hβ i.1 h,
    smul_add, hαh, hβh, map_sum, Finset.smul_sum, smul_smul, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, reconstructedLinearEquiv_apply_alpha, smul_smul, smul_smul, smul_smul]
  congr 1
  have h2 := eq_W_map_2 hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan i₀ i j h
  change reflCoeff hρ₁ hα i.1 h * b₁.repr (α h) j * vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ j =
    reflCoeff hρ₂ hβ i.1 h * b₂.repr (β h) j * vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i at h2
  linear_combination h2

/-- Full `W`-representation equivalence `ρ₁.Equiv ρ₂` reconstructed from an exterior-power
equivalence `ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)` (`2 ≤ d ≤ finrank V₁ - 1`). -/
noncomputable def reconstructedEquiv (i₀ : I) : ρ₁.Equiv ρ₂ := by
  have hcomm_all : ∀ (s : W) (_ : s ∈ S) (i : I),
      reconstructedLinearEquiv hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan i₀
          (ρ₁ s (α i.1)) =
        ρ₂ s (reconstructedLinearEquiv hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan i₀
          (α i.1)) := fun s hs i ↦
    reconstructedLinearEquiv_comm_notMem (I := I) hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind
      hspan i₀ i ⟨s, hs⟩
  exact Representation.Equiv.mk
    (reconstructedLinearEquiv hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan i₀)
    (inter_subgrp_eq_top hS_gen
      (reconstructedLinearEquiv hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan i₀)
      (fun s hs ↦ linearEquiv_comp_eq_of_apply_alpha hind hspan
        (reconstructedLinearEquiv hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan i₀)
        (ρ₁ s) (ρ₂ s) (hcomm_all s hs)))

end ReconstructionEquivariance

/-! ### Theorem 1.3: Isomorphic exterior powers imply isomorphic modules -/

section MainTheorem2

/-- Over an arbitrary field `F`, if two finite-dimensional irreducible reflection representations
`(V₁, ρ₁)` and `(V₂, ρ₂)` of `(W, S)` have isomorphic exterior powers `⋀[F]^d₁ V₁ ≃ ⋀[F]^d₂ V₂`
with `1 ≤ dᵢ ≤ Module.finrank F Vᵢ - 1`, then `d₁ = d₂`,
`Module.finrank F V₁ = Module.finrank F V₂`, and `ρ₁ ≃ ρ₂`. -/
theorem mainTheorem2 {F W V₁ V₂ : Type*} [Field F] [Group W]
    [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible]
    {ρ₂ : Representation F W V₂} [ρ₂.IsIrreducible]
    (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {d₁ d₂ : ℕ} (hd₁_lo : 1 ≤ d₁) (hd₁_hi : d₁ ≤ Module.finrank F V₁ - 1)
    (hd₂_lo : 1 ≤ d₂) (hd₂_hi : d₂ ≤ Module.finrank F V₂ - 1)
    (hiso : Nonempty ((ρ₁.exteriorPower d₁).Equiv (ρ₂.exteriorPower d₂))) :
    d₁ = d₂ ∧ Module.finrank F V₁ = Module.finrank F V₂ ∧ Nonempty (ρ₁.Equiv ρ₂) := by
  obtain ⟨ψ⟩ := hiso
  have hS_ne : S.Nonempty :=
    nonempty_of_isIrreducible_of_two_le_finrank (ρ := ρ₁) hS_gen (by omega)
  obtain ⟨hd_eq, hn_eq, -⟩ := prop_num hS_ne hρ₁ hρ₂ hd₁_lo hd₁_hi hd₂_lo hd₂_hi ψ
  subst hd_eq
  refine ⟨rfl, hn_eq, ?_⟩
  rcases eq_or_lt_of_le hd₁_lo with rfl | hd_ge2
  · exact ⟨ρ₁.exteriorPowerOneEquiv.symm.trans (ψ.trans ρ₂.exteriorPowerOneEquiv)⟩
  · obtain ⟨α, hα⟩ := hρ₁.exists_reflectionVectors
    obtain ⟨β, hβ⟩ := hρ₂.exists_reflectionVectors
    obtain ⟨I, hI_conn, hind, hspan⟩ := exists_weaklyConnected_basis_subset hS_ne hS_gen hρ₁ hα
    have hI_ne : I.Nonempty := by
      have hcard := card_eq_finrank_of_basis_subset hind hspan
      exact Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hI_ne
    exact ⟨reconstructedEquiv hS_gen hρ₁ hρ₂ hα hβ (by omega) hd₁_hi ψ hI_conn hind hspan
      ⟨i₀, hi₀⟩⟩

end MainTheorem2

/-! ### Families of irreducible reflection representations -/

section Corollary15

variable {F W : Type*} [Field F] [CharZero F] [Group W]

/-- Irreducibility and exterior-power isomorphism characterization for an arbitrary indexed family
of finite-dimensional irreducible reflection representations over a field of characteristic
zero. -/
theorem exteriorPower_family_isIrreducible_and_equiv_iff
    {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, FiniteDimensional F (V i)]
    {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ : ∀ i, Representation F W (V i)} [∀ i, (ρ i).IsIrreducible]
    (hρ : ∀ i, IsReflectionRep S (ρ i)) :
    (∀ (i : ι) (d : ℕ), 1 ≤ d → d ≤ Module.finrank F (V i) - 1 →
        ((ρ i).exteriorPower d).IsIrreducible) ∧
      (∀ (i₁ i₂ : ι) (d₁ d₂ : ℕ),
        1 ≤ d₁ → d₁ ≤ Module.finrank F (V i₁) - 1 →
        1 ≤ d₂ → d₂ ≤ Module.finrank F (V i₂) - 1 →
        (Nonempty (((ρ i₁).exteriorPower d₁).Equiv ((ρ i₂).exteriorPower d₂)) ↔
          d₁ = d₂ ∧ Nonempty ((ρ i₁).Equiv (ρ i₂)))) := by
  refine ⟨fun i d hd_lo hd_hi ↦ ?_, fun i₁ i₂ d₁ d₂ hd₁_lo hd₁_hi hd₂_lo hd₂_hi ↦ ?_⟩
  · have hS_ne : S.Nonempty :=
      nonempty_of_isIrreducible_of_two_le_finrank (ρ := ρ i) hS_gen (by omega)
    exact isIrreducible_exteriorPower hS_ne hS_gen (hρ i) (by omega)
  · constructor
    · intro hiso
      obtain ⟨hd_eq, -, heq⟩ :=
        mainTheorem2 hS_gen (hρ i₁) (hρ i₂) hd₁_lo hd₁_hi hd₂_lo hd₂_hi hiso
      exact ⟨hd_eq, heq⟩
    · rintro ⟨rfl, ⟨e⟩⟩
      exact ⟨e.exteriorPower d₁⟩

/-- Given a pairwise non-isomorphic family `{V_i | i ∈ ι}` of finite-dimensional irreducible
reflection representations of `(W, S)` over a characteristic-zero field `F`, the exterior-power
family `{⋀^d V_i | i ∈ ι, 1 ≤ d ≤ dim V_i - 1}` consists of irreducible and pairwise
non-isomorphic representations of `W`. -/
theorem corollary1_5
    {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, FiniteDimensional F (V i)]
    {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ : ∀ i, Representation F W (V i)} [∀ i, (ρ i).IsIrreducible]
    (hρ : ∀ i, IsReflectionRep S (ρ i))
    (hpair : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    (∀ p : (Σ i : ι, {d : ℕ // 1 ≤ d ∧ d ≤ Module.finrank F (V i) - 1}),
        ((ρ p.1).exteriorPower p.2.1).IsIrreducible) ∧
      Pairwise fun p q : (Σ i : ι, {d : ℕ // 1 ≤ d ∧ d ≤ Module.finrank F (V i) - 1}) ↦
        IsEmpty (((ρ p.1).exteriorPower p.2.1).Equiv ((ρ q.1).exteriorPower q.2.1)) := by
  obtain ⟨hirr, hiff⟩ := exteriorPower_family_isIrreducible_and_equiv_iff hS_gen hρ
  refine ⟨fun p ↦ hirr p.1 p.2.1 p.2.2.1 p.2.2.2, fun p q hpq ↦ ⟨fun e ↦ ?_⟩⟩
  obtain ⟨hd_eq, heq⟩ := (hiff p.1 q.1 p.2.1 q.2.1 p.2.2.1 p.2.2.2 q.2.2.1 q.2.2.2).mp ⟨e⟩
  by_cases hi : p.1 = q.1
  · apply hpq
    rcases p with ⟨i₁, ⟨d₁, hd₁⟩⟩
    rcases q with ⟨i₂, ⟨d₂, hd₂⟩⟩
    dsimp only at hi hd_eq
    subst hi; subst hd_eq; rfl
  · exact (hpair hi).false heq.some

end Corollary15

/-! ### Affine Weyl group `\widetilde{A}_n` exterior-power family and non-vacuity -/

section AffineAnApplication

/-- Full parameter type for the affine Weyl group `\widetilde{A}_n` exterior-power union family
`{⋀^d V_x | 1 ≤ d ≤ n, x ∈ Fˣ \ {1}} ∪ {⋀^d (V_1 / U) | 1 ≤ d ≤ n - 1}`. -/
abbrev AffineAnExtParam (F : Type*) [Field F] (n : ℕ) : Type _ :=
  ({x : Fˣ // x ≠ 1} × {d : ℕ // 1 ≤ d ∧ d ≤ n}) ⊕ {d : ℕ // 1 ≤ d ∧ d ≤ n - 1}

/-- Carrier vector space of each exterior power in the `\widetilde{A}_n` exterior-power family. -/
@[expose] def affineAnExtCarrier (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) :
    AffineAnExtParam F n → Type _
  | Sum.inl xd => ⋀[F]^xd.2.1 (Fin (n + 1) → F)
  | Sum.inr d => ⋀[F]^d.1 ((Fin (n + 1) → F) ⧸ (affineAnInvariantsSubrep F n hn).toSubmodule)

instance instAddCommGroupAffineAnExtCarrier (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) :
    ∀ p : AffineAnExtParam F n, AddCommGroup (affineAnExtCarrier F n hn p)
  | Sum.inl xd => inferInstanceAs (AddCommGroup (⋀[F]^xd.2.1 (Fin (n + 1) → F)))
  | Sum.inr d => inferInstanceAs (AddCommGroup
      (⋀[F]^d.1 ((Fin (n + 1) → F) ⧸ (affineAnInvariantsSubrep F n hn).toSubmodule)))

instance instModuleAffineAnExtCarrier (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) :
    ∀ p : AffineAnExtParam F n, Module F (affineAnExtCarrier F n hn p)
  | Sum.inl xd => inferInstanceAs (Module F (⋀[F]^xd.2.1 (Fin (n + 1) → F)))
  | Sum.inr d => inferInstanceAs (Module F
      (⋀[F]^d.1 ((Fin (n + 1) → F) ⧸ (affineAnInvariantsSubrep F n hn).toSubmodule)))

/-- The exterior-power representation of `AffineAnGroup n` attached to each parameter in
`AffineAnExtParam F n`. -/
noncomputable def affineAnExtRep (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) :
    ∀ p : AffineAnExtParam F n,
      Representation F (AffineAnGroup n) (affineAnExtCarrier F n hn p)
  | Sum.inl (x, d) => (affineAnRep F n hn x.1).exteriorPower d.1
  | Sum.inr d => (affineAnQuotRep F n hn).exteriorPower d.1

@[simp]
lemma affineAnExtRep_inl (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n)
    (x : {x : Fˣ // x ≠ 1}) (d : {d : ℕ // 1 ≤ d ∧ d ≤ n}) :
    affineAnExtRep F n hn (Sum.inl (x, d)) = (affineAnRep F n hn x.1).exteriorPower d.1 := by
  rw [affineAnExtRep]

@[simp]
lemma affineAnExtRep_inr (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n)
    (d : {d : ℕ // 1 ≤ d ∧ d ≤ n - 1}) :
    affineAnExtRep F n hn (Sum.inr d) = (affineAnQuotRep F n hn).exteriorPower d.1 := by
  rw [affineAnExtRep]

/-- Over any characteristic-zero field `F` and for any `n ≥ 2`, the union family
`{⋀^d V_x | 1 ≤ d ≤ n, x ∈ Fˣ \ {1}} ∪ {⋀^d (V_1 / U) | 1 ≤ d ≤ n - 1}` of
`AffineAnGroup n`-representations consists of irreducible and pairwise non-isomorphic
representations. -/
theorem affineAnExtRep_isIrreducible_and_pairwise_noniso
    (F : Type*) [Field F] [CharZero F] (n : ℕ) (hn : 2 ≤ n) :
    (∀ p : AffineAnExtParam F n, (affineAnExtRep F n hn p).IsIrreducible) ∧
      Pairwise fun p q : AffineAnExtParam F n ↦
        IsEmpty ((affineAnExtRep F n hn p).Equiv (affineAnExtRep F n hn q)) := by
  have hS_ne : (affineAnGens n).Nonempty := by
    let _ : (affineAnQuotRep F n hn).IsIrreducible := isIrreducible_affineAnQuotRep F n hn
    exact nonempty_of_isIrreducible_of_two_le_finrank (ρ := affineAnQuotRep F n hn)
      (closure_affineAnGens n) (by rw [finrank_affineAnQuotRep F n hn]; exact hn)
  have hdim_V : Module.finrank F (Fin (n + 1) → F) = n + 1 := by simp
  have hdim_Q : Module.finrank F
      ((Fin (n + 1) → F) ⧸ (affineAnInvariantsSubrep F n hn).toSubmodule) = n :=
    finrank_affineAnQuotRep F n hn
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · rcases p with ⟨x, d⟩ | d
    · let _ : (affineAnRep F n hn x.1).IsIrreducible := isIrreducible_affineAnRep F n hn x.2
      exact isIrreducible_exteriorPower hS_ne (closure_affineAnGens n)
        (isReflectionRep_affineAnRep F n hn x.1) (by rw [hdim_V]; exact Nat.le_succ_of_le d.2.2)
    · let _ : (affineAnQuotRep F n hn).IsIrreducible := isIrreducible_affineAnQuotRep F n hn
      exact isIrreducible_exteriorPower hS_ne (closure_affineAnGens n)
        (isReflectionRep_affineAnQuotRep F n hn) (by rw [hdim_Q]; omega)
  · refine ⟨fun e ↦ ?_⟩
    rcases p with ⟨x, d₁⟩ | d₁ <;> rcases q with ⟨y, d₂⟩ | d₂
    · let _ : (affineAnRep F n hn x.1).IsIrreducible := isIrreducible_affineAnRep F n hn x.2
      let _ : (affineAnRep F n hn y.1).IsIrreducible := isIrreducible_affineAnRep F n hn y.2
      obtain ⟨hd_eq, -, heq⟩ := mainTheorem2 (closure_affineAnGens n)
        (isReflectionRep_affineAnRep F n hn x.1) (isReflectionRep_affineAnRep F n hn y.1)
        d₁.2.1 (by rw [hdim_V]; exact d₁.2.2) d₂.2.1 (by rw [hdim_V]; exact d₂.2.2) ⟨e⟩
      have hxy : x = y := Subtype.ext (eq_of_equiv_affineAnRep F n hn heq)
      exact hpq (congrArg Sum.inl (Prod.ext hxy (Subtype.ext hd_eq)))
    · let _ : (affineAnRep F n hn x.1).IsIrreducible := isIrreducible_affineAnRep F n hn x.2
      let _ : (affineAnQuotRep F n hn).IsIrreducible := isIrreducible_affineAnQuotRep F n hn
      obtain ⟨-, -, heq⟩ := mainTheorem2 (closure_affineAnGens n)
        (isReflectionRep_affineAnRep F n hn x.1) (isReflectionRep_affineAnQuotRep F n hn)
        d₁.2.1 (by rw [hdim_V]; exact d₁.2.2) d₂.2.1 (by rw [hdim_Q]; exact d₂.2.2) ⟨e⟩
      exact (isEmpty_equiv_affineAnRep_affineAnQuotRep F n hn x.1).false heq.some
    · let _ : (affineAnQuotRep F n hn).IsIrreducible := isIrreducible_affineAnQuotRep F n hn
      let _ : (affineAnRep F n hn y.1).IsIrreducible := isIrreducible_affineAnRep F n hn y.2
      obtain ⟨-, -, heq⟩ := mainTheorem2 (closure_affineAnGens n)
        (isReflectionRep_affineAnQuotRep F n hn) (isReflectionRep_affineAnRep F n hn y.1)
        d₁.2.1 (by rw [hdim_Q]; exact d₁.2.2) d₂.2.1 (by rw [hdim_V]; exact d₂.2.2) ⟨e⟩
      exact (isEmpty_equiv_affineAnRep_affineAnQuotRep F n hn y.1).false heq.some.symm
    · let _ : (affineAnQuotRep F n hn).IsIrreducible := isIrreducible_affineAnQuotRep F n hn
      obtain ⟨hd_eq, -, -⟩ := mainTheorem2 (closure_affineAnGens n)
        (isReflectionRep_affineAnQuotRep F n hn) (isReflectionRep_affineAnQuotRep F n hn)
        d₁.2.1 (by rw [hdim_Q]; exact d₁.2.2) d₂.2.1 (by rw [hdim_Q]; exact d₂.2.2) ⟨e⟩
      exact hpq (congrArg Sum.inr (Subtype.ext hd_eq))

/-- For every `n ≥ 1`, the parameter space `AffineAnExtParam ℂ n` is uncountable. -/
theorem uncountable_affineAnExtParam_complex (n : ℕ) (hn : 1 ≤ n) :
    Uncountable (AffineAnExtParam ℂ n) := by
  let d₀ : {d : ℕ // 1 ≤ d ∧ d ≤ n} := ⟨1, le_rfl, hn⟩
  let f : ℝ → AffineAnExtParam ℂ n := fun r ↦
    let z : ℂ := (r : ℂ) + Complex.I
    have hz0 : z ≠ 0 := fun h ↦ by
      have him := congrArg Complex.im h
      simp [z] at him
    have hz1 : Units.mk0 z hz0 ≠ 1 := fun h ↦ by
      have him := congrArg Complex.im (congrArg Units.val h)
      simp [z] at him
    Sum.inl (⟨Units.mk0 z hz0, hz1⟩, d₀)
  refine Function.Injective.uncountable (f := f) fun r₁ r₂ h ↦ ?_
  have h1 := congrArg (fun x ↦ Complex.re (Units.val x.1.1)) (Sum.inl.inj h)
  simpa [f] using h1

/-- Applying Theorems 1.2 and 1.3 to the affine Weyl group `\widetilde{A}_n` (`n ≥ 2`) over `ℂ`
yields an uncountable family of irreducible and pairwise non-isomorphic simple
`AffineAnGroup n`-modules (Section 1.2, line 190). -/
theorem affineAnExtRep_uncountable_simple_complex (n : ℕ) (hn : 2 ≤ n) :
    Uncountable (AffineAnExtParam ℂ n) ∧
      (∀ p : AffineAnExtParam ℂ n, (affineAnExtRep ℂ n hn p).IsIrreducible) ∧
      Pairwise fun p q : AffineAnExtParam ℂ n ↦
        IsEmpty ((affineAnExtRep ℂ n hn p).Equiv (affineAnExtRep ℂ n hn q)) :=
  ⟨uncountable_affineAnExtParam_complex n (by omega),
    affineAnExtRep_isIrreducible_and_pairwise_noniso ℂ n hn⟩

/-- Intended-domain non-vacuity check at `n = 2`, `d = 2` over `ℚ`: `V_2` and `V_3` are
3-dimensional irreducible reflection representations of `AffineAnGroup 2`, their second exterior
powers (exercising the `2 ≤ d ≤ dim V - 1` walk-ratio reconstruction regime) are both irreducible
and non-isomorphic, and `mainTheorem2` applies non-vacuously at `d₁ = d₂ = 2`. -/
theorem affineAn_rank2_nonvacuity :
    let x₂ : ℚˣ := Units.mk0 2 (by norm_num)
    let x₃ : ℚˣ := Units.mk0 3 (by norm_num)
    let ρ₂ := affineAnRep ℚ 2 (by decide) x₂
    let ρ₃ := affineAnRep ℚ 2 (by decide) x₃
    (ρ₂.exteriorPower 2).IsIrreducible ∧
      (ρ₃.exteriorPower 2).IsIrreducible ∧
      IsEmpty ((ρ₂.exteriorPower 2).Equiv (ρ₃.exteriorPower 2)) ∧
      (Nonempty ((ρ₂.exteriorPower 2).Equiv (ρ₂.exteriorPower 2)) →
        2 = 2 ∧ Module.finrank ℚ (Fin 3 → ℚ) = Module.finrank ℚ (Fin 3 → ℚ) ∧
          Nonempty (ρ₂.Equiv ρ₂)) := by
  intro x₂ x₃ ρ₂ ρ₃
  have hx₂ : x₂ ≠ 1 := fun h ↦ by
    have hv : (2 : ℚ) = 1 := congrArg Units.val h; norm_num at hv
  have hx₃ : x₃ ≠ 1 := fun h ↦ by
    have hv : (3 : ℚ) = 1 := congrArg Units.val h; norm_num at hv
  have hx₂₃ : x₂ ≠ x₃ := fun h ↦ by
    have hv : (2 : ℚ) = 3 := congrArg Units.val h; norm_num at hv
  let _ : ρ₂.IsIrreducible := isIrreducible_affineAnRep ℚ 2 (by decide) hx₂
  have hfam := affineAnExtRep_isIrreducible_and_pairwise_noniso ℚ 2 (by decide)
  have hp₂ : (affineAnExtRep ℚ 2 (by decide)
      (Sum.inl (⟨x₂, hx₂⟩, ⟨2, by omega, by omega⟩))).IsIrreducible :=
    hfam.1 (Sum.inl (⟨x₂, hx₂⟩, ⟨2, by omega, by omega⟩))
  have hp₃ : (affineAnExtRep ℚ 2 (by decide)
      (Sum.inl (⟨x₃, hx₃⟩, ⟨2, by omega, by omega⟩))).IsIrreducible :=
    hfam.1 (Sum.inl (⟨x₃, hx₃⟩, ⟨2, by omega, by omega⟩))
  have hp₂₃ : (Sum.inl (⟨x₂, hx₂⟩, ⟨2, by omega, by omega⟩) : AffineAnExtParam ℚ 2) ≠
      Sum.inl (⟨x₃, hx₃⟩, ⟨2, by omega, by omega⟩) :=
    fun h ↦ hx₂₃ (congrArg Subtype.val (congrArg Prod.fst (Sum.inl.inj h)))
  have hiso_empty := hfam.2 hp₂₃
  rw [affineAnExtRep_inl] at hp₂ hp₃ hiso_empty
  refine ⟨hp₂, hp₃, hiso_empty, fun hiso ↦ ?_⟩
  have hdim : (2 : ℕ) ≤ Module.finrank ℚ (Fin 3 → ℚ) - 1 := by simp
  have hn2 : (2 : ℕ) ≤ 2 := le_rfl
  have hd1 : (1 : ℕ) ≤ 2 := by omega
  exact mainTheorem2 (closure_affineAnGens 2)
    (isReflectionRep_affineAnRep ℚ 2 hn2 x₂)
    (isReflectionRep_affineAnRep ℚ 2 hn2 x₂)
    hd1 hdim hd1 hdim hiso

end AffineAnApplication

end Papers.arxiv_2401_08215
