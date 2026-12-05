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

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.SupIndep
public import Mathlib.RepresentationTheory.Irreducible
public import Papers.arxiv_2401_08215.ExteriorPowers
public import Papers.arxiv_2401_08215.Preliminaries

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Papers.arxiv_2401_08215.MainTheorem1
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Numerical Constraints, Linear Independence Transfer, and Digraph Coincidence

This module formalizes the first three steps of the reconstruction argument from Section 5 of
Hongsheng Hu, "On exterior powers of reflection representations, II" (`arXiv:2401.08215`), over an
arbitrary field `F` (characteristic-free):

1. **Numerical constraints and eigenvalues**: isomorphic exterior powers `⋀[F]^d₁ V₁ ≃ ⋀[F]^d₂ V₂`
   (`1 ≤ dᵢ ≤ dim Vᵢ - 1`) in the presence of a generalized reflection force `d₁ = d₂`,
   `dim V₁ = dim V₂`, and equal reflection eigenvalues.
2. **Transfer of linear independence**: transport of direct-sum decompositions into intersections
   of `d` negative eigenspaces, transfer of `(d + 1)`-tuple independence, preservation of
   reflection-vector bases, and equivalence of linear independence for arbitrary families.
3. **Coincidence of associated digraphs**: reflection coefficients (`reflCoeff`), order-independent
   isomorphism ratio coefficients (`isoRatioCoeff`), extending tuples, the fundamental ratio
   identity, simultaneous vanishing of reflection coefficients, equality of associated digraphs,
   and quotient identities.

## Main declarations

- `Papers.arxiv_2401_08215.nonempty_of_isIrreducible_of_two_le_finrank`,
  `Papers.arxiv_2401_08215.eq_of_equiv_exteriorPower_of_reflection`,
  `Papers.arxiv_2401_08215.prop_num`
- `Papers.arxiv_2401_08215.iSupIndep_iInf_extNegEigenspace_left`,
  `Papers.arxiv_2401_08215.iSup_iInf_extNegEigenspace_left_eq_top`,
  `Papers.arxiv_2401_08215.iSupIndep_iInf_extNegEigenspace_right`,
  `Papers.arxiv_2401_08215.iSup_iInf_extNegEigenspace_right_eq_top`,
  `Papers.arxiv_2401_08215.linearIndependent_right_of_succ`,
  `Papers.arxiv_2401_08215.basis_right_of_basis_left`,
  `Papers.arxiv_2401_08215.basis_iff_basis`,
  `Papers.arxiv_2401_08215.linearIndependent_iff_linearIndependent`,
  `Papers.arxiv_2401_08215.not_collinear_iff`,
  `Papers.arxiv_2401_08215.exists_smul_eq_iff`
- `Papers.arxiv_2401_08215.reflCoeff`,
  `Papers.arxiv_2401_08215.apply_eq_add_reflCoeff_smul`,
  `Papers.arxiv_2401_08215.reflCoeff_eq_zero_iff_apply_eq`,
  `Papers.arxiv_2401_08215.assocDigraph_adj_iff_reflCoeff_ne_zero`
- `Papers.arxiv_2401_08215.existsUnique_apply_ιMulti_eq_smul_right`,
  `Papers.arxiv_2401_08215.isoRatioCoeff`,
  `Papers.arxiv_2401_08215.apply_ιMulti_eq_isoRatioCoeff_smul`,
  `Papers.arxiv_2401_08215.isoRatioCoeff_ne_zero_of_linearIndependent`,
  `Papers.arxiv_2401_08215.isoRatioCoeff_eq_zero_of_not_linearIndependent`,
  `Papers.arxiv_2401_08215.isoRatioCoeff_eq_of_apply_ιMulti`,
  `Papers.arxiv_2401_08215.isoRatioCoeff_comp_equiv`
- `Papers.arxiv_2401_08215.exists_extending_tuple`,
  `Papers.arxiv_2401_08215.linearIndependent_cons_of_not_pair`,
  `Papers.arxiv_2401_08215.linearIndependent_cons_of_extending_tuple`,
  `Papers.arxiv_2401_08215.isoRatioCoeff_mul_reflCoeff_eq`,
  `Papers.arxiv_2401_08215.reflCoeff_eq_zero_iff`,
  `Papers.arxiv_2401_08215.reflCoeff_ne_zero_iff`,
  `Papers.arxiv_2401_08215.assocDigraph_eq`,
  `Papers.arxiv_2401_08215.div_reflCoeff_eq_div_isoRatioCoeff_of_forward`,
  `Papers.arxiv_2401_08215.div_reflCoeff_eq_div_isoRatioCoeff_of_backward`,
  `Papers.arxiv_2401_08215.div_reflCoeff_eq_div_isoRatioCoeff`

## Source correspondence

- `ext-powers-II.tex`:
  - `\label{subsec-pre-num}`, `\label{prop-num}`: `eq_of_equiv_exteriorPower_of_reflection`,
    `prop_num`.
  - `\label{lem-com-eigen-decomp}`: `iSupIndep_iInf_extNegEigenspace_left`,
    `iSup_iInf_extNegEigenspace_left_eq_top`, `iSupIndep_iInf_extNegEigenspace_right`,
    `iSup_iInf_extNegEigenspace_right_eq_top`.
  - `\label{lem-corr-basis}`: `linearIndependent_right_of_succ`.
  - `\label{prop-corr-basis}`: `basis_right_of_basis_left`, `basis_iff_basis`.
  - `\label{prop-tran-lin-ind}`: `linearIndependent_iff_linearIndependent`, `not_collinear_iff`,
    `exists_smul_eq_iff`.
  - `\label{subsec-coinc-digraphs}`, `\label{rmk-zeta-inde}`: `reflCoeff`, `isoRatioCoeff`,
    `apply_ιMulti_eq_isoRatioCoeff_smul`, `isoRatioCoeff_comp_equiv`.
  - `\label{lem-same-digraph}`: `exists_extending_tuple`.
  - `\label{lem-same-digraph-2}`: `isoRatioCoeff_mul_reflCoeff_eq`.
  - `\label{cor-x-y}`: `reflCoeff_eq_zero_iff`, `assocDigraph_eq`.
  - `\label{cor-same-digraph-2}`: `div_reflCoeff_eq_div_isoRatioCoeff_of_forward`,
    `div_reflCoeff_eq_div_isoRatioCoeff_of_backward`, `div_reflCoeff_eq_div_isoRatioCoeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08215

/-! ### Private combinatorics and exterior-algebra helpers -/

section PrivateHelpers

private lemma choose_lt_choose_left {a b k : ℕ} (hk : 1 ≤ k) (hka : k ≤ a) (hab : a < b) :
    a.choose k < b.choose k := by
  have hstep : a.choose k < (a + 1).choose k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
  exact lt_of_lt_of_le hstep (Nat.choose_le_choose k (by omega))

private lemma finrank_eq_of_equiv_exteriorPower_same_degree {F W V₁ V₂ : Type*}
    [Field F] [Monoid W] [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    {ρ₁ : Representation F W V₁} {ρ₂ : Representation F W V₂}
    {d : ℕ} (hd_lo : 1 ≤ d) (hd_hi : d ≤ Module.finrank F V₁)
    (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)) :
    Module.finrank F V₁ = Module.finrank F V₂ := by
  have hdim : (Module.finrank F V₁).choose d = (Module.finrank F V₂).choose d := by
    have h := ψ.toLinearEquiv.finrank_eq
    rwa [exteriorPower.finrank_eq, exteriorPower.finrank_eq] at h
  have hpos : 0 < (Module.finrank F V₂).choose d := hdim ▸ Nat.choose_pos hd_hi
  have hd_le₂ : d ≤ Module.finrank F V₂ := by
    by_contra hlt
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)] at hpos
    exact lt_irrefl 0 hpos
  rcases lt_trichotomy (Module.finrank F V₁) (Module.finrank F V₂) with hlt | heq | hgt
  · exact absurd hdim (Nat.ne_of_lt (choose_lt_choose_left hd_lo hd_hi hlt))
  · exact heq
  · exact absurd hdim.symm (Nat.ne_of_lt (choose_lt_choose_left hd_lo hd_le₂ hgt))

private noncomputable def powersetCardOrderEquiv {ι : Type*} [LinearOrder ι] {d : ℕ}
    (K : Set.powersetCard ι d) : Fin d ≃ K.val :=
  let emb : Fin d ↪o ι := Set.powersetCard.ofFinEmbEquiv.symm K
  let f : Fin d → K.val := fun k ↦
    ⟨emb k, (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem K (emb k)).mp ⟨k, rfl⟩⟩
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h ↦ emb.injective (congrArg Subtype.val h),
     by rw [Fintype.card_fin, Fintype.card_coe, K.prop]⟩

private lemma ιMulti_eq_sign_smul_ιMulti_family {F V ι : Type*} [Field F]
    [AddCommGroup V] [Module F V] [LinearOrder ι] {d : ℕ}
    (v : ι → V) (K : Set.powersetCard ι d) (eK : Fin d ≃ K.val) :
    ∃ u : ℤˣ, exteriorPower.ιMulti F d (fun k : Fin d ↦ v (eK k).1) =
        u • exteriorPower.ιMulti_family F d v K := by
  let eOrd : Fin d ≃ K.val := powersetCardOrderEquiv K
  let σ : Equiv.Perm (Fin d) := eK.trans eOrd.symm
  have hcomp : (fun k : Fin d ↦ v (eK k).1) =
      (fun k : Fin d ↦ v (Set.powersetCard.ofFinEmbEquiv.symm K k)) ∘ σ := by
    ext k; change v (eK k).1 = v (eOrd (eOrd.symm (eK k))).1; rw [Equiv.apply_symm_apply]
  exact ⟨Equiv.Perm.sign σ, by rw [hcomp, AlternatingMap.map_perm]; rfl⟩

private lemma int_unit_cast_ne_zero {F : Type*} [Field F] (u : ℤˣ) : ((u : ℤ) : F) ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma ιMulti_add_smul_const {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {d : ℕ} (v : Fin d → V) (c : Fin d → F) (w : V) :
    exteriorPower.ιMulti F d (fun r ↦ v r + c r • w) =
      exteriorPower.ιMulti F d v +
        ∑ r : Fin d, c r • exteriorPower.ιMulti F d (Function.update v r w) := by
  change exteriorPower.ιMulti F d (v + fun r ↦ c r • w) = _
  rw [AlternatingMap.map_add_univ]
  let T : Finset (Finset (Fin d)) :=
    insert Finset.univ (Finset.univ.image fun r : Fin d ↦ Finset.univ.erase r)
  have hzero : ∀ s ∈ (Finset.univ : Finset (Finset (Fin d))), s ∉ T →
      exteriorPower.ιMulti F d (s.piecewise v fun r ↦ c r • w) = 0 := by
    intro s _ hsT
    have hne_univ : s ≠ Finset.univ := fun h ↦ hsT (h ▸ Finset.mem_insert_self _ _)
    have hne_erase : ∀ r : Fin d, s ≠ Finset.univ.erase r := fun r h ↦
      hsT (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h.symm⟩))
    have hc0 : sᶜ.card ≠ 0 := fun h0 ↦ hne_univ <| by
      have hce : sᶜ = ∅ := Finset.card_eq_zero.mp h0
      ext x; simpa using (hce ▸ Finset.notMem_empty x : x ∉ sᶜ)
    have hc1 : sᶜ.card ≠ 1 := fun h1 ↦ by
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
      apply hne_erase r; ext x
      have hx : x ∈ sᶜ ↔ x = r := by rw [hr, Finset.mem_singleton]
      simp only [Finset.mem_compl] at hx; simp [Finset.mem_erase, ← hx]
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < sᶜ.card by omega)
    rw [Finset.mem_compl] at hi hj
    let u : Fin d → V := s.piecewise v fun r ↦ c r • w
    have hu : u = Function.update (Function.update u i (c i • w)) j (c j • w) := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [u, hj]
      · by_cases hki : k = i
        · subst hki; simp [u, hi, hkj]
        · simp [hkj, hki]
    change exteriorPower.ιMulti F d u = 0
    rw [hu, AlternatingMap.map_update_smul, Function.update_comm hij,
      AlternatingMap.map_update_smul]
    have hrep : exteriorPower.ιMulti F d (Function.update (Function.update u j w) i w) = 0 := by
      refine (exteriorPower.ιMulti F d).map_eq_zero_of_eq _ (i := i) (j := j) ?_ hij
      rw [Function.update_self, Function.update_of_ne hij.symm, Function.update_self]
    rw [hrep, smul_zero, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ T) hzero]
  have huniv_not : (Finset.univ : Finset (Fin d)) ∉
      Finset.univ.image (fun r : Fin d ↦ Finset.univ.erase r) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro r h; exact (Finset.mem_erase.mp (h.symm ▸ Finset.mem_univ r)).1 rfl
  rw [Finset.sum_insert huniv_not]
  congr 1
  · congr 1; ext r; simp
  · have hinj : Set.InjOn (fun r : Fin d ↦ (Finset.univ : Finset (Fin d)).erase r)
        (Finset.univ : Finset (Fin d)) := by
      intro r₁ _ r₂ _ h; dsimp only at h; by_contra hne
      have : r₁ ∈ (Finset.univ : Finset (Fin d)).erase r₂ :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₁⟩
      rw [← h] at this; exact (Finset.mem_erase.mp this).1 rfl
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hupd : (Finset.univ.erase r).piecewise v (fun k ↦ c k • w) =
        Function.update v r (c r • w) := by
      ext k; by_cases hk : k = r <;> simp [hk]
    rw [hupd, AlternatingMap.map_update_smul]

private lemma not_linearIndependent_pair_iff_exists_smul {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    ¬ LinearIndependent F ![u, v] ↔ ∃ c : F, v = c • u := by
  have h0 : (![u, v] : Fin 2 → V) 0 = u := rfl
  have h1 : (![u, v] : Fin 2 → V) 1 = v := rfl
  rw [linearIndependent_fin2, h0, h1]
  constructor
  · intro hnot
    have hex : ∃ a : F, a • v = u := by
      by_contra hall
      push Not at hall
      exact hnot ⟨hv, hall⟩
    obtain ⟨a, ha⟩ := hex
    have ha0 : a ≠ 0 := fun h ↦ hu (by simpa [h] using ha.symm)
    exact ⟨a⁻¹, by rw [← ha, inv_smul_smul₀ ha0]⟩
  · rintro ⟨c, hc⟩ ⟨_, hall⟩
    have hc0 : c ≠ 0 := fun h ↦ hv (by simpa [h] using hc)
    exact hall c⁻¹ (by rw [hc, inv_smul_smul₀ hc0])

private lemma comp_pair_eq {α β : Type*} (f : α → β) (x y : α) : f ∘ ![x, y] = ![f x, f y] := by
  ext k; fin_cases k <;> rfl

private def omitOneIdx {d' : ℕ} : Fin (d' + 1) → Fin (d' + 2) :=
  Fin.cases 0 (fun k ↦ k.succ.succ)

private lemma omitOneIdx_injective {d' : ℕ} : Function.Injective (@omitOneIdx d') := by
  intro r₁ r₂
  refine Fin.cases ?_ (fun k₁ ↦ ?_) r₁ <;> refine Fin.cases ?_ (fun k₂ ↦ ?_) r₂ <;> intro h <;>
    simp only [omitOneIdx, Fin.cases_zero, Fin.cases_succ] at h
  · rfl
  · exact absurd h.symm (Fin.succ_ne_zero _)
  · exact absurd h (Fin.succ_ne_zero _)
  · exact congrArg Fin.succ (Fin.succ_injective _ (Fin.succ_injective _ h))

private lemma omitOneIdx_ne_one {d' : ℕ} (r : Fin (d' + 1)) : omitOneIdx r ≠ Fin.succ 0 := by
  refine Fin.cases ?_ (fun k ↦ ?_) r <;> intro h <;>
    simp only [omitOneIdx, Fin.cases_zero, Fin.cases_succ] at h
  · exact Fin.succ_ne_zero 0 h.symm
  · exact Fin.succ_ne_zero k (Fin.succ_injective _ h)

private lemma update_cons_zero {α : Type*} {d' : ℕ} (i j : α) (f : Fin d' → α) :
    Function.update (Fin.cons i f : Fin (d' + 1) → α) 0 j = (Fin.cons j f : Fin (d' + 1) → α) := by
  ext r; refine Fin.cases ?_ (fun k ↦ ?_) r <;> simp

private lemma cons_injective {α : Type*} {d' : ℕ} {x : α} {f : Fin d' → α}
    (hf : Function.Injective f) (hxf : ∀ k, f k ≠ x) :
    Function.Injective (Fin.cons x f : Fin (d' + 1) → α) := by
  intro a b
  refine Fin.cases ?_ (fun k₁ ↦ ?_) a <;> refine Fin.cases ?_ (fun k₂ ↦ ?_) b <;> intro h <;>
    simp only [Fin.cons_zero, Fin.cons_succ] at h
  · rfl
  · exact absurd h.symm (hxf k₂)
  · exact absurd h (hxf k₁)
  · exact congrArg Fin.succ (hf h)

end PrivateHelpers

/-! ### Preliminary numerical results and reflection eigenvalues -/

section NumericalResults

/-- If a finite generating set `S` of a group `W` acts via an irreducible representation `ρ` on a
space `V` with `2 ≤ Module.finrank F V`, then `S` is nonempty. -/
theorem nonempty_of_isIrreducible_of_two_le_finrank {F W V : Type*} [Field F] [Group W]
    [AddCommGroup V] [Module F V]
    {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ : Representation F W V} [hρ_irr : ρ.IsIrreducible]
    (hdim : 2 ≤ Module.finrank F V) :
    S.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have htriv : ∀ w : W, w = 1 := fun w ↦ by
    have hbot : (⊥ : Subgroup W) = ⊤ := by simpa [hemp] using hS_gen
    exact Subgroup.mem_bot.mp (hbot.symm ▸ Subgroup.mem_top w)
  have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let T : Subrepresentation ρ :=
    ⟨Submodule.span F {v}, fun w x hx ↦ by rw [htriv w, map_one]; exact hx⟩
  rcases eq_bot_or_eq_top T with hbot | htop
  · have hEq : Submodule.span F {v} = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    exact hv ((Submodule.mem_bot F).mp (hEq ▸ Submodule.subset_span (Set.mem_singleton v)))
  · have hEq : Submodule.span F {v} = ⊤ := congrArg Subrepresentation.toSubmodule htop
    have h1 : Module.finrank F V = 1 := by
      rw [← finrank_top F V, ← hEq, finrank_span_singleton hv]
    omega

/-- If two finite-dimensional representations `ρ₁` and `ρ₂` of a monoid `W` have isomorphic
exterior powers `⋀[F]^d₁ V₁ ≃ ⋀[F]^d₂ V₂` with `1 ≤ dᵢ ≤ Module.finrank F Vᵢ - 1`, and an element
`s : W` acts as a generalized reflection on both spaces, then `d₁ = d₂`,
`Module.finrank F V₁ = Module.finrank F V₂`, and the reflection eigenvalues of `ρ₁ s` and `ρ₂ s`
coincide. -/
theorem eq_of_equiv_exteriorPower_of_reflection {F W V₁ V₂ : Type*} [Field F] [Monoid W]
    [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    {ρ₁ : Representation F W V₁} {ρ₂ : Representation F W V₂}
    {d₁ d₂ : ℕ} (hd₁_lo : 1 ≤ d₁) (hd₁_hi : d₁ ≤ Module.finrank F V₁ - 1)
    (hd₂_lo : 1 ≤ d₂) (hd₂_hi : d₂ ≤ Module.finrank F V₂ - 1)
    (ψ : (ρ₁.exteriorPower d₁).Equiv (ρ₂.exteriorPower d₂))
    {s : W} (hs₁ : IsGeneralizedReflection (ρ₁ s)) (hs₂ : IsGeneralizedReflection (ρ₂ s)) :
    d₁ = d₂ ∧ Module.finrank F V₁ = Module.finrank F V₂ ∧ hs₁.eigenvalue = hs₂.eigenvalue := by
  have hpos_eq : Module.finrank F (extPosEigenspace (ρ₁ s) d₁) =
      Module.finrank F (extPosEigenspace (ρ₂ s) d₂) := finrank_extPosEigenspace_eq_of_equiv ψ s
  have hpos_choose : (Module.finrank F V₁ - 1).choose d₁ = (Module.finrank F V₂ - 1).choose d₂ := by
    rwa [finrank_extPosEigenspace hs₁ d₁, finrank_extPosEigenspace hs₂ d₂] at hpos_eq
  have htot : Module.finrank F (⋀[F]^d₁ V₁) = Module.finrank F (⋀[F]^d₂ V₂) :=
    ψ.toLinearEquiv.finrank_eq
  have hsum₁ :=
    Submodule.finrank_add_eq_of_isCompl (isCompl_extPosEigenspace_extNegEigenspace hs₁ d₁)
  have hsum₂ :=
    Submodule.finrank_add_eq_of_isCompl (isCompl_extPosEigenspace_extNegEigenspace hs₂ d₂)
  have hneg_eq : Module.finrank F (extNegEigenspace hs₁ d₁) =
      Module.finrank F (extNegEigenspace hs₂ d₂) := by omega
  have hneg_choose : (Module.finrank F V₁ - 1).choose (d₁ - 1) =
      (Module.finrank F V₂ - 1).choose (d₂ - 1) := by
    rwa [finrank_extNegEigenspace hs₁ hd₁_lo, finrank_extNegEigenspace hs₂ hd₂_lo] at hneg_eq
  obtain ⟨hn_eq, hd_eq⟩ := eq_of_choose_pred_eq hd₁_lo hd₁_hi hd₂_lo hd₂_hi hpos_choose hneg_choose
  refine ⟨hd_eq, hn_eq, ?_⟩
  obtain ⟨v, hv_mem, hv_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (extNegEigenspace_ne_bot hs₁ hd₁_lo (by omega))
  rw [mem_extNegEigenspace_iff] at hv_mem
  have hψv_ne : ψ v ≠ 0 := fun h0 ↦ hv_ne (ψ.toLinearEquiv.injective (by simpa using h0))
  have hψv_act : exteriorPower.map d₂ (ρ₂ s) (ψ v) = ψ (exteriorPower.map d₁ (ρ₁ s) v) := by
    simpa [Representation.exteriorPower_apply] using
      (LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' s) v).symm
  have hψv_eig : ψ v ∈ Module.End.eigenspace (exteriorPower.map d₂ (ρ₂ s)) hs₁.eigenvalue := by
    rw [Module.End.mem_eigenspace_iff, hψv_act, hv_mem, map_smul]
  have heig_ne : Module.End.eigenspace (exteriorPower.map d₂ (ρ₂ s)) hs₁.eigenvalue ≠ ⊥ :=
    fun hbot ↦ hψv_ne ((Submodule.mem_bot F).mp (hbot ▸ hψv_eig))
  exact (ext_eigenvalue_eq_one_or_eigenvalue hs₂ d₂ heig_ne).resolve_left hs₁.eigenvalue_ne_one

/-- If two finite-dimensional reflection representations `(V₁, ρ₁)` and `(V₂, ρ₂)` with respect to
a nonempty finite set `S` have isomorphic exterior powers `⋀[F]^d₁ V₁ ≃ ⋀[F]^d₂ V₂` with
`1 ≤ dᵢ ≤ Module.finrank F Vᵢ - 1`, then `d₁ = d₂`, `Module.finrank F V₁ = Module.finrank F V₂`,
and the reflection eigenvalues of `ρ₁ s` and `ρ₂ s` agree for every `s ∈ S`. -/
theorem prop_num {F W V₁ V₂ : Type*} [Field F] [Group W]
    [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    {S : Finset W} (hS_ne : S.Nonempty)
    {ρ₁ : Representation F W V₁} {ρ₂ : Representation F W V₂}
    (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {d₁ d₂ : ℕ} (hd₁_lo : 1 ≤ d₁) (hd₁_hi : d₁ ≤ Module.finrank F V₁ - 1)
    (hd₂_lo : 1 ≤ d₂) (hd₂_hi : d₂ ≤ Module.finrank F V₂ - 1)
    (ψ : (ρ₁.exteriorPower d₁).Equiv (ρ₂.exteriorPower d₂)) :
    d₁ = d₂ ∧ Module.finrank F V₁ = Module.finrank F V₂ ∧
      ∀ i : S, (hρ₁ i.1 i.2).eigenvalue = (hρ₂ i.1 i.2).eigenvalue := by
  obtain ⟨s₀, hs₀⟩ := hS_ne
  have h₀ := eq_of_equiv_exteriorPower_of_reflection hd₁_lo hd₁_hi hd₂_lo hd₂_hi ψ
    (hρ₁ s₀ hs₀) (hρ₂ s₀ hs₀)
  exact ⟨h₀.1, h₀.2.1, fun i ↦
    (eq_of_equiv_exteriorPower_of_reflection hd₁_lo hd₁_hi hd₂_lo hd₂_hi ψ
      (hρ₁ i.1 i.2) (hρ₂ i.1 i.2)).2.2⟩

end NumericalResults

/-! ### Transfer of linear independence of reflection vectors -/

section LinearIndependenceTransfer

variable {F W V₁ V₂ : Type*} [Field F] [Group W]
variable [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
variable [AddCommGroup V₂] [Module F V₂]

private lemma exists_basis_supset_of_linearIndepOn
    {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ : Representation F W V₁} [ρ.IsIrreducible] (hρ : IsReflectionRep S ρ)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i))
    (hdim : 2 ≤ Module.finrank F V₁) {K : Set S} (hK : LinearIndepOn F α K) :
    ∃ I : Finset S, K ⊆ (I : Set S) ∧
      LinearIndependent F (fun i : I ↦ α i.1) ∧
      Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤ := by
  classical
  have hS_ne : S.Nonempty := nonempty_of_isIrreducible_of_two_le_finrank (ρ := ρ) hS_gen hdim
  have hspan_top : Submodule.span F (Set.range α) = ⊤ :=
    span_reflectionVectors_eq_top hS_ne hS_gen hρ hα
  obtain ⟨Iset, -, hsub, hspan_I, hind_I⟩ :=
    exists_linearIndepOn_extension hK (Set.subset_univ K)
  let I : Finset S := Iset.toFinset
  have hI_ind : LinearIndependent F fun i : I ↦ α i.1 :=
    hind_I.comp (fun i : I ↦ ⟨i.1, Set.mem_toFinset.mp i.2⟩)
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  refine ⟨I, (Set.coe_toFinset Iset).symm ▸ hsub, hI_ind, ?_⟩
  rw [eq_top_iff, ← hspan_top, Submodule.span_le]
  have hrangeI : α '' Iset = Set.range fun i : I ↦ α i.1 := by
    ext v; simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨x, hx, hv⟩ ↦ ⟨⟨x, Set.mem_toFinset.mpr hx⟩, hv⟩,
      fun ⟨x, hv⟩ ↦ ⟨x.1, Set.mem_toFinset.mp x.2, hv⟩⟩
  rw [← Set.image_univ, ← hrangeI]
  exact hspan_I

private lemma iInf_extNegEigenspace_eq_span_basis_vec
    {S : Finset W} {ρ₁ : Representation F W V₁} (hρ₁ : IsReflectionRep S ρ₁)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {I : Finset S} [LinearOrder I]
    (hind : LinearIndependent F fun i : I ↦ α i.1)
    (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤)
    (d : ℕ) (J : {J : Finset I // J.card = d}) :
    (⨅ i ∈ J.1, extNegEigenspace (hρ₁ i.1.1 i.1.2) d) =
      Submodule.span F
        {(basisOfWeaklyConnectedSubset hind hspan).exteriorPower d
          ⟨J.1, Set.powersetCard.mem_iff.mpr J.2⟩} := by
  let t : Set.powersetCard I d := ⟨J.1, Set.powersetCard.mem_iff.mpr J.2⟩
  let et : Fin d ≃ J.1 := powersetCardOrderEquiv t
  have hind_J : LinearIndependent F fun i : J.1 ↦ α i.1.1 :=
    hind.comp (fun i : J.1 ↦ i.1) Subtype.val_injective
  have hbasis_eq : (basisOfWeaklyConnectedSubset hind hspan).exteriorPower d t =
      exteriorPower.ιMulti F d (fun k : Fin d ↦ α (et k).1.1) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    congr 1; ext k; exact basisOfWeaklyConnectedSubset_apply hind hspan _
  rw [hbasis_eq]
  exact iInf_extNegEigenspace_finset_eq_span_ιMulti
    (fun i : I ↦ hρ₁ i.1.1 i.1.2) (fun i _ ↦ hα i.1) hind_J et

/-- If `{α i | i ∈ I}` is a basis of `V₁` consisting of reflection vectors of `ρ₁`, then the
intersections `⨅ i ∈ J, extNegEigenspace (hρ₁ i.1.1 i.1.2) d` over all `d`-element subsets
`J ⊆ I` are `iSupIndep` in `⋀[F]^d V₁`. -/
theorem iSupIndep_iInf_extNegEigenspace_left
    {S : Finset W} {ρ₁ : Representation F W V₁} (hρ₁ : IsReflectionRep S ρ₁)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {I : Finset S} (hind : LinearIndependent F fun i : I ↦ α i.1)
    (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤) (d : ℕ) :
    iSupIndep fun J : {J : Finset I // J.card = d} ↦
      ⨅ i ∈ J.1, extNegEigenspace (hρ₁ i.1.1 i.1.2) d := by
  classical
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let B := (basisOfWeaklyConnectedSubset hind hspan).exteriorPower d
  let e : {J : Finset I // J.card = d} ≃ Set.powersetCard I d :=
    ⟨fun J ↦ ⟨J.1, Set.powersetCard.mem_iff.mpr J.2⟩,
     fun t ↦ ⟨t.val, Set.powersetCard.mem_iff.mp t.prop⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfun : (fun J : {J : Finset I // J.card = d} ↦
      ⨅ i ∈ J.1, extNegEigenspace (hρ₁ i.1.1 i.1.2) d) =
      fun J ↦ Submodule.span F {B (e J)} :=
    funext fun J ↦ iInf_extNegEigenspace_eq_span_basis_vec hρ₁ hα hind hspan d J
  rw [hfun]
  exact (B.linearIndependent.comp e e.injective).iSupIndep_span_singleton

/-- If `{α i | i ∈ I}` is a basis of `V₁` consisting of reflection vectors of `ρ₁`, then the
intersections `⨅ i ∈ J, extNegEigenspace (hρ₁ i.1.1 i.1.2) d` over all `d`-element subsets
`J ⊆ I` span `⋀[F]^d V₁`. -/
theorem iSup_iInf_extNegEigenspace_left_eq_top
    {S : Finset W} {ρ₁ : Representation F W V₁} (hρ₁ : IsReflectionRep S ρ₁)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {I : Finset S} (hind : LinearIndependent F fun i : I ↦ α i.1)
    (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤) (d : ℕ) :
    (⨆ J : {J : Finset I // J.card = d}, ⨅ i ∈ J.1, extNegEigenspace (hρ₁ i.1.1 i.1.2) d) = ⊤ := by
  classical
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let B := (basisOfWeaklyConnectedSubset hind hspan).exteriorPower d
  let e : {J : Finset I // J.card = d} ≃ Set.powersetCard I d :=
    ⟨fun J ↦ ⟨J.1, Set.powersetCard.mem_iff.mpr J.2⟩,
     fun t ↦ ⟨t.val, Set.powersetCard.mem_iff.mp t.prop⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfun : (fun J : {J : Finset I // J.card = d} ↦
      ⨅ i ∈ J.1, extNegEigenspace (hρ₁ i.1.1 i.1.2) d) =
      fun J ↦ Submodule.span F {B (e J)} :=
    funext fun J ↦ iInf_extNegEigenspace_eq_span_basis_vec hρ₁ hα hind hspan d J
  rw [hfun, ← Submodule.span_iUnion]
  have hunion : (⋃ J : {J : Finset I // J.card = d}, ({B (e J)} : Set (⋀[F]^d V₁))) =
      Set.range B := by
    ext x; simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨fun ⟨J, hJ⟩ ↦ ⟨e J, hJ.symm⟩, fun ⟨t, ht⟩ ↦ ⟨e.symm t, by simp [ht]⟩⟩
  rw [hunion, B.span_eq]

/-- Transporting the decomposition of `⋀[F]^d V₁` along an equivalence
`ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)` when reflection eigenvalues match on `I`, the
intersections `⨅ i ∈ J, extNegEigenspace (hρ₂ i.1.1 i.1.2) d` over all `d`-element subsets
`J ⊆ I` are `iSupIndep` in `⋀[F]^d V₂`. -/
theorem iSupIndep_iInf_extNegEigenspace_right
    {S : Finset W} {ρ₁ : Representation F W V₁} {ρ₂ : Representation F W V₂}
    (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {I : Finset S} (hind : LinearIndependent F fun i : I ↦ α i.1)
    (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤)
    (hlam : ∀ i : I, (hρ₁ i.1.1 i.1.2).eigenvalue = (hρ₂ i.1.1 i.1.2).eigenvalue)
    {d : ℕ} (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)) :
    iSupIndep fun J : {J : Finset I // J.card = d} ↦
      ⨅ i ∈ J.1, extNegEigenspace (hρ₂ i.1.1 i.1.2) d := by
  have hmap := LinearMap.iSupIndep_map ψ.toLinearMap ψ.toLinearEquiv.injective
    (iSupIndep_iInf_extNegEigenspace_left hρ₁ hα hind hspan d)
  have hfun : (fun J : {J : Finset I // J.card = d} ↦
      (⨅ i ∈ J.1, extNegEigenspace (hρ₁ i.1.1 i.1.2) d).map ψ.toLinearMap) =
      fun J ↦ ⨅ i ∈ J.1, extNegEigenspace (hρ₂ i.1.1 i.1.2) d :=
    funext fun _ ↦ map_iInf_extNegEigenspace_finset_eq ψ (w := fun i : I ↦ i.1.1)
      (fun i ↦ hρ₁ i.1.1 i.1.2) (fun i ↦ hρ₂ i.1.1 i.1.2) (fun i _ ↦ hlam i)
  rwa [hfun] at hmap

/-- Transporting the decomposition of `⋀[F]^d V₁` along an equivalence
`ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)` when reflection eigenvalues match on `I`, the
intersections `⨅ i ∈ J, extNegEigenspace (hρ₂ i.1.1 i.1.2) d` over all `d`-element subsets
`J ⊆ I` span `⋀[F]^d V₂`. -/
theorem iSup_iInf_extNegEigenspace_right_eq_top
    {S : Finset W} {ρ₁ : Representation F W V₁} {ρ₂ : Representation F W V₂}
    (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {I : Finset S} (hind : LinearIndependent F fun i : I ↦ α i.1)
    (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤)
    (hlam : ∀ i : I, (hρ₁ i.1.1 i.1.2).eigenvalue = (hρ₂ i.1.1 i.1.2).eigenvalue)
    {d : ℕ} (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)) :
    (⨆ J : {J : Finset I // J.card = d}, ⨅ i ∈ J.1, extNegEigenspace (hρ₂ i.1.1 i.1.2) d) = ⊤ := by
  have hfun : (fun J : {J : Finset I // J.card = d} ↦
      ⨅ i ∈ J.1, extNegEigenspace (hρ₂ i.1.1 i.1.2) d) =
      fun J ↦ (⨅ i ∈ J.1, extNegEigenspace (hρ₁ i.1.1 i.1.2) d).map ψ.toLinearMap :=
    funext fun _ ↦ (map_iInf_extNegEigenspace_finset_eq ψ (w := fun i : I ↦ i.1.1)
      (fun i ↦ hρ₁ i.1.1 i.1.2) (fun i ↦ hρ₂ i.1.1 i.1.2) (fun i _ ↦ hlam i)).symm
  rw [hfun, ← Submodule.map_iSup,
    iSup_iInf_extNegEigenspace_left_eq_top hρ₁ hα hind hspan d,
    Submodule.map_top, LinearMap.range_eq_top.mpr ψ.toLinearEquiv.surjective]

variable [FiniteDimensional F V₂]

/-- If `ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)` is an equivalence of exterior powers
of two reflection representations and `α ∘ j` is a linearly independent `(d + 1)`-tuple of
reflection vectors in `V₁`, then `β ∘ j` is linearly independent in `V₂`. -/
theorem linearIndependent_right_of_succ
    {S : Finset W} {ρ₁ : Representation F W V₁} {ρ₂ : Representation F W V₂}
    (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    {d : ℕ} (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d))
    {j : Fin (d + 1) → S} (hind : LinearIndependent F (α ∘ j)) :
    LinearIndependent F (β ∘ j) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [Fintype.linearIndependent_iff]
    intro g hg i; rw [Fin.eq_zero i]; rw [Fin.sum_univ_one] at hg
    exact (smul_eq_zero.mp hg).resolve_right (hβ (j 0)).1
  · have hd_lo : 1 ≤ d := hd_pos
    have hcard_le : d + 1 ≤ Module.finrank F V₁ := by simpa using hind.fintype_card_le_finrank
    have hn_eq : Module.finrank F V₁ = Module.finrank F V₂ :=
      finrank_eq_of_equiv_exteriorPower_same_degree hd_lo (by omega) ψ
    have hlam : ∀ i : S, (hρ₁ i.1 i.2).eigenvalue = (hρ₂ i.1 i.2).eigenvalue :=
      (prop_num ⟨(j 0).1, (j 0).2⟩ hρ₁ hρ₂ hd_lo (by omega) hd_lo (by omega) ψ).2.2
    by_contra hdep
    obtain ⟨Kset, -, -, hspanK, hindK⟩ :=
      exists_linearIndepOn_extension (K := F) (v := β ∘ j) (s := ∅) (t := Set.univ)
        (linearIndepOn_empty F (β ∘ j)) (Set.empty_subset _)
    let K : Finset (Fin (d + 1)) := Kset.toFinset
    have hK_ind : LinearIndependent F fun r : K ↦ β (j r.1) :=
      hindK.comp (fun r : K ↦ ⟨r.1, Set.mem_toFinset.mp r.2⟩)
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hK_lt : K.card < d + 1 := by
      have hle : K.card ≤ d + 1 := by simpa using Finset.card_le_univ K
      by_contra hnot
      have huniv : K = Finset.univ := Finset.eq_univ_of_card K (by rw [Fintype.card_fin]; omega)
      let e : Fin (d + 1) ≃ K := Equiv.ofBijective (fun r ↦ ⟨r, huniv ▸ Finset.mem_univ r⟩)
        ⟨fun _ _ h ↦ Subtype.mk.inj h, fun r ↦ ⟨r.1, Subtype.ext rfl⟩⟩
      exact hdep (hK_ind.comp e e.injective)
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <|
      iInf_extNegEigenspace_finset_ne_bot (d := d) (fun r ↦ hρ₂ (j r).1 (j r).2)
        (fun r _ ↦ hβ (j r)) hK_ind (by omega) (by omega)
    have hv_all : v ∈ ⨅ r : Fin (d + 1), extNegEigenspace (hρ₂ (j r).1 (j r).2) d := by
      rw [Submodule.mem_iInf]
      intro r
      have hr_span : β (j r) ∈ Submodule.span F (Set.range fun t : K ↦ β (j t.1)) := by
        have hmem := hspanK ⟨r, Set.mem_univ r, rfl⟩
        have hrange : (β ∘ j) '' Kset = Set.range fun t : K ↦ β (j t.1) := by
          ext x; simp only [Set.mem_image, Function.comp_apply, Set.mem_range]
          exact ⟨fun ⟨t, ht, hx⟩ ↦ ⟨⟨t, Set.mem_toFinset.mpr ht⟩, hx⟩,
            fun ⟨t, hx⟩ ↦ ⟨t.1, Set.mem_toFinset.mp t.2, hx⟩⟩
        rwa [← hrange]
      exact iInf_extNegEigenspace_finset_le_of_mem_span (fun t ↦ hρ₂ (j t).1 (j t).2)
        (fun t _ ↦ hβ (j t)) hK_ind (hρ₂ (j r).1 (j r).2) (hβ (j r)) hr_span d hv_mem
    have hψv_mem : ψ.symm v ∈ ⨅ r : Fin (d + 1), extNegEigenspace (hρ₁ (j r).1 (j r).2) d :=
      map_iInf_extNegEigenspace_le ψ.symm.toIntertwiningMap (w := fun r ↦ (j r).1)
        (fun r ↦ hρ₂ (j r).1 (j r).2) (fun r ↦ hρ₁ (j r).1 (j r).2)
        (fun r ↦ (hlam (j r)).symm) ⟨v, hv_all, rfl⟩
    have hbot : (⨅ r : Fin (d + 1), extNegEigenspace (hρ₁ (j r).1 (j r).2) d) = ⊥ :=
      iInf_extNegEigenspace_eq_bot_of_lt (fun r ↦ hρ₁ (j r).1 (j r).2) (fun r ↦ hα (j r))
        hind (Nat.lt_succ_self d)
    rw [hbot, Submodule.mem_bot] at hψv_mem
    exact hv_ne (ψ.symm.toLinearEquiv.injective (by simpa using hψv_mem))

/-- If `1 ≤ d ≤ Module.finrank F V₁ - 1`, `ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)`,
and `{α i | i ∈ I}` is a basis of `V₁` consisting of reflection vectors of `ρ₁`, then
`{β i | i ∈ I}` is a basis of `V₂`. -/
theorem basis_right_of_basis_left
    {S : Finset W} {ρ₁ : Representation F W V₁} {ρ₂ : Representation F W V₂}
    (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    {d : ℕ} (hd_lo : 1 ≤ d) (hd_hi : d ≤ Module.finrank F V₁ - 1)
    (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d))
    {I : Finset S} (hind : LinearIndependent F fun i : I ↦ α i.1)
    (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤) :
    LinearIndependent F (fun i : I ↦ β i.1) ∧
      Submodule.span F (Set.range fun i : I ↦ β i.1) = ⊤ := by
  classical
  have hI_card : I.card = Module.finrank F V₁ := card_eq_finrank_of_basis_subset hind hspan
  have hS_ne : S.Nonempty := by
    obtain ⟨i, -⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
    exact ⟨i.1, i.2⟩
  have hn_eq : Module.finrank F V₁ = Module.finrank F V₂ :=
    finrank_eq_of_equiv_exteriorPower_same_degree hd_lo (by omega) ψ
  have hlam := (prop_num hS_ne hρ₁ hρ₂ hd_lo hd_hi hd_lo (by omega) ψ).2.2
  let U : Submodule F V₂ := Submodule.span F (Set.range fun i : I ↦ β i.1)
  have hU_top : U = ⊤ := by
    by_contra hU_ne
    have hU_lt : Module.finrank F U < Module.finrank F V₂ := Submodule.finrank_lt hU_ne
    have hle_range : ∀ J : {J : Finset I // J.card = d},
        (⨅ i ∈ J.1, extNegEigenspace (hρ₂ i.1.1 i.1.2) d) ≤
          LinearMap.range (exteriorPower.map d U.subtype) := by
      intro J
      have hsdiff_pos : 0 < ((Finset.univ : Finset I) \ J.1).card := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J.1)
        rw [Finset.card_univ, Fintype.card_coe, hI_card, J.2] at h; omega
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hsdiff_pos
      have hi₀_not : i₀ ∉ J.1 := (Finset.mem_sdiff.mp hi₀).2
      let J' : Finset I := insert i₀ J.1
      have hJ'_card : J'.card = d + 1 := by rw [Finset.card_insert_of_notMem hi₀_not, J.2]
      let e' : Fin (d + 1) ≃ J' :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJ'_card])).symm
      have hind_β' : LinearIndependent F (β ∘ fun k : Fin (d + 1) ↦ (e' k).1.1) :=
        linearIndependent_right_of_succ hρ₁ hρ₂ hα hβ ψ
          (hind.comp (fun k : Fin (d + 1) ↦ (e' k).1) fun _ _ h ↦ e'.injective (Subtype.ext h))
      have hind_βJ : LinearIndependent F fun i : J.1 ↦ β i.1.1 := by
        let incl : J.1 → Fin (d + 1) := fun i ↦ e'.symm ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        have hincl : Function.Injective incl := fun _ _ h ↦
          Subtype.ext (Subtype.mk.inj (e'.symm.injective h))
        have hcomp : (fun i : J.1 ↦ β i.1.1) = (β ∘ fun k : Fin (d + 1) ↦ (e' k).1.1) ∘ incl := by
          ext i; simp [incl]
        rw [hcomp]; exact hind_β'.comp incl hincl
      let eJ : Fin d ≃ J.1 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, J.2])).symm
      rw [iInf_extNegEigenspace_finset_eq_span_ιMulti (fun i : I ↦ hρ₂ i.1.1 i.1.2)
        (fun i _ ↦ hβ i.1) hind_βJ eJ, Submodule.span_singleton_le_iff_mem]
      refine ⟨exteriorPower.ιMulti F d (fun k : Fin d ↦
        (⟨β (eJ k).1.1, Submodule.subset_span ⟨(eJ k).1, rfl⟩⟩ : U)), ?_⟩
      rw [exteriorPower.map_apply_ιMulti]; rfl
    have htop_le : (⊤ : Submodule F (⋀[F]^d V₂)) ≤
        LinearMap.range (exteriorPower.map d U.subtype) := by
      rw [← iSup_iInf_extNegEigenspace_right_eq_top hρ₁ hρ₂ hα hind hspan (fun i ↦ hlam i.1) ψ]
      exact iSup_le hle_range
    have hdim_le : Module.finrank F (⋀[F]^d V₂) ≤
        Module.finrank F (LinearMap.range (exteriorPower.map d U.subtype)) := by
      have h1 := Submodule.finrank_mono htop_le; rwa [finrank_top] at h1
    rw [exteriorPower.finrank_eq,
      TauCeti.exteriorPower.finrank_range_map (Submodule.subtype_injective U) d] at hdim_le
    by_cases hUd : d ≤ Module.finrank F U
    · exact absurd hdim_le (not_le_of_gt (choose_lt_choose_left hd_lo hUd hU_lt))
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hUd)] at hdim_le
      exact absurd hdim_le (not_le_of_gt (Nat.choose_pos (by omega)))
  have hcard_eq : Fintype.card I = Module.finrank F V₂ := by rw [Fintype.card_coe, hI_card, hn_eq]
  let b₂ := basisOfTopLeSpanOfCardEqFinrank (fun i : I ↦ β i.1) hU_top.ge hcard_eq
  have hcoe : ⇑b₂ = fun i : I ↦ β i.1 :=
    coe_basisOfTopLeSpanOfCardEqFinrank (fun i : I ↦ β i.1) hU_top.ge hcard_eq
  exact ⟨hcoe ▸ b₂.linearIndependent, hU_top⟩

/-- Symmetric basis transfer: for `1 ≤ d ≤ Module.finrank F V₁ - 1` and
`ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)`, a subset `I ⊆ S` indexes a basis of `V₁`
via `α` if and only if it indexes a basis of `V₂` via `β`. -/
theorem basis_iff_basis
    {S : Finset W} {ρ₁ : Representation F W V₁} {ρ₂ : Representation F W V₂}
    (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    {d : ℕ} (hd_lo : 1 ≤ d) (hd_hi : d ≤ Module.finrank F V₁ - 1)
    (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)) (I : Finset S) :
    (LinearIndependent F (fun i : I ↦ α i.1) ∧
        Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤) ↔
      (LinearIndependent F (fun i : I ↦ β i.1) ∧
        Submodule.span F (Set.range fun i : I ↦ β i.1) = ⊤) := by
  have hn_eq : Module.finrank F V₁ = Module.finrank F V₂ :=
    finrank_eq_of_equiv_exteriorPower_same_degree hd_lo (by omega) ψ
  exact ⟨fun ⟨hind, hspan⟩ ↦ basis_right_of_basis_left hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hind hspan,
    fun ⟨hind, hspan⟩ ↦
      basis_right_of_basis_left hρ₂ hρ₁ hβ hα hd_lo (by omega) ψ.symm hind hspan⟩

private lemma linearIndependent_right_of_linearIndependent_left
    {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible] {ρ₂ : Representation F W V₂}
    (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    {d : ℕ} (hd_lo : 1 ≤ d) (hd_hi : d ≤ Module.finrank F V₁ - 1)
    (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d))
    {κ : Type*} {f : κ → S} (hind : LinearIndependent F (α ∘ f)) :
    LinearIndependent F (β ∘ f) := by
  have hf_inj : Function.Injective f := Function.Injective.of_comp hind.injective
  have hK_ind : LinearIndepOn F α (Set.range f) := by
    let e : κ ≃ Set.range f := Equiv.ofBijective (fun k ↦ ⟨f k, ⟨k, rfl⟩⟩)
      ⟨fun _ _ h ↦ hf_inj (Subtype.mk.inj h), fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩
    have hcomp : (fun x : Set.range f ↦ α x.1) = (α ∘ f) ∘ e.symm := by
      ext ⟨_, k, rfl⟩
      have hek : e.symm ⟨f k, ⟨k, rfl⟩⟩ = k := e.symm_apply_eq.mpr rfl
      change α (f k) = α (f (e.symm ⟨f k, ⟨k, rfl⟩⟩))
      rw [hek]
    rw [LinearIndepOn, hcomp]
    exact hind.comp e.symm e.symm.injective
  obtain ⟨I, hsub, hI_ind, hI_span⟩ :=
    exists_basis_supset_of_linearIndepOn hS_gen hρ₁ hα (by omega) hK_ind
  have hI_β := (basis_right_of_basis_left hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_ind hI_span).1
  exact hI_β.comp (fun k : κ ↦ (⟨f k, hsub ⟨k, rfl⟩⟩ : I)) fun _ _ h ↦ hf_inj (Subtype.mk.inj h)

section IrreducibleTransfer

variable {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
variable {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible]
variable {ρ₂ : Representation F W V₂} [ρ₂.IsIrreducible]
variable (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
variable {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
variable {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
variable {d : ℕ} (hd_lo : 1 ≤ d) (hd_hi : d ≤ Module.finrank F V₁ - 1)
variable (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d))

include hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ in
/-- For two finite-dimensional irreducible reflection representations `(V₁, ρ₁)` and `(V₂, ρ₂)`
with isomorphic exterior powers `⋀[F]^d V₁ ≃ ⋀[F]^d V₂` (`1 ≤ d ≤ Module.finrank F V₁ - 1`), any
family `f : κ → S` produces linearly independent reflection vectors in `V₁` if and only if it
produces linearly independent reflection vectors in `V₂`. -/
theorem linearIndependent_iff_linearIndependent {κ : Type*} (f : κ → S) :
    LinearIndependent F (α ∘ f) ↔ LinearIndependent F (β ∘ f) := by
  have hn_eq : Module.finrank F V₁ = Module.finrank F V₂ :=
    finrank_eq_of_equiv_exteriorPower_same_degree hd_lo (by omega) ψ
  exact ⟨linearIndependent_right_of_linearIndependent_left hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ,
    linearIndependent_right_of_linearIndependent_left hS_gen hρ₂ hρ₁ hβ hα hd_lo (by omega) ψ.symm⟩

include hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ in
/-- Under an isomorphism `ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)` between irreducible
reflection representations with `1 ≤ d ≤ Module.finrank F V₁ - 1`, two reflection vectors
`α i, α j` are linearly independent if and only if `β i, β j` are linearly independent. -/
theorem not_collinear_iff (i j : S) :
    LinearIndependent F ![α i, α j] ↔ LinearIndependent F ![β i, β j] := by
  simpa only [comp_pair_eq] using
    linearIndependent_iff_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ ![i, j]

include hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ in
/-- Under an isomorphism `ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)` between irreducible
reflection representations with `1 ≤ d ≤ Module.finrank F V₁ - 1`, two reflection vectors
`α i, α j` are proportional if and only if `β i, β j` are proportional. -/
theorem exists_smul_eq_iff (i j : S) :
    (∃ c : F, α j = c • α i) ↔ (∃ c : F, β j = c • β i) := by
  rw [← not_linearIndependent_pair_iff_exists_smul (hα i).1 (hα j).1,
    ← not_linearIndependent_pair_iff_exists_smul (hβ i).1 (hβ j).1]
  exact not_congr (not_collinear_iff hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ i j)

end IrreducibleTransfer

end LinearIndependenceTransfer

/-! ### Reflection coefficients, isomorphism ratio coefficients, and digraph coincidence -/

section ReflectionCoefficients

variable {F W V : Type*} [Field F] [Group W] [AddCommGroup V] [Module F V]

/-- The reflection coefficient `x_{i, j}` of a reflection representation `ρ` with chosen reflection
vectors `α`, defined as `(hρ j.1 j.2).dual (hα j) (α i)` so that
`ρ j.1 (α i) = α i + reflCoeff hρ hα i j • α j`. -/
@[expose] noncomputable def reflCoeff {S : Finset W} {ρ : Representation F W V}
    (hρ : IsReflectionRep S ρ) {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i))
    (i j : S) : F :=
  (hρ j.1 j.2).dual (hα j) (α i)

/-- Definitional unfolding of `Papers.arxiv_2401_08215.reflCoeff`. -/
lemma reflCoeff_def {S : Finset W} {ρ : Representation F W V} (hρ : IsReflectionRep S ρ)
    {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i)) (i j : S) :
    reflCoeff hρ hα i j = (hρ j.1 j.2).dual (hα j) (α i) := rfl

/-- Action of a generator `j` on the reflection vector `α i` in terms of `reflCoeff`. -/
theorem apply_eq_add_reflCoeff_smul {S : Finset W} {ρ : Representation F W V}
    (hρ : IsReflectionRep S ρ) {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i))
    (i j : S) : ρ j.1 (α i) = α i + reflCoeff hρ hα i j • α j :=
  (hρ j.1 j.2).apply_eq_add_dual_smul (hα j) (α i)

/-- The reflection coefficient `reflCoeff hρ hα i j` vanishes if and only if `ρ j.1` fixes `α i`. -/
theorem reflCoeff_eq_zero_iff_apply_eq {S : Finset W} {ρ : Representation F W V}
    (hρ : IsReflectionRep S ρ) {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i))
    (i j : S) : reflCoeff hρ hα i j = 0 ↔ ρ j.1 (α i) = α i :=
  (hρ j.1 j.2).dual_apply_eq_zero_iff (hα j) (α i)

/-- Adjacency `i → j` in the associated digraph holds if and only if `i ≠ j` and
`reflCoeff hρ hα i j ≠ 0`. -/
theorem assocDigraph_adj_iff_reflCoeff_ne_zero {S : Finset W} {ρ : Representation F W V}
    (hρ : IsReflectionRep S ρ) {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i))
    (i j : S) : (assocDigraph ρ Subtype.val α).Adj i j ↔ i ≠ j ∧ reflCoeff hρ hα i j ≠ 0 := by
  rw [assocDigraph_adj_iff, ne_eq, ne_eq, ← reflCoeff_eq_zero_iff_apply_eq hρ hα]

private lemma map_exteriorPower_ιMulti_reflCoeff {S : Finset W} {ρ : Representation F W V}
    (hρ : IsReflectionRep S ρ) {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i))
    {d : ℕ} (g : Fin d → S) (j : S) :
    exteriorPower.map d (ρ j.1) (exteriorPower.ιMulti F d (α ∘ g)) =
      exteriorPower.ιMulti F d (α ∘ g) +
        ∑ r : Fin d, reflCoeff hρ hα (g r) j •
          exteriorPower.ιMulti F d (α ∘ Function.update g r j) := by
  rw [exteriorPower.map_apply_ιMulti]
  have hcomp : ρ j.1 ∘ (α ∘ g) = fun r ↦ α (g r) + reflCoeff hρ hα (g r) j • α j :=
    funext fun r ↦ apply_eq_add_reflCoeff_smul hρ hα (g r) j
  rw [hcomp, ιMulti_add_smul_const]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 2; ext k; by_cases hk : k = r <;> simp [hk]

end ReflectionCoefficients

section IsoRatioCoefficients

variable {F W V₁ V₂ : Type*} [Field F] [Group W]
variable [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]

/-- The isomorphism ratio coefficient `ζ_f ∈ F` associated to a `d`-tuple `f : Fin d → S` and an
equivalence `ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)`: when `α ∘ f` is linearly
independent and `ψ (exteriorPower.ιMulti F d (α ∘ f))` is a scalar multiple of
`exteriorPower.ιMulti F d (β ∘ f)`, it returns that scalar; otherwise it returns `0`. -/
noncomputable def isoRatioCoeff {S : Finset W} {ρ₁ : Representation F W V₁}
    {ρ₂ : Representation F W V₂} (α : S → V₁) (β : S → V₂) {d : ℕ}
    (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)) (f : Fin d → S) : F :=
  @ite _ (LinearIndependent F (α ∘ f)) (Classical.propDecidable _)
    (@dite _ (∃ c : F, ψ (exteriorPower.ιMulti F d (α ∘ f)) =
        c • exteriorPower.ιMulti F d (β ∘ f)) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0))
    0

/-- By convention, `isoRatioCoeff α β ψ f = 0` whenever `α ∘ f` is linearly dependent. -/
theorem isoRatioCoeff_eq_zero_of_not_linearIndependent
    {S : Finset W} {ρ₁ : Representation F W V₁} {ρ₂ : Representation F W V₂}
    {α : S → V₁} {β : S → V₂} {d : ℕ}
    (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)) {f : Fin d → S}
    (hdep : ¬ LinearIndependent F (α ∘ f)) : isoRatioCoeff α β ψ f = 0 := by
  simp [isoRatioCoeff, hdep]

/-- Uniqueness characterization of `Papers.arxiv_2401_08215.isoRatioCoeff`: if `α ∘ f` and
`β ∘ f` are linearly independent and
`ψ (exteriorPower.ιMulti F d (α ∘ f)) = c • exteriorPower.ιMulti F d (β ∘ f)`,
then `isoRatioCoeff α β ψ f = c`. -/
theorem isoRatioCoeff_eq_of_apply_ιMulti
    {S : Finset W} {ρ₁ : Representation F W V₁} {ρ₂ : Representation F W V₂}
    {α : S → V₁} {β : S → V₂} {d : ℕ}
    (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)) {f : Fin d → S}
    (hind₁ : LinearIndependent F (α ∘ f)) (hind₂ : LinearIndependent F (β ∘ f)) {c : F}
    (hc : ψ (exteriorPower.ιMulti F d (α ∘ f)) = c • exteriorPower.ιMulti F d (β ∘ f)) :
    isoRatioCoeff α β ψ f = c := by
  have hex : ∃ c' : F,
      ψ (exteriorPower.ιMulti F d (α ∘ f)) = c' • exteriorPower.ιMulti F d (β ∘ f) := ⟨c, hc⟩
  have hval : isoRatioCoeff α β ψ f = hex.choose := by
    simp only [isoRatioCoeff, hind₁, hex, ↓reduceIte, ↓reduceDIte]
  have hne := (exteriorPower.ιMulti_ne_zero_iff (β ∘ f)).mpr hind₂
  have hsub : (hex.choose - c) • exteriorPower.ιMulti F d (β ∘ f) = 0 := by
    rw [sub_smul, hex.choose_spec.symm.trans hc, sub_self]
  rw [hval]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)

section IrreducibleIsoRatio

variable [FiniteDimensional F V₁] [FiniteDimensional F V₂]
variable {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
variable {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible]
variable {ρ₂ : Representation F W V₂} [ρ₂.IsIrreducible]
variable (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
variable {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
variable {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
variable {d : ℕ} (hd_lo : 1 ≤ d) (hd_hi : d ≤ Module.finrank F V₁ - 1)
variable (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d))

include hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ in
/-- For linearly independent reflection vectors `α ∘ f` (`f : Fin d → S`) under an isomorphism
`ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)` between irreducible reflection
representations with `1 ≤ d ≤ Module.finrank F V₁ - 1`, there is a unique scalar `c : F` such that
`ψ (exteriorPower.ιMulti F d (α ∘ f)) = c • exteriorPower.ιMulti F d (β ∘ f)`. -/
theorem existsUnique_apply_ιMulti_eq_smul_right
    {f : Fin d → S} (hind : LinearIndependent F (α ∘ f)) :
    ∃! c : F, ψ (exteriorPower.ιMulti F d (α ∘ f)) = c • exteriorPower.ιMulti F d (β ∘ f) := by
  have hS_ne : S.Nonempty := nonempty_of_isIrreducible_of_two_le_finrank (ρ := ρ₁) hS_gen (by omega)
  have hn_eq : Module.finrank F V₁ = Module.finrank F V₂ :=
    finrank_eq_of_equiv_exteriorPower_same_degree hd_lo (by omega) ψ
  have hlam := (prop_num hS_ne hρ₁ hρ₂ hd_lo hd_hi hd_lo (by omega) ψ).2.2
  have hind_β :=
    (linearIndependent_iff_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ f).mp hind
  have hspan₁ := iInf_extNegEigenspace_eq_span_ιMulti
    (fun k ↦ hρ₁ (f k).1 (f k).2) (fun k ↦ hα (f k)) hind
  have hspan₂ := iInf_extNegEigenspace_eq_span_ιMulti
    (fun k ↦ hρ₂ (f k).1 (f k).2) (fun k ↦ hβ (f k)) hind_β
  have hv₁_mem : exteriorPower.ιMulti F d (α ∘ f) ∈
      ⨅ k : Fin d, extNegEigenspace (hρ₁ (f k).1 (f k).2) d :=
    hspan₁.symm ▸ Submodule.subset_span (Set.mem_singleton _)
  have hψv_mem : ψ (exteriorPower.ιMulti F d (α ∘ f)) ∈
      Submodule.span F {exteriorPower.ιMulti F d (β ∘ f)} :=
    hspan₂ ▸ map_iInf_extNegEigenspace_le ψ.toIntertwiningMap (w := fun k ↦ (f k).1)
      (fun k ↦ hρ₁ (f k).1 (f k).2) (fun k ↦ hρ₂ (f k).1 (f k).2)
      (fun k ↦ hlam (f k)) ⟨_, hv₁_mem, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hψv_mem
  have hv₂_ne := (exteriorPower.ιMulti_ne_zero_iff (β ∘ f)).mpr hind_β
  refine ⟨c, hc.symm, fun c' hc' ↦ ?_⟩
  have hsub : (c' - c) • exteriorPower.ιMulti F d (β ∘ f) = 0 := by
    rw [sub_smul, hc'.symm.trans hc.symm, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₂_ne)

include hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ in
/-- For every `d`-tuple `f : Fin d → S` (whether linearly independent or dependent), the
isomorphism `ψ` acts on `exteriorPower.ιMulti F d (α ∘ f)` by scaling
`exteriorPower.ιMulti F d (β ∘ f)` by `isoRatioCoeff α β ψ f`. -/
theorem apply_ιMulti_eq_isoRatioCoeff_smul (f : Fin d → S) :
    ψ (exteriorPower.ιMulti F d (α ∘ f)) =
      isoRatioCoeff α β ψ f • exteriorPower.ιMulti F d (β ∘ f) := by
  by_cases hind : LinearIndependent F (α ∘ f)
  · obtain ⟨c, hc, -⟩ :=
      existsUnique_apply_ιMulti_eq_smul_right hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hind
    have hind_β :=
      (linearIndependent_iff_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ f).mp hind
    rw [isoRatioCoeff_eq_of_apply_ιMulti ψ hind hind_β hc, hc]
  · have hdep_β : ¬ LinearIndependent F (β ∘ f) :=
      mt (linearIndependent_iff_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ f).mpr hind
    have hv₁ : exteriorPower.ιMulti F d (α ∘ f) = 0 :=
      not_ne_iff.mp (mt (exteriorPower.ιMulti_ne_zero_iff (α ∘ f)).mp hind)
    have hv₂ : exteriorPower.ιMulti F d (β ∘ f) = 0 :=
      not_ne_iff.mp (mt (exteriorPower.ιMulti_ne_zero_iff (β ∘ f)).mp hdep_β)
    rw [hv₁, hv₂, map_zero, smul_zero]

include hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ in
/-- Whenever `α ∘ f` is linearly independent, `isoRatioCoeff α β ψ f` is nonzero. -/
theorem isoRatioCoeff_ne_zero_of_linearIndependent
    {f : Fin d → S} (hind : LinearIndependent F (α ∘ f)) :
    isoRatioCoeff α β ψ f ≠ 0 := by
  intro h0
  have heq := apply_ιMulti_eq_isoRatioCoeff_smul hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ f
  rw [h0, zero_smul] at heq
  exact (exteriorPower.ιMulti_ne_zero_iff (α ∘ f)).mpr hind
    (ψ.toLinearEquiv.injective (by simpa using heq))

include hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ in
/-- The isomorphism ratio coefficient `isoRatioCoeff α β ψ f` is invariant under arbitrary
permutations of the tuple `f : Fin d → S`. -/
theorem isoRatioCoeff_comp_equiv (f : Fin d → S) (σ : Equiv.Perm (Fin d)) :
    isoRatioCoeff α β ψ (f ∘ σ) = isoRatioCoeff α β ψ f := by
  by_cases hind : LinearIndependent F (α ∘ f)
  · have hindσ : LinearIndependent F (α ∘ (f ∘ σ)) := hind.comp σ σ.injective
    have hind_βσ :=
      (linearIndependent_iff_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ (f ∘ σ)).mp hindσ
    have hperm : ψ (exteriorPower.ιMulti F d (α ∘ (f ∘ σ))) =
        isoRatioCoeff α β ψ f • exteriorPower.ιMulti F d (β ∘ (f ∘ σ)) := by
      change ψ (exteriorPower.ιMulti F d ((α ∘ f) ∘ σ)) =
        isoRatioCoeff α β ψ f • exteriorPower.ιMulti F d ((β ∘ f) ∘ σ)
      rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Units.smul_def, Units.smul_def,
        map_zsmul, apply_ιMulti_eq_isoRatioCoeff_smul hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ f,
        smul_comm]
    exact isoRatioCoeff_eq_of_apply_ιMulti ψ hindσ hind_βσ hperm
  · have hdepσ : ¬ LinearIndependent F (α ∘ (f ∘ σ)) := fun h ↦
      hind (by simpa [Function.comp_assoc] using h.comp σ.symm σ.symm.injective)
    rw [isoRatioCoeff_eq_zero_of_not_linearIndependent ψ hdepσ,
      isoRatioCoeff_eq_zero_of_not_linearIndependent ψ hind]

end IrreducibleIsoRatio

end IsoRatioCoefficients

/-! ### Extending tuples, ratio identity, and coincidence of associated digraphs -/

section DigraphCoincidence

variable {F W V₁ V₂ : Type*} [Field F] [Group W]
variable [AddCommGroup V₁] [Module F V₁]

/-- If `α i` and `α j` are nonzero proportional vectors and `α ∘ Fin.cons i f` is linearly
independent, then `α ∘ Fin.cons j f` is linearly independent as well. -/
theorem linearIndependent_cons_of_not_pair
    {S : Type*} {α : S → V₁} {i j : S} (hαi : α i ≠ 0) (hαj : α j ≠ 0)
    (hdep : ¬ LinearIndependent F ![α i, α j])
    {d' : ℕ} {f : Fin d' → S} (hind : LinearIndependent F (α ∘ Fin.cons i f)) :
    LinearIndependent F (α ∘ Fin.cons j f) := by
  obtain ⟨c, hc⟩ := (not_linearIndependent_pair_iff_exists_smul hαi hαj).mp hdep
  have hc0 : c ≠ 0 := fun h0 ↦ hαj (by simpa [h0] using hc)
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro g hg
  let g' : Fin (d' + 1) → F := Fin.cons (g 0 * c) (fun k ↦ g k.succ)
  have hsum : ∑ r : Fin (d' + 1), g' r • (α ∘ Fin.cons i f) r = 0 := by
    rw [Fin.sum_univ_succ] at hg ⊢
    simpa [g', Function.comp_apply, hc, mul_smul] using hg
  have hall := hind g' hsum
  intro r
  refine Fin.cases ?_ (fun k ↦ by simpa [g'] using hall k.succ) r
  have h0 : g 0 * c = 0 := by simpa [g'] using hall 0
  exact (mul_eq_zero.mp h0).resolve_right hc0

/-- Any tuple `f : Fin d' → S` satisfying the extending-tuple conditions makes both
`α ∘ Fin.cons i f` and `α ∘ Fin.cons j f` linearly independent. -/
theorem linearIndependent_cons_of_extending_tuple
    {S : Finset W} {ρ₁ : Representation F W V₁}
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {d' : ℕ} {i j : S} {f : Fin d' → S}
    (h1 : LinearIndependent F ![α i, α j] → LinearIndependent F (α ∘ Fin.cons i (Fin.cons j f)))
    (h2 : ¬ LinearIndependent F ![α i, α j] → LinearIndependent F (α ∘ Fin.cons i f)) :
    LinearIndependent F (α ∘ Fin.cons i f) ∧ LinearIndependent F (α ∘ Fin.cons j f) := by
  by_cases hpair : LinearIndependent F ![α i, α j]
  · have hfull := h1 hpair
    refine ⟨?_, ?_⟩
    · have hcomp : (α ∘ Fin.cons i f) = (α ∘ Fin.cons i (Fin.cons j f)) ∘ omitOneIdx := by
        ext r; refine Fin.cases rfl (fun _ ↦ rfl) r
      rw [hcomp]; exact hfull.comp omitOneIdx omitOneIdx_injective
    · have hcomp : (α ∘ Fin.cons j f) = (α ∘ Fin.cons i (Fin.cons j f)) ∘ Fin.succ := by
        ext r; refine Fin.cases rfl (fun _ ↦ rfl) r
      rw [hcomp]; exact hfull.comp Fin.succ (Fin.succ_injective _)
  · have hi := h2 hpair
    exact ⟨hi,
      linearIndependent_cons_of_not_pair (hα i).1 (hα j).1 hpair hi⟩

variable [FiniteDimensional F V₁]

/-- For any `d' + 1 ≤ Module.finrank F V₁ - 1` and any two indices `i, j : S` in an irreducible
reflection representation, there exists a tuple `f : Fin d' → S` extending `[α i, α j]` to a
linearly independent `(d' + 2)`-tuple when `α i, α j` are not proportional, and extending `α i`
to a linearly independent `(d' + 1)`-tuple when `α i, α j` are proportional. -/
theorem exists_extending_tuple
    {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible] (hρ₁ : IsReflectionRep S ρ₁)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {d' : ℕ} (hd_hi : d' + 1 ≤ Module.finrank F V₁ - 1) (i j : S) :
    ∃ f : Fin d' → S,
      (LinearIndependent F ![α i, α j] → LinearIndependent F (α ∘ Fin.cons i (Fin.cons j f))) ∧
      (¬ LinearIndependent F ![α i, α j] → LinearIndependent F (α ∘ Fin.cons i f)) := by
  classical
  by_cases hpair : LinearIndependent F ![α i, α j]
  · have hij : i ≠ j := fun h ↦ Fin.zero_ne_one <|
      hpair.injective (show (![α i, α j] : Fin 2 → V₁) 0 = ![α i, α j] 1 by simp [h])
    have hK_ind : LinearIndepOn F α ({i, j} : Set S) := by
      let e : Fin 2 ≃ ({i, j} : Set S) :=
        Equiv.ofBijective (fun k ↦ ⟨![i, j] k, by fin_cases k <;> simp⟩)
          ⟨fun a b h ↦ by
            have hval := Subtype.mk.inj h
            fin_cases a <;> fin_cases b <;> simp_all [hij.symm],
           fun ⟨x, hx⟩ ↦ by
            rcases hx with hx | hx <;> [exact ⟨0, Subtype.ext hx.symm⟩;
              exact ⟨1, Subtype.ext hx.symm⟩]⟩
      have hcomp : (fun x : ({i, j} : Set S) ↦ α x.1) = ![α i, α j] ∘ e.symm := by
        ext ⟨x, hx⟩
        rcases Set.mem_insert_iff.mp hx with rfl | hxj
        · have he0 : e.symm ⟨x, hx⟩ = 0 := e.symm_apply_eq.mpr rfl
          change α x = (![α x, α j] : Fin 2 → V₁) (e.symm ⟨x, hx⟩)
          rw [he0]; rfl
        · obtain rfl : x = j := Set.mem_singleton_iff.mp hxj
          have he1 : e.symm ⟨x, hx⟩ = 1 := e.symm_apply_eq.mpr rfl
          change α x = (![α i, α x] : Fin 2 → V₁) (e.symm ⟨x, hx⟩)
          rw [he1]; rfl
      rw [LinearIndepOn, hcomp]
      exact hpair.comp e.symm e.symm.injective
    obtain ⟨I, hsub, hI_ind, hI_span⟩ :=
      exists_basis_supset_of_linearIndepOn hS_gen hρ₁ hα (by omega) hK_ind
    have hI_card := card_eq_finrank_of_basis_subset hI_ind hI_span
    have hiI : i ∈ I := hsub (Set.mem_insert i {j})
    have hjI : j ∈ I := hsub (Set.mem_insert_of_mem i rfl)
    have hsub_pair : ({i, j} : Finset S) ⊆ I := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hiI
      · rwa [Finset.mem_singleton.mp hx']
    have hcard_sdiff : d' ≤ (I \ {i, j}).card := by
      have h := Finset.card_sdiff_add_card_eq_card hsub_pair
      rw [Finset.card_pair hij, hI_card] at h; omega
    obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hcard_sdiff
    let eL : Fin d' ≃ L := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL_card])).symm
    let f : Fin d' → S := fun k ↦ (eL k).1
    refine ⟨f, fun _ ↦ ?_, fun hn ↦ absurd hpair hn⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦ eL.injective (Subtype.ext h)
    have hf_ne_i : ∀ k, f k ≠ i := fun k h ↦
      (Finset.mem_sdiff.mp (hL_sub (eL k).2)).2 (by change f k ∈ ({i, j} : Finset S); simp [h])
    have hf_ne_j : ∀ k, f k ≠ j := fun k h ↦
      (Finset.mem_sdiff.mp (hL_sub (eL k).2)).2 (by change f k ∈ ({i, j} : Finset S); simp [h])
    have hcons_inj : Function.Injective (Fin.cons i (Fin.cons j f) : Fin (d' + 2) → S) :=
      cons_injective (cons_injective hf_inj hf_ne_j) fun r ↦
        Fin.cases hij.symm hf_ne_i r
    let g : Fin (d' + 2) → I := fun r ↦
      ⟨(Fin.cons i (Fin.cons j f) : Fin (d' + 2) → S) r, by
        refine Fin.cases hiI (fun r₁ ↦ Fin.cases hjI (fun k ↦ ?_) r₁) r
        exact (Finset.mem_sdiff.mp (hL_sub (eL k).2)).1⟩
    exact hI_ind.comp g fun _ _ h ↦ hcons_inj (congrArg Subtype.val h)
  · have hK_ind : LinearIndepOn F α ({i} : Set S) := linearIndependent_unique_iff.mpr (hα i).1
    obtain ⟨I, hsub, hI_ind, hI_span⟩ :=
      exists_basis_supset_of_linearIndepOn hS_gen hρ₁ hα (by omega) hK_ind
    have hI_card := card_eq_finrank_of_basis_subset hI_ind hI_span
    have hiI : i ∈ I := hsub rfl
    have hcard_erase : d' ≤ (I.erase i).card := by rw [Finset.card_erase_of_mem hiI, hI_card]; omega
    obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hcard_erase
    let eL : Fin d' ≃ L := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL_card])).symm
    let f : Fin d' → S := fun k ↦ (eL k).1
    refine ⟨f, fun hp ↦ absurd hp hpair, fun _ ↦ ?_⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦ eL.injective (Subtype.ext h)
    have hf_ne_i : ∀ k, f k ≠ i := fun k ↦ (Finset.mem_erase.mp (hL_sub (eL k).2)).1
    have hcons_inj := cons_injective hf_inj hf_ne_i
    let g : Fin (d' + 1) → I := fun r ↦
      ⟨(Fin.cons i f : Fin (d' + 1) → S) r, by
        refine Fin.cases hiI (fun k ↦ Finset.mem_of_mem_erase (hL_sub (eL k).2)) r⟩
    exact hI_ind.comp g fun _ _ h ↦ hcons_inj (congrArg Subtype.val h)

variable [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]

section RatioAndQuotients

variable {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
variable {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible]
variable {ρ₂ : Representation F W V₂} [ρ₂.IsIrreducible]
variable (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
variable {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
variable {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
variable {d' : ℕ} (hd_hi : d' + 1 ≤ Module.finrank F V₁ - 1)
variable (ψ : (ρ₁.exteriorPower (d' + 1)).Equiv (ρ₂.exteriorPower (d' + 1)))

include hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ in
/-- Fundamental ratio identity relating reflection coefficients and isomorphism ratio coefficients:
for `d' + 1 ≤ Module.finrank F V₁ - 1`,
`ψ : (ρ₁.exteriorPower (d' + 1)).Equiv (ρ₂.exteriorPower (d' + 1))`, and any extending tuple
`f : Fin d' → S` for `i, j : S`,
`isoRatioCoeff α β ψ (Fin.cons i f) * reflCoeff hρ₂ hβ i j =`
`isoRatioCoeff α β ψ (Fin.cons j f) * reflCoeff hρ₁ hα i j`. -/
theorem isoRatioCoeff_mul_reflCoeff_eq
    {i j : S} {f : Fin d' → S}
    (h1 : LinearIndependent F ![α i, α j] → LinearIndependent F (α ∘ Fin.cons i (Fin.cons j f)))
    (h2 : ¬ LinearIndependent F ![α i, α j] → LinearIndependent F (α ∘ Fin.cons i f)) :
    isoRatioCoeff α β ψ (Fin.cons i f) * reflCoeff hρ₂ hβ i j =
      isoRatioCoeff α β ψ (Fin.cons j f) * reflCoeff hρ₁ hα i j := by
  have hd_lo : 1 ≤ d' + 1 := Nat.succ_pos d'
  let g : Fin (d' + 1) → S := Fin.cons i f
  have hcomm : exteriorPower.map (d' + 1) (ρ₂ j.1) (ψ (exteriorPower.ιMulti F (d' + 1) (α ∘ g))) =
      ψ (exteriorPower.map (d' + 1) (ρ₁ j.1) (exteriorPower.ιMulti F (d' + 1) (α ∘ g))) := by
    simpa [Representation.exteriorPower_apply] using
      (LinearMap.congr_fun (ψ.toIntertwiningMap.isIntertwining' j.1)
        (exteriorPower.ιMulti F (d' + 1) (α ∘ g))).symm
  have hlhs : exteriorPower.map (d' + 1) (ρ₂ j.1) (ψ (exteriorPower.ιMulti F (d' + 1) (α ∘ g))) =
      isoRatioCoeff α β ψ g • exteriorPower.ιMulti F (d' + 1) (β ∘ g) +
        ∑ r : Fin (d' + 1), (isoRatioCoeff α β ψ g * reflCoeff hρ₂ hβ (g r) j) •
          exteriorPower.ιMulti F (d' + 1) (β ∘ Function.update g r j) := by
    rw [apply_ιMulti_eq_isoRatioCoeff_smul hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ g,
      map_smul, map_exteriorPower_ιMulti_reflCoeff hρ₂ hβ g j, smul_add, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul]
  have hrhs : ψ (exteriorPower.map (d' + 1) (ρ₁ j.1) (exteriorPower.ιMulti F (d' + 1) (α ∘ g))) =
      isoRatioCoeff α β ψ g • exteriorPower.ιMulti F (d' + 1) (β ∘ g) +
        ∑ r : Fin (d' + 1),
          (isoRatioCoeff α β ψ (Function.update g r j) * reflCoeff hρ₁ hα (g r) j) •
          exteriorPower.ιMulti F (d' + 1) (β ∘ Function.update g r j) := by
    rw [map_exteriorPower_ιMulti_reflCoeff hρ₁ hα g j, map_add, map_sum,
      apply_ιMulti_eq_isoRatioCoeff_smul hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ g]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul,
      apply_ιMulti_eq_isoRatioCoeff_smul hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ (Function.update g r j),
      smul_smul, mul_comm]
  have hsum_eq :
      ∑ r : Fin (d' + 1), (isoRatioCoeff α β ψ g * reflCoeff hρ₂ hβ (g r) j) •
        exteriorPower.ιMulti F (d' + 1) (β ∘ Function.update g r j) =
      ∑ r : Fin (d' + 1),
        (isoRatioCoeff α β ψ (Function.update g r j) * reflCoeff hρ₁ hα (g r) j) •
        exteriorPower.ιMulti F (d' + 1) (β ∘ Function.update g r j) :=
    add_left_cancel (hlhs.symm.trans (hcomm.trans hrhs))
  by_cases hpair : LinearIndependent F ![α i, α j]
  · let u : Fin (d' + 2) → S := Fin.cons i (Fin.cons j f)
    have hu_β := (linearIndependent_iff_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ u).mp
      (h1 hpair)
    have hu_omit : ∀ k : Fin (d' + 1), u (omitOneIdx k) = g k := fun k ↦
      Fin.cases rfl (fun _ ↦ rfl) k
    let K : Fin (d' + 1) → Set.powersetCard (Fin (d' + 2)) (d' + 1) := fun r ↦
      ⟨Finset.univ.erase (omitOneIdx r), Set.powersetCard.mem_iff.mpr (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega)⟩
    have hK_inj : Function.Injective K := by
      intro r₁ r₂ h
      have hset : Finset.univ.erase (omitOneIdx r₁) = Finset.univ.erase (omitOneIdx r₂) :=
        congrArg Subtype.val h
      by_contra hne
      have hmem : omitOneIdx r₁ ∈ Finset.univ.erase (omitOneIdx r₂) :=
        Finset.mem_erase.mpr ⟨fun hEq ↦ hne (omitOneIdx_injective hEq), Finset.mem_univ _⟩
      rw [← hset] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
    have hsign_ex : ∀ r : Fin (d' + 1), ∃ sgn : ℤˣ,
        exteriorPower.ιMulti F (d' + 1) (β ∘ Function.update g r j) =
          sgn • exteriorPower.ιMulti_family F (d' + 1) (β ∘ u) (K r) := by
      intro r
      let phi : Fin (d' + 1) → (K r).val := fun k ↦
        if hk : k = r then
          ⟨Fin.succ 0, Finset.mem_erase.mpr ⟨(omitOneIdx_ne_one r).symm, Finset.mem_univ _⟩⟩
        else
          ⟨omitOneIdx k,
            Finset.mem_erase.mpr ⟨fun h ↦ hk (omitOneIdx_injective h), Finset.mem_univ _⟩⟩
      have hphi_inj : Function.Injective phi := by
        intro k₁ k₂ h; have hval := congrArg Subtype.val h
        by_cases hk₁ : k₁ = r <;> by_cases hk₂ : k₂ = r
        · rw [hk₁, hk₂]
        · simp only [phi, hk₁, hk₂, ↓reduceDIte] at hval
          exact absurd hval.symm (omitOneIdx_ne_one k₂)
        · simp only [phi, hk₁, hk₂, ↓reduceDIte] at hval
          exact absurd hval (omitOneIdx_ne_one k₁)
        · simp only [phi, hk₁, hk₂, ↓reduceDIte] at hval
          exact omitOneIdx_injective hval
      let er : Fin (d' + 1) ≃ (K r).val :=
        Equiv.ofBijective phi ((Fintype.bijective_iff_injective_and_card phi).mpr
          ⟨hphi_inj, by rw [Fintype.card_fin, Fintype.card_coe, (K r).prop]⟩)
      have her_eq : (fun k : Fin (d' + 1) ↦ (β ∘ u) (er k).1) = β ∘ Function.update g r j := by
        ext k; by_cases hk : k = r
        · subst hk; simp [er, phi, u]
        · simp [er, phi, hk, hu_omit k]
      rw [← her_eq]; exact ιMulti_eq_sign_smul_ιMulti_family (β ∘ u) (K r) er
    choose sgn hsgn using hsign_ex
    have hli : LinearIndependent F
        (fun r : Fin (d' + 1) ↦ exteriorPower.ιMulti_family F (d' + 1) (β ∘ u) (K r)) :=
      (exteriorPower.ιMulti_family_linearIndependent_field (n := d' + 1) hu_β).comp K hK_inj
    have hsum_zero : ∑ r : Fin (d' + 1),
        ((isoRatioCoeff α β ψ g * reflCoeff hρ₂ hβ (g r) j -
            isoRatioCoeff α β ψ (Function.update g r j) * reflCoeff hρ₁ hα (g r) j) *
          ((sgn r : ℤ) : F)) •
        exteriorPower.ιMulti_family F (d' + 1) (β ∘ u) (K r) = 0 := by
      have hdiff : ∑ r : Fin (d' + 1),
          (isoRatioCoeff α β ψ g * reflCoeff hρ₂ hβ (g r) j -
            isoRatioCoeff α β ψ (Function.update g r j) * reflCoeff hρ₁ hα (g r) j) •
          exteriorPower.ιMulti F (d' + 1) (β ∘ Function.update g r j) = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hsum_eq
      rw [← hdiff]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hsgn r, Units.smul_def, ← Int.cast_smul_eq_zsmul F, smul_smul]
    have hcoeff := Fintype.linearIndependent_iff.mp hli _ hsum_zero 0
    have hsub := (mul_eq_zero.mp hcoeff).resolve_right (int_unit_cast_ne_zero (sgn 0))
    simpa [g, update_cons_zero] using sub_eq_zero.mp hsub
  · have hpair_β : ¬ LinearIndependent F ![β i, β j] :=
      mt (not_collinear_iff hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ i j).mpr hpair
    obtain ⟨c, hc⟩ := (not_linearIndependent_pair_iff_exists_smul (hβ i).1 (hβ j).1).mp hpair_β
    have hvanish : ∀ r : Fin (d' + 1), r ≠ 0 →
        exteriorPower.ιMulti F (d' + 1) (β ∘ Function.update g r j) = 0 := by
      intro r hr
      let w : Fin (d' + 1) → V₂ := β ∘ Function.update g r j
      have hw : w = Function.update w r (c • β i) := by
        ext k; by_cases hk : k = r
        · subst hk; simp [w, hc]
        · simp [hk]
      change exteriorPower.ιMulti F (d' + 1) w = 0
      rw [hw, AlternatingMap.map_update_smul]
      have hrep : exteriorPower.ιMulti F (d' + 1) (Function.update w r (β i)) = 0 := by
        refine (exteriorPower.ιMulti F (d' + 1)).map_eq_zero_of_eq _ (i := 0) (j := r) ?_ hr.symm
        rw [Function.update_of_ne hr.symm, Function.update_self]; simp [w, g, hr.symm]
      rw [hrep, smul_zero]
    rw [Finset.sum_eq_single 0 (fun r _ hr ↦ by rw [hvanish r hr, smul_zero])
        (fun h ↦ absurd (Finset.mem_univ 0) h),
      Finset.sum_eq_single 0 (fun r _ hr ↦ by rw [hvanish r hr, smul_zero])
        (fun h ↦ absurd (Finset.mem_univ 0) h)] at hsum_eq
    simp only [g, Fin.cons_zero, update_cons_zero] at hsum_eq
    have hli_βj := (linearIndependent_iff_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ
      (Fin.cons j f)).mp (linearIndependent_cons_of_extending_tuple hα h1 h2).2
    have hvec_ne := (exteriorPower.ιMulti_ne_zero_iff (β ∘ Fin.cons j f)).mpr hli_βj
    have hsub : (isoRatioCoeff α β ψ (Fin.cons i f) * reflCoeff hρ₂ hβ i j -
        isoRatioCoeff α β ψ (Fin.cons j f) * reflCoeff hρ₁ hα i j) •
        exteriorPower.ιMulti F (d' + 1) (β ∘ Fin.cons j f) = 0 := by
      rw [sub_smul, hsum_eq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hvec_ne)

include hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ in
/-- Forward quotient identity: when `reflCoeff hρ₁ hα i j ≠ 0` and `f : Fin d' → S` satisfies the
extending-tuple conditions for `i, j`, the ratio `reflCoeff hρ₂ hβ i j / reflCoeff hρ₁ hα i j`
equals `isoRatioCoeff α β ψ (Fin.cons j f) / isoRatioCoeff α β ψ (Fin.cons i f)`. -/
theorem div_reflCoeff_eq_div_isoRatioCoeff_of_forward
    {i j : S} {f : Fin d' → S}
    (h1 : LinearIndependent F ![α i, α j] → LinearIndependent F (α ∘ Fin.cons i (Fin.cons j f)))
    (h2 : ¬ LinearIndependent F ![α i, α j] → LinearIndependent F (α ∘ Fin.cons i f))
    (hx : reflCoeff hρ₁ hα i j ≠ 0) :
    reflCoeff hρ₂ hβ i j / reflCoeff hρ₁ hα i j =
      isoRatioCoeff α β ψ (Fin.cons j f) / isoRatioCoeff α β ψ (Fin.cons i f) := by
  have heq := isoRatioCoeff_mul_reflCoeff_eq hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ h1 h2
  have hζi := isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ
    (Nat.succ_pos d') hd_hi ψ (linearIndependent_cons_of_extending_tuple hα h1 h2).1
  field_simp [hx, hζi]
  simpa [mul_comm] using heq

include hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ in
/-- Backward quotient identity: when `reflCoeff hρ₂ hβ j i ≠ 0` and `f : Fin d' → S` satisfies the
extending-tuple conditions for `i, j`, the ratio `reflCoeff hρ₁ hα j i / reflCoeff hρ₂ hβ j i`
equals `isoRatioCoeff α β ψ (Fin.cons j f) / isoRatioCoeff α β ψ (Fin.cons i f)`. -/
theorem div_reflCoeff_eq_div_isoRatioCoeff_of_backward
    {i j : S} {f : Fin d' → S}
    (h1 : LinearIndependent F ![α i, α j] → LinearIndependent F (α ∘ Fin.cons i (Fin.cons j f)))
    (h2 : ¬ LinearIndependent F ![α i, α j] → LinearIndependent F (α ∘ Fin.cons i f))
    (hy : reflCoeff hρ₂ hβ j i ≠ 0) :
    reflCoeff hρ₁ hα j i / reflCoeff hρ₂ hβ j i =
      isoRatioCoeff α β ψ (Fin.cons j f) / isoRatioCoeff α β ψ (Fin.cons i f) := by
  have hswap_pair : LinearIndependent F ![α j, α i] ↔ LinearIndependent F ![α i, α j] := by
    have hcomp : ![α j, α i] = ![α i, α j] ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext k; fin_cases k <;> rfl
    rw [hcomp]
    exact ⟨fun h ↦ by
        simpa [Function.comp_assoc] using h.comp _ (Equiv.swap (0 : Fin 2) 1).injective,
      fun h ↦ h.comp _ (Equiv.swap (0 : Fin 2) 1).injective⟩
  have h1' : LinearIndependent F ![α j, α i] →
      LinearIndependent F (α ∘ Fin.cons j (Fin.cons i f)) := by
    intro hp
    have hfull := h1 (hswap_pair.mp hp)
    let τ : Equiv.Perm (Fin (d' + 2)) := Equiv.swap 0 (Fin.succ 0)
    have hcomp : (α ∘ Fin.cons j (Fin.cons i f)) = (α ∘ Fin.cons i (Fin.cons j f)) ∘ τ := by
      ext r
      refine Fin.cases ?_ (fun r₁ ↦ ?_) r
      · simp [τ]
      · refine Fin.cases ?_ (fun k ↦ ?_) r₁
        · simp [τ]
        · have hne0 : k.succ.succ ≠ (0 : Fin (d' + 2)) := Fin.succ_ne_zero _
          have hne1 : k.succ.succ ≠ Fin.succ 0 :=
            fun h ↦ Fin.succ_ne_zero k (Fin.succ_injective _ h)
          have hfix : τ k.succ.succ = k.succ.succ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
          change α (f k) = α ((Fin.cons i (Fin.cons j f) : Fin (d' + 2) → S) (τ k.succ.succ))
          rw [hfix]; rfl
    rw [hcomp]; exact hfull.comp τ τ.injective
  have h2' : ¬ LinearIndependent F ![α j, α i] → LinearIndependent F (α ∘ Fin.cons j f) :=
    fun _ ↦ (linearIndependent_cons_of_extending_tuple hα h1 h2).2
  have heq := isoRatioCoeff_mul_reflCoeff_eq hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ h1' h2'
  have hζi := isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ
    (Nat.succ_pos d') hd_hi ψ (linearIndependent_cons_of_extending_tuple hα h1 h2).1
  field_simp [hy, hζi]
  simpa [mul_comm] using heq.symm

include hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ in
/-- Combined bidirectional quotient identity: when both `reflCoeff hρ₁ hα i j ≠ 0` and
`reflCoeff hρ₂ hβ j i ≠ 0`, and `f : Fin d' → S` satisfies the extending-tuple conditions for
`i, j`, both reflection-coefficient quotients equal
`isoRatioCoeff α β ψ (Fin.cons j f) / isoRatioCoeff α β ψ (Fin.cons i f)`. -/
theorem div_reflCoeff_eq_div_isoRatioCoeff
    {i j : S} {f : Fin d' → S}
    (h1 : LinearIndependent F ![α i, α j] → LinearIndependent F (α ∘ Fin.cons i (Fin.cons j f)))
    (h2 : ¬ LinearIndependent F ![α i, α j] → LinearIndependent F (α ∘ Fin.cons i f))
    (hx : reflCoeff hρ₁ hα i j ≠ 0) (hy : reflCoeff hρ₂ hβ j i ≠ 0) :
    reflCoeff hρ₂ hβ i j / reflCoeff hρ₁ hα i j =
        isoRatioCoeff α β ψ (Fin.cons j f) / isoRatioCoeff α β ψ (Fin.cons i f) ∧
      isoRatioCoeff α β ψ (Fin.cons j f) / isoRatioCoeff α β ψ (Fin.cons i f) =
        reflCoeff hρ₁ hα j i / reflCoeff hρ₂ hβ j i :=
  ⟨div_reflCoeff_eq_div_isoRatioCoeff_of_forward hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ h1 h2 hx,
    (div_reflCoeff_eq_div_isoRatioCoeff_of_backward hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ h1 h2 hy).symm⟩

end RatioAndQuotients

section SameDigraph

variable {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
variable {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible]
variable {ρ₂ : Representation F W V₂} [ρ₂.IsIrreducible]
variable (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
variable {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
variable {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
variable {d : ℕ} (hd_lo : 1 ≤ d) (hd_hi : d ≤ Module.finrank F V₁ - 1)
variable (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d))

include hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ in
/-- Under an isomorphism `ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)` between
finite-dimensional irreducible reflection representations with `1 ≤ d ≤ Module.finrank F V₁ - 1`,
the reflection coefficients `reflCoeff hρ₁ hα i j` and `reflCoeff hρ₂ hβ i j` vanish
simultaneously. -/
theorem reflCoeff_eq_zero_iff (i j : S) :
    reflCoeff hρ₁ hα i j = 0 ↔ reflCoeff hρ₂ hβ i j = 0 := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨f, h1, h2⟩ := exists_extending_tuple hS_gen hρ₁ hα hd_hi i j
  have heq := isoRatioCoeff_mul_reflCoeff_eq hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ h1 h2
  have ⟨hli_i, hli_j⟩ := linearIndependent_cons_of_extending_tuple hα h1 h2
  have hζi := isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hli_i
  have hζj := isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hli_j
  constructor
  · intro hx
    have h0 : isoRatioCoeff α β ψ (Fin.cons i f) * reflCoeff hρ₂ hβ i j = 0 := by
      rwa [hx, mul_zero] at heq
    exact (mul_eq_zero.mp h0).resolve_left hζi
  · intro hy
    have h0 : isoRatioCoeff α β ψ (Fin.cons j f) * reflCoeff hρ₁ hα i j = 0 := by
      have heq' := heq.symm
      rwa [hy, mul_zero] at heq'
    exact (mul_eq_zero.mp h0).resolve_left hζj

include hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ in
/-- Under an isomorphism `ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d)` between
finite-dimensional irreducible reflection representations with `1 ≤ d ≤ Module.finrank F V₁ - 1`,
the reflection coefficients `reflCoeff hρ₁ hα i j` and `reflCoeff hρ₂ hβ i j` are nonzero
simultaneously. -/
theorem reflCoeff_ne_zero_iff (i j : S) :
    reflCoeff hρ₁ hα i j ≠ 0 ↔ reflCoeff hρ₂ hβ i j ≠ 0 :=
  not_congr (reflCoeff_eq_zero_iff hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ i j)

include hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ in
/-- Coincidence of associated digraphs: two finite-dimensional irreducible reflection
representations with isomorphic exterior powers `⋀[F]^d V₁ ≃ ⋀[F]^d V₂`
(`1 ≤ d ≤ Module.finrank F V₁ - 1`) have identical associated digraphs on `S`. -/
theorem assocDigraph_eq : assocDigraph ρ₁ Subtype.val α = assocDigraph ρ₂ Subtype.val β := by
  ext i j
  rw [assocDigraph_adj_iff_reflCoeff_ne_zero hρ₁ hα,
    assocDigraph_adj_iff_reflCoeff_ne_zero hρ₂ hβ,
    reflCoeff_ne_zero_iff hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ i j]

end SameDigraph

end DigraphCoincidence

end Papers.arxiv_2401_08215
