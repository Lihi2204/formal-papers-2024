module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean B Nganou, "MV-frames",
   arXiv:2405.03604, https://arxiv.org/abs/2405.03604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03604.Defs

import Mathlib.Order.ModularLattice
import Mathlib.Tactic.Linarith
import TauCeti.Order.CompactlyGenerated

/-!
# Coherent and Algebraic MV-Frames (`arXiv:2405.03604`, Section 2)

This module formalizes Section 2 (*Coherent MV-algebras*) of Jean B. Nganou, *"MV-frames"*
(`arXiv:2405.03604`, lines 72–193), characterizing algebraic, regular, and coherent MV-frames
as well as complete and coherent MV-homomorphisms between algebraic MV-frames.

## Main declarations (`main.tex`, Section 2, lines 72–193)

- Lemma 2.1, Proposition 2.2, Corollary 2.3:
  `isCompactElement_pseudocompl_pseudocompl_booleanSkeleton`,
  `isCompactlyGenerated_booleanSkeleton`, `isAtomistic_booleanSkeleton_of_isCompactlyGenerated`,
  `exists_mvEquiv_pi_finLukChain_or_unitInterval_of_isCompactlyGenerated`.
- Proposition 2.4, Corollary 2.5, Corollary 2.6:
  `isCompactElement_pi_finLukChain_iff`, `isCompactElement_pi_unitInterval_iff`,
  `isCompactElement_prod_pi_finLukChain_unitInterval_iff`,
  `setOf_isCompactElement_pi_unitInterval`, `setOf_isCompactElement_pi_finLukChain`,
  `hasFIP_pi_finLukChain`, `hasFIP_prod_pi_finLukChain_unitInterval`.
- Theorem 2.8, Corollary 2.9,
  Corollary 2.10: `isCompactlyGenerated_pi_finLukChain`,
  `exists_mvEquiv_pi_finLukChain_of_isCompactlyGenerated`,
  `isCompactlyGenerated_iff_exists_mvEquiv_pi_finLukChain`, `canonicalMVFrame`,
  `isRegularFrame_pi_finLukChain_iff`, `isRegularFrame_iff_exists_mvEquiv_powerset`,
  `finite_of_isCoherentFrame`, `isCoherentFrame_of_finite`, `isCoherentFrame_of_finite_mvFrame`,
  `isCoherentFrame_iff_finite`.
- Remark 2.11, Proposition 2.12, Examples 2.13–2.14:
  `not_exists_isMaximalCompact_of_infinite`, `not_exists_isMaximalCompact_nat_bool`,
  `isMaximalCompact_pi_finLukChain_iff_of_finite`, `isBooleanCompact_pi_finLukChain_iff`,
  `isCompleteMVHom_iff_map_sSup`, `isCompleteMVHom_iff_continuous_discretePi`,
  `isCoherentMVHom_iff_isComplete_and_maps_isBooleanCompact`, `isCoherentMVHom_tfae_pi_finLukChain`,
  `vacuousMaxCompactHom`, `not_isCoherentMVHom_of_vacuous_isMaximalCompact_witness`,
  `ex213_diagHom`, `isCompleteMVHom_ex213_diagHom`, `not_isCompactElement_ex213_diagHom_half`,
  `not_isCoherentMVHom_ex213_diagHom`, `ex214_embedHom`, `continuous_ex214_embedHom`,
  `isCompleteMVHom_ex214_embedHom`, `isCoherentMVHom_ex214_embedHom`.

## Formalization Notes

In `arXiv:2405.03604`, Remark 2.11 states that the maximal compact elements
(Definition 2.7: maximal in `(k(A), ≤)`) of `∏_{x ∈ X} Ł_{n_x}` are the characteristic functions
`χ_F` of finite subsets `F ⊆ X`, and Proposition 2.12 uses preservation
of these elements to characterize coherent homomorphisms. When `X` is infinite, `k(A) = ⊕_{x ∈ X}
Ł_{n_x}` has no maximal elements (`not_exists_isMaximalCompact_of_infinite`), so a complete
non-coherent map out of an infinite product vacuously preserves literal `IsMaximalCompact`
(`not_isCoherentMVHom_of_vacuous_isMaximalCompact_witness`). The elements `χ_F` for finite `F ⊆ X`
are precisely the Boolean-compact elements `IsBooleanCompact`
(`isBooleanCompact_pi_finLukChain_iff`), for which Proposition 2.12 holds for all index sets
(`isCoherentMVHom_iff_isComplete_and_maps_isBooleanCompact`, `isCoherentMVHom_tfae_pi_finLukChain`).
-/

public section

namespace Papers.arxiv_2405_03604

universe u v

open MVAlgebra

/-! ### Internal Helpers on Finite Chains, Coordinate Spikes, and Order Isomorphisms -/

private lemma finite_finLukChain (n : ℕ) : Finite (FinLukChain n) := by
  refine Finite.of_injective
    (fun k : FinLukChain n ↦
      (⟨k.1.toNat, by obtain ⟨h0, h1⟩ := Set.mem_Icc.mp k.2; omega⟩ : Fin (n + 2)))
    fun k₁ k₂ h ↦ Subtype.ext ?_
  have hv : k₁.1.toNat = k₂.1.toNat := congrArg Fin.val h
  obtain ⟨h0₁, _⟩ := Set.mem_Icc.mp k₁.2; obtain ⟨h0₂, _⟩ := Set.mem_Icc.mp k₂.2; omega

private lemma coe_bot_finLukChain (n : ℕ) : ((⊥ : FinLukChain n) : ℤ) = 0 := by
  rw [IsMVFrame.bot_eq_mvZero, coe_mvZero_icc]

private lemma coe_top_finLukChain (n : ℕ) : ((⊤ : FinLukChain n) : ℤ) = (n : ℤ) + 1 := by
  rw [IsMVFrame.top_eq_mvOne, coe_mvOne_icc]

private lemma top_ne_bot_finLukChain (n : ℕ) : (⊤ : FinLukChain n) ≠ ⊥ := fun h ↦ by
  have hv := congrArg Subtype.val h
  rw [coe_top_finLukChain, coe_bot_finLukChain] at hv; omega

private lemma coord_sSup_mem_finLukChain {X : Type*} {n : X → ℕ}
    {S : Set (∀ x : X, FinLukChain (n x))} (hSne : S.Nonempty) (x : X) :
    ∃ s ∈ S, s x = (sSup S) x := by
  have _ : Finite (FinLukChain (n x)) := finite_finLukChain (n x)
  have hfin : ((fun g : ∀ z, FinLukChain (n z) ↦ g x) '' S).Finite := Set.toFinite _
  let F : Finset (FinLukChain (n x)) := hfin.toFinset
  have hFne : F.Nonempty := let ⟨g, hg⟩ := hSne; ⟨g x, hfin.mem_toFinset.mpr ⟨g, hg, rfl⟩⟩
  obtain ⟨s, hsS, hsm⟩ := hfin.mem_toFinset.mp (Finset.max'_mem F hFne)
  refine ⟨s, hsS, hsm.trans (le_antisymm (hsm ▸ le_sSup hsS x) ?_)⟩
  rw [sSup_apply]
  exact iSup_le fun ⟨g, hgS⟩ ↦ Finset.le_max' F (g x) (hfin.mem_toFinset.mpr ⟨g, hgS, rfl⟩)

private lemma isBoolean_finLukChain_iff {n : ℕ} {v : FinLukChain n} :
    IsBoolean v ↔ v = ⊥ ∨ v = ⊤ := by
  rw [isBoolean_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hv := congrArg Subtype.val h
    rw [coe_mvAdd_icc] at hv; change min (v.1 + v.1) ((n : ℤ) + 1) = v.1 at hv
    obtain ⟨h0, h1⟩ := Set.mem_Icc.mp v.2
    rcases (by omega : v.1 = 0 ∨ v.1 = (n : ℤ) + 1) with hv0 | hv1
    · exact Or.inl (Subtype.ext (hv0.trans (coe_bot_finLukChain n).symm))
    · exact Or.inr (Subtype.ext (hv1.trans (coe_top_finLukChain n).symm))
  · rintro (rfl | rfl)
    · rw [IsMVFrame.bot_eq_mvZero]; exact isBoolean_iff.mp isBoolean_zero
    · rw [IsMVFrame.top_eq_mvOne]; exact isBoolean_iff.mp isBoolean_one

private lemma coe_mvNSMul_finLukChain (n k : ℕ) (v : FinLukChain n) :
    ((mvNSMul k v : FinLukChain n) : ℤ) = min ((k : ℤ) * v.1) ((n : ℤ) + 1) := by
  induction k with
  | zero =>
    simp only [mvNSMul_zero, coe_mvZero_icc, Nat.cast_zero, zero_mul]
    exact (min_eq_left (by omega)).symm
  | succ k ih =>
    rw [mvNSMul_succ, coe_mvAdd_icc, ih]
    change min (min ((k : ℤ) * v.1) ((n : ℤ) + 1) + v.1) ((n : ℤ) + 1) =
      min (((k + 1 : ℕ) : ℤ) * v.1) ((n : ℤ) + 1)
    push_cast
    obtain ⟨hv0, hv1⟩ := Set.mem_Icc.mp v.2
    rcases le_total ((k : ℤ) * v.1) ((n : ℤ) + 1) with hle | hge
    · rw [min_eq_left hle, show ((k : ℤ) + 1) * v.1 = (k : ℤ) * v.1 + v.1 by ring]
    · have hge' : (n : ℤ) + 1 ≤ ((k : ℤ) + 1) * v.1 := by
        rw [show ((k : ℤ) + 1) * v.1 = (k : ℤ) * v.1 + v.1 by ring]; omega
      rw [min_eq_right hge, min_eq_right hge', min_eq_right (by omega)]

private noncomputable def chainSingle {X : Type*} (n : X → ℕ) (x₀ : X)
    (v : FinLukChain (n x₀)) : ∀ x : X, FinLukChain (n x) :=
  let _ := Classical.propDecidable
  fun x ↦ if h : x = x₀ then h ▸ v else ⊥

private lemma chainSingle_eq_same {X : Type*} (n : X → ℕ) (x₀ : X) (v : FinLukChain (n x₀)) :
    chainSingle n x₀ v x₀ = v := by classical simp [chainSingle]

private lemma chainSingle_eq_of_ne {X : Type*} (n : X → ℕ) (x₀ : X) (v : FinLukChain (n x₀))
    {x : X} (hx : x ≠ x₀) : chainSingle n x₀ v x = ⊥ := by classical simp [chainSingle, hx]

private lemma orderIso_isCompactlyGenerated {L₁ L₂ : Type*} [CompleteLattice L₁]
    [CompleteLattice L₂] (e : L₁ ≃o L₂) [IsCompactlyGenerated L₁] :
    IsCompactlyGenerated L₂ := by
  refine ⟨fun b ↦ ?_⟩
  obtain ⟨s, hs_comp, hs_lub⟩ := IsCompactlyGenerated.exists_isLUB (e.symm b)
  refine ⟨e '' s, fun _ ⟨a, ha, h⟩ ↦ h ▸ e.isCompactElement (hs_comp a ha),
    fun _ ⟨a, ha, h⟩ ↦ h ▸ e.le_symm_apply.mp (hs_lub.1 ha), fun u hu ↦ ?_⟩
  simpa using e.monotone (hs_lub.2 fun a ha ↦ e.le_symm_apply.mpr (hu ⟨a, ha, rfl⟩))

private lemma coe_finsetSup_booleanSkeleton {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (T : Finset (booleanSkeletonSubalgebra A)) :
    ((T.sup id : booleanSkeletonSubalgebra A) : A) = T.sup Subtype.val := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact IsMVFrame.bot_eq_mvZero.symm
  | insert b s _ ih =>
    simp only [Finset.sup_insert, id_eq]
    calc ((b ⊔ s.sup id : booleanSkeletonSubalgebra A) : A)
        = mvSup b.1 ((s.sup id : booleanSkeletonSubalgebra A) : A) := rfl
      _ = b.1 ⊔ ((s.sup id : booleanSkeletonSubalgebra A) : A) := (IsMVFrame.sup_eq_mvSup _ _).symm
      _ = b.1 ⊔ s.sup Subtype.val := congrArg (b.1 ⊔ ·) ih

/-! ### Double Pseudocomplementation, Boolean Skeleton, and Atomistic Decomposition -/

/-- If `x` is a compact element of a complete MV-algebra `A`, then its double pseudocomplement
`x**` is a compact element of the Boolean skeleton `booleanSkeletonSubalgebra A`. -/
theorem isCompactElement_pseudocompl_pseudocompl_booleanSkeleton
    {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A] {x : A}
    (hx : IsCompactElement x) :
    IsCompactElement (⟨IsMVFrame.pseudocompl (IsMVFrame.pseudocompl x),
      IsMVFrame.isBoolean_pseudocompl _⟩ : booleanSkeletonSubalgebra A) := by
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
  intro S hle
  have hx_le : x ≤ sSup (Subtype.val '' S) :=
    (IsMVFrame.le_pseudocompl_pseudocompl x).trans hle
  obtain ⟨t, ht_sub, hxt⟩ :=
    (isCompactElement_iff_exists_le_sSup_of_le_sSup x).mp hx (Subtype.val '' S) hx_le
  classical
  let T : Finset (booleanSkeletonSubalgebra A) :=
    t.preimage Subtype.val Subtype.val_injective.injOn
  have hT_sub : (T : Set (booleanSkeletonSubalgebra A)) ⊆ S := fun b hb ↦ by
    obtain ⟨s, hsS, hse⟩ := ht_sub (Finset.mem_preimage.mp hb)
    exact Subtype.val_injective hse ▸ hsS
  have hxT : x ≤ ((T.sup id : booleanSkeletonSubalgebra A) : A) := by
    refine hxt.trans ?_
    rw [coe_finsetSup_booleanSkeleton]
    refine Finset.sup_le fun a ha ↦ ?_
    obtain ⟨s, _, rfl⟩ := ht_sub ha
    exact Finset.le_sup (f := Subtype.val) (Finset.mem_preimage.mpr ha)
  refine ⟨T, hT_sub, ?_⟩
  change IsMVFrame.pseudocompl (IsMVFrame.pseudocompl x) ≤
    ((T.sup id : booleanSkeletonSubalgebra A) : A)
  calc IsMVFrame.pseudocompl (IsMVFrame.pseudocompl x)
      ≤ IsMVFrame.pseudocompl
          (IsMVFrame.pseudocompl ((T.sup id : booleanSkeletonSubalgebra A) : A)) :=
        IsMVFrame.pseudocompl_pseudocompl_mono hxT
    _ = ((T.sup id : booleanSkeletonSubalgebra A) : A) :=
        IsMVFrame.pseudocompl_pseudocompl_of_isBoolean (T.sup id).2

/-- The Boolean skeleton of any algebraic MV-frame is an algebraic complete Boolean algebra. -/
theorem isCompactlyGenerated_booleanSkeleton
    {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A] [IsCompactlyGenerated A] :
    IsCompactlyGenerated (booleanSkeletonSubalgebra A) := by
  refine ⟨fun x ↦ ?_⟩
  let s : Set (booleanSkeletonSubalgebra A) :=
    {b : booleanSkeletonSubalgebra A | IsCompactElement b ∧ b ≤ x}
  refine ⟨s, fun b hb ↦ hb.1, isLUB_iff_sSup_eq.mpr (Subtype.ext ?_)⟩
  rw [coe_sSup_booleanSkeletonSubalgebra]
  refine le_antisymm (sSup_le fun _ ⟨b, hb, h⟩ ↦ h ▸ hb.2) ?_
  conv_lhs => rw [← sSup_compact_le_eq x.1]
  refine sSup_le fun a ⟨ha_comp, hax⟩ ↦ ?_
  let b : booleanSkeletonSubalgebra A :=
    ⟨IsMVFrame.pseudocompl (IsMVFrame.pseudocompl a), IsMVFrame.isBoolean_pseudocompl _⟩
  have hb_le : b ≤ x :=
    (IsMVFrame.pseudocompl_pseudocompl_mono hax).trans_eq
      (IsMVFrame.pseudocompl_pseudocompl_of_isBoolean x.2)
  exact (IsMVFrame.le_pseudocompl_pseudocompl a).trans
    (le_sSup ⟨b, ⟨isCompactElement_pseudocompl_pseudocompl_booleanSkeleton ha_comp, hb_le⟩, rfl⟩)

/-- The Boolean skeleton of any algebraic MV-frame is atomistic. -/
theorem isAtomistic_booleanSkeleton_of_isCompactlyGenerated
    {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A] [IsCompactlyGenerated A] :
    IsAtomistic (booleanSkeletonSubalgebra A) := by
  have _ : IsCompactlyGenerated (booleanSkeletonSubalgebra A) :=
    isCompactlyGenerated_booleanSkeleton
  exact isAtomistic_of_complementedLattice

/-- Every algebraic MV-frame is MV-isomorphic to a direct product of finite Łukasiewicz chains and
copies of the standard MV-algebra `unitInterval`. -/
theorem exists_mvEquiv_pi_finLukChain_or_unitInterval_of_isCompactlyGenerated
    {A : Type u} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A] [IsCompactlyGenerated A] :
    ∃ (I J : Type u) (n : I → ℕ),
      Nonempty (MVEquiv A ((∀ i : I, FinLukChain (n i)) × (J → unitInterval))) := by
  have _ : IsAtomistic (booleanSkeletonSubalgebra A) :=
    isAtomistic_booleanSkeleton_of_isCompactlyGenerated
  exact IsMVFrame.exists_mvEquiv_pi_icc_or_unitInterval_of_isAtomistic

/-! ### Compact Elements and FIP in Products of Chains -/

private lemma isCompactElement_fst_of_prod {L₁ L₂ : Type*} [CompleteLattice L₁]
    [CompleteLattice L₂] {p : L₁ × L₂} (hp : IsCompactElement p) :
    IsCompactElement p.1 := by
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
  intro S₁ hp₁
  rcases S₁.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨∅, by simp, by simpa using hp₁⟩
  · let S : Set (L₁ × L₂) := (fun x ↦ (x, p.2)) '' S₁
    have hleS : p ≤ sSup S := by
      refine ⟨?_, ?_⟩
      · rw [Prod.fst_sSup, show Prod.fst '' S = S₁ by ext x; simp [S]]
        exact hp₁
      · rw [Prod.snd_sSup]
        exact le_sSup ⟨(x₀, p.2), ⟨x₀, hx₀, rfl⟩, rfl⟩
    obtain ⟨t, ht_sub, hpt⟩ :=
      (isCompactElement_iff_exists_le_sSup_of_le_sSup p).mp hp S hleS
    classical
    refine ⟨t.image Prod.fst, fun x hx ↦ ?_, hpt.1.trans ?_⟩
    · obtain ⟨q, hqt, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨x', hx', hq⟩ := ht_sub hqt
      exact (congrArg Prod.fst hq) ▸ hx'
    · rw [Finset.sup_image]
      have hfst : ∀ u : Finset (L₁ × L₂), (u.sup id).1 = u.sup Prod.fst := fun u ↦ by
        induction u using Finset.induction_on with
        | empty => rfl
        | insert a s _ ih => simp [ih]
      exact (hfst t).le

private lemma isCompactElement_prod_bot_right {L₁ L₂ : Type*} [CompleteLattice L₁]
    [CompleteLattice L₂] {a : L₁} (ha : IsCompactElement a) :
    IsCompactElement ((a, ⊥) : L₁ × L₂) := by
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
  intro S hle
  have hle₁ : a ≤ sSup (Prod.fst '' S) := by rw [← Prod.fst_sSup]; exact hle.1
  obtain ⟨t₁, ht₁_sub, hat₁⟩ :=
    (isCompactElement_iff_exists_le_sSup_of_le_sSup a).mp ha (Prod.fst '' S) hle₁
  classical
  choose g hgS hgfst using fun x : t₁ ↦ ht₁_sub x.2
  let t : Finset (L₁ × L₂) := t₁.attach.image g
  refine ⟨t, ?_, hat₁.trans ?_, bot_le⟩
  · intro q hq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
    exact hgS x
  · refine Finset.sup_le fun x hx ↦ ?_
    have hle_sup : g ⟨x, hx⟩ ≤ t.sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem g (Finset.mem_attach _ _))
    exact (hgfst ⟨x, hx⟩).symm.le.trans hle_sup.1

private lemma isCompactElement_prod_iff {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLattice L₂]
    {p : L₁ × L₂} :
    IsCompactElement p ↔ IsCompactElement p.1 ∧ IsCompactElement p.2 := by
  refine ⟨fun hp ↦ ⟨isCompactElement_fst_of_prod hp,
    isCompactElement_fst_of_prod (OrderIso.prodComm.isCompactElement hp)⟩, ?_⟩
  rintro ⟨hp₁, hp₂⟩
  have h₁ : IsCompactElement ((p.1, ⊥) : L₁ × L₂) := isCompactElement_prod_bot_right hp₁
  have h₂ : IsCompactElement ((⊥, p.2) : L₁ × L₂) :=
    OrderIso.prodComm.isCompactElement (isCompactElement_prod_bot_right (L₂ := L₁) hp₂)
  have hp_eq : ((p.1, ⊥) ⊔ (⊥, p.2) : L₁ × L₂) = p := Prod.ext (sup_bot_eq _) (bot_sup_eq _)
  exact hp_eq ▸ h₁.sup h₂

/-- An element of a direct product of finite Łukasiewicz chains `∀ x : X, FinLukChain (n x)` is
compact if and only if it belongs to the finite-support direct sum `FinSupportPi`. -/
theorem isCompactElement_pi_finLukChain_iff {X : Type*} {n : X → ℕ}
    {f : ∀ x : X, FinLukChain (n x)} :
    IsCompactElement f ↔ f ∈ FinSupportPi (fun x ↦ FinLukChain (n x)) := by
  rw [mem_finSupportPi]
  constructor
  · intro hf
    let β : X → ∀ x : X, FinLukChain (n x) := fun k ↦ chainSingle n k (f k)
    have hle : f ≤ ⨆ k : X, β k := fun x ↦ by
      rw [iSup_apply]
      have hsame : β x x = f x := chainSingle_eq_same n x (f x)
      exact hsame.symm.le.trans (le_iSup (fun k ↦ β k x) x)
    obtain ⟨F, hF⟩ := hf.exists_finset_of_le_iSup β hle
    refine F.finite_toSet.subset fun x hx ↦ ?_
    by_contra hxF
    have hbot : (⨆ k ∈ F, β k) x = ⊥ := by
      simp only [iSup_apply]
      exact le_antisymm (iSup₂_le fun k hk ↦
        (chainSingle_eq_of_ne n k (f k) fun h ↦ by subst h; exact hxF hk).le) bot_le
    exact hx (le_bot_iff.mp ((hF x).trans hbot.le))
  · intro hfin
    rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
    intro S hle
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · refine ⟨∅, by simp, ?_⟩
      have hbot : (sSup (∅ : Set (∀ x : X, FinLukChain (n x)))) = ⊥ := sSup_empty
      rw [hbot] at hle
      simpa using hle
    · classical
      let F : Finset X := hfin.toFinset
      choose g hgS hgk using fun k : F ↦ coord_sSup_mem_finLukChain hSne k.1
      let t : Finset (∀ x : X, FinLukChain (n x)) := F.attach.image g
      refine ⟨t, fun q hq ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq; exact hgS k
      · by_cases hx : f x = ⊥
        · simp [hx]
        · have hxF : x ∈ F := hfin.mem_toFinset.mpr hx
          have hle_t : g ⟨x, hxF⟩ ≤ t.sup id :=
            Finset.le_sup (f := id) (Finset.mem_image_of_mem g (Finset.mem_attach _ _))
          exact (hle x).trans ((hgk ⟨x, hxF⟩).symm.le.trans (hle_t x))

/-- In any power `X → unitInterval` of the standard MV-algebra `[0, 1]`, the only compact element
is `⊥`. -/
theorem isCompactElement_pi_unitInterval_iff {X : Type*} {f : X → unitInterval} :
    IsCompactElement f ↔ f = ⊥ := by
  refine ⟨fun hf ↦ ?_, by rintro rfl; exact IsCompactElement.bot⟩
  by_contra hne
  have hex : ∃ j : X, f j ≠ ⊥ := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨j, hj⟩ := hex
  have hpos : (0 : ℝ) < (f j : ℝ) :=
    lt_of_le_of_ne (f j).2.1 fun h0 ↦ hj (Subtype.ext h0.symm)
  classical
  let xSeq : ℕ → unitInterval := fun n ↦
    ⟨(n : ℝ) / ((n : ℝ) + 1) * (f j : ℝ),
      mul_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity)) (f j).2.1,
      (mul_le_of_le_one_left (f j).2.1
        ((div_le_one (by positivity)).mpr (by linarith))).trans (f j).2.2⟩
  let β : ℕ → (X → unitInterval) := fun n k ↦ if k = j then xSeq n else f k
  have hβ_mono : Monotone β := fun m n hmn k ↦ by
    dsimp only [β]
    split_ifs with hkj
    · refine mul_le_mul_of_nonneg_right ?_ (f j).2.1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmnR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      nlinarith
    · exact le_rfl
  have hle_sup : f ≤ ⨆ n : ℕ, β n := fun k ↦ by
    rw [iSup_apply]
    by_cases hkj : k = j
    · subst hkj
      let u : unitInterval := ⨆ n : ℕ, β n k
      have hu_ge : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) * (f k : ℝ) ≤ (u : ℝ) := fun n ↦ by
        have hle_R : (β n k : ℝ) ≤ (u : ℝ) := Subtype.coe_le_coe.mpr (le_iSup (fun n ↦ β n k) n)
        simpa [β, xSeq] using hle_R
      change (f k : ℝ) ≤ (u : ℝ)
      by_contra hlt
      push Not at hlt
      have hgap : 0 < (f k : ℝ) - (u : ℝ) := sub_pos.mpr hlt
      obtain ⟨N, hN⟩ := exists_nat_gt ((f k : ℝ) / ((f k : ℝ) - (u : ℝ)))
      have hN' : (f k : ℝ) < (N : ℝ) * ((f k : ℝ) - (u : ℝ)) := (div_lt_iff₀ hgap).mp hN
      have hNu := hu_ge N
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hNpos] at hNu
      linarith
    · have h0 : β 0 k = f k := ite_eq_right_iff.mpr fun h ↦ (hkj h).elim
      exact h0.symm.le.trans (le_iSup (fun n ↦ β n k) 0)
  obtain ⟨F, hF⟩ := hf.exists_finset_of_le_iSup β hle_sup
  let N := F.sup id
  have hFN : (⨆ n ∈ F, β n) ≤ β N := iSup₂_le fun n hn ↦ hβ_mono (Finset.le_sup (f := id) hn)
  have hfj : (f j : ℝ) ≤ (β N j : ℝ) := Subtype.coe_le_coe.mpr ((hF j).trans (hFN j))
  have hlt_self : (β N j : ℝ) < (f j : ℝ) := by
    simp only [β, ↓reduceIte, xSeq]
    have hlt1 : (N : ℝ) / ((N : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  exact hlt_self.not_ge hfj

/-- Characterization of compact elements in `(∀ i : I, FinLukChain (n i)) × (J → unitInterval)`:
`p` is compact if and only if `p.1` has finite support and `p.2 = ⊥`. -/
theorem isCompactElement_prod_pi_finLukChain_unitInterval_iff
    {I J : Type*} {n : I → ℕ} {p : (∀ i : I, FinLukChain (n i)) × (J → unitInterval)} :
    IsCompactElement p ↔ p.1 ∈ FinSupportPi (fun i ↦ FinLukChain (n i)) ∧ p.2 = ⊥ := by
  rw [isCompactElement_prod_iff, isCompactElement_pi_finLukChain_iff,
    isCompactElement_pi_unitInterval_iff]

/-- The set of compact elements of `X → unitInterval` is `{⊥}`. -/
theorem setOf_isCompactElement_pi_unitInterval (X : Type*) :
    {f : X → unitInterval | IsCompactElement f} = {⊥} := by
  ext f; exact isCompactElement_pi_unitInterval_iff

/-- The set of compact elements of `∀ x : X, FinLukChain (n x)` is the direct sum
`FinSupportPi (fun x ↦ FinLukChain (n x))`. -/
theorem setOf_isCompactElement_pi_finLukChain {X : Type*} (n : X → ℕ) :
    {f : ∀ x : X, FinLukChain (n x) | IsCompactElement f} =
      FinSupportPi (fun x ↦ FinLukChain (n x)) := by
  ext f; exact isCompactElement_pi_finLukChain_iff

/-- Every direct product `∀ x : X, FinLukChain (n x)` of finite Łukasiewicz chains has the finite
intersection property. -/
theorem hasFIP_pi_finLukChain {X : Type*} (n : X → ℕ) :
    HasFIP (∀ x : X, FinLukChain (n x)) := by
  rw [hasFIP_iff]
  intro a b ha hb
  rw [isCompactElement_pi_finLukChain_iff, mem_finSupportPi] at ha hb ⊢
  refine ha.subset fun x hx hax ↦ hx ?_
  change a x ⊓ b x = ⊥
  rw [hax, bot_inf_eq]

/-- Every MV-frame of the form `(∀ i : I, FinLukChain (n i)) × (J → unitInterval)` has the finite
intersection property. -/
theorem hasFIP_prod_pi_finLukChain_unitInterval {I J : Type*} (n : I → ℕ) :
    HasFIP ((∀ i : I, FinLukChain (n i)) × (J → unitInterval)) := by
  rw [hasFIP_iff]
  intro p q hp hq
  rw [isCompactElement_prod_pi_finLukChain_unitInterval_iff] at hp hq ⊢
  refine ⟨?_, ?_⟩
  · rw [← isCompactElement_pi_finLukChain_iff]
    exact hasFIP_iff.mp (hasFIP_pi_finLukChain n)
      (isCompactElement_pi_finLukChain_iff.mpr hp.1)
      (isCompactElement_pi_finLukChain_iff.mpr hq.1)
  · change p.2 ⊓ q.2 = ⊥
    rw [hp.2, hq.2, bot_inf_eq]

/-! ### Characterization of Algebraic, Regular, and Coherent MV-Frames -/

/-- Every direct product `∀ x : X, FinLukChain (n x)` of finite Łukasiewicz chains is an algebraic
MV-frame (`IsCompactlyGenerated`). -/
theorem isCompactlyGenerated_pi_finLukChain {X : Type*} (n : X → ℕ) :
    IsCompactlyGenerated (∀ x : X, FinLukChain (n x)) := by
  refine ⟨fun α ↦ ?_⟩
  let β : X → ∀ x : X, FinLukChain (n x) := fun t ↦ chainSingle n t (α t)
  refine ⟨Set.range β, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [isCompactElement_pi_finLukChain_iff, mem_finSupportPi]
    refine (Set.finite_singleton t).subset fun x hx ↦ ?_
    by_contra hxt
    exact hx (chainSingle_eq_of_ne n t (α t) hxt)
  · refine ⟨?_, fun u hu x ↦ (chainSingle_eq_same n x (α x)).symm.le.trans (hu ⟨x, rfl⟩ x)⟩
    rintro _ ⟨t, rfl⟩ x
    by_cases hxt : x = t
    · subst hxt; exact (chainSingle_eq_same n x (α x)).le
    · change chainSingle n t (α t) x ≤ α x
      rw [chainSingle_eq_of_ne n t (α t) hxt]; exact bot_le

/-- Every algebraic MV-frame `A` is MV-isomorphic to a direct product of finite Łukasiewicz chains
`∀ x : X, FinLukChain (n x)`. -/
theorem exists_mvEquiv_pi_finLukChain_of_isCompactlyGenerated
    {A : Type u} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A] [IsCompactlyGenerated A] :
    ∃ (X : Type u) (n : X → ℕ), Nonempty (MVEquiv A (∀ x : X, FinLukChain (n x))) := by
  obtain ⟨I, J, n, ⟨e⟩⟩ :=
    exists_mvEquiv_pi_finLukChain_or_unitInterval_of_isCompactlyGenerated (A := A)
  have _ : IsCompactlyGenerated ((∀ i : I, FinLukChain (n i)) × (J → unitInterval)) :=
    orderIso_isCompactlyGenerated e.orderIso
  have hJ : IsEmpty J := ⟨fun j₀ ↦ by
    let α : (∀ i : I, FinLukChain (n i)) × (J → unitInterval) :=
      (⊥, piCharFun (fun _ ↦ unitInterval) {j₀})
    have hsub : {c : (∀ i : I, FinLukChain (n i)) × (J → unitInterval) |
        IsCompactElement c ∧ c ≤ α} ⊆ {⊥} := fun c ⟨hc_comp, hc_le⟩ ↦ by
      obtain ⟨_, hc₂⟩ := isCompactElement_prod_pi_finLukChain_unitInterval_iff.mp hc_comp
      exact Prod.ext (le_bot_iff.mp hc_le.1) hc₂
    have hα_bot : α ≤ ⊥ := by
      conv_lhs => rw [← sSup_compact_le_eq α]
      exact sSup_le fun c hc ↦ (Set.mem_singleton_iff.mp (hsub hc)).le
    have hj₀ : (⊤ : unitInterval) ≤ ⊥ := by simpa [α] using hα_bot.2 j₀
    have h10 : (1 : ℝ) ≤ 0 := hj₀
    linarith⟩
  let projEquiv : MVEquiv ((∀ i : I, FinLukChain (n i)) × (J → unitInterval))
      (∀ i : I, FinLukChain (n i)) :=
    { toEquiv :=
        { toFun := Prod.fst
          invFun := fun f ↦ (f, ⊥)
          left_inv := fun p ↦ Prod.ext rfl (funext fun j ↦ (hJ.false j).elim)
          right_inv := fun _ ↦ rfl }
      map_mvZero' := rfl
      map_mvNeg' := fun _ ↦ rfl
      map_mvAdd' := fun _ _ ↦ rfl }
  exact ⟨I, n, ⟨e.trans projEquiv⟩⟩

/-- A complete MV-algebra `A` is an algebraic MV-frame if and only if it is MV-isomorphic to a
direct product of finite Łukasiewicz chains. -/
theorem isCompactlyGenerated_iff_exists_mvEquiv_pi_finLukChain
    {A : Type u} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A] :
    IsCompactlyGenerated A ↔
      ∃ (X : Type u) (n : X → ℕ), Nonempty (MVEquiv A (∀ x : X, FinLukChain (n x))) := by
  refine ⟨fun _ ↦ exists_mvEquiv_pi_finLukChain_of_isCompactlyGenerated, ?_⟩
  rintro ⟨X, n, ⟨e⟩⟩
  have _ : IsCompactlyGenerated (∀ x : X, FinLukChain (n x)) :=
    isCompactlyGenerated_pi_finLukChain n
  exact orderIso_isCompactlyGenerated e.symm.orderIso

/-- Canonical `Order.Frame A` structure extending the ambient `CompleteLattice A` of a complete
MV-algebra via infinite meet-join distributivity. -/
@[expose, instance_reducible]
noncomputable def canonicalMVFrame (A : Type*) [MVAlgebra A] [CompleteLattice A] [IsMVFrame A] :
    Order.Frame A :=
  Order.Frame.ofMinimalAxioms ⟨fun a S ↦ (IsMVFrame.inf_sSup_eq a S).le⟩

private lemma canonicalMVFrame_compl_eq_pseudocompl {A : Type*} [MVAlgebra A] [CompleteLattice A]
    [IsMVFrame A] (z : A) :
    @Compl.compl A (canonicalMVFrame A).toCompl z = IsMVFrame.pseudocompl z := by
  let _ : Order.Frame A := canonicalMVFrame A
  exact le_antisymm (IsMVFrame.le_pseudocompl_iff.mpr compl_inf_eq_bot)
    (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (IsMVFrame.pseudocompl_inf_self z)))

private lemma mvEquiv_pseudocompl {A B : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]
    [MVAlgebra B] [CompleteLattice B] [IsMVFrame B] (e : MVEquiv A B) (z : A) :
    e (IsMVFrame.pseudocompl z) = IsMVFrame.pseudocompl (e z) := by
  refine le_antisymm ?_ ?_
  · rw [IsMVFrame.le_pseudocompl_iff]
    change e.orderIso (IsMVFrame.pseudocompl z) ⊓ e.orderIso z = ⊥
    rw [← e.orderIso.map_inf, IsMVFrame.pseudocompl_inf_self, e.orderIso.map_bot]
  · rw [← e.orderIso.apply_symm_apply (IsMVFrame.pseudocompl (e z)), e.orderIso_apply]
    refine e.orderIso.monotone (IsMVFrame.le_pseudocompl_iff.mpr ?_)
    apply e.orderIso.injective
    rw [e.orderIso.map_inf, e.orderIso.apply_symm_apply, e.orderIso_apply,
      IsMVFrame.pseudocompl_inf_self, e.orderIso.map_bot]

private lemma mvEquiv_isRegularFrame {A B : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]
    [MVAlgebra B] [CompleteLattice B] [IsMVFrame B] (e : MVEquiv A B)
    (hA : @Order.IsRegularFrame A (canonicalMVFrame A)) :
    @Order.IsRegularFrame B (canonicalMVFrame B) := by
  let _ : Order.Frame A := canonicalMVFrame A
  let _ : Order.Frame B := canonicalMVFrame B
  rw [Order.isRegularFrame_iff] at hA ⊢
  intro b
  refine le_antisymm ?_ (sSup_le fun y (hy : Order.RatherBelow y b) ↦ hy.le)
  have hb_eq : b = e.orderIso (sSup {x : A | Order.RatherBelow x (e.symm b)}) := by
    rw [← hA (e.symm b)]; exact (e.apply_symm_apply b).symm
  conv_lhs => rw [hb_eq]
  rw [e.orderIso.map_sSup, ← sSup_image]
  refine sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  refine le_sSup ?_
  change Order.RatherBelow x (e.symm b) at hx
  change Order.RatherBelow (e.orderIso x) b
  rw [Order.ratherBelow_iff, canonicalMVFrame_compl_eq_pseudocompl] at hx ⊢
  rw [e.orderIso_apply, ← mvEquiv_pseudocompl e x]
  have hsup : e.orderIso (IsMVFrame.pseudocompl x ⊔ e.symm b) = e.orderIso ⊤ := congrArg e hx
  rwa [e.orderIso.map_sup, e.orderIso.map_top, e.orderIso_apply, e.orderIso_apply,
    e.apply_symm_apply] at hsup

private noncomputable def piBoolChainPowersetEquiv {X : Type u} {n : X → ℕ}
    (hn : ∀ x : X, n x = 0) :
    @MVEquiv (∀ x : X, FinLukChain (n x)) (Set X) _ (MVAlgebra.ofBooleanAlgebra (Set X)) := by
  let _ : MVAlgebra (Set X) := MVAlgebra.ofBooleanAlgebra (Set X)
  let c1 (x : X) : FinLukChain (n x) := ⟨1, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let c0 (x : X) : FinLukChain (n x) := ⟨0, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  refine
    { toEquiv :=
        { toFun := fun f ↦ {x : X | (f x).1 = 1}
          invFun := fun S x ↦ by classical exact if x ∈ S then c1 x else c0 x
          left_inv := fun f ↦ funext fun x ↦ Subtype.ext <| by
            obtain ⟨h0, h1⟩ := Set.mem_Icc.mp (f x).2
            have hnx := hn x
            classical
            dsimp [c1, c0]
            split_ifs with hx
            · exact hx.symm
            · change (0 : ℤ) = (f x).1; omega
          right_inv := fun S ↦ by
            ext x; classical dsimp [c1, c0]; split_ifs with hx <;> simp [hx] }
      map_mvZero' := by
        ext x
        change ((mvZero : FinLukChain (n x)) : ℤ) = 1 ↔ x ∈ (mvZero : Set X)
        rw [coe_mvZero_icc, ofBooleanAlgebra_mvZero]; simp
      map_mvNeg' := fun f ↦ by
        ext x
        change ((mvNeg (f x) : FinLukChain (n x)) : ℤ) = 1 ↔
          x ∈ @mvNeg (Set X) (ofBooleanAlgebra (Set X)) {z | (f z).1 = 1}
        rw [coe_mvNeg_icc, ofBooleanAlgebra_mvNeg, Set.mem_compl_iff, Set.mem_ofPred_eq]
        obtain ⟨h0, h1⟩ := Set.mem_Icc.mp (f x).2
        have hnx := hn x; omega
      map_mvAdd' := fun f g ↦ by
        ext x
        change ((mvAdd (f x) (g x) : FinLukChain (n x)) : ℤ) = 1 ↔
          x ∈ @mvAdd (Set X) (ofBooleanAlgebra (Set X)) {z | (f z).1 = 1} {z | (g z).1 = 1}
        rw [coe_mvAdd_icc, ofBooleanAlgebra_mvAdd]
        change min ((f x).1 + (g x).1) ((n x : ℤ) + 1) = 1 ↔ (f x).1 = 1 ∨ (g x).1 = 1
        obtain ⟨hf0, hf1⟩ := Set.mem_Icc.mp (f x).2
        obtain ⟨hg0, hg1⟩ := Set.mem_Icc.mp (g x).2
        have hnx := hn x; omega }

private lemma isRegularFrame_canonical_set (X : Type u) :
    let _ : MVAlgebra (Set X) := MVAlgebra.ofBooleanAlgebra (Set X)
    let _ : IsMVFrame (Set X) := IsMVFrame.ofBooleanAlgebra (Set X)
    @Order.IsRegularFrame (Set X) (canonicalMVFrame (Set X)) := by
  let _ : MVAlgebra (Set X) := MVAlgebra.ofBooleanAlgebra (Set X)
  let _ : IsMVFrame (Set X) := IsMVFrame.ofBooleanAlgebra (Set X)
  let instF : Order.Frame (Set X) := canonicalMVFrame (Set X)
  rw [@Order.isRegularFrame_iff (Set X) instF]
  intro S
  refine le_antisymm ?_
    (sSup_le fun T (hT : @Order.RatherBelow (Set X) instF.toHeytingAlgebra T S) ↦
      @Order.RatherBelow.le (Set X) instF.toHeytingAlgebra T S hT)
  refine le_sSup ?_
  change @Order.RatherBelow (Set X) instF.toHeytingAlgebra S S
  rw [@Order.ratherBelow_iff (Set X) instF.toHeytingAlgebra,
    canonicalMVFrame_compl_eq_pseudocompl,
    IsMVFrame.pseudocompl_of_isBoolean (MVAlgebra.isBoolean_ofBooleanAlgebra S),
    ofBooleanAlgebra_mvNeg]
  exact compl_sup_eq_top

/-- A direct product `∀ x : X, FinLukChain (n x)` of finite Łukasiewicz chains is a regular frame
if and only if every factor is the two-element chain (`∀ x, n x = 0`). -/
theorem isRegularFrame_pi_finLukChain_iff {X : Type u} {n : X → ℕ} :
    @Order.IsRegularFrame (∀ x : X, FinLukChain (n x))
      (canonicalMVFrame (∀ x : X, FinLukChain (n x))) ↔ ∀ x : X, n x = 0 := by
  constructor
  · intro hreg x₀
    let _ : Order.Frame (∀ x : X, FinLukChain (n x)) :=
      canonicalMVFrame (∀ x : X, FinLukChain (n x))
    have _ : IsCompactlyGenerated (∀ x : X, FinLukChain (n x)) :=
      isCompactlyGenerated_pi_finLukChain n
    by_contra hne
    let t : FinLukChain (n x₀) := ⟨1, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let α : ∀ x : X, FinLukChain (n x) := chainSingle n x₀ t
    have hα_comp : IsCompactElement α := by
      rw [isCompactElement_pi_finLukChain_iff, mem_finSupportPi]
      refine (Set.finite_singleton x₀).subset fun x hx ↦ ?_
      by_contra hxx₀
      exact hx (chainSingle_eq_of_ne n x₀ t hxx₀)
    have hcompl : @Compl.compl _ (canonicalMVFrame _).toCompl α ⊔ α = ⊤ :=
      @IsCompactElement.compl_sup_eq_top _ (canonicalMVFrame _) hreg α hα_comp
    rw [canonicalMVFrame_compl_eq_pseudocompl] at hcompl
    have hp_inf : (IsMVFrame.pseudocompl α ⊓ α) x₀ = ⊥ := by
      rw [IsMVFrame.pseudocompl_inf_self]; rfl
    have hp_x₀ : IsMVFrame.pseudocompl α x₀ = ⊥ := by
      have hv : min ((IsMVFrame.pseudocompl α x₀ : FinLukChain (n x₀)) : ℤ)
          ((α x₀ : FinLukChain (n x₀)) : ℤ) = 0 := by
        simpa [coe_bot_finLukChain] using congrArg Subtype.val hp_inf
      have hαx₀ : α x₀ = t := chainSingle_eq_same n x₀ t
      rw [hαx₀] at hv
      obtain ⟨hp0, _⟩ := Set.mem_Icc.mp (IsMVFrame.pseudocompl α x₀).2
      have hval : ((IsMVFrame.pseudocompl α x₀ : FinLukChain (n x₀)) : ℤ) = 0 := by
        dsimp [t] at hv; omega
      exact Subtype.ext (hval.trans (coe_bot_finLukChain _).symm)
    have htop_x₀ : IsMVFrame.pseudocompl α x₀ ⊔ α x₀ = ⊤ := congrFun hcompl x₀
    rw [hp_x₀, bot_sup_eq] at htop_x₀
    change chainSingle n x₀ t x₀ = ⊤ at htop_x₀
    rw [chainSingle_eq_same] at htop_x₀
    have hv_top := congrArg Subtype.val htop_x₀
    rw [coe_top_finLukChain] at hv_top
    dsimp [t] at hv_top; omega
  · intro hn
    let _ : MVAlgebra (Set X) := MVAlgebra.ofBooleanAlgebra (Set X)
    let _ : IsMVFrame (Set X) := IsMVFrame.ofBooleanAlgebra (Set X)
    exact mvEquiv_isRegularFrame (piBoolChainPowersetEquiv hn).symm (isRegularFrame_canonical_set X)

/-- An algebraic MV-frame `A` is regular if and only if it is MV-isomorphic to a powerset Boolean
algebra `Set X`. -/
theorem isRegularFrame_iff_exists_mvEquiv_powerset
    {A : Type u} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A] [IsCompactlyGenerated A] :
    @Order.IsRegularFrame A (canonicalMVFrame A) ↔
      ∃ (X : Type u), Nonempty (@MVEquiv A (Set X) _ (MVAlgebra.ofBooleanAlgebra (Set X))) := by
  constructor
  · intro hreg
    obtain ⟨X, n, ⟨e⟩⟩ := exists_mvEquiv_pi_finLukChain_of_isCompactlyGenerated (A := A)
    have hn : ∀ x : X, n x = 0 :=
      isRegularFrame_pi_finLukChain_iff.mp (mvEquiv_isRegularFrame e hreg)
    let _ : MVAlgebra (Set X) := MVAlgebra.ofBooleanAlgebra (Set X)
    exact ⟨X, ⟨e.trans (piBoolChainPowersetEquiv hn)⟩⟩
  · rintro ⟨X, ⟨e⟩⟩
    let _ : MVAlgebra (Set X) := MVAlgebra.ofBooleanAlgebra (Set X)
    let _ : IsMVFrame (Set X) := IsMVFrame.ofBooleanAlgebra (Set X)
    exact mvEquiv_isRegularFrame e.symm (isRegularFrame_canonical_set X)

/-- Every coherent MV-frame is finite. -/
theorem finite_of_isCoherentFrame
    {A : Type u} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]
    (h : @Order.IsCoherentFrame A (canonicalMVFrame A)) :
    Finite A := by
  let _ : Order.Frame A := canonicalMVFrame A
  have _ : IsCompactlyGenerated A := h.toIsCompactlyGenerated
  obtain ⟨X, n, ⟨e⟩⟩ := exists_mvEquiv_pi_finLukChain_of_isCompactlyGenerated (A := A)
  have htop_comp : IsCompactElement (⊤ : ∀ x : X, FinLukChain (n x)) := by
    rw [← e.orderIso.map_top]
    exact e.orderIso.isCompactElement h.isCompactElement_top
  rw [isCompactElement_pi_finLukChain_iff, mem_finSupportPi] at htop_comp
  have huniv : {x : X | (⊤ : ∀ x : X, FinLukChain (n x)) x ≠ ⊥} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ top_ne_bot_finLukChain (n x)
  rw [huniv] at htop_comp
  have _ : Finite X := Set.finite_univ_iff.mp htop_comp
  have _ : ∀ x : X, Finite (FinLukChain (n x)) := fun x ↦ finite_finLukChain (n x)
  exact Finite.of_equiv (∀ x : X, FinLukChain (n x)) e.toEquiv.symm

/-- Every finite complete MV-algebra is a coherent MV-frame. -/
theorem isCoherentFrame_of_finite
    {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A] [Finite A] :
    @Order.IsCoherentFrame A (canonicalMVFrame A) := by
  let _ : Order.Frame A := canonicalMVFrame A
  exact Order.isCoherentFrame_iff.mpr
    ⟨IsCompactlyGenerated.of_wellFoundedGT, IsCompactElement.of_wellFoundedGT ⊤,
      fun _ _ _ _ ↦ IsCompactElement.of_wellFoundedGT _⟩

/-- Every finite complete MV-algebra also satisfies `Order.IsCoherentFrame` on `IsMVFrame.frame`. -/
theorem isCoherentFrame_of_finite_mvFrame
    {A : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A] [Finite A] :
    @Order.IsCoherentFrame A (IsMVFrame.frame A) := by
  let instF : Order.Frame A := IsMVFrame.frame A
  have hw : @WellFoundedGT A instF.toLT := @Finite.to_wellFoundedGT A _ instF.toPreorder
  exact @Order.IsCoherentFrame.mk A instF
    (@IsCompactlyGenerated.of_wellFoundedGT A instF.toPreorder hw)
    (@IsCompactElement.of_wellFoundedGT A instF.toPreorder _ hw)
    (fun _ _ _ _ ↦ @IsCompactElement.of_wellFoundedGT A instF.toPreorder _ hw)

/-- A complete MV-algebra is a coherent MV-frame if and only if it is finite. -/
theorem isCoherentFrame_iff_finite
    {A : Type u} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A] :
    @Order.IsCoherentFrame A (canonicalMVFrame A) ↔ Finite A :=
  ⟨finite_of_isCoherentFrame, fun _ ↦ isCoherentFrame_of_finite⟩

/-! ### Maximal Compact vs. Boolean-Compact Elements -/

/-- When the index type `X` is infinite, `∀ x : X, FinLukChain (n x)` has no maximal compact
elements in the literal order-theoretic sense (`IsMaximalCompact`). -/
theorem not_exists_isMaximalCompact_of_infinite
    {X : Type*} [Infinite X] (n : X → ℕ) :
    ¬ ∃ a : ∀ x : X, FinLukChain (n x), IsMaximalCompact a := by
  rintro ⟨a, ha⟩
  rw [isMaximalCompact_iff, isCompactElement_pi_finLukChain_iff, mem_finSupportPi] at ha
  obtain ⟨hfin, hmax⟩ := ha
  obtain ⟨x₀, _, hx₀⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  have hax₀ : a x₀ = ⊥ := not_not.mp hx₀
  classical
  let b : ∀ x : X, FinLukChain (n x) := fun x ↦ if x = x₀ then ⊤ else a x
  have hb_comp : IsCompactElement b := by
    rw [isCompactElement_pi_finLukChain_iff, mem_finSupportPi]
    refine (hfin.insert x₀).subset fun x hx ↦ ?_
    by_cases hxx₀ : x = x₀
    · subst hxx₀; exact Set.mem_insert x _
    · exact Set.mem_insert_of_mem x₀ (by simpa [b, hxx₀] using hx)
  have hab : a ≤ b := fun x ↦ by dsimp only [b]; split_ifs <;> [exact le_top; exact le_rfl]
  have htop_le_bot : (⊤ : FinLukChain (n x₀)) ≤ ⊥ := by simpa [b, hax₀] using hmax b hb_comp hab x₀
  exact top_ne_bot_finLukChain (n x₀) (le_bot_iff.mp htop_le_bot)

/-- Concrete counterexample on `ℕ → FinLukChain 0` (`Ł_2^ℕ`): there are no maximal compact
elements in the literal order-theoretic sense. -/
theorem not_exists_isMaximalCompact_nat_bool :
    ¬ ∃ a : ℕ → FinLukChain 0, IsMaximalCompact a :=
  not_exists_isMaximalCompact_of_infinite (fun _ : ℕ ↦ 0)

/-- When the index type `X` is finite, the unique maximal compact element of
`∀ x : X, FinLukChain (n x)` is `⊤ = piCharFun _ Set.univ`. -/
theorem isMaximalCompact_pi_finLukChain_iff_of_finite
    {X : Type*} [Finite X] {n : X → ℕ} {f : ∀ x : X, FinLukChain (n x)} :
    IsMaximalCompact f ↔ f = piCharFun (fun x ↦ FinLukChain (n x)) Set.univ := by
  have htop_eq : (⊤ : ∀ x : X, FinLukChain (n x)) =
      piCharFun (fun x ↦ FinLukChain (n x)) Set.univ := by ext x; simp
  rw [← htop_eq, isMaximalCompact_iff]
  have htop_comp : IsCompactElement (⊤ : ∀ x : X, FinLukChain (n x)) := by
    rw [isCompactElement_pi_finLukChain_iff, mem_finSupportPi]
    exact Set.toFinite _
  exact ⟨fun ⟨_, hmax⟩ ↦ le_antisymm le_top (hmax ⊤ htop_comp le_top),
    fun h ↦ h ▸ ⟨htop_comp, fun _ _ _ ↦ le_top⟩⟩

/-- In `∀ x : X, FinLukChain (n x)`, the Boolean-compact elements (`IsBooleanCompact`) are
precisely the characteristic functions `piCharFun _ F` of finite subsets `F ⊆ X`. -/
theorem isBooleanCompact_pi_finLukChain_iff
    {X : Type*} {n : X → ℕ} {f : ∀ x : X, FinLukChain (n x)} :
    IsBooleanCompact f ↔
      ∃ F : Set X, F.Finite ∧ f = piCharFun (fun x ↦ FinLukChain (n x)) F := by
  rw [isBooleanCompact_iff, isCompactElement_pi_finLukChain_iff, mem_finSupportPi]
  constructor
  · rintro ⟨hfin, hbool⟩
    refine ⟨{x : X | f x ≠ ⊥}, hfin, funext fun x ↦ ?_⟩
    have hbx : IsBoolean (f x) := isBoolean_iff.mpr (congrFun (isBoolean_iff.mp hbool) x)
    by_cases hx : f x = ⊥
    · rw [hx, piCharFun_apply_of_not_mem (by simp [hx])]
    · rw [piCharFun_apply_of_mem hx]
      exact (isBoolean_finLukChain_iff.mp hbx).resolve_left hx
  · rintro ⟨F, hF, rfl⟩
    refine ⟨hF.subset fun x hx ↦ by by_contra hxF; exact hx (piCharFun_apply_of_not_mem hxF), ?_⟩
    rw [isBoolean_iff]
    funext x
    change mvAdd (piCharFun (fun z ↦ FinLukChain (n z)) F x)
        (piCharFun (fun z ↦ FinLukChain (n z)) F x) =
      piCharFun (fun z ↦ FinLukChain (n z)) F x
    by_cases hxF : x ∈ F
    · rw [piCharFun_apply_of_mem hxF]
      exact isBoolean_iff.mp (isBoolean_finLukChain_iff.mpr (Or.inr rfl))
    · rw [piCharFun_apply_of_not_mem hxF]
      exact isBoolean_iff.mp (isBoolean_finLukChain_iff.mpr (Or.inl rfl))

/-! ### Complete, Continuous, and Coherent Homomorphisms -/

/-- An MV-homomorphism between complete MV-algebras is complete if and only if it preserves
arbitrary suprema. -/
theorem isCompleteMVHom_iff_map_sSup
    {A B : Type*} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]
    [MVAlgebra B] [CompleteLattice B] [IsMVFrame B] (φ : MVHom A B) :
    IsCompleteMVHom φ ↔ ∀ S : Set A, φ (sSup S) = sSup (φ '' S) := by
  rw [isCompleteMVHom_iff]
  refine ⟨And.left, fun hSup ↦ ⟨hSup, fun S ↦ ?_⟩⟩
  rw [IsMVFrame.sInf_eq_mvNeg_sSup_mvNeg, φ.map_mvNeg, hSup (mvNeg '' S)]
  have himg : φ '' (mvNeg '' S) = mvNeg '' (φ '' S) := by
    ext b; simp only [Set.mem_image]; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨φ a, ⟨a, ha, rfl⟩, (φ.map_mvNeg a).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨mvNeg a, ⟨a, ha, rfl⟩, φ.map_mvNeg a⟩
  rw [himg, ← IsMVFrame.sInf_eq_mvNeg_sSup_mvNeg]

/-- An MV-homomorphism between direct products of finite Łukasiewicz chains is complete if and only
if it is continuous with respect to the product of the discrete topologies. -/
theorem isCompleteMVHom_iff_continuous_discretePi
    {X Y : Type*} {n : X → ℕ} {m : Y → ℕ}
    (φ : MVHom (∀ x : X, FinLukChain (n x)) (∀ y : Y, FinLukChain (m y))) :
    IsCompleteMVHom φ ↔ @Continuous _ _ (discretePiTopology n) (discretePiTopology m) φ := by
  rw [isCompleteMVHom_iff_map_sSup, discretePiTopology_def n, discretePiTopology_def m]
  constructor
  · intro hSup
    refine @continuous_pi _ _ _ (@Pi.topologicalSpace X _ fun _ ↦ ⊥) (fun _ ↦ ⊥) _ fun y ↦ ?_
    let ψ : MVHom (∀ x : X, FinLukChain (n x)) (FinLukChain (m y)) :=
      (MVHom.eval (fun y ↦ FinLukChain (m y)) y).comp φ
    have hψ_apply : ∀ f : ∀ x : X, FinLukChain (n x), ψ f = φ f y := fun f ↦ by
      simp [ψ, MVHom.comp_apply, MVHom.eval_apply]
    have hψ_sSup : ∀ S : Set (∀ x : X, FinLukChain (n x)), ψ (sSup S) = sSup (ψ '' S) := fun S ↦ by
      rw [hψ_apply, hSup S, sSup_apply]; refine le_antisymm (iSup_le ?_) (sSup_le ?_)
      · rintro ⟨_, a, ha, rfl⟩; exact (hψ_apply a).symm.le.trans (le_sSup ⟨a, ha, rfl⟩)
      · rintro _ ⟨a, ha, rfl⟩
        exact (hψ_apply a).le.trans
          (le_iSup (fun g : φ '' S ↦ (g : ∀ y, FinLukChain (m y)) y) ⟨φ a, a, ha, rfl⟩)
    let e : X → ∀ x : X, FinLukChain (n x) := fun x ↦ piCharFun (fun z ↦ FinLukChain (n z)) {x}
    have he_sup : sSup (Set.range e) = ⊤ := le_antisymm le_top fun x ↦ by
      rw [sSup_apply]
      have hex : e x x = ⊤ := piCharFun_apply_of_mem (Set.mem_singleton x)
      exact le_trans (by simp [hex])
        (le_iSup (fun f : Set.range e ↦ (f : ∀ z, FinLukChain (n z)) x) ⟨e x, x, rfl⟩)
    have hψ_top : sSup (ψ '' Set.range e) = ⊤ := by
      rw [← hψ_sSup, he_sup, IsMVFrame.top_eq_mvOne, ψ.map_mvOne, ← IsMVFrame.top_eq_mvOne]
    have hex_ne : ∃ x₀ : X, ψ (e x₀) ≠ ⊥ := by
      by_contra hbot; push Not at hbot
      refine top_ne_bot_finLukChain (m y) (le_bot_iff.mp ?_)
      rw [← hψ_top]; refine sSup_le ?_; rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact (hbot x).le
    obtain ⟨x₀, hx₀⟩ := hex_ne
    have he_bool : IsBoolean (e x₀) := (isBooleanCompact_iff.mp
      (isBooleanCompact_pi_finLukChain_iff.mpr ⟨{x₀}, Set.finite_singleton x₀, rfl⟩)).2
    have hψe_bool : IsBoolean (ψ (e x₀)) := by
      rw [isBoolean_iff, ← ψ.map_mvAdd, isBoolean_iff.mp he_bool]
    have hψe_top : ψ (e x₀) = ⊤ := (isBoolean_finLukChain_iff.mp hψe_bool).resolve_left hx₀
    have hψ_neg : ψ (mvNeg (e x₀)) = mvZero := by
      rw [ψ.map_mvNeg, hψe_top, IsMVFrame.top_eq_mvOne, mvNeg_one]
    have hfactor : ∀ f : ∀ x : X, FinLukChain (n x),
        φ f y = ψ (chainSingle n x₀ (f x₀)) := fun f ↦ by
      rw [← hψ_apply]
      have hle₁ : chainSingle n x₀ (f x₀) ≤ f := fun z ↦ by
        by_cases hz : z = x₀
        · subst hz; exact (chainSingle_eq_same n z (f z)).le
        · rw [chainSingle_eq_of_ne n x₀ (f x₀) hz]; exact bot_le
      have hle₂ : f ≤ mvAdd (chainSingle n x₀ (f x₀)) (mvNeg (e x₀)) := fun z ↦ by
        change f z ≤ mvAdd (chainSingle n x₀ (f x₀) z)
          (mvNeg (piCharFun (fun w ↦ FinLukChain (n w)) {x₀} z))
        by_cases hz : z = x₀
        · subst hz
          rw [chainSingle_eq_same, piCharFun_apply_of_mem (Set.mem_singleton z),
            IsMVFrame.top_eq_mvOne, mvNeg_one, mvAdd_zero]
        · have hnot : z ∉ ({x₀} : Set X) := fun h ↦ hz (Set.mem_singleton_iff.mp h)
          rw [chainSingle_eq_of_ne n x₀ (f x₀) hz, piCharFun_apply_of_not_mem hnot,
            IsMVFrame.bot_eq_mvZero, ← mvOne_def, zero_mvAdd, ← IsMVFrame.top_eq_mvOne]
          exact le_top
      refine le_antisymm ?_ (IsMVFrame.le_iff.mpr (ψ.map_mvLe (IsMVFrame.le_iff.mp hle₁)))
      have h₂ := IsMVFrame.le_iff.mpr (ψ.map_mvLe (IsMVFrame.le_iff.mp hle₂))
      rwa [ψ.map_mvAdd, hψ_neg, mvAdd_zero] at h₂
    have hfun : (fun f : ∀ x : X, FinLukChain (n x) ↦ φ f y) =
        (fun v : FinLukChain (n x₀) ↦ ψ (chainSingle n x₀ v)) ∘ (fun f ↦ f x₀) :=
      funext hfactor
    have hg : @Continuous _ _ ⊥ ⊥ (fun v : FinLukChain (n x₀) ↦ ψ (chainSingle n x₀ v)) :=
      (@continuous_def _ _ ⊥ ⊥ _).mpr fun _ _ ↦ trivial
    have hf : @Continuous _ _ (@Pi.topologicalSpace X _ fun _ ↦ ⊥) ⊥
        (fun f : ∀ x : X, FinLukChain (n x) ↦ f x₀) :=
      @continuous_apply X _ (fun _ ↦ ⊥) x₀
    exact hfun ▸ @Continuous.comp _ _ _ (@Pi.topologicalSpace X _ fun _ ↦ ⊥) ⊥ ⊥ _ _ hg hf
  · intro hcont S
    rcases S.eq_empty_or_nonempty with rfl | ⟨sDef, hsDef⟩
    · have h1 : (sSup (∅ : Set (∀ x : X, FinLukChain (n x)))) = ⊥ := sSup_empty
      have h2 : (sSup (∅ : Set (∀ y : Y, FinLukChain (m y)))) = ⊥ := sSup_empty
      rw [Set.image_empty, h1, h2, IsMVFrame.bot_eq_mvZero, IsMVFrame.bot_eq_mvZero, φ.map_mvZero]
    · refine funext fun y ↦ le_antisymm ?_ ?_
      · let ψ : (∀ x : X, FinLukChain (n x)) → FinLukChain (m y) := fun f ↦ φ f y
        have hψ_cont : @Continuous _ _ (@Pi.topologicalSpace X _ fun _ ↦ ⊥) ⊥ ψ :=
          @Continuous.comp _ _ _ (@Pi.topologicalSpace X _ fun _ ↦ ⊥)
            (@Pi.topologicalSpace Y _ fun _ ↦ ⊥) ⊥ _ _
            (@continuous_apply Y _ (fun _ ↦ ⊥) y) hcont
        have hpre : ψ ⁻¹' {ψ (sSup S)} ∈ @nhds _ (@Pi.topologicalSpace X _ fun _ ↦ ⊥) (sSup S) :=
          (@Continuous.tendsto _ _ (@Pi.topologicalSpace X _ fun _ ↦ ⊥) ⊥ ψ hψ_cont (sSup S))
            (@IsOpen.mem_nhds _ ⊥ _ _ trivial rfl)
        rw [@nhds_pi X _ (fun _ ↦ ⊥), Filter.mem_pi] at hpre
        obtain ⟨I, hIfin, t, ht_nhds, hsub⟩ := hpre
        classical
        let F : Finset X := hIfin.toFinset
        choose s₀ hs₀S hs₀_eq using
          fun x : F ↦ coord_sSup_mem_finLukChain ⟨sDef, hsDef⟩ x.1
        let uFin : Finset (∀ x : X, FinLukChain (n x)) := insert sDef (F.attach.image s₀)
        let g : ∀ x : X, FinLukChain (n x) := uFin.sup id
        have hg_le : g ≤ sSup S := Finset.sup_le fun f hf ↦ by
          rcases Finset.mem_insert.mp hf with rfl | hf'
          · exact le_sSup hsDef
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf'; exact le_sSup (hs₀S x)
        have hg_eq_on : ∀ x ∈ I, g x = (sSup S) x := fun x hxI ↦ by
          refine le_antisymm (hg_le x) ?_
          have hxF : x ∈ F := hIfin.mem_toFinset.mpr hxI
          have hle_g : s₀ ⟨x, hxF⟩ ≤ g := Finset.le_sup (f := id)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem s₀ (Finset.mem_attach _ _)))
          exact (hs₀_eq ⟨x, hxF⟩).symm.le.trans (hle_g x)
        have hg_mem : g ∈ I.pi t := fun x hxI ↦
          hg_eq_on x hxI ▸ @mem_of_mem_nhds _ ⊥ _ _ (ht_nhds x)
        have hψg : φ g y = φ (sSup S) y := hsub hg_mem
        rw [← hψg]
        have hφ_sup : ∀ u : Finset (∀ x : X, FinLukChain (n x)),
            φ (u.sup id) = u.sup (fun f ↦ φ f) := fun u ↦ by
          induction u using Finset.induction_on with
          | empty =>
            simp only [Finset.sup_empty]
            rw [IsMVFrame.bot_eq_mvZero, IsMVFrame.bot_eq_mvZero, φ.map_mvZero]
          | insert a u' _ ih =>
            simp only [Finset.sup_insert, id_eq]
            rw [IsMVFrame.sup_eq_mvSup, φ.map_mvSup, ← IsMVFrame.sup_eq_mvSup, ih]
        have hφg_le : φ g ≤ sSup (φ '' S) := by
          change φ (uFin.sup id) ≤ sSup (φ '' S); rw [hφ_sup]
          refine Finset.sup_le fun f hf ↦ ?_
          rcases Finset.mem_insert.mp hf with rfl | hf'
          · exact le_sSup ⟨f, hsDef, rfl⟩
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf'; exact le_sSup ⟨s₀ x, hs₀S x, rfl⟩
        exact hφg_le y
      · rw [sSup_apply]
        exact iSup_le fun ⟨_, ⟨s, hsS, rfl⟩⟩ ↦
          (IsMVFrame.le_iff.mpr (φ.map_mvLe (IsMVFrame.le_iff.mp (le_sSup hsS)))) y

private lemma pi_mvNSMul_apply {X : Type*} {n : X → ℕ} (k : ℕ)
    (α : ∀ x : X, FinLukChain (n x)) (x : X) :
    (mvNSMul k α) x = mvNSMul k (α x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mvNSMul_succ, mvNSMul_succ]; exact congrArg (fun z ↦ mvAdd z (α x)) ih

private lemma isCoherentMVHom_of_maps_isBooleanCompact_pi
    {X Y : Type*} {n : X → ℕ} {m : Y → ℕ}
    (φ : MVHom (∀ x : X, FinLukChain (n x)) (∀ y : Y, FinLukChain (m y)))
    (hcomp : IsCompleteMVHom φ)
    (hbool : ∀ a, IsBooleanCompact a → IsBooleanCompact (φ a)) :
    IsCoherentMVHom φ := by
  rw [isCoherentMVHom_iff]
  refine ⟨(isCompleteMVHom_iff.mp hcomp).1, fun α hα ↦ ?_⟩
  rw [isCompactElement_pi_finLukChain_iff, mem_finSupportPi] at hα ⊢
  classical
  let F : Set X := {x : X | α x ≠ ⊥}
  let m₀ : ℕ := hα.toFinset.sup (fun x ↦ n x + 1)
  have hN_eq : mvNSMul (m₀ + 1) α = piCharFun (fun x ↦ FinLukChain (n x)) F := by
    funext x; rw [pi_mvNSMul_apply]
    by_cases hxF : x ∈ F
    · rw [piCharFun_apply_of_mem hxF]; apply Subtype.ext
      rw [coe_mvNSMul_finLukChain, coe_top_finLukChain]
      have hx_ne : α x ≠ ⊥ := hxF
      have hx_pos : 1 ≤ (α x).1 := by
        obtain ⟨h0, _⟩ := Set.mem_Icc.mp (α x).2
        by_contra hlt
        exact hx_ne (Subtype.ext ((by omega : (α x).1 = 0).trans (coe_bot_finLukChain _).symm))
      have hN_ge : n x + 1 ≤ m₀ + 1 :=
        (Finset.le_sup (f := fun z ↦ n z + 1) (hα.mem_toFinset.mpr hxF)).trans (Nat.le_succ m₀)
      have hmul : (n x : ℤ) + 1 ≤ ((m₀ + 1 : ℕ) : ℤ) * (α x).1 := by
        calc (n x : ℤ) + 1 ≤ ((m₀ + 1 : ℕ) : ℤ) := by exact_mod_cast hN_ge
          _ = ((m₀ + 1 : ℕ) : ℤ) * 1 := (mul_one _).symm
          _ ≤ ((m₀ + 1 : ℕ) : ℤ) * (α x).1 :=
            mul_le_mul_of_nonneg_left hx_pos (Nat.cast_nonneg _)
      exact min_eq_right hmul
    · rw [piCharFun_apply_of_not_mem hxF, not_not.mp hxF, IsMVFrame.bot_eq_mvZero, mvNSMul_mvZero]
  have hχ_bool : IsBooleanCompact (piCharFun (fun x ↦ FinLukChain (n x)) F) :=
    isBooleanCompact_pi_finLukChain_iff.mpr ⟨F, hα, rfl⟩
  have hφχ_comp : IsCompactElement (φ (piCharFun (fun x ↦ FinLukChain (n x)) F)) :=
    (isBooleanCompact_iff.mp (hbool _ hχ_bool)).1
  rw [isCompactElement_pi_finLukChain_iff, mem_finSupportPi] at hφχ_comp
  refine hφχ_comp.subset fun y hy hbot ↦ hy ?_
  have hle_N : φ α ≤ φ (piCharFun (fun x ↦ FinLukChain (n x)) F) := by
    rw [← hN_eq, φ.map_mvNSMul, mvNSMul_succ]
    exact IsMVFrame.le_iff.mpr (mvLe_mvAdd_right (mvNSMul m₀ (φ α)) (φ α))
  exact le_bot_iff.mp ((hle_N y).trans hbot.le)

/-- An MV-homomorphism `φ : MVHom A B` between algebraic MV-frames is coherent if and only if it
is complete and maps Boolean-compact elements to Boolean-compact elements. -/
theorem isCoherentMVHom_iff_isComplete_and_maps_isBooleanCompact
    {A : Type u} {B : Type v} [MVAlgebra A] [CompleteLattice A] [IsMVFrame A]
    [IsCompactlyGenerated A] [MVAlgebra B] [CompleteLattice B] [IsMVFrame B]
    [IsCompactlyGenerated B] (φ : MVHom A B) :
    IsCoherentMVHom φ ↔
      IsCompleteMVHom φ ∧ ∀ a : A, IsBooleanCompact a → IsBooleanCompact (φ a) := by
  constructor
  · intro hcoh
    rw [isCoherentMVHom_iff] at hcoh
    refine ⟨(isCompleteMVHom_iff_map_sSup φ).mpr hcoh.1, fun a ha ↦ ?_⟩
    rw [isBooleanCompact_iff] at ha ⊢
    exact ⟨hcoh.2 a ha.1, isBoolean_iff.mpr (by rw [← φ.map_mvAdd, isBoolean_iff.mp ha.2])⟩
  · rintro ⟨hcomp, hbool⟩
    obtain ⟨X, n, ⟨eA⟩⟩ := exists_mvEquiv_pi_finLukChain_of_isCompactlyGenerated (A := A)
    obtain ⟨Y, m, ⟨eB⟩⟩ := exists_mvEquiv_pi_finLukChain_of_isCompactlyGenerated (A := B)
    let ψ : MVHom (∀ x : X, FinLukChain (n x)) (∀ y : Y, FinLukChain (m y)) :=
      eB.toMVHom.comp (φ.comp eA.symm.toMVHom)
    have hψ_comp : IsCompleteMVHom ψ := by
      rw [isCompleteMVHom_iff_map_sSup]; intro S
      change eB.orderIso (φ (eA.symm.orderIso (sSup S))) = sSup (ψ '' S)
      rw [eA.symm.orderIso.map_sSup, ← sSup_image, (isCompleteMVHom_iff.mp hcomp).1,
        eB.orderIso.map_sSup, ← sSup_image]
      congr 1; ext b; simp [ψ, MVHom.comp_apply]
    have hψ_bool : ∀ u, IsBooleanCompact u → IsBooleanCompact (ψ u) := fun u hu ↦ by
      rw [isBooleanCompact_iff] at hu ⊢
      have ha_bool : IsBoolean (eA.symm u) := by
        rw [isBoolean_iff, ← eA.symm.map_mvAdd, isBoolean_iff.mp hu.2]
      have hφa := isBooleanCompact_iff.mp (hbool (eA.symm u)
        (isBooleanCompact_iff.mpr ⟨eA.symm.orderIso.isCompactElement hu.1, ha_bool⟩))
      refine ⟨eB.orderIso.isCompactElement hφa.1, ?_⟩
      change IsBoolean (eB (φ (eA.symm u)))
      rw [isBoolean_iff, ← eB.map_mvAdd, isBoolean_iff.mp hφa.2]
    have hψ_coh := isCoherentMVHom_of_maps_isBooleanCompact_pi ψ hψ_comp hψ_bool
    rw [isCoherentMVHom_iff] at hψ_coh ⊢
    refine ⟨(isCompleteMVHom_iff.mp hcomp).1, fun a ha ↦ ?_⟩
    have hψu_comp := hψ_coh.2 (eA a) (eA.orderIso.isCompactElement ha)
    have heq : eB.symm (ψ (eA a)) = φ a := by
      change eB.symm (eB (φ (eA.symm (eA a)))) = φ a; rw [eA.symm_apply_apply, eB.symm_apply_apply]
    exact heq ▸ eB.symm.orderIso.isCompactElement hψu_comp

/-- Equivalence of coherence, completeness plus Boolean-compact preservation, and Stone-topology
continuity plus Boolean-compact preservation for MV-homomorphisms between products of finite
Łukasiewicz chains. -/
theorem isCoherentMVHom_tfae_pi_finLukChain
    {X Y : Type*} {n : X → ℕ} {m : Y → ℕ}
    (φ : MVHom (∀ x : X, FinLukChain (n x)) (∀ y : Y, FinLukChain (m y))) :
    List.TFAE
      [IsCoherentMVHom φ,
       IsCompleteMVHom φ ∧ ∀ a, IsBooleanCompact a → IsBooleanCompact (φ a),
       @Continuous _ _ (discretePiTopology n) (discretePiTopology m) φ ∧
         ∀ a, IsBooleanCompact a → IsBooleanCompact (φ a)] := by
  have _ := isCompactlyGenerated_pi_finLukChain n
  have _ := isCompactlyGenerated_pi_finLukChain m
  tfae_have 1 ↔ 2 := isCoherentMVHom_iff_isComplete_and_maps_isBooleanCompact φ
  tfae_have 2 ↔ 3 := and_congr_left' (isCompleteMVHom_iff_continuous_discretePi φ)
  tfae_finish

/-- Constant-at-`0` MV-endomorphism `f ↦ fun _ ↦ f 0` on `ℕ → FinLukChain 1`, witnessing that
literal `IsMaximalCompact` preservation is vacuous on infinite products. -/
def vacuousMaxCompactHom : MVHom (ℕ → FinLukChain 1) (ℕ → FinLukChain 1) :=
  MVHom.pi fun _ ↦ MVHom.eval (fun _ : ℕ ↦ FinLukChain 1) 0

theorem vacuousMaxCompactHom_def :
    vacuousMaxCompactHom = MVHom.pi (fun _ : ℕ ↦ MVHom.eval (fun _ : ℕ ↦ FinLukChain 1) 0) :=
  MVHom.ext fun f ↦ funext fun k ↦ by simp [vacuousMaxCompactHom, MVHom.pi_apply, MVHom.eval_apply]

@[simp] theorem vacuousMaxCompactHom_apply (f : ℕ → FinLukChain 1) (k : ℕ) :
    vacuousMaxCompactHom f k = f 0 := by
  simp [vacuousMaxCompactHom, MVHom.pi_apply, MVHom.eval_apply]

/-- `vacuousMaxCompactHom` is complete, continuous, and vacuously preserves literal
`IsMaximalCompact`, yet is not coherent. -/
theorem not_isCoherentMVHom_of_vacuous_isMaximalCompact_witness :
    IsCompleteMVHom vacuousMaxCompactHom ∧
      @Continuous _ _ (discretePiTopology fun _ : ℕ ↦ 1) (discretePiTopology fun _ : ℕ ↦ 1)
        vacuousMaxCompactHom ∧
      (∀ a : ℕ → FinLukChain 1, IsMaximalCompact a → IsMaximalCompact (vacuousMaxCompactHom a)) ∧
      ¬ IsCoherentMVHom vacuousMaxCompactHom := by
  have hcont : @Continuous _ _ (discretePiTopology fun _ : ℕ ↦ 1)
      (discretePiTopology fun _ : ℕ ↦ 1) vacuousMaxCompactHom := by
    rw [discretePiTopology_def (fun _ : ℕ ↦ 1)]
    refine @continuous_pi _ _ _ (@Pi.topologicalSpace ℕ _ fun _ ↦ ⊥) (fun _ ↦ ⊥) _ fun k ↦ ?_
    have hfun : (fun f : ℕ → FinLukChain 1 ↦ vacuousMaxCompactHom f k) = fun f ↦ f 0 :=
      funext fun f ↦ vacuousMaxCompactHom_apply f k
    exact hfun ▸ @continuous_apply ℕ (fun _ ↦ FinLukChain 1) (fun _ ↦ ⊥) 0
  refine ⟨(isCompleteMVHom_iff_continuous_discretePi vacuousMaxCompactHom).mpr hcont, hcont,
    fun a ha ↦ (not_exists_isMaximalCompact_of_infinite (fun _ : ℕ ↦ 1) ⟨a, ha⟩).elim,
    fun hcoh ↦ ?_⟩
  let e₀ : ℕ → FinLukChain 1 := piCharFun (fun _ ↦ FinLukChain 1) {0}
  have he₀ : IsCompactElement e₀ := (isBooleanCompact_iff.mp
    (isBooleanCompact_pi_finLukChain_iff.mpr ⟨{0}, Set.finite_singleton 0, rfl⟩)).1
  have hφe₀ := (isCoherentMVHom_iff.mp hcoh).2 e₀ he₀
  rw [isCompactElement_pi_finLukChain_iff, mem_finSupportPi] at hφe₀
  have huniv : {k : ℕ | vacuousMaxCompactHom e₀ k ≠ ⊥} = Set.univ :=
    Set.eq_univ_of_forall fun k ↦ by
      change vacuousMaxCompactHom e₀ k ≠ ⊥
      rw [vacuousMaxCompactHom_apply,
        show e₀ 0 = ⊤ from piCharFun_apply_of_mem (Set.mem_singleton 0)]
      exact top_ne_bot_finLukChain 1
  exact Set.infinite_univ (huniv ▸ hφe₀)

/-! ### Diagonal and Coordinate-Embedding Examples -/

/-- Diagonal inclusion `τ : FinLukChain 1 → (ℕ → FinLukChain 1)` sending `x ↦ fun _ ↦ x`. -/
def ex213_diagHom : MVHom (FinLukChain 1) (ℕ → FinLukChain 1) :=
  MVHom.pi fun _ ↦ MVHom.id (FinLukChain 1)

theorem ex213_diagHom_def :
    ex213_diagHom = MVHom.pi (fun _ : ℕ ↦ MVHom.id (FinLukChain 1)) :=
  MVHom.ext fun x ↦ funext fun k ↦ by simp [ex213_diagHom, MVHom.pi_apply, MVHom.id_apply]

@[simp] theorem ex213_diagHom_apply (x : FinLukChain 1) (k : ℕ) :
    ex213_diagHom x k = x := by
  simp [ex213_diagHom, MVHom.pi_apply, MVHom.id_apply]

/-- The diagonal inclusion `ex213_diagHom` is a complete MV-homomorphism. -/
theorem isCompleteMVHom_ex213_diagHom : IsCompleteMVHom ex213_diagHom := by
  rw [isCompleteMVHom_iff_map_sSup]; intro S; funext k; rw [ex213_diagHom_apply, sSup_apply]
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · exact le_antisymm
      (sSup_le fun x hx ↦ le_iSup_of_le ⟨ex213_diagHom x, ⟨x, hx, rfl⟩⟩
        (ex213_diagHom_apply x k).symm.le)
      (iSup_le fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ (ex213_diagHom_apply x k).le.trans (le_sSup hx))

/-- The image of the middle element `1/2` (`⟨1, _⟩ : FinLukChain 1`) under `ex213_diagHom` is not
compact in `ℕ → FinLukChain 1`. -/
theorem not_isCompactElement_ex213_diagHom_half :
    ¬ IsCompactElement (ex213_diagHom ⟨1, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩) := by
  rw [isCompactElement_pi_finLukChain_iff, mem_finSupportPi]
  let half : FinLukChain 1 := ⟨1, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  intro hfin
  have huniv : {k : ℕ | ex213_diagHom half k ≠ ⊥} = Set.univ := Set.eq_univ_of_forall fun k ↦ by
    change ex213_diagHom half k ≠ ⊥; rw [ex213_diagHom_apply]; intro h
    have hv := congrArg Subtype.val h; rw [coe_bot_finLukChain] at hv; dsimp [half] at hv; omega
  exact Set.infinite_univ (huniv ▸ hfin)

/-- The diagonal inclusion `ex213_diagHom` fails to map compact elements of `FinLukChain 1` to
compact elements, and hence is not coherent. -/
theorem not_isCoherentMVHom_ex213_diagHom : ¬ IsCoherentMVHom ex213_diagHom := fun hcoh ↦ by
  have _ : Finite (FinLukChain 1) := finite_finLukChain 1
  exact not_isCompactElement_ex213_diagHom_half
    ((isCoherentMVHom_iff.mp hcoh).2 _ (IsCompactElement.of_wellFoundedGT _))

private def finLukDoubleHom (n : ℕ) : MVHom (FinLukChain n) (FinLukChain (2 * n + 1)) where
  toFun k := ⟨2 * k.1, Set.mem_Icc.mpr ⟨by obtain ⟨h0, _⟩ := Set.mem_Icc.mp k.2; omega,
    by obtain ⟨_, h1⟩ := Set.mem_Icc.mp k.2; omega⟩⟩
  map_mvZero' := Subtype.ext (by simp [coe_mvZero_icc])
  map_mvNeg' k := Subtype.ext (by simp only [coe_mvNeg_icc]; push_cast; omega)
  map_mvAdd' k₁ k₂ := Subtype.ext <| by
    simp only [coe_mvAdd_icc]
    change (2 * min (k₁.1 + k₂.1) ((n : ℤ) + 1) : ℤ) =
      min (2 * k₁.1 + 2 * k₂.1) (((2 * n + 1 : ℕ) : ℤ) + 1)
    push_cast
    obtain ⟨h10, h11⟩ := Set.mem_Icc.mp k₁.2; obtain ⟨h20, h21⟩ := Set.mem_Icc.mp k₂.2; omega

/-- Coordinatewise dyadic embedding `(∀ n : ℕ, FinLukChain n) → (∀ n : ℕ, FinLukChain (2 * n + 1))`
corresponding to `∏_{m ≥ 2} Ł_m → ∏_{m ≥ 2} Ł_{2m - 1}`. -/
def ex214_embedHom : MVHom (∀ n : ℕ, FinLukChain n) (∀ n : ℕ, FinLukChain (2 * n + 1)) :=
  MVHom.pi fun n ↦ (finLukDoubleHom n).comp (MVHom.eval (fun k : ℕ ↦ FinLukChain k) n)

@[simp] theorem coe_ex214_embedHom_apply (f : ∀ n : ℕ, FinLukChain n) (n : ℕ) :
    ((ex214_embedHom f n : FinLukChain (2 * n + 1)) : ℤ) = 2 * (f n : ℤ) := by
  simp [ex214_embedHom, MVHom.pi_apply, MVHom.comp_apply, MVHom.eval_apply, finLukDoubleHom]

/-- `ex214_embedHom` is continuous with respect to the Stone product topologies. -/
theorem continuous_ex214_embedHom :
    @Continuous _ _ (discretePiTopology id) (discretePiTopology fun n ↦ 2 * n + 1)
      ex214_embedHom := by
  rw [discretePiTopology_def id, discretePiTopology_def (fun n ↦ 2 * n + 1)]
  refine @continuous_pi _ _ _ (@Pi.topologicalSpace ℕ _ fun _ ↦ ⊥) (fun _ ↦ ⊥) _ fun n ↦ ?_
  have hfun : (fun f : ∀ k : ℕ, FinLukChain k ↦ ex214_embedHom f n) =
      (finLukDoubleHom n) ∘ (fun f ↦ f n) := funext fun f ↦ by
    simp [ex214_embedHom, MVHom.pi_apply, MVHom.comp_apply, MVHom.eval_apply]
  have hg : @Continuous _ _ ⊥ ⊥ (finLukDoubleHom n) :=
    (@continuous_def _ _ ⊥ ⊥ _).mpr fun _ _ ↦ trivial
  have hf : @Continuous _ _ (@Pi.topologicalSpace ℕ _ fun _ ↦ ⊥) ⊥
      (fun f : ∀ k : ℕ, FinLukChain k ↦ f n) := @continuous_apply ℕ FinLukChain (fun _ ↦ ⊥) n
  exact hfun ▸ @Continuous.comp _ _ _ (@Pi.topologicalSpace ℕ _ fun _ ↦ ⊥) ⊥ ⊥ _ _ hg hf

/-- `ex214_embedHom` is a complete MV-homomorphism. -/
theorem isCompleteMVHom_ex214_embedHom : IsCompleteMVHom ex214_embedHom :=
  (isCompleteMVHom_iff_continuous_discretePi ex214_embedHom).mpr continuous_ex214_embedHom

/-- `ex214_embedHom` maps finite-support elements into finite-support elements and is a coherent
MV-frame homomorphism. -/
theorem isCoherentMVHom_ex214_embedHom : IsCoherentMVHom ex214_embedHom := by
  rw [isCoherentMVHom_iff]
  refine ⟨(isCompleteMVHom_iff.mp isCompleteMVHom_ex214_embedHom).1, fun α hα ↦ ?_⟩
  rw [isCompactElement_pi_finLukChain_iff, mem_finSupportPi] at hα ⊢
  refine hα.subset fun n hn hαn ↦ hn (Subtype.ext ?_)
  rw [coe_ex214_embedHom_apply, hαn, coe_bot_finLukChain, coe_bot_finLukChain, mul_zero]

end Papers.arxiv_2405_03604
