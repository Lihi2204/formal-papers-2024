module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2403_12860.ProjectivePhi

import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
import PaperLib.LinearAlgebra.Projectivization.Subspace
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Hyperplane-Orthogoval Spaces and Erratum 4 Counterexamples

Section 5.1 hyperplane-orthogovality basics, triviality, bound optimality, projective arc
equivalence, sharp implications to line-orthogovality and askewness, and Erratum 4 counterexamples
for Mark Saaltink, *Mutually orthogoval projective and affine spaces* (`arXiv:2403.12860v1`),
formalized under standard Lean axioms.

## Main declarations

- Section 5.1 basics, triviality, bound optimality, and projective arc equivalence:
  `AffineSpaceOn.isHyperplaneOrthogoval_two_iff_isOrthogoval`,
  `ProjectiveSpaceOn.isHyperplaneOrthogoval_two_iff_isOrthogoval`,
  `AffineSpaceOn.isHyperplaneOrthogoval_of_natCard_le`,
  `ProjectiveSpaceOn.isHyperplaneOrthogoval_of_natCard_add_one_le`,
  `AffineSpaceOn.exists_mem_hyperplanes_subset_inter_of_mem_lines`,
  `AffineSpaceOn.not_isHyperplaneOrthogoval_bound_lt`,
  `ProjectiveSpaceOn.exists_mem_hyperplanes_subset_inter_of_mem_lines`,
  `ProjectiveSpaceOn.not_isHyperplaneOrthogoval_bound_lt`,
  `ProjectiveSpaceOn.isHyperplaneOrthogoval_iff_forall_lines_isArc`.
- Erratum 4 counterexamples and sharp repaired implications between hyperplane-orthogovality,
  askewness, and line-orthogovality:
  `AffineSpaceOn.IsHyperplaneOrthogoval.ncard_inter_subspace_le`,
  `ProjectiveSpaceOn.IsHyperplaneOrthogoval.ncard_inter_subspace_le`,
  `AffineSpaceOn.IsHyperplaneOrthogoval.isOrthogoval`,
  `ProjectiveSpaceOn.IsHyperplaneOrthogoval.isOrthogoval`,
  `AffineSpaceOn.IsHyperplaneOrthogoval.isAskew`,
  `ProjectiveSpaceOn.IsHyperplaneOrthogoval.isAskew`,
  `AffineSpaceOn.IsAskew.isHyperplaneOrthogoval`,
  `ProjectiveSpaceOn.IsAskew.isHyperplaneOrthogoval`,
  `AffineSpaceOn.IsAskew.isOrthogoval`,
  `ProjectiveSpaceOn.IsAskew.isOrthogoval`,
  `not_isHyperplaneOrthogoval_imp_isOrthogoval_affine_eq`,
  `exists_distinct_isHyperplaneOrthogoval_not_isOrthogoval_affine_eq`,
  `not_isHyperplaneOrthogoval_imp_isOrthogoval_projective_eq`,
  `exists_distinct_isHyperplaneOrthogoval_not_isOrthogoval_projective_eq`.

## Source correspondence

- `higher-dimensions.tex`, Section 5.1 (`\label{sec:askew}`,
  lines 449–479).

-/

public section

namespace Papers.arxiv_2403_12860

open scoped Affine LinearAlgebra.Projectivization

/-! ### Private Set, Span, and Line Cardinality Helpers -/

private lemma not_finite_and_ncard_le_iff_exists_subset {α : Type*} {s : Set α} {k : ℕ} :
    ¬ (s.Finite ∧ s.ncard ≤ k) ↔ ∃ T ⊆ s, T.Finite ∧ T.ncard = k + 1 := by
  constructor
  · intro h
    by_cases hs : s.Finite
    · have hk : k + 1 ≤ s.ncard := by by_contra hlt; exact h ⟨hs, by omega⟩
      obtain ⟨T, hTs, hTcard⟩ := Set.exists_subset_card_eq hk
      exact ⟨T, hTs, hs.subset hTs, hTcard⟩
    · exact Set.Infinite.exists_subset_ncard_eq hs (k + 1)
  · rintro ⟨T, hTs, -, hTcard⟩ ⟨hsfin, hsle⟩
    have := Set.ncard_le_ncard hTs hsfin; omega

private lemma exists_subset_ncard_eq_of_ncard_or_infinite {α : Type*} {s : Set α} {n : ℕ}
    (h : s.Infinite ∨ (s.Finite ∧ n ≤ s.ncard)) : ∃ T ⊆ s, T.Finite ∧ T.ncard = n := by
  rcases h with hinf | ⟨hfin, hn⟩
  · exact Set.Infinite.exists_subset_ncard_eq hinf n
  · obtain ⟨T, hTs, hTcard⟩ := Set.exists_subset_card_eq hn
    exact ⟨T, hTs, hfin.subset hTs, hTcard⟩

private lemma exists_disjoint_subset_ncard_eq {α : Type*} {s T₀ : Set α} {n : ℕ}
    (hT₀s : T₀ ⊆ s) (hT₀fin : T₀.Finite) (hT₀n : T₀.ncard ≤ n)
    (hs : s.Infinite ∨ (s.Finite ∧ n ≤ s.ncard)) :
    ∃ E ⊆ s, E.Finite ∧ Disjoint T₀ E ∧ (T₀ ∪ E).Finite ∧ (T₀ ∪ E).ncard = n := by
  have hdiff : (s \ T₀).Infinite ∨ ((s \ T₀).Finite ∧ n - T₀.ncard ≤ (s \ T₀).ncard) := by
    rcases hs with hinf | ⟨hfin, hn⟩
    · exact Or.inl (hinf.sdiff hT₀fin)
    · refine Or.inr ⟨hfin.sdiff, ?_⟩; rw [Set.ncard_sdiff hT₀s hT₀fin]; omega
  obtain ⟨E, hEs, hEfin, hEcard⟩ := exists_subset_ncard_eq_of_ncard_or_infinite hdiff
  have hdisj : Disjoint T₀ E := Set.disjoint_left.mpr fun _ hxT hxE ↦ (hEs hxE).2 hxT
  refine ⟨E, fun _ hx ↦ (hEs hx).1, hEfin, hdisj, hT₀fin.union hEfin, ?_⟩
  rw [Set.ncard_union_eq hdisj hT₀fin hEfin, hEcard]; omega

private lemma set_inf_or_le_of_ring_bound {α K : Type*} {s : Set α} {n : ℕ}
    (hs : (Infinite K → s.Infinite) ∧ (Finite K → s.Finite ∧ s.ncard = n))
    {m : ℕ} (hm : Infinite K ∨ m ≤ n) : s.Infinite ∨ (s.Finite ∧ m ≤ s.ncard) := by
  by_cases hK : Finite K
  · rcases hm with hKinf | hmle
    · exact absurd hK hKinf.not_finite
    · exact Or.inr ⟨(hs.2 hK).1, (hs.2 hK).2 ▸ hmle⟩
  · exact Or.inl (hs.1 (not_finite_iff_infinite.mp hK))

private lemma affineLine_card_or_infinite {K : Type*} [DivisionRing K] {d : ℕ} {X : Type*}
    {S : AffineSpaceOn K d X} {l : Set X} (hl : l ∈ S.lines) :
    (Infinite K → l.Infinite) ∧ (Finite K → l.Finite ∧ l.ncard = Nat.card K) := by
  refine ⟨fun hKinf ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := S.exists_equiv
    rcases hl with ⟨_, ⟨W, ⟨p₀, hp₀⟩, hWdim, rfl⟩, rfl⟩
    obtain ⟨⟨v, hvW⟩, hv0, _⟩ := finrank_eq_one_iff'.mp hWdim
    have hv : v ≠ 0 := Subtype.coe_injective.ne hv0
    have hmem : ∀ t : K, e (p₀ + t • v) ∈ e '' (W : Set (Fin d → K)) := fun t ↦
      ⟨p₀ + t • v, by simpa [vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction (W.direction.smul_mem t hvW) hp₀, rfl⟩
    have hinj : Function.Injective (fun t : K ↦ (⟨e (p₀ + t • v), hmem t⟩ :
        ↥(e '' (W : Set (Fin d → K))))) := fun t₁ t₂ h ↦ by
      have h0 : (t₁ - t₂) • v = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact add_left_cancel (e.injective (congrArg Subtype.val h))
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv)
    exact Set.infinite_coe_iff.mp (Infinite.of_injective _ hinj)
  · obtain ⟨e, _⟩ := S.exists_equiv; have : Finite X := Finite.of_equiv _ e
    exact ⟨Set.toFinite l, S.ncard_of_mem_lines hl⟩

private lemma projectiveLine_card_or_infinite {K : Type*} [DivisionRing K] {d : ℕ} {X : Type*}
    {S : ProjectiveSpaceOn K d X} {l : Set X} (hl : l ∈ S.lines) :
    (Infinite K → l.Infinite) ∧ (Finite K → l.Finite ∧ l.ncard = Nat.card K + 1) := by
  obtain ⟨e, rfl⟩ := S.exists_equiv
  rcases hl with ⟨_, ⟨W, hWdim, rfl⟩, rfl⟩
  let b := Module.Basis.ofVectorSpace K W.submodule
  have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex K W.submodule) = 2 := by
    have _ : FiniteDimensional K W.submodule := Module.finite_of_finrank_eq_succ hWdim
    let _ : Fintype (Module.Basis.ofVectorSpaceIndex K W.submodule) := Fintype.ofFinite _
    rw [← Module.finrank_eq_card_basis b, hWdim]
  let b2 : Module.Basis (Fin 2) K W.submodule := b.reindex (Fintype.equivFinOfCardEq hcard)
  let v₀ : Fin (d + 1) → K := (b2 0).1
  let v₁ : Fin (d + 1) → K := (b2 1).1
  have hv_li : LinearIndependent K ![v₀, v₁] := by
    have hli : LinearIndependent K (fun i : Fin 2 ↦ (b2 i : Fin (d + 1) → K)) :=
      b2.linearIndependent.map' W.submodule.subtype (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
    convert hli using 1; ext i; fin_cases i <;> rfl
  have hv₁ : v₁ ≠ 0 := hv_li.ne_zero 1
  have hv_comb : ∀ (t : K), v₀ + t • v₁ ≠ 0 := fun t h ↦
    one_ne_zero ((Fintype.linearIndependent_iff.mp hv_li) ![1, t]
      (by simpa [Fin.sum_univ_two] using h) 0)
  let toFun : K ⊕ Unit → ℙ K (Fin (d + 1) → K)
    | Sum.inl t => Projectivization.mk K (v₀ + t • v₁) (hv_comb t)
    | Sum.inr () => Projectivization.mk K v₁ hv₁
  have hinj : Function.Injective toFun := fun a b hab ↦ by
    rcases a with t₁ | ⟨⟩ <;> rcases b with t₂ | ⟨⟩
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hab
      have hc' : c • v₀ + (c * t₂) • v₁ = v₀ + t₁ • v₁ := by
        simpa [smul_add, smul_smul] using hc
      have hlin : (c - 1) • v₀ + (c * t₂ - t₁) • v₁ = 0 := by
        rw [sub_smul, one_smul, sub_smul]
        have h1 := congrArg (· - (v₀ + t₁ • v₁)) hc'
        rw [sub_self] at h1
        calc c • v₀ - v₀ + ((c * t₂) • v₁ - t₁ • v₁)
            = c • v₀ + (c * t₂) • v₁ - (v₀ + t₁ • v₁) := by abel
          _ = 0 := h1
      have hcoeff := (Fintype.linearIndependent_iff.mp hv_li) ![c - 1, c * t₂ - t₁]
        (by simpa [Fin.sum_univ_two] using hlin)
      have hc1 : c = 1 := sub_eq_zero.mp (hcoeff 0)
      have ht : c * t₂ - t₁ = 0 := hcoeff 1
      rw [hc1, one_mul, sub_eq_zero] at ht; exact congrArg Sum.inl ht.symm
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hab
      have hlin : (-1 : K) • v₀ + (c - t₁) • v₁ = 0 := by
        rw [neg_smul, one_smul, sub_smul]
        have h1 : c • v₁ = v₀ + t₁ • v₁ := hc
        calc -v₀ + (c • v₁ - t₁ • v₁) = c • v₁ - (v₀ + t₁ • v₁) := by abel
          _ = 0 := sub_eq_zero.mpr h1
      exact False.elim (neg_ne_zero.mpr one_ne_zero ((Fintype.linearIndependent_iff.mp hv_li)
        ![-1, c - t₁] (by simpa [Fin.sum_univ_two] using hlin) 0))
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hab
      have hc' : c • v₀ + (c * t₂) • v₁ = v₁ := by simpa [smul_add, smul_smul] using hc
      have hlin : c • v₀ + (c * t₂ - 1) • v₁ = 0 := by
        rw [sub_smul, one_smul]
        calc c • v₀ + ((c * t₂) • v₁ - v₁) = c • v₀ + (c * t₂) • v₁ - v₁ := by abel
          _ = 0 := sub_eq_zero.mpr hc'
      have hcoeff := (Fintype.linearIndependent_iff.mp hv_li) ![c, c * t₂ - 1]
        (by simpa [Fin.sum_univ_two] using hlin)
      have h1 : c * t₂ - 1 = 0 := hcoeff 1
      have h0 : c = 0 := hcoeff 0
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at h1
      exact False.elim (one_ne_zero h1)
    · rfl
  have hrange : Set.range toFun = (W : Set (ℙ K (Fin (d + 1) → K))) := by
    ext p; constructor
    · rintro ⟨t | ⟨⟩, rfl⟩
      · exact (Projectivization.Subspace.mem_submodule_iff W (hv_comb t)).mp
          (add_mem (b2 0).2 (W.submodule.smul_mem t (b2 1).2))
      · exact (Projectivization.Subspace.mem_submodule_iff W hv₁).mp (b2 1).2
    · intro hpW; induction p using Projectivization.ind with | h v hv =>
      have hcoe := congrArg Subtype.val
        (b2.sum_repr ⟨v, (Projectivization.Subspace.mem_submodule_iff W hv).mpr hpW⟩)
      simp only [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul] at hcoe
      set c₀ := b2.repr ⟨v, (Projectivization.Subspace.mem_submodule_iff W hv).mpr hpW⟩ 0
      set c₁ := b2.repr ⟨v, (Projectivization.Subspace.mem_submodule_iff W hv).mpr hpW⟩ 1
      by_cases hc₀ : c₀ = 0
      · refine ⟨Sum.inr (), (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨c₁⁻¹, ?_⟩⟩
        rw [← hcoe, hc₀, zero_smul, zero_add, smul_smul, inv_mul_cancel₀ ?_, one_smul]
        intro hc₁; apply hv; rw [← hcoe, hc₀, hc₁, zero_smul, zero_smul, add_zero]
      · refine ⟨Sum.inl (c₀⁻¹ * c₁), (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨c₀⁻¹, ?_⟩⟩
        rw [← hcoe, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc₀, one_smul]
  have heq_rng : e '' (W : Set (ℙ K (Fin (d + 1) → K))) = Set.range (e ∘ toFun) := by
    rw [← hrange, Set.range_comp]
  have hφ_inj : Function.Injective (e ∘ toFun) := e.injective.comp hinj
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [heq_rng]; exact Set.infinite_range_of_injective hφ_inj
  · rw [heq_rng]
    refine ⟨Set.finite_range _, ?_⟩
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ, Nat.card_sum,
      Nat.card_unique (α := Unit)]

private lemma affineSpaceOn_exists_mem_subspaces_union {K : Type*} [DivisionRing K] {d j m : ℕ}
    {X : Type*} {S : AffineSpaceOn K d X} {U T₀ E : Set X} (hU : U ∈ S.subspaces j)
    (hT₀U : T₀ ⊆ U) (hT₀ne : T₀.Nonempty) (hEfin : E.Finite) (hm : j + E.ncard ≤ m)
    (hmd : m ≤ d) : ∃ H ∈ S.subspaces m, T₀ ∪ E ⊆ H := by
  obtain ⟨e, rfl⟩ := S.exists_equiv
  rcases hU with ⟨_, ⟨W, -, hWdim, rfl⟩, rfl⟩
  rw [AffineSpaceOn.exists_mem_subspaces_ofEquiv_subset_iff e (hT₀ne.mono Set.subset_union_left)
    hmd]
  obtain ⟨x₀, hx₀⟩ := hT₀ne
  have hex₀W : e.symm x₀ ∈ W := by obtain ⟨w, hwW, hwx⟩ := hT₀U hx₀; simpa [← hwx] using hwW
  let S₀ : Set (Fin d → K) := (fun y ↦ e.symm y -ᵥ e.symm x₀) '' E
  let M : AffineSubspace K (Fin d → K) :=
    AffineSubspace.mk' (e.symm x₀) (W.direction ⊔ Submodule.span K S₀)
  have hle : affineSpan K (e.symm '' (T₀ ∪ E)) ≤ M := affineSpan_le.mpr <| by
    rintro _ ⟨y, hy, rfl⟩; rw [SetLike.mem_coe, AffineSubspace.mem_mk']
    rcases hy with hyT₀ | hyE
    · obtain ⟨w, hwW, hwy⟩ := hT₀U hyT₀
      exact Submodule.mem_sup_left
        (AffineSubspace.vsub_mem_direction (by simpa [← hwy] using hwW) hex₀W)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨y, hyE, rfl⟩)
  have hdir : (affineSpan K (e.symm '' (T₀ ∪ E))).direction ≤ W.direction ⊔ Submodule.span K S₀ :=
    by simpa [M] using AffineSubspace.direction_le hle
  have hfin_span : Module.finrank K (Submodule.span K S₀) ≤ E.ncard :=
    (finrank_span_le_ncard S₀ (hEfin.image _)).trans (Set.ncard_image_le hEfin)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W.direction (Submodule.span K S₀)
  have := Submodule.finrank_mono hdir
  omega

private lemma projectiveSpaceOn_exists_mem_flatsOfRank_union {K : Type*} [DivisionRing K]
    {d r m : ℕ} {X : Type*} {S : ProjectiveSpaceOn K d X} {U T₀ E : Set X}
    (hU : U ∈ S.flatsOfRank r) (hT₀U : T₀ ⊆ U) (hEfin : E.Finite) (hm : r + E.ncard ≤ m)
    (hmd : m ≤ d + 1) : ∃ H ∈ S.flatsOfRank m, T₀ ∪ E ⊆ H := by
  obtain ⟨e, rfl⟩ := S.exists_equiv
  rcases hU with ⟨_, ⟨W, hWdim, rfl⟩, rfl⟩
  rw [ProjectiveSpaceOn.exists_mem_flatsOfRank_ofEquiv_subset_iff e hmd]
  let S₀ : Set (Fin (d + 1) → K) := Projectivization.rep '' (e.symm '' E)
  have hle : Projectivization.Subspace.span (e.symm '' (T₀ ∪ E)) ≤
      (W.submodule ⊔ Submodule.span K S₀).projectivization := by
    rw [Projectivization.Subspace.span_le_subspace_iff]
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_projectivization_iff_submodule_le,
      Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
    rcases hy with hyT₀ | hyE
    · obtain ⟨w, hwW, hwy⟩ := hT₀U hyT₀
      exact Submodule.mem_sup_left ((Projectivization.Subspace.mem_submodule_iff W
        (Projectivization.rep_ne_zero (e.symm y))).mpr (by simpa [← hwy] using hwW))
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨e.symm y, ⟨y, hyE, rfl⟩, rfl⟩)
  have hsub : (Projectivization.Subspace.span (e.symm '' (T₀ ∪ E))).submodule ≤
      W.submodule ⊔ Submodule.span K S₀ := by
    simpa [Projectivization.Subspace.submodule.apply_symm_apply] using
      Projectivization.Subspace.submodule.monotone hle
  have hfin_span : Module.finrank K (Submodule.span K S₀) ≤ E.ncard :=
    (finrank_span_le_ncard S₀ ((hEfin.image e.symm).image _)).trans
      ((Set.ncard_image_le (hEfin.image e.symm)).trans (Set.ncard_image_le hEfin))
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W.submodule (Submodule.span K S₀)
  have := Submodule.finrank_mono hsub
  omega

private lemma affineSpaceOn_exists_mem_hyperplanes_of_ncard_le {K : Type*} [DivisionRing K]
    {d : ℕ} {X : Type*} (hd : 1 ≤ d) (S : AffineSpaceOn K d X) {T : Set X} (hTfin : T.Finite)
    (hTd : T.ncard ≤ d) : ∃ H ∈ S.hyperplanes, T ⊆ H := by
  obtain ⟨e, rfl⟩ := S.exists_equiv
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · obtain ⟨H, hH⟩ := (AffineSpaceOn.ofEquiv K d e).subspaces_nonempty_of_le (j := d - 1) (by omega)
    exact ⟨H, hH, Set.empty_subset _⟩
  · let W₀ : AffineSubspace K (Fin d → K) := AffineSubspace.mk' (e.symm x₀) ⊥
    have hU : ({x₀} : Set X) ∈ (AffineSpaceOn.ofEquiv K d e).subspaces 0 := by
      refine ⟨{e.symm x₀}, ⟨W₀, ⟨e.symm x₀, AffineSubspace.self_mem_mk' _ _⟩,
        by rw [AffineSubspace.direction_mk', finrank_bot], ?_⟩, by simp⟩
      ext z; simp [W₀, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_zero]
    have hcard : (T \ {x₀}).ncard ≤ d - 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx₀) (Set.finite_singleton x₀),
        Set.ncard_singleton]
      omega
    obtain ⟨H, hH, hsub⟩ := affineSpaceOn_exists_mem_subspaces_union hU Set.Subset.rfl
      (Set.singleton_nonempty x₀) (E := T \ {x₀}) hTfin.sdiff (m := d - 1)
      (by omega) (by omega)
    exact ⟨H, hH, fun y hy ↦ hsub (by
      by_cases h : y = x₀ <;> [exact Or.inl h; exact Or.inr ⟨hy, h⟩])⟩

private lemma projectiveSpaceOn_exists_mem_hyperplanes_of_ncard_le {K : Type*} [DivisionRing K]
    {d : ℕ} {X : Type*} (hd : 1 ≤ d) (S : ProjectiveSpaceOn K d X) {T : Set X} (hTfin : T.Finite)
    (hTd : T.ncard ≤ d) : ∃ H ∈ S.hyperplanes, T ⊆ H := by
  obtain ⟨e, rfl⟩ := S.exists_equiv
  let S₀ : Set (Fin (d + 1) → K) := Projectivization.rep '' (e.symm '' T)
  have hdim : Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule ≤ d := by
    rw [Projectivization.Subspace.submodule_span_eq_span_rep]
    exact (finrank_span_le_ncard S₀ ((hTfin.image e.symm).image _)).trans
      (((Set.ncard_image_le (hTfin.image e.symm)).trans (Set.ncard_image_le hTfin)).trans hTd)
  rw [ProjectiveSpaceOn.hyperplanes_eq_flatsOfRank _ hd]
  exact (ProjectiveSpaceOn.exists_mem_flatsOfRank_ofEquiv_subset_iff e (by omega)).mpr hdim

/-! ### 1. Section 5.1 Basics: Dimension Two, Small-`q` Triviality, Bound Optimality, and Arcs -/

section HyperplaneBasics

variable {K : Type*} [DivisionRing K] {d : ℕ} {X : Type*}

/-- At dimension `d = 2`, affine hyperplane-orthogovality coincides with line-orthogovality. -/
theorem AffineSpaceOn.isHyperplaneOrthogoval_two_iff_isOrthogoval
    {S₁ S₂ : AffineSpaceOn K 2 X} :
    S₁.IsHyperplaneOrthogoval S₂ ↔ S₁.IsOrthogoval S₂ := by
  rw [AffineSpaceOn.isHyperplaneOrthogoval_iff, AffineSpaceOn.isOrthogoval_iff_isKOrthogoval_two,
    AffineSpaceOn.isKOrthogoval_iff, AffineSpaceOn.hyperplanes_def, AffineSpaceOn.lines_def]
  exact and_iff_left_of_imp fun h l₂ hl₂ l₁ hl₁ ↦ by rw [Set.inter_comm]; exact h l₁ hl₁ l₂ hl₂

/-- At dimension `d = 2`, projective hyperplane-orthogovality coincides with line-orthogovality. -/
theorem ProjectiveSpaceOn.isHyperplaneOrthogoval_two_iff_isOrthogoval
    {S₁ S₂ : ProjectiveSpaceOn K 2 X} :
    S₁.IsHyperplaneOrthogoval S₂ ↔ S₁.IsOrthogoval S₂ := by
  rw [ProjectiveSpaceOn.isHyperplaneOrthogoval_iff,
    ProjectiveSpaceOn.isOrthogoval_iff_isKOrthogoval_two, ProjectiveSpaceOn.isKOrthogoval_iff,
    ProjectiveSpaceOn.hyperplanes_def, ProjectiveSpaceOn.lines_def]
  exact and_iff_left_of_imp fun h l₂ hl₂ l₁ hl₁ ↦ by rw [Set.inter_comm]; exact h l₁ hl₁ l₂ hl₂

/-- Over a finite division ring `K` with `Nat.card K ≤ d`, every pair of `d`-dimensional affine
spaces on `X` is vacuously hyperplane-orthogoval because each line has `Nat.card K ≤ d` points. -/
theorem AffineSpaceOn.isHyperplaneOrthogoval_of_natCard_le [Finite K] (hd : Nat.card K ≤ d)
    (S₁ S₂ : AffineSpaceOn K d X) : S₁.IsHyperplaneOrthogoval S₂ := by
  have hhalf : ∀ A B : AffineSpaceOn K d X,
      ∀ l ∈ A.lines, ∀ H ∈ B.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d := fun A B l hl H _ ↦
    by
      obtain ⟨hlfin, hlcard⟩ := (affineLine_card_or_infinite hl).2 inferInstance
      exact ⟨hlfin.subset Set.inter_subset_left,
        (Set.ncard_le_ncard Set.inter_subset_left hlfin).trans (hlcard ▸ hd)⟩
  exact ⟨hhalf S₁ S₂, hhalf S₂ S₁⟩

/-- Over a finite division ring `K` with `Nat.card K + 1 ≤ d`, every pair of `d`-dimensional
projective spaces on `X` is vacuously hyperplane-orthogoval because each line has
`Nat.card K + 1 ≤ d` points. -/
theorem ProjectiveSpaceOn.isHyperplaneOrthogoval_of_natCard_add_one_le [Finite K]
    (hd : Nat.card K + 1 ≤ d) (S₁ S₂ : ProjectiveSpaceOn K d X) :
    S₁.IsHyperplaneOrthogoval S₂ := by
  have hhalf : ∀ A B : ProjectiveSpaceOn K d X,
      ∀ l ∈ A.lines, ∀ H ∈ B.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d := fun A B l hl H _ ↦
    by
      obtain ⟨hlfin, hlcard⟩ := (projectiveLine_card_or_infinite hl).2 inferInstance
      exact ⟨hlfin.subset Set.inter_subset_left,
        (Set.ncard_le_ncard Set.inter_subset_left hlfin).trans (hlcard ▸ hd)⟩
  exact ⟨hhalf S₁ S₂, hhalf S₂ S₁⟩

/-- Optimality witness for the affine hyperplane-orthogoval bound `d`. -/
theorem AffineSpaceOn.exists_mem_hyperplanes_subset_inter_of_mem_lines (hd : 1 ≤ d)
    (hK : Infinite K ∨ d ≤ Nat.card K) (S₁ S₂ : AffineSpaceOn K d X)
    {l : Set X} (hl : l ∈ S₁.lines) :
    ∃ H ∈ S₂.hyperplanes, ∃ T ⊆ l ∩ H, T.Finite ∧ T.ncard = d := by
  obtain ⟨T, hTl, hTfin, hTcard⟩ := exists_subset_ncard_eq_of_ncard_or_infinite
    (set_inf_or_le_of_ring_bound (affineLine_card_or_infinite hl) hK)
  obtain ⟨H, hH, hTH⟩ := affineSpaceOn_exists_mem_hyperplanes_of_ncard_le hd S₂ hTfin hTcard.le
  exact ⟨H, hH, T, Set.subset_inter hTl hTH, hTfin, hTcard⟩

/-- The bound `≤ d` in affine `IsHyperplaneOrthogoval` cannot be strengthened to `≤ d - 1` when
`1 ≤ d` and `d ≤ Nat.card K`. -/
theorem AffineSpaceOn.not_isHyperplaneOrthogoval_bound_lt (hd : 1 ≤ d) (hK : d ≤ Nat.card K)
    (S₁ S₂ : AffineSpaceOn K d X) :
    ¬ ∀ l ∈ S₁.lines, ∀ H ∈ S₂.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d - 1 := by
  intro h
  obtain ⟨l, hl⟩ := S₁.lines_nonempty_of_one_le hd
  obtain ⟨H, hH, T, hTlH, -, hTcard⟩ :=
    S₁.exists_mem_hyperplanes_subset_inter_of_mem_lines hd (Or.inr hK) S₂ hl
  have hle := Set.ncard_le_ncard hTlH (h l hl H hH).1; have := (h l hl H hH).2; omega

/-- Optimality witness for the projective hyperplane-orthogoval bound `d`. -/
theorem ProjectiveSpaceOn.exists_mem_hyperplanes_subset_inter_of_mem_lines (hd : 1 ≤ d)
    (hK : Infinite K ∨ d ≤ Nat.card K + 1) (S₁ S₂ : ProjectiveSpaceOn K d X)
    {l : Set X} (hl : l ∈ S₁.lines) :
    ∃ H ∈ S₂.hyperplanes, ∃ T ⊆ l ∩ H, T.Finite ∧ T.ncard = d := by
  obtain ⟨T, hTl, hTfin, hTcard⟩ := exists_subset_ncard_eq_of_ncard_or_infinite
    (set_inf_or_le_of_ring_bound (projectiveLine_card_or_infinite hl) hK)
  obtain ⟨H, hH, hTH⟩ := projectiveSpaceOn_exists_mem_hyperplanes_of_ncard_le hd S₂ hTfin hTcard.le
  exact ⟨H, hH, T, Set.subset_inter hTl hTH, hTfin, hTcard⟩

/-- The bound `≤ d` in projective `IsHyperplaneOrthogoval` cannot be strengthened to `≤ d - 1` when
`1 ≤ d` and `d ≤ Nat.card K + 1`. -/
theorem ProjectiveSpaceOn.not_isHyperplaneOrthogoval_bound_lt (hd : 1 ≤ d)
    (hK : d ≤ Nat.card K + 1) (S₁ S₂ : ProjectiveSpaceOn K d X) :
    ¬ ∀ l ∈ S₁.lines, ∀ H ∈ S₂.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d - 1 := by
  intro h
  obtain ⟨l, hl⟩ := S₁.lines_nonempty_of_one_le hd
  obtain ⟨H, hH, T, hTlH, -, hTcard⟩ :=
    S₁.exists_mem_hyperplanes_subset_inter_of_mem_lines hd (Or.inr hK) S₂ hl
  have hle := Set.ncard_le_ncard hTlH (h l hl H hH).1; have := (h l hl H hH).2; omega

private lemma projectiveSpaceOn_forall_hyperplanes_inter_iff_isArc (hd : 1 ≤ d)
    (S : ProjectiveSpaceOn K d X) (A : Set X) :
    (∀ H ∈ S.hyperplanes, (A ∩ H).Finite ∧ (A ∩ H).ncard ≤ d) ↔ S.IsArc A := by
  rw [ProjectiveSpaceOn.isArc_iff]
  constructor
  · intro h T hTA hTfin hTcard j hj ⟨U, hU, hTU⟩
    obtain ⟨e, rfl⟩ := S.exists_equiv
    have hle : Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule ≤ j + 1 :=
      (ProjectiveSpaceOn.exists_mem_flatsOfRank_ofEquiv_subset_iff e (by omega)).mp ⟨U, hU, hTU⟩
    have hT_sub_H : ∃ H ∈ (ProjectiveSpaceOn.ofEquiv K d e).hyperplanes, T ⊆ H := by
      rw [ProjectiveSpaceOn.hyperplanes_eq_flatsOfRank _ hd]
      exact (ProjectiveSpaceOn.exists_mem_flatsOfRank_ofEquiv_subset_iff e (by omega)).mpr
        (hle.trans (by omega))
    obtain ⟨H, hH, hTH⟩ := hT_sub_H
    have hle_d := (Set.ncard_le_ncard (Set.subset_inter hTA hTH) (h H hH).1).trans (h H hH).2
    omega
  · intro harc H hH
    by_contra hbad
    obtain ⟨T, hTAH, hTfin, hTcard⟩ := not_finite_and_ncard_le_iff_exists_subset.mp hbad
    rw [Set.subset_inter_iff] at hTAH
    exact harc hTAH.1 hTfin hTcard (d - 1) (by omega) ⟨H, hH, hTAH.2⟩

/-- Projective hyperplane-orthogovality holds if and only if every line of each space is an arc
in the other (`higher-dimensions.tex`, line 465). -/
theorem ProjectiveSpaceOn.isHyperplaneOrthogoval_iff_forall_lines_isArc
    (S₁ S₂ : ProjectiveSpaceOn K d X) :
    S₁.IsHyperplaneOrthogoval S₂ ↔
      (∀ l ∈ S₁.lines, S₂.IsArc l) ∧ (∀ l ∈ S₂.lines, S₁.IsArc l) := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hbot : ∀ S : ProjectiveSpaceOn K 0 X, S.lines = ∅ := fun S ↦
      S.flatsOfRank_eq_empty_of_gt (r := 2) (by omega)
    simp [ProjectiveSpaceOn.isHyperplaneOrthogoval_iff, hbot]
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
    rw [ProjectiveSpaceOn.isHyperplaneOrthogoval_iff]
    exact and_congr
      (forall₂_congr fun l _ ↦ projectiveSpaceOn_forall_hyperplanes_inter_iff_isArc hd1 S₂ l)
      (forall₂_congr fun l _ ↦ projectiveSpaceOn_forall_hyperplanes_inter_iff_isArc hd1 S₁ l)

end HyperplaneBasics

/-! ### 2. Erratum 4, Subspace Intersection Bounds, and Askewness (Lines 471–478) -/

section AskewAndHyperplane

variable {K : Type*} [DivisionRing K] {d : ℕ} {X : Type*}

/-- If `S₁` and `S₂` are hyperplane-orthogoval affine spaces and lines have `≥ d + 1` points, then
every line of `S₁` meets every `j`-dimensional subspace of `S₂` (`j < d`) in at most `j + 1`
points. -/
theorem AffineSpaceOn.IsHyperplaneOrthogoval.ncard_inter_subspace_le
    {S₁ S₂ : AffineSpaceOn K d X} (h : S₁.IsHyperplaneOrthogoval S₂)
    (hK : Infinite K ∨ d < Nat.card K) {j : ℕ} (hj : j < d)
    {l U : Set X} (hl : l ∈ S₁.lines) (hU : U ∈ S₂.subspaces j) :
    (l ∩ U).Finite ∧ (l ∩ U).ncard ≤ j + 1 := by
  by_contra hbad
  obtain ⟨T₀, hT₀, hT₀fin, hT₀card⟩ := not_finite_and_ncard_le_iff_exists_subset.mp hbad
  rw [Set.subset_inter_iff] at hT₀
  obtain ⟨E, hEl, hEfin, hdisj, hTfin, hTcard⟩ := exists_disjoint_subset_ncard_eq hT₀.1 hT₀fin
    (n := d + 1) (by omega) (set_inf_or_le_of_ring_bound (affineLine_card_or_infinite hl)
      (hK.imp id fun hk ↦ by omega))
  have hEcard : E.ncard = (d + 1) - (j + 2) := by
    rw [Set.ncard_union_eq hdisj hT₀fin hEfin, hT₀card] at hTcard; omega
  have hT₀ne : T₀.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨H, hH, hTH⟩ := affineSpaceOn_exists_mem_subspaces_union hU hT₀.2 hT₀ne hEfin
    (m := d - 1) (by omega) (by omega)
  have hle := Set.ncard_le_ncard (Set.subset_inter (Set.union_subset hT₀.1 hEl) hTH)
    (h.1 l hl H hH).1
  have hbound := (h.1 l hl H hH).2
  omega

/-- If `S₁` and `S₂` are hyperplane-orthogoval projective spaces and lines have `≥ d + 1` points,
then every line of `S₁` meets every `j`-dimensional subspace of `S₂` (`j < d`) in at most `j + 1`
points. -/
theorem ProjectiveSpaceOn.IsHyperplaneOrthogoval.ncard_inter_subspace_le
    {S₁ S₂ : ProjectiveSpaceOn K d X} (h : S₁.IsHyperplaneOrthogoval S₂)
    (hK : Infinite K ∨ d < Nat.card K + 1) {j : ℕ} (hj : j < d)
    {l U : Set X} (hl : l ∈ S₁.lines) (hU : U ∈ S₂.subspaces j) :
    (l ∩ U).Finite ∧ (l ∩ U).ncard ≤ j + 1 := by
  by_contra hbad
  obtain ⟨T₀, hT₀, hT₀fin, hT₀card⟩ := not_finite_and_ncard_le_iff_exists_subset.mp hbad
  rw [Set.subset_inter_iff] at hT₀
  obtain ⟨E, hEl, hEfin, hdisj, hTfin, hTcard⟩ := exists_disjoint_subset_ncard_eq hT₀.1 hT₀fin
    (n := d + 1) (by omega) (set_inf_or_le_of_ring_bound (projectiveLine_card_or_infinite hl)
      (hK.imp id fun hk ↦ by omega))
  have hEcard : E.ncard = (d + 1) - (j + 2) := by
    rw [Set.ncard_union_eq hdisj hT₀fin hEfin, hT₀card] at hTcard; omega
  have hd1 : 1 ≤ d := by omega
  obtain ⟨H, hH, hTH⟩ := projectiveSpaceOn_exists_mem_flatsOfRank_union hU hT₀.2 hEfin
    (m := d) (by omega) (by omega)
  have hH' : H ∈ S₂.hyperplanes := by rwa [ProjectiveSpaceOn.hyperplanes_eq_flatsOfRank _ hd1]
  have hle := Set.ncard_le_ncard (Set.subset_inter (Set.union_subset hT₀.1 hEl) hTH)
    (h.1 l hl H hH').1
  have hbound := (h.1 l hl H hH').2
  omega

/-- Sharp repaired affine `IsHyperplaneOrthogoval → IsOrthogoval` (`2 ≤ d`, `Infinite K` or
`d < Nat.card K`). -/
theorem AffineSpaceOn.IsHyperplaneOrthogoval.isOrthogoval_of_infinite_or_lt
    (hd : 2 ≤ d) (hK : Infinite K ∨ d < Nat.card K) {S₁ S₂ : AffineSpaceOn K d X}
    (h : S₁.IsHyperplaneOrthogoval S₂) : S₁.IsOrthogoval S₂ :=
  fun _ hl₁ _ hl₂ ↦ h.ncard_inter_subspace_le hK (by omega) hl₁ hl₂

/-- Sharp repaired affine `IsHyperplaneOrthogoval → IsOrthogoval` (`2 ≤ d`, `d < Nat.card K`). -/
theorem AffineSpaceOn.IsHyperplaneOrthogoval.isOrthogoval (hd : 2 ≤ d) (hK : d < Nat.card K)
    {S₁ S₂ : AffineSpaceOn K d X} (h : S₁.IsHyperplaneOrthogoval S₂) : S₁.IsOrthogoval S₂ :=
  h.isOrthogoval_of_infinite_or_lt hd (Or.inr hK)

/-- Sharp repaired projective `IsHyperplaneOrthogoval → IsOrthogoval` (`2 ≤ d`, `Infinite K` or
`d < Nat.card K + 1`). -/
theorem ProjectiveSpaceOn.IsHyperplaneOrthogoval.isOrthogoval_of_infinite_or_lt
    (hd : 2 ≤ d) (hK : Infinite K ∨ d < Nat.card K + 1) {S₁ S₂ : ProjectiveSpaceOn K d X}
    (h : S₁.IsHyperplaneOrthogoval S₂) : S₁.IsOrthogoval S₂ :=
  fun _ hl₁ _ hl₂ ↦ h.ncard_inter_subspace_le hK (by omega) hl₁ hl₂

/-- Sharp repaired projective `IsHyperplaneOrthogoval → IsOrthogoval` (`2 ≤ d`,
`d < Nat.card K + 1`). -/
theorem ProjectiveSpaceOn.IsHyperplaneOrthogoval.isOrthogoval (hd : 2 ≤ d)
    (hK : d < Nat.card K + 1) {S₁ S₂ : ProjectiveSpaceOn K d X}
    (h : S₁.IsHyperplaneOrthogoval S₂) : S₁.IsOrthogoval S₂ :=
  h.isOrthogoval_of_infinite_or_lt hd (Or.inr hK)

private lemma affineSpaceOn_inGeneralLinearPosition_of_isHyperplaneOrthogoval
    (hK : Infinite K ∨ d < Nat.card K) {S₁ S₂ : AffineSpaceOn K d X}
    (h : S₁.IsHyperplaneOrthogoval S₂) {l : Set X} (hl : l ∈ S₁.lines) :
    S₂.InGeneralLinearPosition l := by
  obtain ⟨e, rfl⟩ := S₂.exists_equiv
  rw [AffineSpaceOn.inGeneralLinearPosition_ofEquiv_iff]
  intro T hTl hTfin hTne
  have hle_d : Module.finrank K (affineSpan K (e.symm '' T)).direction ≤ d := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (affineSpan K (e.symm '' T)).direction
  obtain ⟨x₀, hx₀⟩ := hTne
  let S₀ : Set (Fin d → K) := (fun y ↦ e.symm y -ᵥ e.symm x₀) '' (T \ {x₀})
  have hle_sub : affineSpan K (e.symm '' T) ≤
      AffineSubspace.mk' (e.symm x₀) (Submodule.span K S₀) :=
    affineSpan_le.mpr <| by
      rintro _ ⟨y, hyT, rfl⟩; rw [SetLike.mem_coe, AffineSubspace.mem_mk']
      by_cases hyx : y = x₀
      · subst hyx; rw [vsub_self]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨y, ⟨hyT, hyx⟩, rfl⟩
  have hle_card : Module.finrank K (affineSpan K (e.symm '' T)).direction ≤ T.ncard - 1 := by
    refine (Submodule.finrank_mono (by simpa using AffineSubspace.direction_le hle_sub)).trans ?_
    refine (finrank_span_le_ncard S₀ (hTfin.sdiff.image _)).trans
      ((Set.ncard_image_le hTfin.sdiff).trans ?_)
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx₀), Set.ncard_singleton]
  refine le_antisymm (le_min hle_card hle_d) ?_
  set m := Module.finrank K (affineSpan K (e.symm '' T)).direction
  by_cases hmd : m < d
  · obtain ⟨U, hU, hTU⟩ :=
      (AffineSpaceOn.exists_mem_subspaces_ofEquiv_subset_iff e ⟨x₀, hx₀⟩ hmd.le).mpr le_rfl
    obtain ⟨hlUfin, hlUcard⟩ := h.ncard_inter_subspace_le hK hmd hl hU
    have hTcard := (Set.ncard_le_ncard (Set.subset_inter hTl hTU) hlUfin).trans hlUcard
    exact (Nat.min_le_left _ _).trans (by omega)
  · exact (Nat.min_le_right _ _).trans (by omega)

/-- When `Infinite K` or `d < Nat.card K`, affine hyperplane-orthogovality implies askewness. -/
theorem AffineSpaceOn.IsHyperplaneOrthogoval.isAskew_of_infinite_or_lt
    (hK : Infinite K ∨ d < Nat.card K) {S₁ S₂ : AffineSpaceOn K d X}
    (h : S₁.IsHyperplaneOrthogoval S₂) : S₁.IsAskew S₂ :=
  ⟨fun _ hl ↦ affineSpaceOn_inGeneralLinearPosition_of_isHyperplaneOrthogoval hK h hl,
   fun _ hl ↦ affineSpaceOn_inGeneralLinearPosition_of_isHyperplaneOrthogoval hK h.symm hl⟩

/-- When `d < Nat.card K`, affine hyperplane-orthogovality implies askewness. -/
theorem AffineSpaceOn.IsHyperplaneOrthogoval.isAskew (hK : d < Nat.card K)
    {S₁ S₂ : AffineSpaceOn K d X} (h : S₁.IsHyperplaneOrthogoval S₂) : S₁.IsAskew S₂ :=
  h.isAskew_of_infinite_or_lt (Or.inr hK)

private lemma projectiveSpaceOn_inGeneralLinearPosition_of_isHyperplaneOrthogoval
    (hK : Infinite K ∨ d < Nat.card K + 1) {S₁ S₂ : ProjectiveSpaceOn K d X}
    (h : S₁.IsHyperplaneOrthogoval S₂) {l : Set X} (hl : l ∈ S₁.lines) :
    S₂.InGeneralLinearPosition l := by
  obtain ⟨e, rfl⟩ := S₂.exists_equiv
  rw [ProjectiveSpaceOn.inGeneralLinearPosition_ofEquiv_iff]
  intro T hTl hTfin
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp
  · have hle_d : Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule ≤
        d + 1 := by
      simpa [Module.finrank_fin_fun] using
        Submodule.finrank_le (Projectivization.Subspace.span (e.symm '' T)).submodule
    have hle_card : Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule ≤
        T.ncard := by
      rw [Projectivization.Subspace.submodule_span_eq_span_rep]
      exact (finrank_span_le_ncard _ ((hTfin.image e.symm).image _)).trans
        ((Set.ncard_image_le (hTfin.image e.symm)).trans (Set.ncard_image_le hTfin))
    refine le_antisymm (le_min hle_card hle_d) ?_
    set rk := Module.finrank K (Projectivization.Subspace.span (e.symm '' T)).submodule
    have hrk_pos : 1 ≤ rk := by
      obtain ⟨x₀, hx₀⟩ := hTne
      have hsub : (e.symm x₀).submodule ≤
          (Projectivization.Subspace.span (e.symm '' T)).submodule :=
        (Submodule.mem_projectivization_iff_submodule_le _ _).mp <| by
          rw [Submodule.projectivization, Projectivization.Subspace.submodule.symm_apply_apply]
          exact Projectivization.Subspace.subset_span _ ⟨x₀, hx₀, rfl⟩
      have hmon := Submodule.finrank_mono hsub
      rwa [Projectivization.finrank_submodule] at hmon
    by_cases hlt : rk - 1 < d
    · obtain ⟨U, hU, hTU⟩ := (ProjectiveSpaceOn.exists_mem_flatsOfRank_ofEquiv_subset_iff e
        (by omega)).mpr (Nat.sub_add_cancel hrk_pos).ge
      obtain ⟨hlUfin, hlUcard⟩ := h.ncard_inter_subspace_le hK hlt hl hU
      have hTcard := (Set.ncard_le_ncard (Set.subset_inter hTl hTU) hlUfin).trans hlUcard
      exact (Nat.min_le_left _ _).trans (by omega)
    · exact (Nat.min_le_right _ _).trans (by omega)

/-- When `Infinite K` or `d < Nat.card K + 1`, projective hyperplane-orthogovality implies
askewness. -/
theorem ProjectiveSpaceOn.IsHyperplaneOrthogoval.isAskew_of_infinite_or_lt
    (hK : Infinite K ∨ d < Nat.card K + 1) {S₁ S₂ : ProjectiveSpaceOn K d X}
    (h : S₁.IsHyperplaneOrthogoval S₂) : S₁.IsAskew S₂ :=
  ⟨fun _ hl ↦ projectiveSpaceOn_inGeneralLinearPosition_of_isHyperplaneOrthogoval hK h hl,
   fun _ hl ↦ projectiveSpaceOn_inGeneralLinearPosition_of_isHyperplaneOrthogoval hK h.symm hl⟩

/-- When `d < Nat.card K + 1`, projective hyperplane-orthogovality implies askewness. -/
theorem ProjectiveSpaceOn.IsHyperplaneOrthogoval.isAskew (hK : d < Nat.card K + 1)
    {S₁ S₂ : ProjectiveSpaceOn K d X} (h : S₁.IsHyperplaneOrthogoval S₂) : S₁.IsAskew S₂ :=
  h.isAskew_of_infinite_or_lt (Or.inr hK)

/-- Unconditionally over any division ring `K`, askew affine spaces are hyperplane-orthogoval. -/
theorem AffineSpaceOn.IsAskew.isHyperplaneOrthogoval {S₁ S₂ : AffineSpaceOn K d X}
    (h : S₁.IsAskew S₂) : S₁.IsHyperplaneOrthogoval S₂ := by
  have hhalf : ∀ (A B : AffineSpaceOn K d X), (∀ l ∈ A.lines, B.InGeneralLinearPosition l) →
      ∀ l ∈ A.lines, ∀ H ∈ B.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d := fun A B hAB l hl
      H hH ↦ by
    rcases eq_or_ne d 0 with rfl | hd
    · have hbot := AffineSpaceOn.subspaces_eq_empty_of_gt A (j := 1) (by omega)
      change l ∈ A.subspaces 1 at hl; rw [hbot] at hl; exact False.elim hl
    · by_contra hbad
      obtain ⟨T, hTlH, hTfin, hTcard⟩ := not_finite_and_ncard_le_iff_exists_subset.mp hbad
      rw [Set.subset_inter_iff] at hTlH
      have hTne : T.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      have hm := (hAB l hl hTlH.1 hTfin hTne (d - 1) (by omega)).mp ⟨H, hH, hTlH.2⟩
      rw [hTcard] at hm; omega
  exact ⟨hhalf S₁ S₂ h.1, hhalf S₂ S₁ h.2⟩

/-- Unconditionally over any division ring `K`, askew projective spaces are
hyperplane-orthogoval. -/
theorem ProjectiveSpaceOn.IsAskew.isHyperplaneOrthogoval {S₁ S₂ : ProjectiveSpaceOn K d X}
    (h : S₁.IsAskew S₂) : S₁.IsHyperplaneOrthogoval S₂ := by
  have hhalf : ∀ (A B : ProjectiveSpaceOn K d X),
      (∀ l ∈ A.lines, B.InGeneralLinearPosition l) →
      ∀ l ∈ A.lines, ∀ H ∈ B.hyperplanes, (l ∩ H).Finite ∧ (l ∩ H).ncard ≤ d := fun A B hAB l hl
      H hH ↦ by
    rcases eq_or_ne d 0 with rfl | hd
    · have hbot := ProjectiveSpaceOn.flatsOfRank_eq_empty_of_gt A (r := 2) (by omega)
      change l ∈ A.flatsOfRank 2 at hl; rw [hbot] at hl; exact False.elim hl
    · by_contra hbad
      obtain ⟨T, hTlH, hTfin, hTcard⟩ := not_finite_and_ncard_le_iff_exists_subset.mp hbad
      rw [Set.subset_inter_iff] at hTlH
      have hTne : T.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      have hm := (ProjectiveSpaceOn.inGeneralLinearPosition_iff_subspaces.mp (hAB l hl)
        hTlH.1 hTfin hTne (d - 1) (by omega)).mp ⟨H, hH, hTlH.2⟩
      rw [hTcard] at hm; omega
  exact ⟨hhalf S₁ S₂ h.1, hhalf S₂ S₁ h.2⟩

/-- For `2 ≤ d` over any division ring `K`, askew affine spaces are line-orthogoval. -/
theorem AffineSpaceOn.IsAskew.isOrthogoval (hd : 2 ≤ d) {S₁ S₂ : AffineSpaceOn K d X}
    (h : S₁.IsAskew S₂) : S₁.IsOrthogoval S₂ := by
  intro l₁ hl₁ l₂ hl₂; by_contra hbad
  obtain ⟨T, hTl, hTfin, hTcard⟩ := not_finite_and_ncard_le_iff_exists_subset.mp hbad
  rw [Set.subset_inter_iff] at hTl
  have hTne : T.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hm := (h.1 l₁ hl₁ hTl.1 hTfin hTne 1 (by omega)).mp ⟨l₂, hl₂, hTl.2⟩
  rw [hTcard] at hm; omega

/-- For `2 ≤ d` over any division ring `K`, askew projective spaces are line-orthogoval. -/
theorem ProjectiveSpaceOn.IsAskew.isOrthogoval (hd : 2 ≤ d) {S₁ S₂ : ProjectiveSpaceOn K d X}
    (h : S₁.IsAskew S₂) : S₁.IsOrthogoval S₂ := by
  intro l₁ hl₁ l₂ hl₂; by_contra hbad
  obtain ⟨T, hTl, hTfin, hTcard⟩ := not_finite_and_ncard_le_iff_exists_subset.mp hbad
  rw [Set.subset_inter_iff] at hTl
  have hTne : T.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hm := (ProjectiveSpaceOn.inGeneralLinearPosition_iff_subspaces.mp (h.1 l₁ hl₁)
    hTl.1 hTfin hTne 1 (by omega)).mp ⟨l₂, hl₂, hTl.2⟩
  rw [hTcard] at hm; omega

/-- **Erratum 4 counterexample (affine equality `d = q = 3`)**: `AffineSpaceOn.std (ZMod 3) 3`
is hyperplane-orthogoval to itself yet not line-orthogoval to itself. -/
theorem not_isHyperplaneOrthogoval_imp_isOrthogoval_affine_eq :
    (AffineSpaceOn.std (ZMod 3) 3).IsHyperplaneOrthogoval (AffineSpaceOn.std (ZMod 3) 3) ∧
      ¬ (AffineSpaceOn.std (ZMod 3) 3).IsOrthogoval (AffineSpaceOn.std (ZMod 3) 3) :=
  ⟨AffineSpaceOn.isHyperplaneOrthogoval_of_natCard_le (by simp) _ _,
   (AffineSpaceOn.std (ZMod 3) 3).not_isOrthogoval_self (by omega) (by simp)⟩

/-- **Erratum 4 counterexample (distinct affine spaces at `d = q = 3`)**: there exist distinct
`S₁ ≠ S₂ : AffineSpaceOn (ZMod 3) 3 (Fin 3 → ZMod 3)` that are hyperplane-orthogoval yet not
line-orthogoval. -/
theorem exists_distinct_isHyperplaneOrthogoval_not_isOrthogoval_affine_eq :
    ∃ S₁ S₂ : AffineSpaceOn (ZMod 3) 3 (Fin 3 → ZMod 3),
      S₁ ≠ S₂ ∧ S₁.IsHyperplaneOrthogoval S₂ ∧ ¬ S₁.IsOrthogoval S₂ := by
  let S₁ := AffineSpaceOn.std (ZMod 3) 3
  let p₁ : Fin 3 → ZMod 3 := ![0, 1, 0]
  let p₂ : Fin 3 → ZMod 3 := ![0, 0, 1]
  let τ : Equiv.Perm (Fin 3 → ZMod 3) := Equiv.swap p₁ p₂
  let S₂ := τ • S₁
  have hl₀ : (AffineSubspace.mk' (0 : Fin 3 → ZMod 3) (ZMod 3 ∙ ![1, 0, 0]) :
      Set (Fin 3 → ZMod 3)) ∈ S₁.lines := by
    rw [AffineSpaceOn.lines_std, mem_stdAffineFlatsOfDim_iff]
    exact ⟨_, ⟨0, AffineSubspace.self_mem_mk' _ _⟩,
      by rw [AffineSubspace.direction_mk', finrank_span_singleton (by decide)], rfl⟩
  have hfix : ∀ x ∈ (AffineSubspace.mk' (0 : Fin 3 → ZMod 3) (ZMod 3 ∙ ![1, 0, 0]) :
      Set (Fin 3 → ZMod 3)), τ x = x := fun x hx ↦ by
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero,
      Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    refine Equiv.swap_apply_of_ne_of_ne (fun h ↦ ?_) (fun h ↦ ?_)
    · have h1 := congrFun h 1; simp [p₁] at h1
    · have h2 := congrFun h 2; simp [p₂] at h2
  have hl₀_mem_S₂ : (AffineSubspace.mk' (0 : Fin 3 → ZMod 3) (ZMod 3 ∙ ![1, 0, 0]) :
      Set (Fin 3 → ZMod 3)) ∈ S₂.lines := by
    rw [AffineSpaceOn.lines_smul]
    refine ⟨_, hl₀, ?_⟩
    ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (hfix y hy).symm ▸ hy, fun hx ↦ ⟨x, hx, hfix x hx⟩⟩
  have hnot_orth : ¬ S₁.IsOrthogoval S₂ := fun horth ↦ by
    have hle := (horth _ hl₀ _ hl₀_mem_S₂).2
    rw [Set.inter_self, AffineSpaceOn.ncard_of_mem_lines hl₀, Nat.card_zmod] at hle; omega
  have hl₁ : (AffineSubspace.mk' (0 : Fin 3 → ZMod 3) (ZMod 3 ∙ p₁) :
      Set (Fin 3 → ZMod 3)) ∈ S₁.lines := by
    rw [AffineSpaceOn.lines_std, mem_stdAffineFlatsOfDim_iff]
    exact ⟨_, ⟨0, AffineSubspace.self_mem_mk' _ _⟩,
      by rw [AffineSubspace.direction_mk', finrank_span_singleton (by decide)], rfl⟩
  have hne : S₁ ≠ S₂ := fun heq ↦ by
    have himg : τ '' (AffineSubspace.mk' (0 : Fin 3 → ZMod 3) (ZMod 3 ∙ p₁) :
        Set (Fin 3 → ZMod 3)) ∈ S₁.lines := by
      rw [heq, AffineSpaceOn.lines_smul]; exact ⟨_, hl₁, rfl⟩
    rw [AffineSpaceOn.lines_std, mem_stdAffineFlatsOfDim_iff] at himg
    obtain ⟨W, -, hWdim, hWeq⟩ := himg
    have h0W : (0 : Fin 3 → ZMod 3) ∈ W := by
      rw [← SetLike.mem_coe, hWeq]
      exact ⟨0, AffineSubspace.self_mem_mk' _ _,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)⟩
    have h2W : (2 : ZMod 3) • p₁ ∈ W := by
      rw [← SetLike.mem_coe, hWeq]
      refine ⟨(2 : ZMod 3) • p₁, ?_, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
      exact Submodule.smul_mem _ 2 (Submodule.mem_span_singleton_self p₁)
    have hp₂W : p₂ ∈ W := by
      rw [← SetLike.mem_coe, hWeq]
      refine ⟨p₁, ?_, Equiv.swap_apply_left p₁ p₂⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
      exact Submodule.mem_span_singleton_self p₁
    have hli : LinearIndependent (ZMod 3) ![(2 : ZMod 3) • p₁, p₂] := by
      rw [linearIndependent_fin2]
      refine ⟨by decide, fun a ha ↦ ?_⟩
      have h1 := congrFun ha 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
        Pi.smul_apply, smul_eq_mul, p₁, p₂, Matrix.cons_val_fin_one, mul_zero, mul_one] at h1
      exact absurd h1 (by decide)
    have hspan : Submodule.span (ZMod 3) (Set.range ![(2 : ZMod 3) • p₁, p₂]) ≤ W.direction :=
      Submodule.span_le.mpr <| by
        rintro _ ⟨i, rfl⟩; fin_cases i
        · simpa using AffineSubspace.vsub_mem_direction h2W h0W
        · simpa using AffineSubspace.vsub_mem_direction hp₂W h0W
    have hle := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli, Fintype.card_fin] at hle; omega
  exact ⟨S₁, S₂, hne, AffineSpaceOn.isHyperplaneOrthogoval_of_natCard_le (by simp) S₁ S₂, hnot_orth⟩

/-- **Erratum 4 counterexample (projective equality `d = q + 1 = 3`)**: `ProjectiveSpaceOn.std
(ZMod 2) 3` is hyperplane-orthogoval to itself yet not line-orthogoval to itself. -/
theorem not_isHyperplaneOrthogoval_imp_isOrthogoval_projective_eq :
    (ProjectiveSpaceOn.std (ZMod 2) 3).IsHyperplaneOrthogoval (ProjectiveSpaceOn.std (ZMod 2) 3) ∧
      ¬ (ProjectiveSpaceOn.std (ZMod 2) 3).IsOrthogoval (ProjectiveSpaceOn.std (ZMod 2) 3) :=
  ⟨ProjectiveSpaceOn.isHyperplaneOrthogoval_of_natCard_add_one_le (by simp) _ _,
   (ProjectiveSpaceOn.std (ZMod 2) 3).not_isOrthogoval_self (by omega)⟩

private lemma zmod2_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide

private lemma zmod2_mk_eq_mk_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    Projectivization.mk (ZMod 2) u hu = Projectivization.mk (ZMod 2) v hv ↔ u = v := by
  rw [Projectivization.mk_eq_mk_iff (ZMod 2)]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨1, by simp [h]⟩⟩
  have hc1 : (c : ZMod 2) = 1 := (zmod2_cases (c : ZMod 2)).resolve_left c.ne_zero
  have h' := hc.symm; rw [Units.smul_def, hc1, one_smul] at h'; exact h'

/-- **Erratum 4 counterexample (distinct projective spaces at `d = q + 1 = 3`)**: there exist
distinct `S₁ ≠ S₂ : ProjectiveSpaceOn (ZMod 2) 3 (ℙ (ZMod 2) (Fin 4 → ZMod 2))` that are
hyperplane-orthogoval yet not line-orthogoval. -/
theorem exists_distinct_isHyperplaneOrthogoval_not_isOrthogoval_projective_eq :
    ∃ S₁ S₂ : ProjectiveSpaceOn (ZMod 2) 3 (ℙ (ZMod 2) (Fin 4 → ZMod 2)),
      S₁ ≠ S₂ ∧ S₁.IsHyperplaneOrthogoval S₂ ∧ ¬ S₁.IsOrthogoval S₂ := by
  classical
  let S₁ := ProjectiveSpaceOn.std (ZMod 2) 3
  let v₀ : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
  let v₁ : Fin 4 → ZMod 2 := ![0, 1, 0, 0]
  let v₂ : Fin 4 → ZMod 2 := ![0, 0, 1, 0]
  let v₃ : Fin 4 → ZMod 2 := ![0, 0, 0, 1]
  let p₀ := Projectivization.mk (ZMod 2) v₀ (by decide)
  let p₁ := Projectivization.mk (ZMod 2) v₁ (by decide)
  let p₂ := Projectivization.mk (ZMod 2) v₂ (by decide)
  let p₃ := Projectivization.mk (ZMod 2) v₃ (by decide)
  let q₀ := Projectivization.mk (ZMod 2) (v₀ + v₂) (by decide)
  let τ : Equiv.Perm (ℙ (ZMod 2) (Fin 4 → ZMod 2)) := Equiv.swap p₂ p₃
  let S₂ := τ • S₁
  have hp₀p₁ : p₀ ≠ p₁ := by
    simp only [p₀, p₁, ne_eq, zmod2_mk_eq_mk_iff]; decide
  have hl₀ : (Projectivization.joinLine p₀ p₁ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ∈ S₁.lines := by
    rw [ProjectiveSpaceOn.lines_std, mem_stdProjectiveFlatsOfRank_iff]
    exact ⟨_, Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hp₀p₁, rfl⟩
  have hneq_l₀ : ∀ x ∈ Projectivization.joinLine p₀ p₁, x ≠ p₂ ∧ x ≠ p₃ := fun x hx ↦ by
    induction x using Projectivization.ind with | h w hw =>
    have hmem : w ∈ p₀.submodule ⊔ p₁.submodule := by
      simpa [Projectivization.submodule_joinLine] using
        (Projectivization.Subspace.mem_submodule_iff _ hw).mpr hx
    obtain ⟨w₀, hw₀, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp hmem
    rw [Projectivization.submodule_mk] at hw₀ hw₁
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw₀
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · exact absurd (by simp) hw
    all_goals
      exact ⟨by simp only [p₂, ne_eq, zmod2_mk_eq_mk_iff]; decide,
        by simp only [p₃, ne_eq, zmod2_mk_eq_mk_iff]; decide⟩
  have hfix : ∀ x ∈ (Projectivization.joinLine p₀ p₁ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))),
      τ x = x := fun x hx ↦ Equiv.swap_apply_of_ne_of_ne (hneq_l₀ x hx).1 (hneq_l₀ x hx).2
  have hl₀_mem_S₂ :
      (Projectivization.joinLine p₀ p₁ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ∈ S₂.lines := by
    rw [ProjectiveSpaceOn.lines_smul]
    refine ⟨_, hl₀, ?_⟩
    ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (hfix y hy).symm ▸ hy, fun hx ↦ ⟨x, hx, hfix x hx⟩⟩
  have hnot_orth : ¬ S₁.IsOrthogoval S₂ := fun horth ↦ by
    have hle := (horth _ hl₀ _ hl₀_mem_S₂).2
    rw [Set.inter_self, ProjectiveSpaceOn.ncard_of_mem_lines hl₀, Nat.card_zmod] at hle; omega
  have hp₀p₂ : p₀ ≠ p₂ := by simp only [p₀, p₂, ne_eq, zmod2_mk_eq_mk_iff]; decide
  have hl₁ : (Projectivization.joinLine p₀ p₂ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ∈ S₁.lines := by
    rw [ProjectiveSpaceOn.lines_std, mem_stdProjectiveFlatsOfRank_iff]
    exact ⟨_, Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hp₀p₂, rfl⟩
  have hne : S₁ ≠ S₂ := fun heq ↦ by
    have himg : τ '' (Projectivization.joinLine p₀ p₂ : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ∈
        S₁.lines := by rw [heq, ProjectiveSpaceOn.lines_smul]; exact ⟨_, hl₁, rfl⟩
    rw [ProjectiveSpaceOn.lines_std, mem_stdProjectiveFlatsOfRank_iff] at himg
    obtain ⟨W, hWdim, hWeq⟩ := himg
    have hmemW : ∀ x ∈ Projectivization.joinLine p₀ p₂, τ x ∈ W := fun x hx ↦ by
      rw [← SetLike.mem_coe, hWeq]; exact ⟨x, hx, rfl⟩
    have hp₀_fix : τ p₀ = p₀ := Equiv.swap_apply_of_ne_of_ne hp₀p₂
      (by simp only [p₀, p₃, ne_eq, zmod2_mk_eq_mk_iff]; decide)
    have hq₀_mem : q₀ ∈ Projectivization.joinLine p₀ p₂ :=
      (Projectivization.Subspace.mem_submodule_iff _ (by decide)).mp <| by
        rw [Projectivization.submodule_joinLine]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v₀))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₂))
    have hq₀_fix : τ q₀ = q₀ := Equiv.swap_apply_of_ne_of_ne
      (by simp only [q₀, p₂, ne_eq, zmod2_mk_eq_mk_iff]; decide)
      (by simp only [q₀, p₃, ne_eq, zmod2_mk_eq_mk_iff]; decide)
    have hv₀W : v₀ ∈ W.submodule := (Projectivization.Subspace.mem_submodule_iff W _).mpr
      (hp₀_fix ▸ hmemW p₀ (Projectivization.mem_joinLine_left p₀ p₂))
    have hv₃W : v₃ ∈ W.submodule := (Projectivization.Subspace.mem_submodule_iff W _).mpr
      (by simpa [τ] using hmemW p₂ (Projectivization.mem_joinLine_right p₀ p₂))
    have hv₀₂W : v₀ + v₂ ∈ W.submodule := (Projectivization.Subspace.mem_submodule_iff W _).mpr
      (hq₀_fix ▸ hmemW q₀ hq₀_mem)
    have hli : LinearIndependent (ZMod 2) ![v₀, v₃, v₀ + v₂] := by
      rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fin.sum_univ_three] at hg
      rcases zmod2_cases (g 0) with h0 | h0 <;> rcases zmod2_cases (g 1) with h1 | h1 <;>
        rcases zmod2_cases (g 2) with h2 | h2
      all_goals
        rw [h0, h1, h2] at hg
        fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact absurd hg (by decide)
    have hspan : Submodule.span (ZMod 2) (Set.range ![v₀, v₃, v₀ + v₂]) ≤ W.submodule :=
      Submodule.span_le.mpr <| by
        rintro _ ⟨i, rfl⟩; fin_cases i <;> [exact hv₀W; exact hv₃W; exact hv₀₂W]
    have hle := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli, Fintype.card_fin, hWdim] at hle; omega
  exact ⟨S₁, S₂, hne,
    ProjectiveSpaceOn.isHyperplaneOrthogoval_of_natCard_add_one_le (by simp) S₁ S₂, hnot_orth⟩

end AskewAndHyperplane

end Papers.arxiv_2403_12860

end
