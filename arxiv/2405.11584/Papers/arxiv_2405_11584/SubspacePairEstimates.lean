module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized q-Kneser graphs", arXiv:2405.11584 (v1), https://arxiv.org/abs/2405.11584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Ring

/-!
# Subspace-Pair Intersection Estimate

Formalizes Lemma 3.2 (`\label{numberofpairs}`) from Section 3 of Klaus Metsch, "On the treewidth of
generalized $q$-Kneser graphs" (`arXiv:2405.11584v1`), under standard Lean axioms:

For two $k$-dimensional subspaces $K_1, K_2$ of a vector space over $\mathbb{F}_q$ with
$\dim(K_1 \sqcap K_2) = s$ and any $t, i \in \mathbb{N}$, the number of pairs $(T_1, T_2)$ of
$t$-dimensional subspaces $T_1 \le K_1$ and $T_2 \le K_2$ satisfying $\dim(T_1 \sqcap T_2) = i$ is
at most $\binom{s}{i}_q \binom{k - i}{t - i}_q^2$ (`natCard_subspace_pairs_finrank_inf_eq_le`).

## Main declarations

* `Papers.«arxiv-2405.11584».natCard_subspace_pairs_finrank_inf_eq_le`: upper bound on pairs of
  $t$-subspaces inside two $k$-subspaces meeting in prescribed dimension.

## Source correspondence

* Section 3 (A lower bound for the treewidth):
  - Lemma 3.2 (`\label{numberofpairs}`): `natCard_subspace_pairs_finrank_inf_eq_le`.
-/

public section

namespace Papers.arxiv_2405_11584

private lemma natCard_subspace_pairs_finrank_inf_eq_le_of_finiteDimensional
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {K₁ K₂ : Submodule F V} {k s t i : ℕ}
    (hK₁ : Module.finrank F K₁ = k) (hK₂ : Module.finrank F K₂ = k)
    (hs : Module.finrank F ↥(K₁ ⊓ K₂) = s) :
    Nat.card {p : {T₁ : Submodule F V // T₁ ≤ K₁ ∧ Module.finrank F T₁ = t} ×
        {T₂ : Submodule F V // T₂ ≤ K₂ ∧ Module.finrank F T₂ = t} //
        Module.finrank F ↥(p.1.1 ⊓ p.2.1) = i} ≤
      qBinom (Nat.card F) s i * qBinom (Nat.card F) (k - i) (t - i) ^ 2 := by
  rcases lt_or_ge t i with hti | hit
  · have hempty :
        IsEmpty {p : {T₁ : Submodule F V // T₁ ≤ K₁ ∧ Module.finrank F T₁ = t} ×
          {T₂ : Submodule F V // T₂ ≤ K₂ ∧ Module.finrank F T₂ = t} //
          Module.finrank F ↥(p.1.1 ⊓ p.2.1) = i} := by
      refine ⟨fun p ↦ ?_⟩
      have hle := Submodule.finrank_mono (inf_le_left : p.1.1.1 ⊓ p.1.2.1 ≤ p.1.1.1)
      rw [p.2, p.1.1.2.2] at hle; omega
    rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
  · let Dom :=
      {p : {T₁ : Submodule F V // T₁ ≤ K₁ ∧ Module.finrank F T₁ = t} ×
        {T₂ : Submodule F V // T₂ ≤ K₂ ∧ Module.finrank F T₂ = t} //
        Module.finrank F ↥(p.1.1 ⊓ p.2.1) = i}
    let IType := {I : Submodule F V // I ≤ K₁ ⊓ K₂ ∧ Module.finrank F I = i}
    let PType (I : IType) :=
      {T₁ : Submodule F V // I.1 ≤ T₁ ∧ T₁ ≤ K₁ ∧ Module.finrank F T₁ = t} ×
      {T₂ : Submodule F V // I.1 ≤ T₂ ∧ T₂ ≤ K₂ ∧ Module.finrank F T₂ = t}
    let f : Dom → Σ I : IType, PType I :=
      fun p ↦
        ⟨⟨p.1.1.1 ⊓ p.1.2.1, inf_le_inf p.1.1.2.1 p.1.2.2.1, p.2⟩,
          ⟨p.1.1.1, inf_le_left, p.1.1.2⟩, ⟨p.1.2.1, inf_le_right, p.1.2.2⟩⟩
    have hf_inj : Function.Injective f := by
      intro p₁ p₂ hp
      have h1 : p₁.1.1.1 = p₂.1.1.1 := congr_arg (fun x : Σ I : IType, PType I ↦ x.2.1.1) hp
      have h2 : p₁.1.2.1 = p₂.1.2.1 := congr_arg (fun x : Σ I : IType, PType I ↦ x.2.2.1) hp
      exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    have hfinV : Finite V := Module.finite_of_finite F
    let _ : Finite (Submodule F V) := Finite.of_injective SetLike.coe SetLike.coe_injective
    cases nonempty_fintype Dom
    cases nonempty_fintype IType
    cases nonempty_fintype (Σ I : IType, PType I)
    have hcard_le : Nat.card Dom ≤ Nat.card (Σ I : IType, PType I) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective f hf_inj
    rw [Nat.card_sigma] at hcard_le
    have hfiber :
        ∀ I : IType, Nat.card (PType I) = qBinom (Nat.card F) (k - i) (t - i) ^ 2 := by
      intro I
      have hdim : t = Module.finrank F I.1 + (t - i) := by rw [I.2.2]; omega
      have hIK₁ : I.1 ≤ K₁ := I.2.1.trans inf_le_left
      have hIK₂ : I.1 ≤ K₂ := I.2.1.trans inf_le_right
      have e₁ :
          {T₁ : Submodule F V // I.1 ≤ T₁ ∧ T₁ ≤ K₁ ∧ Module.finrank F T₁ = t} ≃
            {T₁ : Submodule F V //
              I.1 ≤ T₁ ∧ T₁ ≤ K₁ ∧ Module.finrank F T₁ = Module.finrank F I.1 + (t - i)} :=
        Equiv.subtypeEquivRight fun _ ↦
          and_congr_right fun _ ↦ and_congr_right fun _ ↦ by conv_lhs => rw [hdim]
      have e₂ :
          {T₂ : Submodule F V // I.1 ≤ T₂ ∧ T₂ ≤ K₂ ∧ Module.finrank F T₂ = t} ≃
            {T₂ : Submodule F V //
              I.1 ≤ T₂ ∧ T₂ ≤ K₂ ∧ Module.finrank F T₂ = Module.finrank F I.1 + (t - i)} :=
        Equiv.subtypeEquivRight fun _ ↦
          and_congr_right fun _ ↦ and_congr_right fun _ ↦ by conv_lhs => rw [hdim]
      change Nat.card
        ({T₁ : Submodule F V // I.1 ≤ T₁ ∧ T₁ ≤ K₁ ∧ Module.finrank F T₁ = t} ×
          {T₂ : Submodule F V // I.1 ≤ T₂ ∧ T₂ ≤ K₂ ∧ Module.finrank F T₂ = t}) = _
      rw [Nat.card_prod, Nat.card_congr e₁, Nat.card_congr e₂,
        Submodule.natCard_le_and_le_and_finrank_eq hIK₁ (t - i),
        Submodule.natCard_le_and_le_and_finrank_eq hIK₂ (t - i), hK₁, hK₂, I.2.2, sq]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card] at hcard_le
    rw [Submodule.natCard_le_and_finrank_eq (K₁ ⊓ K₂) i, hs] at hcard_le; exact hcard_le

private lemma finrank_sup_span_singleton_of_finiteDimensional_left {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {B : Submodule F V} [FiniteDimensional F B]
    {v : V} (hv : v ∉ B) :
    Module.finrank F ↥(B ⊔ F ∙ v) = Module.finrank F B + 1 := by
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ B.zero_mem)
  have hspan : Module.finrank F ↥(F ∙ v) = 1 := finrank_span_singleton hv0
  have hinf : B ⊓ F ∙ v = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    rcases Submodule.mem_inf.mp hx with ⟨hxB, hxv⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxv
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hc] using B.smul_mem c⁻¹ hxB) hv
  have : FiniteDimensional F ↥(F ∙ v) := Module.Finite.span_singleton F v
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq B (F ∙ v)
  rw [hinf, finrank_bot, add_zero, hspan] at hsup; exact hsup

private lemma infinite_finrank_eq_of_not_finiteDimensional {F U : Type*} [Field F]
    [AddCommGroup U] [Module F U] (hU : ¬ FiniteDimensional F U) {m : ℕ} (hm : 0 < m) :
    Infinite {S : Submodule F U // Module.finrank F S = m} := by
  let b := Module.Basis.ofVectorSpace F U
  let ι := ↑(Module.Basis.ofVectorSpaceIndex F U)
  have : Infinite ι := not_finite_iff_infinite.mp fun _ ↦ hU (Module.Finite.of_basis b)
  let e : ℕ ↪ ι := Infinite.natEmbedding ι
  let idx (n : ℕ) : Fin m → ι := fun j ↦ if (j : ℕ) + 1 < m then e j else e (m - 1 + n)
  have hidx_inj (n : ℕ) : Function.Injective (idx n) := fun j₁ j₂ h ↦ by
    dsimp [idx] at h
    split_ifs at h with h₁ h₂ h₂
    · exact Fin.ext (by simpa using e.injective h)
    · have := e.injective h; omega
    · have := e.injective h; omega
    · exact Fin.ext (by omega)
  let g (n : ℕ) : Fin m → U := fun j ↦ b (idx n j)
  let S (n : ℕ) : {S : Submodule F U // Module.finrank F S = m} :=
    ⟨Submodule.span F (Set.range (g n)),
      (finrank_span_eq_card (b.linearIndependent.comp _ (hidx_inj n))).trans (Fintype.card_fin m)⟩
  refine Infinite.of_injective S fun n₁ n₂ hS ↦ by_contra fun hne ↦ ?_
  let last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hmem₁ : b (e (m - 1 + n₁)) ∈ (S n₁).1 :=
    Submodule.subset_span ⟨last, by dsimp [g, idx, last]; rw [ite_eq_right_iff.mpr (by omega)]⟩
  have hker : (S n₂).1 ≤ LinearMap.ker (b.coord (e (m - 1 + n₁))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    dsimp only [SetLike.mem_coe, g]
    rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Basis.coord_apply, b.repr_self]
    refine Finsupp.single_eq_of_ne ?_
    dsimp [idx]
    split_ifs with hj
    · exact fun h ↦ by have := e.injective h; omega
    · exact fun h ↦ hne (by have := e.injective h; omega)
  have hzero := LinearMap.mem_ker.mp (hker (hS ▸ hmem₁))
  rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same] at hzero
  exact one_ne_zero hzero

private lemma exists_nat_not_finiteDimensional_submodules {F U : Type*} [Field F]
    [AddCommGroup U] [Module F U] (hU : ¬ FiniteDimensional F U) :
    ∃ H : ℕ → Submodule F U, Function.Injective H ∧ ∀ n, ¬ FiniteDimensional F ↥(H n) := by
  let b := Module.Basis.ofVectorSpace F U
  let ι := ↑(Module.Basis.ofVectorSpaceIndex F U)
  have : Infinite ι := not_finite_iff_infinite.mp fun _ ↦ hU (Module.Finite.of_basis b)
  let e : ℕ ↪ ι := Infinite.natEmbedding ι
  let H (n : ℕ) : Submodule F U := LinearMap.ker (b.coord (e n))
  refine ⟨H, fun n₁ n₂ hH ↦ by_contra fun hne ↦ ?_, fun n hfin ↦ ?_⟩
  · have hmem₁ : b (e n₂) ∈ H n₁ := by
      dsimp only [H]
      rw [LinearMap.mem_ker, Module.Basis.coord_apply, b.repr_self]
      exact Finsupp.single_eq_of_ne (fun h ↦ hne (e.injective h))
    have hmem₂ : b (e n₂) ∈ H n₂ := hH ▸ hmem₁
    dsimp only [H] at hmem₂
    rw [LinearMap.mem_ker, Module.Basis.coord_apply, b.repr_self,
      Finsupp.single_eq_same] at hmem₂
    exact one_ne_zero hmem₂
  · have htop : H n ⊔ F ∙ b (e n) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [show x = (x - b.coord (e n) x • b (e n)) + b.coord (e n) x • b (e n) by abel]
      refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      dsimp only [H]
      simp [LinearMap.mem_ker, Module.Basis.coord_apply, b.repr_self]
    have : FiniteDimensional F ↥(H n) := hfin
    have : FiniteDimensional F ↥(F ∙ b (e n)) := Module.Finite.span_singleton F (b (e n))
    have : FiniteDimensional F ↥(⊤ : Submodule F U) := htop ▸ Submodule.finite_sup _ _
    exact hU (Module.Finite.equiv (Submodule.topEquiv (R := F) (M := U)))

private lemma natCard_subspace_pairs_of_finite_factors
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {K₁ K₂ : Submodule F V} {k s t i : ℕ}
    (hfd₁ : FiniteDimensional F K₁) (hfd₂ : FiniteDimensional F K₂)
    (hK₁ : Module.finrank F K₁ = k) (hK₂ : Module.finrank F K₂ = k)
    (hs : Module.finrank F ↥(K₁ ⊓ K₂) = s) :
    Nat.card {p : {T₁ : Submodule F V // T₁ ≤ K₁ ∧ Module.finrank F T₁ = t} ×
        {T₂ : Submodule F V // T₂ ≤ K₂ ∧ Module.finrank F T₂ = t} //
        Module.finrank F ↥(p.1.1 ⊓ p.2.1) = i} ≤
      qBinom (Nat.card F) s i * qBinom (Nat.card F) (k - i) (t - i) ^ 2 := by
  let W : Submodule F V := K₁ ⊔ K₂
  have : FiniteDimensional F ↥W := Submodule.finite_sup K₁ K₂
  let K₁' := K₁.comap W.subtype
  let K₂' := K₂.comap W.subtype
  have hK₁' : Module.finrank F ↥K₁' = k :=
    (Submodule.comapSubtypeEquivOfLe (le_sup_left : K₁ ≤ W)).finrank_eq.trans hK₁
  have hK₂' : Module.finrank F ↥K₂' = k :=
    (Submodule.comapSubtypeEquivOfLe (le_sup_right : K₂ ≤ W)).finrank_eq.trans hK₂
  have hs' : Module.finrank F ↥(K₁' ⊓ K₂') = s := by
    rw [show K₁' ⊓ K₂' = (K₁ ⊓ K₂).comap W.subtype from (Submodule.comap_inf K₁ K₂ W.subtype).symm]
    exact (Submodule.comapSubtypeEquivOfLe
      (inf_le_left.trans (le_sup_left : K₁ ≤ W))).finrank_eq.trans hs
  let Dom :=
    {p : {T₁ : Submodule F V // T₁ ≤ K₁ ∧ Module.finrank F T₁ = t} ×
      {T₂ : Submodule F V // T₂ ≤ K₂ ∧ Module.finrank F T₂ = t} //
      Module.finrank F ↥(p.1.1 ⊓ p.2.1) = i}
  let Dom' :=
    {p : {T₁ : Submodule F ↥W // T₁ ≤ K₁' ∧ Module.finrank F T₁ = t} ×
      {T₂ : Submodule F ↥W // T₂ ≤ K₂' ∧ Module.finrank F T₂ = t} //
      Module.finrank F ↥(p.1.1 ⊓ p.2.1) = i}
  have e : Dom ≃ Dom' :=
    { toFun := fun p ↦
        ⟨(⟨p.1.1.1.comap W.subtype, Submodule.comap_mono p.1.1.2.1,
            (Submodule.comapSubtypeEquivOfLe
              (p.1.1.2.1.trans (le_sup_left : K₁ ≤ W))).finrank_eq.trans p.1.1.2.2⟩,
          ⟨p.1.2.1.comap W.subtype, Submodule.comap_mono p.1.2.2.1,
            (Submodule.comapSubtypeEquivOfLe
              (p.1.2.2.1.trans (le_sup_right : K₂ ≤ W))).finrank_eq.trans p.1.2.2.2⟩), by
          rw [← Submodule.comap_inf]
          exact (Submodule.comapSubtypeEquivOfLe
            (inf_le_left.trans (p.1.1.2.1.trans (le_sup_left : K₁ ≤ W)))).finrank_eq.trans p.2⟩
      invFun := fun q ↦
        ⟨(⟨q.1.1.1.map W.subtype,
            (Submodule.map_mono q.1.1.2.1).trans
              ((Submodule.map_comap_subtype W K₁).le.trans inf_le_right),
            (Submodule.finrank_map_subtype_eq W q.1.1.1).trans q.1.1.2.2⟩,
          ⟨q.1.2.1.map W.subtype,
            (Submodule.map_mono q.1.2.2.1).trans
              ((Submodule.map_comap_subtype W K₂).le.trans inf_le_right),
            (Submodule.finrank_map_subtype_eq W q.1.2.1).trans q.1.2.2.2⟩), by
          rw [← Submodule.map_inf W.subtype W.injective_subtype]
          exact (Submodule.finrank_map_subtype_eq W (q.1.1.1 ⊓ q.1.2.1)).trans q.2⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext
        (Subtype.ext ((Submodule.map_comap_subtype W p.1.1.1).trans
          (inf_eq_right.mpr (p.1.1.2.1.trans le_sup_left))))
        (Subtype.ext ((Submodule.map_comap_subtype W p.1.2.1).trans
          (inf_eq_right.mpr (p.1.2.2.1.trans le_sup_right)))))
      right_inv := fun q ↦ Subtype.ext (Prod.ext
        (Subtype.ext (Submodule.comap_map_eq_of_injective W.injective_subtype q.1.1.1))
        (Subtype.ext (Submodule.comap_map_eq_of_injective W.injective_subtype q.1.2.1))) }
  change Nat.card Dom ≤ _
  rw [Nat.card_congr e]
  exact natCard_subspace_pairs_finrank_inf_eq_le_of_finiteDimensional hK₁' hK₂' hs'

private lemma infinite_pairs_of_finrank_zero_zero
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {K₁ K₂ : Submodule F V} (hnot : ¬ FiniteDimensional F K₁ ∨ ¬ FiniteDimensional F K₂) :
    Infinite {p : {T₁ : Submodule F V // T₁ ≤ K₁ ∧ Module.finrank F T₁ = 0} ×
      {T₂ : Submodule F V // T₂ ≤ K₂ ∧ Module.finrank F T₂ = 0} //
      Module.finrank F ↥(p.1.1 ⊓ p.2.1) = 0} := by
  rcases hnot with h1 | h2
  · obtain ⟨H, hH_inj, hH_inf⟩ := exists_nat_not_finiteDimensional_submodules h1
    refine Infinite.of_injective
      (fun n ↦ ⟨(⟨(H n).map K₁.subtype, Submodule.map_subtype_le K₁ (H n),
        Module.finrank_of_infinite_dimensional fun _ ↦ hH_inf n (Module.Finite.equiv
          (Submodule.equivMapOfInjective K₁.subtype K₁.injective_subtype (H n)).symm)⟩,
        ⟨⊥, bot_le, finrank_bot F V⟩), by simp⟩)
      fun n₁ n₂ h ↦ hH_inj (by
        have hmap : (H n₁).map K₁.subtype = (H n₂).map K₁.subtype :=
          congr_arg (fun x ↦ x.1.1.1) h
        simpa only [Submodule.comap_map_eq_of_injective K₁.injective_subtype] using
          congr_arg (Submodule.comap K₁.subtype) hmap)
  · obtain ⟨H, hH_inj, hH_inf⟩ := exists_nat_not_finiteDimensional_submodules h2
    refine Infinite.of_injective
      (fun n ↦ ⟨(⟨⊥, bot_le, finrank_bot F V⟩,
        ⟨(H n).map K₂.subtype, Submodule.map_subtype_le K₂ (H n),
        Module.finrank_of_infinite_dimensional fun _ ↦ hH_inf n (Module.Finite.equiv
          (Submodule.equivMapOfInjective K₂.subtype K₂.injective_subtype (H n)).symm)⟩), by simp⟩)
      fun n₁ n₂ h ↦ hH_inj (by
        have hmap : (H n₁).map K₂.subtype = (H n₂).map K₂.subtype :=
          congr_arg (fun x ↦ x.1.2.1) h
        simpa only [Submodule.comap_map_eq_of_injective K₂.injective_subtype] using
          congr_arg (Submodule.comap K₂.subtype) hmap)

private lemma infinite_pairs_of_finrank_zero_pos
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {K₁ K₂ : Submodule F V} {i : ℕ} (hi0 : 0 < i)
    (p : {p : {T₁ : Submodule F V // T₁ ≤ K₁ ∧ Module.finrank F T₁ = 0} ×
      {T₂ : Submodule F V // T₂ ≤ K₂ ∧ Module.finrank F T₂ = 0} //
      Module.finrank F ↥(p.1.1 ⊓ p.2.1) = i}) :
    Infinite {p : {T₁ : Submodule F V // T₁ ≤ K₁ ∧ Module.finrank F T₁ = 0} ×
      {T₂ : Submodule F V // T₂ ≤ K₂ ∧ Module.finrank F T₂ = 0} //
      Module.finrank F ↥(p.1.1 ⊓ p.2.1) = i} := by
  have hT₁_inf : ¬ FiniteDimensional F ↥p.1.1.1 := fun hfin ↦ by
    have : FiniteDimensional F ↥p.1.1.1 := hfin
    have hle := Submodule.finrank_mono (inf_le_left : p.1.1.1 ⊓ p.1.2.1 ≤ p.1.1.1)
    rw [p.2, p.1.1.2.2] at hle
    omega
  let I : Submodule F ↥p.1.1.1 := (p.1.1.1 ⊓ p.1.2.1).comap p.1.1.1.subtype
  have : FiniteDimensional F ↥(p.1.1.1 ⊓ p.1.2.1) := Module.finite_of_finrank_pos (p.2.symm ▸ hi0)
  have : FiniteDimensional F ↥I :=
    Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe inf_le_left).symm
  obtain ⟨C, hIC⟩ := Submodule.exists_isCompl I
  have hC_inf : ¬ FiniteDimensional F ↥C := fun hfin ↦ by
    have : FiniteDimensional F ↥C := hfin
    have : FiniteDimensional F ↥(⊤ : Submodule F ↥p.1.1.1) :=
      hIC.sup_eq_top ▸ Submodule.finite_sup I C
    exact hT₁_inf (Module.Finite.equiv (Submodule.topEquiv (R := F) (M := ↥p.1.1.1)))
  obtain ⟨H, hH_inj, hH_inf⟩ := exists_nat_not_finiteDimensional_submodules hC_inf
  let J (n : ℕ) := I ⊔ (H n).map C.subtype
  let T₁ (n : ℕ) : Submodule F V := (J n).map p.1.1.1.subtype
  have hT₁_inf' (n : ℕ) : ¬ FiniteDimensional F ↥(T₁ n) := fun hfin ↦ by
    have : FiniteDimensional F ↥(T₁ n) := hfin
    have : FiniteDimensional F ↥(J n) := Module.Finite.equiv
      (Submodule.equivMapOfInjective p.1.1.1.subtype p.1.1.1.injective_subtype (J n)).symm
    have : FiniteDimensional F ↥((H n).map C.subtype) := Module.Finite.equiv
      (Submodule.comapSubtypeEquivOfLe (le_sup_right : (H n).map C.subtype ≤ J n))
    exact hH_inf n (Module.Finite.equiv
      (Submodule.equivMapOfInjective C.subtype C.injective_subtype (H n)).symm)
  have hT₁_inf_eq (n : ℕ) : T₁ n ⊓ p.1.2.1 = p.1.1.1 ⊓ p.1.2.1 :=
    le_antisymm (inf_le_inf_right p.1.2.1 (Submodule.map_subtype_le p.1.1.1 _)) (le_inf
      ((by rw [Submodule.map_comap_subtype, inf_eq_right.mpr inf_le_left] :
        p.1.1.1 ⊓ p.1.2.1 = I.map p.1.1.1.subtype) ▸ Submodule.map_mono le_sup_left) inf_le_right)
  have hT₁_inj : Function.Injective T₁ := fun n₁ n₂ h ↦ hH_inj (by
    have heq_sub : J n₁ = J n₂ := by
      simpa only [T₁, Submodule.comap_map_eq_of_injective p.1.1.1.injective_subtype] using
        congr_arg (Submodule.comap p.1.1.1.subtype) h
    have hmod (m : ℕ) : J m ⊓ C = (H m).map C.subtype := by
      refine le_antisymm ?_ (le_inf le_sup_right (Submodule.map_subtype_le C (H m)))
      intro x ⟨hxsup, hxC⟩
      rcases Submodule.mem_sup.mp hxsup with ⟨y, hyI, z, hzH, rfl⟩
      have hyC : y ∈ C := by
        have hsub := C.sub_mem hxC (Submodule.map_subtype_le C (H m) hzH)
        rwa [add_sub_cancel_right] at hsub
      have hy0 : y = 0 := by
        rw [← Submodule.mem_bot (R := F), ← hIC.inf_eq_bot]; exact ⟨hyI, hyC⟩
      rw [hy0, zero_add]; exact hzH
    have hinfC := congr_arg (· ⊓ C) heq_sub
    rw [hmod n₁, hmod n₂] at hinfC
    simpa only [Submodule.comap_map_eq_of_injective C.injective_subtype] using
      congr_arg (Submodule.comap C.subtype) hinfC)
  exact Infinite.of_injective (fun n ↦ ⟨(⟨T₁ n, (Submodule.map_subtype_le p.1.1.1 _).trans
      p.1.1.2.1, Module.finrank_of_infinite_dimensional (hT₁_inf' n)⟩, p.1.2), by
      rw [hT₁_inf_eq n]; exact p.2⟩) fun n₁ n₂ h ↦ hT₁_inj (congr_arg (fun x ↦ x.1.1.1) h)

private lemma natCard_subspace_pairs_of_finrank_eq
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {K₁ K₂ : Submodule F V} {k s t : ℕ} (ht0 : 0 < t)
    (hs : Module.finrank F ↥(K₁ ⊓ K₂) = s) :
    Nat.card {p : {T₁ : Submodule F V // T₁ ≤ K₁ ∧ Module.finrank F T₁ = t} ×
        {T₂ : Submodule F V // T₂ ≤ K₂ ∧ Module.finrank F T₂ = t} //
        Module.finrank F ↥(p.1.1 ⊓ p.2.1) = t} ≤
      qBinom (Nat.card F) s t * qBinom (Nat.card F) (k - t) (t - t) ^ 2 := by
  let M := K₁ ⊓ K₂
  let IType := {I : Submodule F V // I ≤ M ∧ Module.finrank F I = t}
  let Dom := {p : {T₁ : Submodule F V // T₁ ≤ K₁ ∧ Module.finrank F T₁ = t} ×
    {T₂ : Submodule F V // T₂ ≤ K₂ ∧ Module.finrank F T₂ = t} //
    Module.finrank F ↥(p.1.1 ⊓ p.2.1) = t}
  have eq_of_dom (p : Dom) : p.1.1.1 ⊓ p.1.2.1 = p.1.1.1 ∧ p.1.1.1 ⊓ p.1.2.1 = p.1.2.1 := by
    have : FiniteDimensional F ↥p.1.1.1 := Module.finite_of_finrank_pos (p.1.1.2.2.symm ▸ ht0)
    have : FiniteDimensional F ↥p.1.2.1 := Module.finite_of_finrank_pos (p.1.2.2.2.symm ▸ ht0)
    exact ⟨Submodule.eq_of_le_of_finrank_eq inf_le_left (p.2.trans p.1.1.2.2.symm),
      Submodule.eq_of_le_of_finrank_eq inf_le_right (p.2.trans p.1.2.2.2.symm)⟩
  have e : Dom ≃ IType :=
    { toFun := fun p ↦ ⟨p.1.1.1, le_inf p.1.1.2.1
        ((eq_of_dom p).1.symm.trans (eq_of_dom p).2 ▸ p.1.2.2.1), p.1.1.2.2⟩
      invFun := fun I ↦ ⟨(⟨I.1, I.2.1.trans inf_le_left, I.2.2⟩,
        ⟨I.1, I.2.1.trans inf_le_right, I.2.2⟩), by rw [inf_idem]; exact I.2.2⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl
        (Subtype.ext ((eq_of_dom p).1.symm.trans (eq_of_dom p).2)))
      right_inv := fun _ ↦ rfl }
  change Nat.card Dom ≤ _
  by_cases hM_fd : FiniteDimensional F ↥M
  · have : FiniteDimensional F ↥M := hM_fd
    let IType' := {I' : Submodule F ↥M // Module.finrank F I' = t}
    have e' : IType ≃ IType' :=
      { toFun := fun I ↦ ⟨I.1.comap M.subtype,
          (Submodule.comapSubtypeEquivOfLe I.2.1).finrank_eq.trans I.2.2⟩
        invFun := fun I' ↦ ⟨I'.1.map M.subtype, Submodule.map_subtype_le M I'.1,
          (Submodule.finrank_map_subtype_eq M I'.1).trans I'.2⟩
        left_inv := fun I ↦ Subtype.ext
          ((Submodule.map_comap_subtype M I.1).trans (inf_eq_right.mpr I.2.1))
        right_inv := fun I' ↦ Subtype.ext
          (Submodule.comap_map_eq_of_injective M.injective_subtype I'.1) }
    rw [Nat.card_congr e, Nat.card_congr e', Submodule.natCard_finrank_eq, hs,
      Nat.sub_self, qBinom_zero_right, one_pow, mul_one]
  · have : Infinite {S : Submodule F ↥M // Module.finrank F S = t} :=
      infinite_finrank_eq_of_not_finiteDimensional hM_fd ht0
    let f : {S : Submodule F ↥M // Module.finrank F S = t} → Dom := fun S ↦ e.symm
      ⟨S.1.map M.subtype, Submodule.map_subtype_le M S.1,
        (Submodule.finrank_map_subtype_eq M S.1).trans S.2⟩
    have : Infinite Dom := Infinite.of_injective f fun S₁ S₂ h ↦ Subtype.ext (by
      have h1 := congr_arg (fun x : IType ↦ x.1) (e.symm.injective h)
      simpa only [Submodule.comap_map_eq_of_injective M.injective_subtype] using
        congr_arg (Submodule.comap M.subtype) h1)
    rw [Nat.card_eq_zero_of_infinite]; exact Nat.zero_le _

private lemma infinite_pairs_of_finrank_lt
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {K₁ K₂ : Submodule F V} {t i : ℕ}
    (hkK₁ : Module.finrank F K₁ = 0) (ht0 : 0 < t) (hit : i < t)
    (p : {p : {T₁ : Submodule F V // T₁ ≤ K₁ ∧ Module.finrank F T₁ = t} ×
      {T₂ : Submodule F V // T₂ ≤ K₂ ∧ Module.finrank F T₂ = t} //
      Module.finrank F ↥(p.1.1 ⊓ p.2.1) = i}) :
    Infinite {p : {T₁ : Submodule F V // T₁ ≤ K₁ ∧ Module.finrank F T₁ = t} ×
      {T₂ : Submodule F V // T₂ ≤ K₂ ∧ Module.finrank F T₂ = t} //
      Module.finrank F ↥(p.1.1 ⊓ p.2.1) = i} := by
  have : FiniteDimensional F ↥p.1.1.1 := Module.finite_of_finrank_pos (p.1.1.2.2.symm ▸ ht0)
  have : FiniteDimensional F ↥p.1.2.1 := Module.finite_of_finrank_pos (p.1.2.2.2.symm ▸ ht0)
  have hK₁_inf : ¬ FiniteDimensional F ↥K₁ := fun hfin ↦ by
    have : FiniteDimensional F ↥K₁ := hfin
    have hle := Submodule.finrank_mono p.1.1.2.1; rw [p.1.1.2.2, hkK₁] at hle; omega
  let I₀ : Submodule F ↥p.1.1.1 := (p.1.1.1 ⊓ p.1.2.1).comap p.1.1.1.subtype
  have hI₀_dim : Module.finrank F ↥I₀ = i :=
    (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq.trans p.2
  obtain ⟨Q, hIQ⟩ := Submodule.exists_isCompl I₀
  have hQ_dim : Module.finrank F ↥Q = t - i := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq I₀ Q
    rw [hIQ.sup_eq_top, hIQ.inf_eq_bot, finrank_bot, add_zero, hI₀_dim, finrank_top,
      p.1.1.2.2] at hsup; omega
  obtain ⟨Q₀, hQ₀Q, hQ₀_dim⟩ :=
    Submodule.exists_le_and_finrank_eq Q (by omega : t - 1 - i ≤ Module.finrank F ↥Q)
  let B₀ : Submodule F ↥p.1.1.1 := I₀ ⊔ Q₀
  have hB₀_dim : Module.finrank F ↥B₀ = t - 1 := by
    have hbot : I₀ ⊓ Q₀ = ⊥ := eq_bot_iff.mpr (hIQ.inf_eq_bot ▸ inf_le_inf_left I₀ hQ₀Q)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq I₀ Q₀
    rw [hbot, finrank_bot, add_zero, hI₀_dim, hQ₀_dim] at hsup
    exact hsup.trans (Nat.add_sub_of_le (Nat.le_sub_one_of_lt hit))
  let B : Submodule F V := B₀.map p.1.1.1.subtype
  have hBT₁ : B ≤ p.1.1.1 := Submodule.map_subtype_le p.1.1.1 B₀
  have hInfB : p.1.1.1 ⊓ p.1.2.1 ≤ B :=
    (by rw [Submodule.map_comap_subtype, inf_eq_right.mpr inf_le_left] :
      p.1.1.1 ⊓ p.1.2.1 = I₀.map p.1.1.1.subtype) ▸ Submodule.map_mono le_sup_left
  have hB_dim : Module.finrank F ↥B = t - 1 :=
    (Submodule.finrank_map_subtype_eq p.1.1.1 B₀).trans hB₀_dim
  have : FiniteDimensional F ↥B :=
    Module.Finite.equiv (Submodule.equivMapOfInjective p.1.1.1.subtype p.1.1.1.injective_subtype B₀)
  have : FiniteDimensional F ↥(K₁ ⊓ p.1.2.1) :=
    Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe (inf_le_right : K₁ ⊓ p.1.2.1 ≤ p.1.2.1))
  have : FiniteDimensional F ↥(B ⊔ (K₁ ⊓ p.1.2.1)) := Submodule.finite_sup _ _
  let P : Submodule F ↥K₁ := (B ⊔ (K₁ ⊓ p.1.2.1)).comap K₁.subtype
  have : FiniteDimensional F ↥P := Module.Finite.equiv
    (Submodule.comapSubtypeEquivOfLe (sup_le (hBT₁.trans p.1.1.2.1) inf_le_left)).symm
  obtain ⟨C, hPC⟩ := Submodule.exists_isCompl P
  have hC_inf : ¬ FiniteDimensional F ↥C := fun hfin ↦ by
    have : FiniteDimensional F ↥C := hfin
    have : FiniteDimensional F ↥(⊤ : Submodule F ↥K₁) := hPC.sup_eq_top ▸ Submodule.finite_sup P C
    exact hK₁_inf (Module.Finite.equiv (Submodule.topEquiv (R := F) (M := ↥K₁)))
  let b := Module.Basis.ofVectorSpace F ↥C
  let ι := ↑(Module.Basis.ofVectorSpaceIndex F ↥C)
  have : Infinite ι := not_finite_iff_infinite.mp fun _ ↦ hC_inf (Module.Finite.of_basis b)
  let v (a : ι) : V := K₁.subtype (C.subtype (b a))
  have hv_notMem (a : ι) : v a ∉ B ⊔ (K₁ ⊓ p.1.2.1) := fun hva ↦ b.ne_zero a
    (Subtype.ext ((Submodule.mem_bot F).mp (hPC.inf_eq_bot ▸ ⟨hva, (b a).2⟩)))
  let T₁ (a : ι) : Submodule F V := B ⊔ F ∙ v a
  have hT₁K₁ (a : ι) : T₁ a ≤ K₁ := sup_le (hBT₁.trans p.1.1.2.1)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (C.subtype (b a)).2))
  have hT₁_dim (a : ι) : Module.finrank F ↥(T₁ a) = t := by
    rw [show T₁ a = B ⊔ F ∙ v a from rfl, finrank_sup_span_singleton_of_finiteDimensional_left
      (fun h ↦ hv_notMem a (Submodule.mem_sup_left h)), hB_dim]; omega
  have hT₁_inf (a : ι) : T₁ a ⊓ p.1.2.1 = p.1.1.1 ⊓ p.1.2.1 := by
    have h1 : T₁ a ⊓ p.1.2.1 = T₁ a ⊓ (K₁ ⊓ p.1.2.1) :=
      le_antisymm (fun x hx ↦ ⟨hx.1, hT₁K₁ a hx.1, hx.2⟩) (inf_le_inf_left _ inf_le_right)
    rw [h1, show T₁ a = B ⊔ F ∙ v a from rfl,
      Submodule.sup_span_singleton_inf_eq_of_notMem_sup (hv_notMem a)]
    exact le_antisymm (fun x hx ↦ ⟨hBT₁ hx.1, hx.2.2⟩)
      (le_inf hInfB (le_inf (inf_le_left.trans p.1.1.2.1) inf_le_right))
  have hT₁_inj : Function.Injective T₁ := fun a₁ a₂ h ↦ by
    have hva₁ : v a₁ ∈ T₁ a₂ :=
      h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self (v a₁))
    rcases Submodule.mem_sup.mp hva₁ with ⟨y, hyB, z, hz, hyz⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hsubB : v a₁ - c • v a₂ ∈ B := (show v a₁ - c • v a₂ = y by rw [← hyz]; abel) ▸ hyB
    have h0 : b a₁ - c • b a₂ = 0 := Subtype.ext ((Submodule.mem_bot F).mp
      (hPC.inf_eq_bot ▸ ⟨Submodule.mem_sup_left hsubB, (b a₁ - c • b a₂).2⟩))
    by_contra hne
    have hcoord := congr_arg (b.coord a₁) h0
    simp only [map_zero, map_sub, map_smul, Module.Basis.coord_apply, b.repr_self,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, smul_zero, sub_zero] at hcoord
    exact one_ne_zero hcoord
  exact Infinite.of_injective
    (fun a ↦ ⟨(⟨T₁ a, hT₁K₁ a, hT₁_dim a⟩, p.1.2), by rw [hT₁_inf a]; exact p.2⟩)
    fun a₁ a₂ h ↦ hT₁_inj (congr_arg (fun x ↦ x.1.1.1) h)

/-- Upper bound on the number of pairs $(T_1, T_2)$ of $t$-dimensional subspaces with
$T_1 \le K_1$, $T_2 \le K_2$, and $\dim_F(T_1 \sqcap T_2) = i$ when $\dim_F K_1 = \dim_F K_2 = k$
and $\dim_F(K_1 \sqcap K_2) = s$: at most $\binom{s}{i}_q \binom{k - i}{t - i}_q^2$. -/
theorem natCard_subspace_pairs_finrank_inf_eq_le
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    {K₁ K₂ : Submodule F V} {k s t i : ℕ}
    (hK₁ : Module.finrank F K₁ = k) (hK₂ : Module.finrank F K₂ = k)
    (hs : Module.finrank F ↥(K₁ ⊓ K₂) = s) :
    Nat.card {p : {T₁ : Submodule F V // T₁ ≤ K₁ ∧ Module.finrank F T₁ = t} ×
        {T₂ : Submodule F V // T₂ ≤ K₂ ∧ Module.finrank F T₂ = t} //
        Module.finrank F ↥(p.1.1 ⊓ p.2.1) = i} ≤
      qBinom (Nat.card F) s i * qBinom (Nat.card F) (k - i) (t - i) ^ 2 := by
  let Dom :=
    {p : {T₁ : Submodule F V // T₁ ≤ K₁ ∧ Module.finrank F T₁ = t} ×
      {T₂ : Submodule F V // T₂ ≤ K₂ ∧ Module.finrank F T₂ = t} //
      Module.finrank F ↥(p.1.1 ⊓ p.2.1) = i}
  change Nat.card Dom ≤ _
  by_cases hfd : FiniteDimensional F K₁ ∧ FiniteDimensional F K₂
  · exact natCard_subspace_pairs_of_finite_factors hfd.1 hfd.2 hK₁ hK₂ hs
  · have hnot : ¬ FiniteDimensional F K₁ ∨ ¬ FiniteDimensional F K₂ := not_and_or.mp hfd
    have hk0 : k = 0 := by
      rcases hnot with h1 | h2
      · exact hK₁.symm.trans (Module.finrank_of_infinite_dimensional h1)
      · exact hK₂.symm.trans (Module.finrank_of_infinite_dimensional h2)
    have hkK₁ : Module.finrank F K₁ = 0 := hK₁.trans hk0
    rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht0
    · rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
      · have : Infinite Dom := infinite_pairs_of_finrank_zero_zero hnot
        rw [Nat.card_eq_zero_of_infinite]; exact Nat.zero_le _
      · rcases isEmpty_or_nonempty Dom with hemp | ⟨⟨p⟩⟩
        · rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
        · have : Infinite Dom := infinite_pairs_of_finrank_zero_pos hi0 p
          rw [Nat.card_eq_zero_of_infinite]; exact Nat.zero_le _
    · rcases lt_trichotomy t i with hti | rfl | hit
      · have hemp : IsEmpty Dom := ⟨fun p ↦ by
          have : FiniteDimensional F ↥p.1.1.1 :=
            Module.finite_of_finrank_pos (p.1.1.2.2.symm ▸ ht0)
          have hle := Submodule.finrank_mono (inf_le_left : p.1.1.1 ⊓ p.1.2.1 ≤ p.1.1.1)
          rw [p.2, p.1.1.2.2] at hle; omega⟩
        rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
      · exact natCard_subspace_pairs_of_finrank_eq ht0 hs
      · rcases isEmpty_or_nonempty Dom with hemp | ⟨⟨p⟩⟩
        · rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
        · have : Infinite Dom := infinite_pairs_of_finrank_lt hkK₁ ht0 hit p
          rw [Nat.card_eq_zero_of_infinite]; exact Nat.zero_le _

end Papers.arxiv_2405_11584
