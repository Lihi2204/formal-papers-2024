module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Anderson, W. Riley Casper, Sam
   Fleyshman, Matt Rathbun, "Disconnected Cliques in Derangement Graphs", arXiv:2407.14155v1,
   https://arxiv.org/abs/2407.14155v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14155.SpectralModular
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FinCases

/-!
# Maximal Cliques in $X_3$ and $X_4$, and MOLS of Order 4

Formalization of Sections 3.1 and 3.2 of *Disconnected Cliques in Derangement Graphs*
(`arXiv:2407.14155`).

## Main declarations

* $X_3$ (`s6proof.tex:561-575`, `\label{cor:X3}`): `cor_X3_nonClique`, `cor_X3`,
  `sum_mod3_eq_zero_of_one_mem_fin3`, `exists_cor_X3_witness`.
* $X_4$ modular obstructions (`s6proof.tex:590-623`, `\label{cor:X4}`, `\eqref{eqn:wtR}`,
  `\eqref{eqn:R}`): `cor_X4_nonClique`, `cor_X4`, `card_inter_even_of_mod2_dep_fin4`,
  `mod2_dep_pair_structure_fin4`, `not_isFin4FourCycle_of_mod2_quad_fin4`,
  `not_isFin4FourCycle_of_mod2_pair_fin4`, `isFin4DoubleTransposition_of_mod2_dep_fin4`.
* $X_4$ classification and MOLS (`s6proof.tex:625-627`): `kleinFourClique`,
  `isMaximalClique_kleinFourClique`, `eq_kleinFour_of_areDisconnected_fin4`,
  `eq_image_mul_right_of_areDisconnected_fin4`, `eq_image_inv_mul_of_areDisconnected_fin4`,
  `exists_three_mutually_disconnected_fin4`, `exists_three_mols_fin4`, `card_le_three_mols_fin4`.
-/

public section

namespace Papers.arxiv_2407_14155

open Equiv SimpleGraph

section Section3_1_X3

private lemma sum_clique_indicators_eq_one {N : ℕ} (hN : 2 ≤ N) {F : Type*} [Ring F]
    {C C' : Finset (Equiv.Perm (Fin N))} (hC : IsMaximalClique (derangementGraph N) C)
    (hdisc : AreDisconnected (derangementGraph N) C C') :
    (fun σ : ↥(C ∪ C') ↦ if σ.1 ∈ C then (1 : F) else 0) +
      (fun σ : ↥(C ∪ C') ↦ if σ.1 ∈ C' then (1 : F) else 0) = fun _ ↦ 1 := by
  have hdisj := disjoint_of_areDisconnected_of_isMaximalClique hN hC hdisc
  ext σ; rcases Finset.mem_union.mp σ.2 with hσ | hσ
  · simp [hσ, Finset.disjoint_left.mp hdisj hσ]
  · simp [hσ, Finset.disjoint_right.mp hdisj hσ]

private lemma not_const_of_disjoint_clique_span {N : ℕ} (hN : 2 ≤ N) {F : Type*} [Field F]
    {C C' : Finset (Equiv.Perm (Fin N))} (hC : IsMaximalClique (derangementGraph N) C)
    (hdisc : AreDisconnected (derangementGraph N) C C') {g : ↥(C ∪ C') → F}
    (hgmem : g ∈ Submodule.span F
      {fun σ ↦ if σ.1 ∈ C then (1 : F) else 0,
       fun σ ↦ if σ.1 ∈ C' then (1 : F) else 0} → False) :
    ∃ σ₁ σ₂ : ↥(C ∪ C'), g σ₁ ≠ g σ₂ := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp (by rw [card_eq_of_isMaximalClique hC]; omega)
  let s₀ : ↥(C ∪ C') := ⟨σ₀, Finset.mem_union_left C' hσ₀⟩
  by_contra! hconst
  refine hgmem ?_
  rw [show g = g s₀ • ((fun σ ↦ if σ.1 ∈ C then (1 : F) else 0) +
      (fun σ ↦ if σ.1 ∈ C' then (1 : F) else 0)) by
    rw [sum_clique_indicators_eq_one hN hC hdisc]; ext σ; simpa [smul_eq_mul] using hconst σ s₀]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
    (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- Linear-algebraic form of Corollary `cor:X3`: two linearly independent non-constant
`ZMod 3`-valued dependencies on $C \cup C'$ disjoint from the clique indicator span. -/
theorem cor_X3_nonClique {C C' : Finset (Equiv.Perm (Fin 3))}
    (hC : IsMaximalClique (derangementGraph 3) C)
    (hC' : IsMaximalClique (derangementGraph 3) C')
    (hdisc : AreDisconnected (derangementGraph 3) C C') :
    ∃ f : Fin 2 → ↥(C ∪ C') → ZMod 3,
      LinearIndependent (ZMod 3) f ∧
      Disjoint (Submodule.span (ZMod 3) (Set.range f))
        (Submodule.span (ZMod 3)
          {fun σ ↦ if σ.1 ∈ C then 1 else 0, fun σ ↦ if σ.1 ∈ C' then 1 else 0}) ∧
      (∀ i, ∃ σ₁ σ₂ : ↥(C ∪ C'), f i σ₁ ≠ f i σ₂) ∧
      ∀ i τ, ∑ σ : ↥(C ∪ C'), f i σ * (fixedPointCount σ.1 τ : ZMod 3) = 0 := by
  have hchar : ringChar (ZMod 3) ∣ 3 := by rw [ZMod.ringChar_zmod_n]
  obtain ⟨f, hlin, hdisj, hsum⟩ := exists_nonClique_deps_of_areDisconnected
    (k := 2) (by decide : 2 ≤ 3) hchar hC hC' hdisc (by decide)
  refine ⟨f, hlin, hdisj, fun i ↦ not_const_of_disjoint_clique_span (by decide : 2 ≤ 3) hC hdisc
    fun hmem ↦ hlin.ne_zero i ((Submodule.mem_bot (ZMod 3)).mp
      (hdisj.eq_bot ▸ Submodule.mem_inf.mpr ⟨Submodule.subset_span ⟨i, rfl⟩, hmem⟩)), hsum⟩

/-- Corollary `cor:X3`: distinct non-constant `f₁, f₂ : ↥(C ∪ C') → Fin 3` with
$\sum_{\sigma \in C \cup \tilde C} f_i(\sigma)\,n(\sigma; \tau) \equiv 0 \pmod 3$. -/
theorem cor_X3 {C C' : Finset (Equiv.Perm (Fin 3))}
    (hC : IsMaximalClique (derangementGraph 3) C)
    (hC' : IsMaximalClique (derangementGraph 3) C')
    (hdisc : AreDisconnected (derangementGraph 3) C C') :
    ∃ f₁ f₂ : ↥(C ∪ C') → Fin 3,
      f₁ ≠ f₂ ∧ (∃ σ₁ σ₂ : ↥(C ∪ C'), f₁ σ₁ ≠ f₁ σ₂) ∧
      (∃ σ₁ σ₂ : ↥(C ∪ C'), f₂ σ₁ ≠ f₂ σ₂) ∧
      (∀ τ, (∑ σ : ↥(C ∪ C'), (f₁ σ : ℕ) * fixedPointCount σ.1 τ) % 3 = 0) ∧
      (∀ τ, (∑ σ : ↥(C ∪ C'), (f₂ σ : ℕ) * fixedPointCount σ.1 τ) % 3 = 0) := by
  obtain ⟨f, hlin, _, hnc, hsum⟩ := cor_X3_nonClique hC hC' hdisc
  let toFin : Fin 2 → ↥(C ∪ C') → Fin 3 := fun i σ ↦ ⟨(f i σ).val, ZMod.val_lt (f i σ)⟩
  have hmod : ∀ i τ, (∑ σ : ↥(C ∪ C'), (toFin i σ : ℕ) * fixedPointCount σ.1 τ) % 3 = 0 :=
    fun i τ ↦ Nat.mod_eq_zero_of_dvd <| (ZMod.natCast_eq_zero_iff _ 3).mp <| by
      push_cast; simpa [toFin, ZMod.natCast_val] using hsum i τ
  have hne : toFin 0 ≠ toFin 1 := fun heq ↦ (by decide : (0 : Fin 2) ≠ 1) <|
    hlin.injective (funext fun σ ↦ ZMod.val_injective 3 (congrArg Fin.val (congrFun heq σ)))
  have hnc' : ∀ i, ∃ σ₁ σ₂ : ↥(C ∪ C'), toFin i σ₁ ≠ toFin i σ₂ := fun i ↦
    let ⟨σ₁, σ₂, h⟩ := hnc i
    ⟨σ₁, σ₂, fun heq ↦ h (ZMod.val_injective 3 (congrArg Fin.val heq))⟩
  exact ⟨toFin 0, toFin 1, hne, hnc' 0, hnc' 1, hmod 0, hmod 1⟩

private lemma mod3_entry_eq_ite {C C' : Finset (Equiv.Perm (Fin 3))}
    (hC : IsMaximalClique (derangementGraph 3) C)
    (hC' : IsMaximalClique (derangementGraph 3) C')
    (hdisc : AreDisconnected (derangementGraph 3) C C')
    {τ : Equiv.Perm (Fin 3)} (hτ : τ ∈ C) (fσ : ZMod 3) {σ : Equiv.Perm (Fin 3)}
    (hmem : σ ∈ C ∪ C') :
    fσ * (fixedPointCount σ τ : ZMod 3) = if σ ∈ C' then fσ else 0 := by
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
  by_cases hσ' : σ ∈ C'
  · simp [hσ', fixedPointCount_comm τ σ ▸ (fixedPointCount_eq_one_iff τ σ).mpr
      (mul_inv_mem_nearDerangements_of_areDisconnected hC' hdisc hτ hσ')]
  · have hσ : σ ∈ C := (Finset.mem_union.mp hmem).resolve_right hσ'
    by_cases heq : σ = τ
    · subst heq; rw [fixedPointCount_self, h3, mul_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hσ').symm
    · have hadj := hC.isClique hσ hτ heq
      rw [derangementGraph_adj_iff_mem_derangements, ← fixedPointCount_eq_zero_iff] at hadj
      simp [hσ', hadj]

/-- Any $\mathbb{F}_3$-dependency on disconnected $C, \tilde C$ in $X_3$ with $1 \in C$ sums to
$0 \pmod 3$ on $\tilde C$ and on $C$ separately. -/
theorem sum_mod3_eq_zero_of_one_mem_fin3 {C C' : Finset (Equiv.Perm (Fin 3))}
    (hC : IsMaximalClique (derangementGraph 3) C)
    (hC' : IsMaximalClique (derangementGraph 3) C')
    (hdisc : AreDisconnected (derangementGraph 3) C C')
    (h1 : (1 : Equiv.Perm (Fin 3)) ∈ C) {f : ↥(C ∪ C') → ZMod 3}
    (hf : ∀ τ, ∑ σ : ↥(C ∪ C'), f σ * (fixedPointCount σ.1 τ : ZMod 3) = 0) :
    (∑ σ : ↥(C ∪ C'), if σ.1 ∈ C' then f σ else 0) = 0 ∧
      (∑ σ : ↥(C ∪ C'), if σ.1 ∈ C then f σ else 0) = 0 := by
  obtain ⟨τ, hτ⟩ := Finset.card_pos.mp (by rw [card_eq_of_isMaximalClique hC']; decide)
  exact ⟨(Finset.sum_congr rfl fun σ _ ↦
      (mod3_entry_eq_ite hC hC' hdisc h1 (f σ) σ.2).symm).trans (hf 1),
    (Finset.sum_congr rfl fun σ _ ↦ (mod3_entry_eq_ite hC' hC hdisc.symm hτ (f σ)
      (Finset.mem_union.mpr (Finset.mem_union.mp σ.2).symm)).symm).trans (hf τ)⟩

/-- Non-vacuity witness for Section 3.1 in $X_3$. -/
theorem exists_cor_X3_witness :
    ∃ C C' : Finset (Equiv.Perm (Fin 3)),
      IsMaximalClique (derangementGraph 3) C ∧ IsMaximalClique (derangementGraph 3) C' ∧
      AreDisconnected (derangementGraph 3) C C' ∧ (1 : Equiv.Perm (Fin 3)) ∈ C ∧
      ∃ f : Fin 2 → ↥(C ∪ C') → ZMod 3, LinearIndependent (ZMod 3) f ∧
        (∀ i, ∃ σ₁ σ₂ : ↥(C ∪ C'), f i σ₁ ≠ f i σ₂) ∧
        (∀ i τ, ∑ σ : ↥(C ∪ C'), f i σ * (fixedPointCount σ.1 τ : ZMod 3) = 0) ∧
        ∀ i, (∑ σ : ↥(C ∪ C'), if σ.1 ∈ C' then f i σ else 0) = 0 ∧
          (∑ σ : ↥(C ∪ C'), if σ.1 ∈ C then f i σ else 0) = 0 := by
  obtain ⟨C₀, C₀', hdisc₀⟩ := exists_areDisconnected_fin3
  let γ : Equiv.Perm (Fin 3) := (C₀ 0)⁻¹
  let C := C₀.toFinset.image (· * γ); let C' := C₀'.toFinset.image (· * γ)
  have hC := isMaximalClique_derangementGraph_image_mul_right C₀.isMaximalClique γ
  have hC' := isMaximalClique_derangementGraph_image_mul_right C₀'.isMaximalClique γ
  have h0 : AreDisconnected (derangementGraph 3) C₀.toFinset C₀'.toFinset := by
    simpa [C₀.coe_toFinset, C₀'.coe_toFinset] using hdisc₀
  have hdisc : AreDisconnected (derangementGraph 3) C C' := by
    simpa [C, C'] using areDisconnected_derangementGraph_image_mul_right h0 γ
  have h1 : (1 : Equiv.Perm (Fin 3)) ∈ C :=
    Finset.mem_image.mpr ⟨C₀ 0, C₀.mem_toFinset.mpr ⟨0, rfl⟩, by simp [γ]⟩
  obtain ⟨f, hlin, _, hnc, hsum⟩ := cor_X3_nonClique hC hC' hdisc
  exact ⟨C, C', hC, hC', hdisc, h1, f, hlin, hnc, hsum,
    fun i ↦ sum_mod3_eq_zero_of_one_mem_fin3 hC hC' hdisc h1 (hsum i)⟩

end Section3_1_X3

section Section3_2_X4

/-- Linear-algebraic form of Corollary `cor:X4`: three linearly independent `ZMod 2`-valued
dependencies on $C \cup C'$ disjoint from the clique indicator span. -/
theorem cor_X4_nonClique {C C' : Finset (Equiv.Perm (Fin 4))}
    (hC : IsMaximalClique (derangementGraph 4) C)
    (hC' : IsMaximalClique (derangementGraph 4) C')
    (hdisc : AreDisconnected (derangementGraph 4) C C') :
    ∃ f : Fin 3 → ↥(C ∪ C') → ZMod 2,
      LinearIndependent (ZMod 2) f ∧
      Disjoint (Submodule.span (ZMod 2) (Set.range f))
        (Submodule.span (ZMod 2)
          {fun σ ↦ if σ.1 ∈ C then 1 else 0, fun σ ↦ if σ.1 ∈ C' then 1 else 0}) ∧
      ∀ i τ, ∑ σ : ↥(C ∪ C'), f i σ * (fixedPointCount σ.1 τ : ZMod 2) = 0 := by
  have hchar : ringChar (ZMod 2) ∣ 4 := by rw [ZMod.ringChar_zmod_n]; decide
  exact exists_nonClique_deps_of_areDisconnected
    (k := 3) (by decide : 2 ≤ 4) hchar hC hC' hdisc (by decide)

private lemma finset_of_zmod2_dep_props {C C' : Finset (Equiv.Perm (Fin 4))}
    (hC : IsMaximalClique (derangementGraph 4) C)
    (hdisc : AreDisconnected (derangementGraph 4) C C')
    {f : Fin 3 → ↥(C ∪ C') → ZMod 2} (hlin : LinearIndependent (ZMod 2) f)
    (hdisj : Disjoint (Submodule.span (ZMod 2) (Set.range f))
      (Submodule.span (ZMod 2)
        {fun σ ↦ if σ.1 ∈ C then 1 else 0, fun σ ↦ if σ.1 ∈ C' then 1 else 0}))
    (hsum : ∀ i τ, ∑ σ : ↥(C ∪ C'), f i σ * (fixedPointCount σ.1 τ : ZMod 2) = 0) :
    let R : Fin 3 → Finset (Equiv.Perm (Fin 4)) := fun i ↦
      (Finset.univ.filter fun σ : ↥(C ∪ C') ↦ f i σ = 1).image Subtype.val
    (∀ i j, i ≠ j → R i ≠ R j) ∧ (∀ i, (R i).Nonempty) ∧ (∀ i, R i ⊂ C ∪ C') ∧
      (∀ i, R i ≠ C) ∧ (∀ i, R i ≠ C') ∧ ∀ i τ, (∑ σ ∈ R i, fixedPointCount σ τ) % 2 = 0 := by
  classical
  intro R
  let u₁ : ↥(C ∪ C') → ZMod 2 := fun σ ↦ if σ.1 ∈ C then 1 else 0
  let u₂ : ↥(C ∪ C') → ZMod 2 := fun σ ↦ if σ.1 ∈ C' then 1 else 0
  have hmem_R : ∀ i (σ : ↥(C ∪ C')), σ.1 ∈ R i ↔ f i σ = 1 := fun i σ ↦ by
    simp only [R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hσ', heq⟩ ↦ Subtype.ext heq ▸ hσ', fun h ↦ ⟨σ, h, rfl⟩⟩
  have hf_eq : ∀ i, f i = fun σ ↦ if σ.1 ∈ R i then 1 else 0 := fun i ↦ by
    ext σ; rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (f i σ) with h0 | h1
    · rw [h0, ite_eq_right_iff.mpr fun hm ↦
        absurd (h0 ▸ (hmem_R i σ).mp hm) (by decide : (0 : ZMod 2) ≠ 1)]
    · rw [h1, ite_eq_left_iff.mpr fun hm ↦ absurd ((hmem_R i σ).mpr h1) hm]
  have hnot_span : ∀ i, f i ∉ Submodule.span (ZMod 2) {u₁, u₂} := fun i hmem ↦
    hlin.ne_zero i <| (Submodule.mem_bot (ZMod 2)).mp
      (hdisj.eq_bot ▸ Submodule.mem_inf.mpr ⟨Submodule.subset_span ⟨i, rfl⟩, hmem⟩)
  have hsub : ∀ i, R i ⊆ C ∪ C' := fun i x hx ↦ by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx; exact σ.2
  have hinj : ∀ i j, i ≠ j → R i ≠ R j := fun i j hij hR ↦
    hij (hlin.injective (by rw [hf_eq i, hf_eq j, hR]))
  have hne_empty : ∀ i, (R i).Nonempty := fun i ↦
    Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hlin.ne_zero i (by rw [hf_eq i, hemp]; ext; simp)
  have hssub : ∀ i, R i ⊂ C ∪ C' := fun i ↦
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub i, fun heq ↦ hnot_span i <| by
      rw [show f i = u₁ + u₂ by
        rw [hf_eq i, sum_clique_indicators_eq_one (by decide : 2 ≤ 4) hC hdisc]
        ext σ; simp [heq, σ.2]]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
  have hneC : ∀ i, R i ≠ C := fun i heq ↦ hnot_span i <| by
    rw [hf_eq i, heq]; exact Submodule.subset_span (Set.mem_insert _ _)
  have hneC' : ∀ i, R i ≠ C' := fun i heq ↦ hnot_span i <| by
    rw [hf_eq i, heq]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hmod : ∀ i τ, (∑ σ ∈ R i, fixedPointCount σ τ) % 2 = 0 := fun i τ ↦ by
    apply Nat.mod_eq_zero_of_dvd; rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    rw [← Finset.inter_eq_right.mpr (hsub i), ← Finset.sum_ite_mem (C ∪ C') (R i),
      ← Finset.sum_coe_sort (C ∪ C')
        (fun σ ↦ if σ ∈ R i then (fixedPointCount σ τ : ZMod 2) else 0),
      Finset.sum_congr rfl fun σ _ ↦ show (if σ.1 ∈ R i then (fixedPointCount σ.1 τ : ZMod 2)
        else 0) = f i σ * (fixedPointCount σ.1 τ : ZMod 2) by
        by_cases hm : σ.1 ∈ R i <;> simp [hf_eq i, hm], hsum i τ]
  exact ⟨hinj, hne_empty, hssub, hneC, hneC', hmod⟩

/-- Corollary `cor:X4`: three distinct proper nonempty subsets
$R_1, R_2, R_3 \subset C \cup \tilde C$ distinct from $C, \tilde C$ with mod-$2$ sum $0$. -/
theorem cor_X4 {C C' : Finset (Equiv.Perm (Fin 4))}
    (hC : IsMaximalClique (derangementGraph 4) C)
    (hC' : IsMaximalClique (derangementGraph 4) C')
    (hdisc : AreDisconnected (derangementGraph 4) C C') :
    ∃ R₁ R₂ R₃ : Finset (Equiv.Perm (Fin 4)),
      R₁ ≠ R₂ ∧ R₁ ≠ R₃ ∧ R₂ ≠ R₃ ∧ R₁.Nonempty ∧ R₂.Nonempty ∧ R₃.Nonempty ∧
      R₁ ⊂ C ∪ C' ∧ R₂ ⊂ C ∪ C' ∧ R₃ ⊂ C ∪ C' ∧
      R₁ ≠ C ∧ R₁ ≠ C' ∧ R₂ ≠ C ∧ R₂ ≠ C' ∧ R₃ ≠ C ∧ R₃ ≠ C' ∧
      (∀ τ, (∑ σ ∈ R₁, fixedPointCount σ τ) % 2 = 0) ∧
      (∀ τ, (∑ σ ∈ R₂, fixedPointCount σ τ) % 2 = 0) ∧
      (∀ τ, (∑ σ ∈ R₃, fixedPointCount σ τ) % 2 = 0) := by
  obtain ⟨f, hlin, hdisj, hsum⟩ := cor_X4_nonClique hC hC' hdisc
  obtain ⟨hinj, hne, hssub, hneC, hneC', hmod⟩ :=
    finset_of_zmod2_dep_props hC hdisc hlin hdisj hsum
  refine ⟨_, _, _, hinj 0 1 (by decide), hinj 0 2 (by decide), hinj 1 2 (by decide),
    hne 0, hne 1, hne 2, hssub 0, hssub 1, hssub 2,
    hneC 0, hneC' 0, hneC 1, hneC' 1, hneC 2, hneC' 2, hmod 0, hmod 1, hmod 2⟩

private lemma card_inter_even_aux {C C' R : Finset (Equiv.Perm (Fin 4))}
    (hC : IsMaximalClique (derangementGraph 4) C) (hC' : IsMaximalClique (derangementGraph 4) C')
    (hdisc : AreDisconnected (derangementGraph 4) C C') (hR : R ⊆ C ∪ C')
    (hmod : ∀ τ, (∑ σ ∈ R, fixedPointCount σ τ) % 2 = 0)
    {τ : Equiv.Perm (Fin 4)} (hτ : τ ∈ C) : (R ∩ C').card % 2 = 0 := by
  have hdisj := disjoint_of_areDisconnected_of_isMaximalClique (by decide : 2 ≤ 4) hC hdisc
  have hsplit : R = (R ∩ C) ∪ (R ∩ C') := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hR]
  have hdisjR :=
    hdisj.mono (Finset.inter_subset_right (s₁ := R)) (Finset.inter_subset_right (s₁ := R))
  have hsumτ := hmod τ
  have hsumC : (∑ σ ∈ R ∩ C, fixedPointCount σ τ) % 2 = 0 := by
    refine Nat.mod_eq_zero_of_dvd (Finset.dvd_sum fun σ hσ ↦ ?_)
    rcases eq_or_ne σ τ with rfl | hne
    · simp [fixedPointCount_self]
    · have hadj := hC.isClique (Finset.mem_inter.mp hσ).2 hτ hne
      rw [derangementGraph_adj_iff_mem_derangements, ← fixedPointCount_eq_zero_iff] at hadj
      simp [hadj]
  have hsumC' : ∑ σ ∈ R ∩ C', fixedPointCount σ τ = (R ∩ C').card := by
    have h1 : ∀ σ ∈ R ∩ C', fixedPointCount σ τ = 1 := fun σ hσ ↦
      (fixedPointCount_comm τ σ) ▸ (fixedPointCount_eq_one_iff τ σ).mpr
        (mul_inv_mem_nearDerangements_of_areDisconnected hC' hdisc hτ
          (Finset.mem_inter.mp hσ).2)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsplit, Finset.sum_union hdisjR, hsumC'] at hsumτ; omega

/-- Equations `\eqref{eqn:wtR}` and `\eqref{eqn:R}`: for $1 \in C$, any mod-$2$ dependency
$R \subseteq C \cup \tilde C$ intersects both $C$ and $\tilde C$ in an even number of elements. -/
theorem card_inter_even_of_mod2_dep_fin4 {C C' R : Finset (Equiv.Perm (Fin 4))}
    (hC : IsMaximalClique (derangementGraph 4) C) (hC' : IsMaximalClique (derangementGraph 4) C')
    (hdisc : AreDisconnected (derangementGraph 4) C C') (h1 : (1 : Equiv.Perm (Fin 4)) ∈ C)
    (hR : R ⊆ C ∪ C') (hmod : ∀ τ, (∑ σ ∈ R, fixedPointCount σ τ) % 2 = 0) :
    (R ∩ C).card % 2 = 0 ∧ (R ∩ C').card % 2 = 0 := by
  obtain ⟨τ, hτ⟩ := Finset.card_pos.mp (by rw [card_eq_of_isMaximalClique hC']; decide)
  exact ⟨card_inter_even_aux hC' hC hdisc.symm (Finset.union_comm C C' ▸ hR) hmod hτ,
    card_inter_even_aux hC hC' hdisc hR hmod h1⟩

private lemma extract_delta_of_card_two {C R : Finset (Equiv.Perm (Fin 4))}
    (hC : IsMaximalClique (derangementGraph 4) C) (hcardC : (R ∩ C).card = 2)
    (h1 : (1 : Equiv.Perm (Fin 4)) ∈ R ∩ C) :
    ∃ δ : Equiv.Perm (Fin 4),
      δ ≠ 1 ∧ δ ∈ C ∧ R ∩ C = {1, δ} ∧ δ ∈ derangements (Fin 4) := by
  obtain ⟨δ, hδ_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h1, hcardC])
  have hδ_mem : δ ∈ (R ∩ C).erase 1 := hδ_eq ▸ Finset.mem_singleton_self δ
  have hδ_ne : δ ≠ 1 := (Finset.mem_erase.mp hδ_mem).1
  have hδC : δ ∈ C := (Finset.mem_inter.mp (Finset.mem_erase.mp hδ_mem).2).2
  exact ⟨δ, hδ_ne, hδC, by rw [← Finset.insert_erase h1, hδ_eq], by
    simpa using derangementGraph_adj_iff_mem_derangements.mp
      (hC.isClique hδC (Finset.mem_inter.mp h1).2 hδ_ne)⟩

/-- Structure of a $4$-element mod-$2$ dependency $R \cap C = \{1, \delta\}$,
$R \cap \tilde C = \{\eta_1, \eta_2\}$ (`s6proof.tex:610-615`). -/
theorem mod2_dep_pair_structure_fin4 {C C' R : Finset (Equiv.Perm (Fin 4))}
    (hC : IsMaximalClique (derangementGraph 4) C) (hC' : IsMaximalClique (derangementGraph 4) C')
    (hdisc : AreDisconnected (derangementGraph 4) C C')
    (hcardC : (R ∩ C).card = 2) (hcardC' : (R ∩ C').card = 2)
    (h1 : (1 : Equiv.Perm (Fin 4)) ∈ R ∩ C) :
    ∃ δ η₁ η₂ : Equiv.Perm (Fin 4),
      δ ≠ 1 ∧ η₁ ≠ η₂ ∧ R ∩ C = {1, δ} ∧ R ∩ C' = {η₁, η₂} ∧
      δ ∈ derangements (Fin 4) ∧
      η₁ ∈ nearDerangements (Fin 4) ∧ η₂ ∈ nearDerangements (Fin 4) ∧
      η₁ * δ⁻¹ ∈ nearDerangements (Fin 4) ∧ η₂ * δ⁻¹ ∈ nearDerangements (Fin 4) ∧
      η₁ * η₂⁻¹ ∈ derangements (Fin 4) := by
  obtain ⟨δ, hδ_ne, hδC, hRC_eq, hδ_der⟩ := extract_delta_of_card_two hC hcardC h1
  have h1C : (1 : Equiv.Perm (Fin 4)) ∈ C := (Finset.mem_inter.mp h1).2
  obtain ⟨η₁, η₂, hη_ne, hRC'_eq⟩ := Finset.card_eq_two.mp hcardC'
  have hη₁C' : η₁ ∈ C' := (Finset.mem_inter.mp (hRC'_eq ▸ Finset.mem_insert_self η₁ {η₂})).2
  have hη₂C' : η₂ ∈ C' :=
    (Finset.mem_inter.mp (hRC'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self η₂))).2
  refine ⟨δ, η₁, η₂, hδ_ne, hη_ne, hRC_eq, hRC'_eq, hδ_der,
    inv_mem_nearDerangements_iff.mp (by
      simpa using mul_inv_mem_nearDerangements_of_areDisconnected hC' hdisc h1C hη₁C'),
    inv_mem_nearDerangements_iff.mp (by
      simpa using mul_inv_mem_nearDerangements_of_areDisconnected hC' hdisc h1C hη₂C'),
    mul_inv_mem_nearDerangements_of_areDisconnected hC hdisc.symm hη₁C' hδC,
    mul_inv_mem_nearDerangements_of_areDisconnected hC hdisc.symm hη₂C' hδC,
    derangementGraph_adj_iff_mem_derangements.mp (hC'.isClique hη₁C' hη₂C' hη_ne)⟩

private lemma cycleType_eq_three_of_sum_eq_three {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} (hsum : σ.cycleType.sum = 3) : σ.cycleType = {3} := by
  have hm0 : σ.cycleType ≠ 0 := fun h0 ↦ by rw [h0, Multiset.sum_zero] at hsum; omega
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hm0
  have hc2 := Equiv.Perm.two_le_of_mem_cycleType hc
  have hmc := (Multiset.cons_erase hc).symm
  have hrem : σ.cycleType.erase c = 0 := by
    by_contra hne; obtain ⟨d, hd⟩ := Multiset.exists_mem_of_ne_zero hne
    have hd2 := Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_of_mem_erase hd)
    have hle := Multiset.le_sum_of_mem hd; rw [hmc, Multiset.sum_cons] at hsum; omega
  rw [hmc, hrem, Multiset.sum_cons, Multiset.sum_zero] at hsum
  have hc3 : c = 3 := by omega
  rw [hmc, hrem, hc3]; rfl

private lemma sign_eq_one_of_mem_nearDerangements_fin4 {η : Equiv.Perm (Fin 4)}
    (hη : η ∈ nearDerangements (Fin 4)) : Equiv.Perm.sign η = 1 := by
  obtain ⟨a, ha, huniq⟩ := mem_nearDerangements_iff.mp hη
  have hsupp : η.support = Finset.univ.erase a := by
    ext x; simp only [Equiv.Perm.mem_support, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hne heq ↦ hne (heq ▸ ha), fun hne hfix ↦ hne (huniq x hfix)⟩
  exact Equiv.Perm.IsThreeCycle.sign (cycleType_eq_three_of_sum_eq_three (by
    rw [Equiv.Perm.sum_cycleType, hsupp, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]))

private lemma fixedPointCount_one_even_of_sign_neg_one {σ : Equiv.Perm (Fin 4)}
    (hsign : Equiv.Perm.sign σ = -1) : fixedPointCount σ 1 % 2 = 0 := by
  let p : Fin 4 → Prop := fun x ↦ σ x = x
  have hfp : fixedPointCount σ 1 = (Finset.univ.filter p).card := by
    rw [fixedPointCount_def]; congr 1
  have hsupp : σ.support = Finset.univ.filter (fun a ↦ ¬p a) := by ext x; simp [p, ne_eq]
  have hsum_card : fixedPointCount σ 1 + σ.support.card = 4 := by
    rw [hfp, hsupp]
    have hfc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4))) p
    rw [Finset.card_univ, Fintype.card_fin] at hfc; exact hfc
  have hct : σ.cycleType.sum = σ.support.card := by rw [Equiv.Perm.sum_cycleType]
  have hodd : fixedPointCount σ 1 ≠ 1 ∧ fixedPointCount σ 1 ≠ 3 := by
    refine ⟨fun h1 ↦ ?_, fun h3 ↦ ?_⟩
    · have hs1 := Equiv.Perm.IsThreeCycle.sign
        (cycleType_eq_three_of_sum_eq_three (σ := σ) (by omega))
      rw [hsign] at hs1; exact absurd hs1 (by decide)
    · have hs1 : σ.cycleType.sum = 1 := by omega
      by_cases h0 : σ.cycleType = 0
      · rw [h0, Multiset.sum_zero] at hs1; omega
      · obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero h0
        have hc2 := Equiv.Perm.two_le_of_mem_cycleType hc
        have hle := Multiset.le_sum_of_mem hc; omega
  omega

private lemma fixedPointCount_swap_even_of_sign_one {σ : Equiv.Perm (Fin 4)}
    (hsign : Equiv.Perm.sign σ = 1) {u v : Fin 4} (huv : u ≠ v) :
    fixedPointCount σ (Equiv.swap u v) % 2 = 0 := by
  have hs : Equiv.Perm.sign (σ * (Equiv.swap u v)⁻¹) = -1 := by
    rw [map_mul, map_inv, hsign, Equiv.Perm.sign_swap huv]; decide
  rw [← fixedPointCount_mul_right (Equiv.swap u v)⁻¹ σ (Equiv.swap u v), mul_inv_cancel]
  exact fixedPointCount_one_even_of_sign_neg_one hs

private lemma fourCycle_apply_apply_ne {δ : Equiv.Perm (Fin 4)}
    (h4 : Equiv.Perm.IsFin4FourCycle δ) (x : Fin 4) : δ (δ x) ≠ x := by
  obtain ⟨τ, rfl⟩ := (Equiv.Perm.isFin4FourCycle_iff_exists_conj_finRotate δ).mp h4
  have hrot : ∀ y : Fin 4, finRotate 4 (finRotate 4 y) ≠ y := by decide
  intro heq; apply hrot (τ⁻¹ x); apply τ.injective; simpa [Equiv.Perm.mul_apply] using heq

private lemma fourCycle_cases_pair {δ : Equiv.Perm (Fin 4)}
    (h4 : Equiv.Perm.IsFin4FourCycle δ) {a₁ a₂ : Fin 4} (hne : a₁ ≠ a₂) :
    δ a₁ = a₂ ∨ δ (δ a₁) = a₂ ∨ δ a₂ = a₁ := by
  obtain ⟨τ, rfl⟩ := (Equiv.Perm.isFin4FourCycle_iff_exists_conj_finRotate δ).mp h4
  have hrot : ∀ i j : Fin 4, i ≠ j →
      finRotate 4 i = j ∨ finRotate 4 (finRotate 4 i) = j ∨ finRotate 4 j = i := by decide
  rcases hrot (τ⁻¹ a₁) (τ⁻¹ a₂) (fun h ↦ hne (τ⁻¹.injective h)) with h | h | h
  · left; simpa [Equiv.Perm.mul_apply] using congrArg τ h
  · right; left; simpa [Equiv.Perm.mul_apply] using congrArg τ h
  · right; right; simpa [Equiv.Perm.mul_apply] using congrArg τ h

private lemma fixedPointCount_fourCycle_swap_eq_one {δ : Equiv.Perm (Fin 4)}
    (h4 : Equiv.Perm.IsFin4FourCycle δ) {u v : Fin 4} (hdu : δ u = v) :
    fixedPointCount δ (Equiv.swap u v) = 1 := by
  rw [fixedPointCount_def, Finset.card_eq_one]; refine ⟨u, ?_⟩
  ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hz ↦ ?_, fun hz ↦ by subst hz; rw [hdu, Equiv.swap_apply_left]⟩
  by_contra hzu
  by_cases hzv : z = v
  · subst hzv; rw [Equiv.swap_apply_right, ← hdu] at hz; exact fourCycle_apply_apply_ne h4 u hz
  · rw [Equiv.swap_apply_of_ne_of_ne hzu hzv] at hz
    exact ((Equiv.Perm.isFin4FourCycle_iff δ).mp h4).1 z hz

/-- Elimination of $4$-cycles (`s6proof.tex:618-623`) on a mod-$2$ dependency
$\{1, \delta, \eta_1, \eta_2\}$ via $\tau_1 = (a_1\, a_2)$ and $\tau_2 = (a_1\, x)$. -/
theorem not_isFin4FourCycle_of_mod2_quad_fin4 {δ η₁ η₂ : Equiv.Perm (Fin 4)}
    (hδ : δ ∈ derangements (Fin 4))
    (hη₁ : η₁ ∈ nearDerangements (Fin 4)) (hη₂ : η₂ ∈ nearDerangements (Fin 4))
    (hη₁₂ : η₁ * η₂⁻¹ ∈ derangements (Fin 4))
    (hsum : ∀ τ, (fixedPointCount 1 τ + fixedPointCount δ τ +
      fixedPointCount η₁ τ + fixedPointCount η₂ τ) % 2 = 0) :
    ¬ Equiv.Perm.IsFin4FourCycle δ := by
  intro h4
  obtain ⟨a₁, ha₁, _⟩ := mem_nearDerangements_iff.mp hη₁
  obtain ⟨a₂, ha₂, _⟩ := mem_nearDerangements_iff.mp hη₂
  have ha₁₂ : a₁ ≠ a₂ := fun heq ↦ by
    subst heq; exact hη₁₂ a₁ (by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, η₂.symm_apply_eq.mpr ha₂.symm, ha₁])
  have hcontra : ∀ {u v : Fin 4}, u ≠ v → δ u = v → False := fun {u v} huv hdu ↦ by
    have h1 := fixedPointCount_swap_even_of_sign_one (σ := 1) (by decide) huv
    have h2 := fixedPointCount_swap_even_of_sign_one
      (sign_eq_one_of_mem_nearDerangements_fin4 hη₁) huv
    have h3 := fixedPointCount_swap_even_of_sign_one
      (sign_eq_one_of_mem_nearDerangements_fin4 hη₂) huv
    have h4' := fixedPointCount_fourCycle_swap_eq_one h4 hdu
    have hs := hsum (Equiv.swap u v); omega
  rcases fourCycle_cases_pair h4 ha₁₂ with h | h | h
  · exact hcontra ha₁₂ h
  · exact hcontra (mem_derangements_iff_forall_ne.mp hδ a₁).symm rfl
  · exact hcontra ha₁₂.symm h

/-- Elimination of $4$-cycles in the $2$-element case ($\tilde R = \emptyset$). -/
theorem not_isFin4FourCycle_of_mod2_pair_fin4 {δ : Equiv.Perm (Fin 4)}
    (hδ : δ ∈ derangements (Fin 4))
    (hsum : ∀ τ, (fixedPointCount 1 τ + fixedPointCount δ τ) % 2 = 0) :
    ¬ Equiv.Perm.IsFin4FourCycle δ := by
  intro h4
  have h0δ : (0 : Fin 4) ≠ δ 0 := (mem_derangements_iff_forall_ne.mp hδ 0).symm
  have h1 := fixedPointCount_swap_even_of_sign_one (σ := 1) (by decide) h0δ
  have h2 := fixedPointCount_fourCycle_swap_eq_one h4 (rfl : δ 0 = δ 0)
  have hs := hsum (Equiv.swap 0 (δ 0)); omega

/-- Combined modular obstruction deduction: if $1 \in R \cap C$ and $|R \cap C| = 2$, then the
other element $\delta \in (R \cap C) \setminus \{1\}$ is a double transposition. -/
theorem isFin4DoubleTransposition_of_mod2_dep_fin4 {C C' R : Finset (Equiv.Perm (Fin 4))}
    (hC : IsMaximalClique (derangementGraph 4) C) (hC' : IsMaximalClique (derangementGraph 4) C')
    (hdisc : AreDisconnected (derangementGraph 4) C C')
    (h1 : (1 : Equiv.Perm (Fin 4)) ∈ C) (hR : R ⊆ C ∪ C') (h1R : (1 : Equiv.Perm (Fin 4)) ∈ R)
    (hcardC : (R ∩ C).card = 2) (hmod : ∀ τ, (∑ σ ∈ R, fixedPointCount σ τ) % 2 = 0) :
    ∃ δ : Equiv.Perm (Fin 4),
      δ ≠ 1 ∧ R ∩ C = {1, δ} ∧ Equiv.Perm.IsFin4DoubleTransposition δ := by
  have hdisj := disjoint_of_areDisconnected_of_isMaximalClique (by decide : 2 ≤ 4) hC hdisc
  have heven := (card_inter_even_of_mod2_dep_fin4 hC hC' hdisc h1 hR hmod).2
  have hle4 : (R ∩ C').card ≤ 4 :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_eq_of_isMaximalClique hC')
  have h1RC : (1 : Equiv.Perm (Fin 4)) ∈ R ∩ C := Finset.mem_inter.mpr ⟨h1R, h1⟩
  obtain ⟨δ, hδ_ne, _, hRC_eq, hδ_der⟩ := extract_delta_of_card_two hC hcardC h1RC
  have hsplitR : R = (R ∩ C) ∪ (R ∩ C') := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hR]
  have hdisjR :=
    hdisj.mono (Finset.inter_subset_right (s₁ := R)) (Finset.inter_subset_right (s₁ := R))
  have hnot4 : ¬ Equiv.Perm.IsFin4FourCycle δ := by
    rcases (by omega : (R ∩ C').card = 0 ∨ (R ∩ C').card = 2 ∨ (R ∩ C').card = 4) with
      hc0 | hc2 | hc4
    · refine not_isFin4FourCycle_of_mod2_pair_fin4 hδ_der fun τ ↦ ?_
      have hsum' := hmod τ
      rwa [hsplitR, Finset.card_eq_zero.mp hc0, Finset.union_empty, hRC_eq,
        Finset.sum_pair hδ_ne.symm] at hsum'
    · obtain ⟨δ', η₁, η₂, hδ'ne, hηne, hRC', hRC'', hδ'der, hη₁, hη₂, _, _, hη₁₂⟩ :=
        mod2_dep_pair_structure_fin4 hC hC' hdisc hcardC hc2 h1RC
      have hδ_eq' : δ' = δ := by
        simpa [hδ'ne] using show δ' ∈ ({1, δ} : Finset _) from
          hRC_eq ▸ hRC' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self δ')
      subst hδ_eq'
      refine not_isFin4FourCycle_of_mod2_quad_fin4 hδ_der hη₁ hη₂ hη₁₂ fun τ ↦ ?_
      have hsum' := hmod τ
      rw [hsplitR, hRC_eq, hRC'', Finset.sum_union (by rw [← hRC_eq, ← hRC'']; exact hdisjR),
        Finset.sum_pair hδ'ne.symm, Finset.sum_pair hηne] at hsum'
      simpa [add_assoc] using hsum'
    · have hC'_eq : R ∩ C' = C' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [card_eq_of_isMaximalClique hC', hc4])
      refine not_isFin4FourCycle_of_mod2_pair_fin4 hδ_der fun τ ↦ ?_
      have hsum1 := hmod τ; have hsumC' := sum_fixedPointCount_eq_of_isMaximalClique hC' τ
      rw [hsplitR, hC'_eq, hRC_eq, Finset.sum_union (by rw [← hRC_eq, ← hC'_eq]; exact hdisjR),
        Finset.sum_pair hδ_ne.symm, hsumC'] at hsum1; omega
  exact ⟨δ, hδ_ne, hRC_eq,
    (Equiv.Perm.isFin4FourCycle_or_isFin4DoubleTransposition_of_mem_derangements
      hδ_der).resolve_left hnot4⟩

/-- The Klein four-subgroup maximal clique $V_4$ in $X_4$. -/
def kleinFourClique : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun σ ↦ σ = 1 ∨ Equiv.Perm.IsFin4DoubleTransposition σ

/-- Unfolding lemma for `kleinFourClique`. -/
lemma kleinFourClique_def :
    kleinFourClique =
      Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦
        σ = 1 ∨ Equiv.Perm.IsFin4DoubleTransposition σ := (rfl)

/-- Membership characterization for `kleinFourClique`. -/
@[simp, grind =]
lemma mem_kleinFourClique_iff {σ : Equiv.Perm (Fin 4)} :
    σ ∈ kleinFourClique ↔ σ = 1 ∨ Equiv.Perm.IsFin4DoubleTransposition σ := by
  simp [kleinFourClique_def]

private def fin4D2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def fin4D3 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

private lemma kleinFourClique_eq_four :
    kleinFourClique = {1, Equiv.Perm.fin4DoubleSwap, fin4D2, fin4D3} := by
  have hsplit : kleinFourClique =
      insert 1 (Finset.univ.filter Equiv.Perm.IsFin4DoubleTransposition) := by
    ext σ; simp [mem_kleinFourClique_iff]
  have h1not : (1 : Equiv.Perm (Fin 4)) ∉
      Finset.univ.filter Equiv.Perm.IsFin4DoubleTransposition := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h ↦ Equiv.Perm.ne_one_of_mem_derangements h.1 rfl
  have hsub : {1, Equiv.Perm.fin4DoubleSwap, fin4D2, fin4D3} ⊆ kleinFourClique := by
    intro σ hσ; rw [mem_kleinFourClique_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr Equiv.Perm.isFin4DoubleTransposition_fin4DoubleSwap
    · exact Or.inr (by rw [Equiv.Perm.isFin4DoubleTransposition_iff]; decide)
    · exact Or.inr (by rw [Equiv.Perm.isFin4DoubleTransposition_iff]; decide)
  exact (Finset.eq_of_subset_of_card_le hsub (by
    rw [hsplit, Finset.card_insert_of_notMem h1not, Equiv.Perm.card_doubleTranspositions_fin4]
    decide)).symm

/-- The Klein four-subgroup `kleinFourClique` is a maximal clique in `derangementGraph 4`. -/
theorem isMaximalClique_kleinFourClique :
    IsMaximalClique (derangementGraph 4) kleinFourClique := by
  apply isMaximalClique_of_card_eq
  · rw [kleinFourClique_eq_four]
    intro σ hσ τ hτ hne; rw [derangementGraph_adj_iff_forall_ne]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hσ hτ
    rcases hσ with rfl | rfl | rfl | rfl <;> rcases hτ with rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | (intro x; fin_cases x <;> decide)
  · rw [kleinFourClique_eq_four]; decide

/-- Uniqueness in $X_4$ (`s6proof.tex:625`): `kleinFourClique` is the unique maximal clique
containing $1$ with a disconnected partner maximal clique. -/
theorem eq_kleinFour_of_areDisconnected_fin4 {C C' : Finset (Equiv.Perm (Fin 4))}
    (hC : IsMaximalClique (derangementGraph 4) C) (hC' : IsMaximalClique (derangementGraph 4) C')
    (hdisc : AreDisconnected (derangementGraph 4) C C')
    (h1 : (1 : Equiv.Perm (Fin 4)) ∈ C) : C = kleinFourClique := by
  obtain ⟨η, hη⟩ := Finset.card_pos.mp (by rw [card_eq_of_isMaximalClique hC']; decide)
  have hsignη : Equiv.Perm.sign η = 1 := by
    simpa using sign_eq_one_of_mem_nearDerangements_fin4
      (mul_inv_mem_nearDerangements_of_areDisconnected hC' hdisc h1 hη)
  have hsub : C ⊆ kleinFourClique := fun δ hδ ↦ by
    rw [mem_kleinFourClique_iff]
    rcases eq_or_ne δ 1 with rfl | hne
    · exact Or.inl rfl
    · right
      have hder : δ ∈ derangements (Fin 4) := by
        simpa using derangementGraph_adj_iff_mem_derangements.mp (hC.isClique hδ h1 hne)
      have hsignδ : Equiv.Perm.sign δ = 1 := by
        have hs := sign_eq_one_of_mem_nearDerangements_fin4
          (mul_inv_mem_nearDerangements_of_areDisconnected hC' hdisc hδ hη)
        rw [map_mul, map_inv, hsignη] at hs; simpa using hs
      exact (Equiv.Perm.isFin4FourCycle_or_isFin4DoubleTransposition_of_mem_derangements
        hder).resolve_left fun h4 ↦ by
          have hs4 := Equiv.Perm.sign_of_isFin4FourCycle h4
          rw [hsignδ] at hs4; exact absurd hs4 (by decide)
  exact Finset.eq_of_subset_of_card_le hsub (by
    rw [card_eq_of_isMaximalClique isMaximalClique_kleinFourClique,
      card_eq_of_isMaximalClique hC])

private lemma finset_image_mul_right {α : Type*} [DecidableEq α] [Monoid α]
    (S : Finset α) (a b : α) :
    (S.image (· * a)).image (· * b) = S.image (· * (a * b)) := by
  rw [Finset.image_image]; congr 1; funext x; dsimp; exact mul_assoc x a b

private lemma finset_image_mul_one {α : Type*} [DecidableEq α] [Monoid α] (S : Finset α) :
    S.image (· * (1 : α)) = S := by
  rw [show (fun x : α ↦ x * 1) = id from funext mul_one, Finset.image_id]

/-- Translation characterization (`s6proof.tex:627`): if $1 \in C$ and $C, \tilde C$ are
disconnected maximal cliques in $X_4$, then $\tilde C = C \eta$ for every $\eta \in \tilde C$. -/
theorem eq_image_mul_right_of_areDisconnected_fin4 {C C' : Finset (Equiv.Perm (Fin 4))}
    (hC : IsMaximalClique (derangementGraph 4) C)
    (hC' : IsMaximalClique (derangementGraph 4) C')
    (hdisc : AreDisconnected (derangementGraph 4) C C') (h1 : (1 : Equiv.Perm (Fin 4)) ∈ C)
    {η : Equiv.Perm (Fin 4)} (hη : η ∈ C') : C' = C.image (· * η) := by
  have hCK := eq_kleinFour_of_areDisconnected_fin4 hC hC' hdisc h1
  have hC'K := eq_kleinFour_of_areDisconnected_fin4
    (isMaximalClique_derangementGraph_image_mul_right hC' η⁻¹)
    (isMaximalClique_derangementGraph_image_mul_right hC η⁻¹)
    (areDisconnected_derangementGraph_image_mul_right hdisc.symm η⁻¹)
    (Finset.mem_image.mpr ⟨η, hη, by simp⟩)
  rw [hCK, ← hC'K, finset_image_mul_right, inv_mul_cancel, finset_image_mul_one]

/-- General translation characterization in $X_4$: $\tilde C = C \sigma^{-1} \eta$ for any
$\sigma \in C$, $\eta \in \tilde C$. -/
theorem eq_image_inv_mul_of_areDisconnected_fin4 {C C' : Finset (Equiv.Perm (Fin 4))}
    (hC : IsMaximalClique (derangementGraph 4) C)
    (hC' : IsMaximalClique (derangementGraph 4) C')
    (hdisc : AreDisconnected (derangementGraph 4) C C')
    {σ η : Equiv.Perm (Fin 4)} (hσ : σ ∈ C) (hη : η ∈ C') :
    C' = C.image (· * (σ⁻¹ * η)) := by
  have him := eq_image_mul_right_of_areDisconnected_fin4
    (isMaximalClique_derangementGraph_image_mul_right hC σ⁻¹)
    (isMaximalClique_derangementGraph_image_mul_right hC' σ⁻¹)
    (areDisconnected_derangementGraph_image_mul_right hdisc σ⁻¹)
    (Finset.mem_image.mpr ⟨σ, hσ, by simp⟩) (Finset.mem_image.mpr ⟨η, hη, rfl⟩)
  have him' := congrArg (Finset.image (· * σ)) him
  rw [finset_image_mul_right C' σ⁻¹ σ, inv_mul_cancel, finset_image_mul_one,
    finset_image_mul_right _ (η * σ⁻¹) σ, finset_image_mul_right C,
    show σ⁻¹ * (η * σ⁻¹ * σ) = σ⁻¹ * η by group] at him'
  exact him'

private def fin4Cycle3 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

private lemma areDisconnected_kleinFour_cycle :
    AreDisconnected (derangementGraph 4)
      kleinFourClique (kleinFourClique.image (· * fin4Cycle3)) := by
  rw [areDisconnected_iff, kleinFourClique_eq_four]
  intro u hu v hv hadj
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton] at hu hv
  obtain ⟨w, hw, rfl⟩ := hv; rw [derangementGraph_adj_iff_forall_ne] at hadj
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl
  all_goals exact (by decide : ¬ ∀ x : Fin 4, _ ≠ _) hadj

private lemma not_exists_four_mutually_disconnected_fin4 :
    ¬ ∃ C : Fin 4 → Finset (Equiv.Perm (Fin 4)),
      (∀ i, IsMaximalClique (derangementGraph 4) (C i)) ∧
      ∀ i j, i ≠ j → AreDisconnected (derangementGraph 4) (C i) (C j) := by
  rintro ⟨C, hmax, hdisc⟩
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp (by rw [card_eq_of_isMaximalClique (hmax 0)]; decide)
  let D : Fin 4 → Finset (Equiv.Perm (Fin 4)) := fun i ↦ (C i).image (· * σ₀⁻¹)
  have hDmax := fun i ↦ isMaximalClique_derangementGraph_image_mul_right (hmax i) σ₀⁻¹
  have hDdisc : ∀ i j, i ≠ j → AreDisconnected (derangementGraph 4) (D i) (D j) :=
    fun i j hij ↦ areDisconnected_derangementGraph_image_mul_right (hdisc i j hij) σ₀⁻¹
  have h1 : (1 : Equiv.Perm (Fin 4)) ∈ D 0 := Finset.mem_image.mpr ⟨σ₀, hσ₀, by simp⟩
  let S : Finset (Equiv.Perm (Fin 4)) :=
    Finset.univ.filter fun σ : Equiv.Perm (Fin 4) ↦ ∀ a : Fin 4, σ a = a ↔ a = 0
  have hScard : S.card = 2 := by decide
  have hex : ∀ i : Fin 4, i ≠ 0 → ∃ η ∈ D i, η ∈ S := fun i hi ↦ by
    have hbij := bijOn_eval_of_isClique_card_eq (hDmax i).isClique
      (card_eq_of_isMaximalClique (hDmax i)) 0
    obtain ⟨η, hηDi, hη0⟩ := hbij.surjOn (Set.mem_univ (0 : Fin 4))
    have hnd := inv_mem_nearDerangements_iff.mp (by
      simpa using mul_inv_mem_nearDerangements_of_areDisconnected
        (hDmax i) (hDdisc 0 i hi.symm) h1 hηDi)
    obtain ⟨b, _, huniq⟩ := mem_nearDerangements_iff.mp hnd
    refine ⟨η, hηDi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ↦
      ⟨fun ha ↦ (huniq a ha).trans (huniq 0 hη0).symm, fun ha ↦ ha ▸ hη0⟩⟩⟩
  let η : Fin 3 → Equiv.Perm (Fin 4) := fun i ↦ Classical.choose (hex i.succ (Fin.succ_ne_zero i))
  have hηspec : ∀ i, η i ∈ D i.succ ∧ η i ∈ S :=
    fun i ↦ Classical.choose_spec (hex i.succ (Fin.succ_ne_zero i))
  have hinj : Function.Injective η := fun i j hij ↦ by
    by_contra hne
    have hd := disjoint_of_areDisconnected_of_isMaximalClique (by decide : 2 ≤ 4)
      (hDmax i.succ) (hDdisc i.succ j.succ fun h ↦ hne (Fin.succ_injective _ h))
    exact Finset.disjoint_left.mp hd (hηspec i).1 (hij ▸ (hηspec j).1)
  have hsub : Finset.univ.image η ⊆ S := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (hηspec i).2
  have hle := (Finset.card_image_of_injective Finset.univ hinj).symm.trans_le
    ((Finset.card_le_card hsub).trans_eq hScard)
  rw [Finset.card_univ, Fintype.card_fin] at hle; omega

private lemma three_disconnected_of_clique_cycle (K : Finset (Equiv.Perm (Fin 4)))
    (hK : IsMaximalClique (derangementGraph 4) K)
    (h01 : AreDisconnected (derangementGraph 4) K (K.image (· * fin4Cycle3))) :
    ∃ C : Fin 3 → Finset (Equiv.Perm (Fin 4)),
      (∀ i, IsMaximalClique (derangementGraph 4) (C i)) ∧
      ∀ i j, i ≠ j → AreDisconnected (derangementGraph 4) (C i) (C j) := by
  let C : Fin 3 → Finset (Equiv.Perm (Fin 4))
    | 0 => K
    | 1 => K.image (· * fin4Cycle3)
    | 2 => K.image (· * fin4Cycle3⁻¹)
  have hmax : ∀ i, IsMaximalClique (derangementGraph 4) (C i) := fun i ↦ by
    fin_cases i
    · exact hK
    · exact isMaximalClique_derangementGraph_image_mul_right hK _
    · exact isMaximalClique_derangementGraph_image_mul_right hK _
  have hmul : fin4Cycle3 * fin4Cycle3 = fin4Cycle3⁻¹ := by decide
  have h12 : AreDisconnected (derangementGraph 4) (C 1) (C 2) := by
    have h := areDisconnected_derangementGraph_image_mul_right h01 fin4Cycle3
    rwa [finset_image_mul_right, hmul] at h
  have h20 : AreDisconnected (derangementGraph 4) (C 2) (C 0) := by
    have h := areDisconnected_derangementGraph_image_mul_right h01 fin4Cycle3⁻¹
    rwa [finset_image_mul_right, mul_inv_cancel, finset_image_mul_one] at h
  refine ⟨C, hmax, fun i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij | exact h01 | exact h01.symm
    | exact h12 | exact h12.symm | exact h20 | exact h20.symm

/-- Maximal clique family in $X_4$ (`s6proof.tex:627`): there exist three mutually disconnected
maximal cliques in $X_4$ ($V_4$, $V_4 \cdot c[0, 1, 2]$, $V_4 \cdot c[0, 2, 1]$), and no four. -/
theorem exists_three_mutually_disconnected_fin4 :
    (∃ C : Fin 3 → Finset (Equiv.Perm (Fin 4)),
      (∀ i, IsMaximalClique (derangementGraph 4) (C i)) ∧
      (∀ i j, i ≠ j → AreDisconnected (derangementGraph 4) (C i) (C j))) ∧
    ¬ ∃ C : Fin 4 → Finset (Equiv.Perm (Fin 4)),
      (∀ i, IsMaximalClique (derangementGraph 4) (C i)) ∧
      ∀ i j, i ≠ j → AreDisconnected (derangementGraph 4) (C i) (C j) :=
  ⟨three_disconnected_of_clique_cycle kleinFourClique isMaximalClique_kleinFourClique
    areDisconnected_kleinFour_cycle, not_exists_four_mutually_disconnected_fin4⟩

private def transportLatinSquare {α β : Type*} (e : α ≃ β) (L : LatinSquare α) :
    LatinSquare β where
  toFun x y := e (L (e.symm x) (e.symm y))
  row_bijective x := e.bijective.comp ((L.row_bijective (e.symm x)).comp e.symm.bijective)
  col_bijective y := e.bijective.comp ((L.col_bijective (e.symm y)).comp e.symm.bijective)

private lemma orthogonal_transportLatinSquare {α β : Type*} (e : α ≃ β)
    {L₁ L₂ : LatinSquare α} (h : L₁.Orthogonal L₂) :
    (transportLatinSquare e L₁).Orthogonal (transportLatinSquare e L₂) := by
  rw [LatinSquare.orthogonal_iff] at h ⊢
  have hcomp :
      (fun p : β × β ↦
          (transportLatinSquare e L₁ p.1 p.2, transportLatinSquare e L₂ p.1 p.2)) =
        (e.prodCongr e) ∘ (fun p : α × α ↦ (L₁ p.1 p.2, L₂ p.1 p.2)) ∘
          (e.symm.prodCongr e.symm) := by ext ⟨x, y⟩ <;> rfl
  rw [hcomp]
  exact (e.prodCongr e).bijective.comp (h.comp (e.symm.prodCongr e.symm).bijective)

/-- Existence of three mutually orthogonal Latin squares of order $4$ (`s6proof.tex:627`),
constructed via `LatinSquare.linearField` on `GaloisField 2 2`. -/
theorem exists_three_mols_fin4 :
    ∃ L : Fin 3 → LatinSquare (Fin 4), LatinSquare.AreMutuallyOrthogonal L := by
  classical
  have hcardK : Nat.card (GaloisField 2 2) = 4 := by simpa using GaloisField.card 2 2 (by decide)
  have hcardU : Nat.card (GaloisField 2 2)ˣ = 3 := by
    have h := Nat.card_eq_card_units_add_one (GaloisField 2 2); omega
  let eK : GaloisField 2 2 ≃ Fin 4 := Finite.equivFinOfCardEq hcardK
  let eU : Fin 3 ≃ (GaloisField 2 2)ˣ := (Finite.equivFinOfCardEq hcardU).symm
  refine ⟨fun i ↦ transportLatinSquare eK (LatinSquare.linearField (eU i)), fun i j hij ↦ ?_⟩
  exact orthogonal_transportLatinSquare eK
    (LatinSquare.areMutuallyOrthogonal_linearField (GaloisField 2 2) (eU.injective.ne hij))

/-- Upper bound for MOLS of order $4$: any mutually orthogonal family has size at most $3$. -/
theorem card_le_three_mols_fin4 {ι : Type*} [Fintype ι] {L : ι → LatinSquare (Fin 4)}
    (hL : LatinSquare.AreMutuallyOrthogonal L) : Fintype.card ι ≤ 3 := by
  have h := LatinSquare.card_add_one_le_of_areMutuallyOrthogonal hL
  rw [Fintype.card_fin] at h; omega

end Section3_2_X4

end Papers.arxiv_2407_14155
