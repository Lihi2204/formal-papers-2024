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
import Mathlib.Tactic.FinCases

/-!
# Euler's 36 Officer Problem: Modular Quads, Fixed-Point Data, and Cycle-Type Exclusions

Formalizes Sections 4.1 and 4.2a of *Disconnected Cliques in Derangement Graphs*
(`arXiv:2407.14155`), reducing disconnected maximal cliques in $X_6$ to modular quads and
excluding $(2,2,2)$- and $(2,4)$-cycle types for $\delta$.

## Source correspondence (`s6proof.tex`)
* `s6proof.tex:718-737`: `cor_X6_nonClique`, `cor_X6`, `IsModularQuad`,
  `not_even_sum_pair_of_mem_derangements_fin6`,
  `exists_isModularQuad_of_areDisconnected_fin6`, and quad symmetries.
* `s6proof.tex:742-771` (`\label{lem:allsix}`): `nearFixedPoint`, `quadA1`–`quadC2`,
  `quadD`–`quadH`, `lem_allsix`.
* `s6proof.tex:801-844` (`\label{lem:b1b2c1c2}`, `\label{lem:sigmaaction}`,
  `\label{remk:sigmaa1}`): `(2,2,2)`-exclusion, `b1_mem`–`c2_mem`, `sigma_action`,
  `exists_wlog_delta_a1_eq_b2`, `(2,4)`-exclusion.
-/

public section
namespace Papers.arxiv_2407_14155
open Equiv SimpleGraph
open scoped Pointwise

section Sec41Corollary

private lemma exists_nonClique_dep_zmod (p : ℕ) [Fact p.Prime] (hp : p ∣ 6)
    {C C' : Finset (Perm (Fin 6))} (hC : IsMaximalClique (derangementGraph 6) C)
    (hC' : IsMaximalClique (derangementGraph 6) C')
    (hdisc : AreDisconnected (derangementGraph 6) C C') :
    ∃ v : ↥(C ∪ C') → ZMod p, v ∉ Submodule.span (ZMod p)
        {fun σ ↦ if σ.1 ∈ C then (1 : ZMod p) else 0,
         fun σ ↦ if σ.1 ∈ C' then (1 : ZMod p) else 0} ∧
      (∀ c : ZMod p, v ≠ fun _ ↦ c) ∧
      ∀ τ, ∑ σ : ↥(C ∪ C'), v σ * (fixedPointCount σ.1 τ : ZMod p) = 0 := by
  classical
  have hdisj := disjoint_of_areDisconnected_of_isMaximalClique (by decide) hC hdisc
  obtain ⟨g, hlin, hdisj_sp, hker⟩ := exists_nonClique_deps_of_areDisconnected (F := ZMod p)
    (N := 6) (k := 1) (by decide) (by rwa [ZMod.ringChar_zmod_n]) hC hC' hdisc (by decide)
  let u₁ : ↥(C ∪ C') → ZMod p := fun σ ↦ if σ.1 ∈ C then 1 else 0
  let u₂ : ↥(C ∪ C') → ZMod p := fun σ ↦ if σ.1 ∈ C' then 1 else 0
  have hnot : g 0 ∉ Submodule.span (ZMod p) {u₁, u₂} := fun hm ↦ hlin.ne_zero 0
    (Submodule.disjoint_def.mp hdisj_sp _ (Submodule.subset_span ⟨0, rfl⟩) hm)
  refine ⟨g 0, hnot, fun c hc ↦ hnot ?_, hker 0⟩
  rw [show g 0 = c • (u₁ + u₂) from by
    ext σ; rw [hc, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rcases Finset.mem_union.mp σ.2 with h | h
    · simp [u₁, u₂, h, Finset.disjoint_left.mp hdisj h]
    · simp [u₁, u₂, h, Finset.disjoint_right.mp hdisj h]]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))

/-- Mod-$2$ non-clique dependency corollary for $X_6$: disconnected maximal cliques $C, C'$ in
$X_6$ admit a nonempty proper subset $R \subset C \cup C'$ ($R \neq C, C'$) whose fixed-point
sum against any $\tau \in S_6$ is even. -/
theorem cor_X6_nonClique {C C' : Finset (Equiv.Perm (Fin 6))}
    (hC : IsMaximalClique (derangementGraph 6) C)
    (hC' : IsMaximalClique (derangementGraph 6) C')
    (hdisc : AreDisconnected (derangementGraph 6) C C') :
    ∃ R : Finset (Equiv.Perm (Fin 6)), R.Nonempty ∧ R ⊂ C ∪ C' ∧ R ≠ C ∧ R ≠ C' ∧
      ∀ τ : Equiv.Perm (Fin 6), (∑ σ ∈ R, fixedPointCount σ τ) % 2 = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨v, hv_sp, hv_nc, hker⟩ := exists_nonClique_dep_zmod 2 (by decide) hC hC' hdisc
  let R := (Finset.univ.filter fun σ : ↥(C ∪ C') ↦ v σ = 1).image Subtype.val
  have hR_sub : R ⊆ C ∪ C' := Finset.image_subset_iff.mpr fun σ _ ↦ σ.2
  have hm (σ : ↥(C ∪ C')) : σ.1 ∈ R ↔ v σ = 1 := by simp [R]
  have hv_ind : v = fun σ ↦ if σ.1 ∈ R then 1 else 0 := by
    ext σ; by_cases h1 : v σ = 1; · simp [h1, (hm σ).mpr h1]
    · have hz : v σ = 0 ∨ v σ = 1 := by generalize v σ = x; fin_cases x <;> [left; right] <;> rfl
      simp [hz.resolve_right h1, mt (hm σ).mp h1]
  refine ⟨R, Finset.nonempty_iff_ne_empty.mpr fun hE ↦ hv_nc 0 (by rw [hv_ind]; ext; simp [hE]),
    Finset.ssubset_iff_subset_ne.mpr ⟨hR_sub, fun hEq ↦ hv_nc 1
      (by rw [hv_ind]; ext σ; simp [hEq, σ.2])⟩,
    fun hEq ↦ hv_sp (by rw [hv_ind, hEq]; exact Submodule.subset_span (by simp)),
    fun hEq ↦ hv_sp (by rw [hv_ind, hEq]; exact Submodule.subset_span (by simp)), fun τ ↦ ?_⟩
  have hker' := hker τ; nth_rw 1 [hv_ind] at hker'
  simp only [ite_mul, one_mul, zero_mul] at hker'
  rw [Finset.sum_coe_sort (C ∪ C') (fun σ ↦ if σ ∈ R then (fixedPointCount σ τ : ZMod 2)
    else 0), Finset.sum_ite_mem, Finset.inter_eq_right.mpr hR_sub, ← Nat.cast_sum] at hker'
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).mp hker')

/-- Full modular-obstruction corollary for $X_6$: disconnected maximal cliques $C, C'$ in
$X_6$ admit both a proper nonempty mod-$2$ dependency and a non-constant mod-$3$ dependency. -/
theorem cor_X6 {C C' : Finset (Equiv.Perm (Fin 6))}
    (hC : IsMaximalClique (derangementGraph 6) C)
    (hC' : IsMaximalClique (derangementGraph 6) C')
    (hdisc : AreDisconnected (derangementGraph 6) C C') :
    (∃ R : Finset (Equiv.Perm (Fin 6)), R.Nonempty ∧ R ⊂ C ∪ C' ∧ R ≠ C ∧ R ≠ C' ∧
      ∀ τ : Equiv.Perm (Fin 6), (∑ σ ∈ R, fixedPointCount σ τ) % 2 = 0) ∧
    (∃ f : ↥(C ∪ C') → Fin 3, (∃ σ₁ σ₂ : ↥(C ∪ C'), f σ₁ ≠ f σ₂) ∧ ∀ τ : Equiv.Perm (Fin 6),
      (∑ σ : ↥(C ∪ C'), (f σ : ℕ) * fixedPointCount σ.1 τ) % 3 = 0) := by
  classical
  refine ⟨cor_X6_nonClique hC hC' hdisc, ?_⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨v, _, hv_nc, hker⟩ := exists_nonClique_dep_zmod 3 (by decide) hC hC' hdisc
  let f : ↥(C ∪ C') → Fin 3 := fun σ ↦ ⟨(v σ).val, ZMod.val_lt (v σ)⟩
  have hf_cast (σ) : ((f σ : ℕ) : ZMod 3) = v σ := ZMod.natCast_zmod_val (v σ)
  refine ⟨f, ?_, fun τ ↦ Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 3).mp (by
    simp only [Nat.cast_sum, Nat.cast_mul, hf_cast]; exact hker τ))⟩
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp (by rw [card_eq_of_isMaximalClique hC]; decide)
  by_contra! hconst; exact hv_nc (v ⟨σ₀, Finset.mem_union_left C' hσ₀⟩)
    (by ext σ; rw [← hf_cast σ, hconst σ ⟨σ₀, Finset.mem_union_left C' hσ₀⟩, hf_cast])

end Sec41Corollary

section ModularQuads

/-- A modular quad `(δ, η₁, η₂)` in $S_6$ represents $R = \{1, \delta, \eta_1, \eta_2\}$ with
$\delta, \eta_1 \eta_2^{-1} \in \Delta_6$, near-derangements $\eta_j, \eta_j \delta^{-1}$,
and $\sum_{\sigma \in R} n(\sigma; \tau)$ even for all $\tau \in S_6$. -/
def IsModularQuad (δ η₁ η₂ : Equiv.Perm (Fin 6)) : Prop :=
  δ ∈ derangements (Fin 6) ∧ η₁ ∈ nearDerangements (Fin 6) ∧ η₂ ∈ nearDerangements (Fin 6) ∧
  η₁ * δ⁻¹ ∈ nearDerangements (Fin 6) ∧ η₂ * δ⁻¹ ∈ nearDerangements (Fin 6) ∧
  η₁ * η₂⁻¹ ∈ derangements (Fin 6) ∧ ∀ τ : Equiv.Perm (Fin 6), (fixedPointCount 1 τ +
    fixedPointCount δ τ + fixedPointCount η₁ τ + fixedPointCount η₂ τ) % 2 = 0

lemma isModularQuad_def (δ η₁ η₂ : Equiv.Perm (Fin 6)) : IsModularQuad δ η₁ η₂ =
    (δ ∈ derangements (Fin 6) ∧ η₁ ∈ nearDerangements (Fin 6) ∧ η₂ ∈ nearDerangements (Fin 6) ∧
      η₁ * δ⁻¹ ∈ nearDerangements (Fin 6) ∧ η₂ * δ⁻¹ ∈ nearDerangements (Fin 6) ∧
      η₁ * η₂⁻¹ ∈ derangements (Fin 6) ∧ ∀ τ : Equiv.Perm (Fin 6), (fixedPointCount 1 τ +
        fixedPointCount δ τ + fixedPointCount η₁ τ + fixedPointCount η₂ τ) % 2 = 0) := (rfl)
lemma isModularQuad_iff {δ η₁ η₂ : Equiv.Perm (Fin 6)} : IsModularQuad δ η₁ η₂ ↔
    δ ∈ derangements (Fin 6) ∧ η₁ ∈ nearDerangements (Fin 6) ∧ η₂ ∈ nearDerangements (Fin 6) ∧
      η₁ * δ⁻¹ ∈ nearDerangements (Fin 6) ∧ η₂ * δ⁻¹ ∈ nearDerangements (Fin 6) ∧
      η₁ * η₂⁻¹ ∈ derangements (Fin 6) ∧ ∀ τ : Equiv.Perm (Fin 6), (fixedPointCount 1 τ +
        fixedPointCount δ τ + fixedPointCount η₁ τ + fixedPointCount η₂ τ) % 2 = 0 := Iff.rfl

private lemma fixedPointCount_one_compl {τ : Perm (Fin 6)} {S : Finset (Fin 6)}
    (h : ∀ x, x = τ x ↔ x ∉ S) : fixedPointCount 1 τ = 6 - S.card := by
  have hs : (Finset.univ.filter fun x : Fin 6 ↦ (1 : Perm (Fin 6)) x = τ x) = Finset.univ \ S :=
    Finset.ext fun x ↦ by rw [Finset.mem_filter]; simp [Finset.mem_sdiff, h x]
  rw [fixedPointCount_def, hs, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin]
private lemma fixedPointCount_one_swap {a b : Fin 6} (hab : a ≠ b) :
    fixedPointCount 1 (Equiv.swap a b) = 4 := by
  rw [fixedPointCount_one_compl (S := {a, b}), Finset.card_pair hab]; intro x
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Equiv.swap_apply_def]
  split_ifs with h1 h2 <;> simp [*, hab.symm]

/-- No single derangement $\delta \in \Delta_6$ can form a mod-$2$ even pair $\{1, \delta\}$. -/
theorem not_even_sum_pair_of_mem_derangements_fin6 {δ : Equiv.Perm (Fin 6)}
    (hδ : δ ∈ derangements (Fin 6)) :
    ¬ (∀ τ : Equiv.Perm (Fin 6), (fixedPointCount 1 τ + fixedPointCount δ τ) % 2 = 0) := by
  intro heven; have hδne := mem_derangements_iff_forall_ne.mp hδ
  by_cases h2 : ∀ z : Fin 6, δ (δ z) = z
  · obtain ⟨x, hx0, hx1⟩ : ∃ x : Fin 6, x ≠ 0 ∧ x ≠ δ 0 := by
      generalize δ 0 = d; fin_cases d <;> decide
    have h4 : ({0, δ 0, x, δ x} : Finset (Fin 6)).card ≤ 4 := le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_singleton _).le)))))
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt h4 (by decide : 4 < (Finset.univ : Finset (Fin 6)).card))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← ne_eq] at hy
    let τ := Equiv.swap 0 x * Equiv.swap x y
    have hτ0 : τ 0 = x := by simp [τ, Perm.mul_apply, Equiv.swap_apply_def, hx0.symm, hy.1.symm]
    have hτx : τ x = y := by simp [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hy.1 hy.2.2.1]
    have hτy : τ y = 0 := by simp [τ, Perm.mul_apply]
    have h1τ : fixedPointCount 1 τ = 3 := by
      rw [fixedPointCount_one_compl (S := {0, x, y}), Finset.card_insert_of_notMem
        (by simp [hx0.symm, hy.1.symm]), Finset.card_pair hy.2.2.1.symm]
      intro t; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases eq_or_ne t 0 with rfl | ht0; · simp [hτ0, hx0.symm]
      rcases eq_or_ne t x with rfl | htx; · simp [hτx, hy.2.2.1.symm]
      rcases eq_or_ne t y with rfl | hty; · simp [hτy, hy.1]
      simp [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, *]
    have hδτ : fixedPointCount δ τ = 0 := by
      rw [fixedPointCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t _
      rcases eq_or_ne t 0 with rfl | ht0; · rw [hτ0]; exact hx1.symm
      rcases eq_or_ne t x with rfl | htx; · rw [hτx]; exact hy.2.2.2.symm
      rcases eq_or_ne t y with rfl | hty
      · rw [hτy]; exact fun e ↦ hy.2.1 (δ.injective (e.trans (h2 0).symm))
      simp [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, *]
    have h := heven τ; rw [h1τ, hδτ] at h; omega
  · push Not at h2; obtain ⟨a, hda⟩ := h2
    have hδτ : fixedPointCount δ (Equiv.swap a (δ a)) = 1 :=
      (fixedPointCount_eq_one_iff _ _).mpr <| mem_nearDerangements_iff.mpr
        ⟨δ a, by simp [Perm.mul_apply], fun y hy ↦ by
          simp only [Perm.mul_apply, Equiv.swap_inv] at hy
          rcases eq_or_ne y a with rfl | hya; · exact absurd (by simpa using hy) hda
          rcases eq_or_ne y (δ a) with rfl | hyb; · rfl
          rw [Equiv.swap_apply_of_ne_of_ne hya hyb] at hy; exact absurd hy (hδne y)⟩
    have h := heven (Equiv.swap a (δ a))
    rw [fixedPointCount_one_swap (hδne a).symm, hδτ] at h; omega

private lemma inter_union_inter {α : Type*} [DecidableEq α] {R A B : Finset α}
    (h : R ⊆ A ∪ B) : R = R ∩ A ∪ R ∩ B := Finset.ext fun σ ↦ by
  have hσ := @h σ; simp only [Finset.mem_union, Finset.mem_inter] at hσ ⊢; tauto
private lemma exists_pair_of_even_sub_clique {C S : Finset (Perm (Fin 6))}
    (hC : IsMaximalClique (derangementGraph 6) C) (hsub : S ⊆ C) (hne : S.Nonempty)
    (hneC : S ≠ C) (hev : S.card % 2 = 0) : ∃ T ⊆ C, T.card = 2 ∧
      ∀ τ, (∑ σ ∈ T, fixedPointCount σ τ) % 2 = (∑ σ ∈ S, fixedPointCount σ τ) % 2 := by
  have hcardC := card_eq_of_isMaximalClique hC; have hpos := Finset.card_pos.mpr hne
  have hlt : S.card < 6 := by
    simpa [hcardC] using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneC⟩)
  rcases (by omega : S.card = 2 ∨ S.card = 4) with h2 | h4; · exact ⟨S, hsub, h2, fun _ ↦ rfl⟩
  refine ⟨C \ S, Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hsub, hcardC, h4], ?_⟩
  intro τ; have htot := Finset.sum_sdiff hsub (f := fun σ ↦ fixedPointCount σ τ)
  rw [sum_fixedPointCount_eq_of_isMaximalClique hC τ] at htot; omega
private lemma not_even_sum_proper_even_subset_clique {C S : Finset (Perm (Fin 6))}
    (hC : IsMaximalClique (derangementGraph 6) C) (hsub : S ⊆ C) (hne : S.Nonempty)
    (hproper : S ≠ C) (hc : S.card % 2 = 0) (hs : ∀ τ, (∑ σ ∈ S, fixedPointCount σ τ) % 2 = 0) :
    False := by
  obtain ⟨T, hTC, hT2, hTpar⟩ := exists_pair_of_even_sub_clique hC hsub hne hproper hc
  obtain ⟨σ₁, σ₂, hσne, rfl⟩ := Finset.card_eq_two.mp hT2
  refine not_even_sum_pair_of_mem_derangements_fin6 (derangementGraph_adj_iff_mem_derangements.mp
    (hC.isClique (hTC (by simp)) (hTC (by simp)) hσne.symm)) fun τ ↦ ?_
  have hp := hTpar (τ * σ₁); rw [hs, Finset.sum_pair hσne] at hp
  rwa [← fixedPointCount_mul_right σ₁ 1 τ, ← fixedPointCount_mul_right σ₁ (σ₂ * σ₁⁻¹) τ,
    one_mul, inv_mul_cancel_right]
private lemma inter_clique_card_even {R A B : Finset (Perm (Fin 6))}
    (hA : IsMaximalClique (derangementGraph 6) A) (hB : IsMaximalClique (derangementGraph 6) B)
    (hdisc : AreDisconnected (derangementGraph 6) A B)
    (hsub : R ⊆ A ∪ B) (heven : ∀ τ, (∑ σ ∈ R, fixedPointCount σ τ) % 2 = 0) :
    (R ∩ A).card % 2 = 0 := by
  have hdisj := disjoint_of_areDisconnected_of_isMaximalClique (by decide) hA hdisc
  obtain ⟨τ, hτ⟩ := Finset.card_pos.mp (by rw [card_eq_of_isMaximalClique hB]; decide)
  have hsum1 : ∑ σ ∈ R ∩ A, fixedPointCount σ τ = (R ∩ A).card :=
    (Finset.sum_congr rfl fun σ hσ ↦ (fixedPointCount_eq_one_iff σ τ).mpr <|
      mul_inv_mem_nearDerangements_of_areDisconnected hB hdisc
        (Finset.inter_subset_right hσ) hτ).trans (by simp)
  have hsum2 : (∑ σ ∈ R ∩ B, fixedPointCount σ τ) % 2 = 0 := Nat.mod_eq_zero_of_dvd <|
    Finset.dvd_sum fun σ hσ ↦ by
      rcases eq_or_ne σ τ with rfl | hne; · exact ⟨3, fixedPointCount_self _⟩
      exact (fixedPointCount_eq_zero_iff σ τ).mpr (derangementGraph_adj_iff_mem_derangements.mp
        (hB.isClique (Finset.inter_subset_right hσ) hτ hne)) ▸ dvd_zero 2
  have htot := heven τ; rw [inter_union_inter hsub, Finset.sum_union
    (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right), hsum1] at htot; omega
private lemma inter_clique_pair_reduce {R A B : Finset (Perm (Fin 6))}
    (hA : IsMaximalClique (derangementGraph 6) A) (hB : IsMaximalClique (derangementGraph 6) B)
    (hdisc : AreDisconnected (derangementGraph 6) A B) (hRne : R.Nonempty) (hRss : R ⊂ A ∪ B)
    (hR_A : R ≠ A) (hR_B : R ≠ B) (heven : ∀ τ, (∑ σ ∈ R, fixedPointCount σ τ) % 2 = 0) :
    ∃ S ⊆ A, S.card = 2 ∧
      ∀ τ, (∑ σ ∈ S, fixedPointCount σ τ) % 2 = (∑ σ ∈ R ∩ A, fixedPointCount σ τ) % 2 := by
  have hdisj := disjoint_of_areDisconnected_of_isMaximalClique (by decide) hA hdisc
  have hReq := inter_union_inter hRss.subset
  have hevA := inter_clique_card_even hA hB hdisc hRss.subset heven
  have hevB := inter_clique_card_even hB hA hdisc.symm
    (Finset.union_comm A B ▸ hRss.subset) heven
  have hne {X Y} (hY : IsMaximalClique (derangementGraph 6) Y) (hXY : R ⊆ X ∪ Y) (hRY : R ≠ Y)
      (hYev : (R ∩ Y).card % 2 = 0) : (R ∩ X).Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
    have hRY' : R ∩ Y = R := by simpa [hE] using (inter_union_inter hXY).symm
    exact not_even_sum_proper_even_subset_clique hY (hRY' ▸ Finset.inter_subset_right) hRne
      hRY (hRY' ▸ hYev) heven
  have hneCA : R ∩ A ≠ A := fun hEq ↦ not_even_sum_proper_even_subset_clique hB
    Finset.inter_subset_right (hne hA (Finset.union_comm A B ▸ hRss.subset) hR_A hevA)
    (fun hEq2 ↦ hRss.ne (by rw [hReq, hEq, hEq2])) hevB fun τ ↦ by
      have htot := heven τ; rw [hReq, Finset.sum_union
        (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right), hEq,
        sum_fixedPointCount_eq_of_isMaximalClique hA τ] at htot; omega
  exact exists_pair_of_even_sub_clique hA Finset.inter_subset_right
    (hne hB hRss.subset hR_B hevB) hneCA hevA
private lemma fixedPointCount_add4_mul_right (γ a b c d τ : Perm (Fin 6)) :
    fixedPointCount a τ + fixedPointCount b τ + fixedPointCount c τ + fixedPointCount d τ =
      fixedPointCount (a * γ) (τ * γ) + fixedPointCount (b * γ) (τ * γ) +
        fixedPointCount (c * γ) (τ * γ) + fixedPointCount (d * γ) (τ * γ) := by
  simp only [fixedPointCount_mul_right]

/-- Reduction of disconnected maximal cliques in $X_6$ to a modular quad `(δ, η₁, η₂)`
preserving the clique embeddings `1, δ ∈ C.image (· * γ⁻¹)` and `η₁, η₂ ∈ C'.image (· * γ⁻¹)`.
-/
theorem exists_isModularQuad_of_areDisconnected_fin6
    {C C' : Finset (Equiv.Perm (Fin 6))} (hC : IsMaximalClique (derangementGraph 6) C)
    (hC' : IsMaximalClique (derangementGraph 6) C')
    (hdisc : AreDisconnected (derangementGraph 6) C C') :
    ∃ γ ∈ C, ∃ δ η₁ η₂ : Equiv.Perm (Fin 6), IsModularQuad δ η₁ η₂ ∧
      1 ∈ C.image (· * γ⁻¹) ∧ δ ∈ C.image (· * γ⁻¹) ∧
      η₁ ∈ C'.image (· * γ⁻¹) ∧ η₂ ∈ C'.image (· * γ⁻¹) := by
  classical
  have hdisj := disjoint_of_areDisconnected_of_isMaximalClique (by decide) hC hdisc
  obtain ⟨R, hRne, hRss, hR_C, hR_C', hReven⟩ := cor_X6_nonClique hC hC' hdisc
  obtain ⟨S₁, hS₁_sub, hS₁_card, hS₁_par⟩ :=
    inter_clique_pair_reduce hC hC' hdisc hRne hRss hR_C hR_C' hReven
  obtain ⟨S₂, hS₂_sub, hS₂_card, hS₂_par⟩ := inter_clique_pair_reduce hC' hC hdisc.symm hRne
    (Finset.union_comm C C' ▸ hRss) hR_C' hR_C hReven
  obtain ⟨γ, δ₀, hγδ₀, rfl⟩ := Finset.card_eq_two.mp hS₁_card
  obtain ⟨η₁₀, η₂₀, hηne, rfl⟩ := Finset.card_eq_two.mp hS₂_card
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hS₁_sub hS₂_sub
  have hnd {a b} (ha : a ∈ C') (hb : b ∈ C) : a * b⁻¹ ∈ nearDerangements (Fin 6) :=
    mul_inv_mem_nearDerangements_of_areDisconnected hC hdisc.symm ha hb
  refine ⟨γ, hS₁_sub.1, δ₀ * γ⁻¹, η₁₀ * γ⁻¹, η₂₀ * γ⁻¹, isModularQuad_iff.mpr ⟨
    derangementGraph_adj_iff_mem_derangements.mp (hC.isClique hS₁_sub.2 hS₁_sub.1 hγδ₀.symm),
    hnd hS₂_sub.1 hS₁_sub.1, hnd hS₂_sub.2 hS₁_sub.1,
    (by group : (η₁₀ * γ⁻¹) * (δ₀ * γ⁻¹)⁻¹ = η₁₀ * δ₀⁻¹) ▸ hnd hS₂_sub.1 hS₁_sub.2,
    (by group : (η₂₀ * γ⁻¹) * (δ₀ * γ⁻¹)⁻¹ = η₂₀ * δ₀⁻¹) ▸ hnd hS₂_sub.2 hS₁_sub.2,
    (by group : (η₁₀ * γ⁻¹) * (η₂₀ * γ⁻¹)⁻¹ = η₁₀ * η₂₀⁻¹) ▸
      derangementGraph_adj_iff_mem_derangements.mp (hC'.isClique hS₂_sub.1 hS₂_sub.2 hηne),
    fun τ ↦ ?_⟩, Finset.mem_image.mpr ⟨γ, hS₁_sub.1, mul_inv_cancel γ⟩,
    Finset.mem_image_of_mem _ hS₁_sub.2, Finset.mem_image_of_mem _ hS₂_sub.1,
    Finset.mem_image_of_mem _ hS₂_sub.2⟩
  have htot := hReven (τ * γ); rw [inter_union_inter hRss.subset, Finset.sum_union
    (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)] at htot
  have h1 := hS₁_par (τ * γ); have h2 := hS₂_par (τ * γ)
  rw [Finset.sum_pair hγδ₀] at h1; rw [Finset.sum_pair hηne] at h2
  rw [fixedPointCount_add4_mul_right γ]; simp only [one_mul, inv_mul_cancel_right]; omega

variable {δ η₁ η₂ : Perm (Fin 6)} (h : IsModularQuad δ η₁ η₂)
include h
lemma IsModularQuad.delta_mem_derangements : δ ∈ derangements (Fin 6) := h.1
lemma IsModularQuad.delta_inv_mem_derangements :
    δ⁻¹ ∈ derangements (Fin 6) := inv_derangements_eq (Fin 6) ▸ Set.inv_mem_inv.mpr h.1
lemma IsModularQuad.eta1_mem_nearDerangements : η₁ ∈ nearDerangements (Fin 6) := h.2.1
lemma IsModularQuad.eta2_mem_nearDerangements : η₂ ∈ nearDerangements (Fin 6) := h.2.2.1
lemma IsModularQuad.eta1_mul_delta_inv_mem_nearDerangements :
    η₁ * δ⁻¹ ∈ nearDerangements (Fin 6) := h.2.2.2.1
lemma IsModularQuad.eta2_mul_delta_inv_mem_nearDerangements :
    η₂ * δ⁻¹ ∈ nearDerangements (Fin 6) := h.2.2.2.2.1
lemma IsModularQuad.eta1_mul_eta2_inv_mem_derangements :
    η₁ * η₂⁻¹ ∈ derangements (Fin 6) := h.2.2.2.2.2.1
lemma IsModularQuad.eta2_mul_eta1_inv_mem_derangements : η₂ * η₁⁻¹ ∈ derangements (Fin 6) := by
  simpa [mul_inv_rev] using inv_derangements_eq (Fin 6) ▸ Set.inv_mem_inv.mpr h.2.2.2.2.2.1
lemma IsModularQuad.even_sum (τ : Perm (Fin 6)) : (fixedPointCount 1 τ + fixedPointCount δ τ +
    fixedPointCount η₁ τ + fixedPointCount η₂ τ) % 2 = 0 := h.2.2.2.2.2.2 τ
lemma IsModularQuad.swap : IsModularQuad δ η₂ η₁ :=
  isModularQuad_iff.mpr ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1,
    h.eta2_mul_eta1_inv_mem_derangements, fun τ ↦ by have := h.even_sum τ; omega⟩
lemma IsModularQuad.inv : IsModularQuad δ⁻¹ η₁⁻¹ η₂⁻¹ :=
  isModularQuad_iff.mpr ⟨h.delta_inv_mem_derangements, inv_mem_nearDerangements_iff.mpr h.2.1,
    inv_mem_nearDerangements_iff.mpr h.2.2.1,
    by simpa using inv_mul_mem_nearDerangements_iff.mpr h.2.2.2.1,
    by simpa using inv_mul_mem_nearDerangements_iff.mpr h.2.2.2.2.1,
    (by group : η₁⁻¹ * (η₂⁻¹)⁻¹ = η₁⁻¹ * (η₂ * η₁⁻¹) * (η₁⁻¹)⁻¹) ▸
      (Equiv.Perm.IsConj.mem_derangements_iff (isConj_iff.mpr ⟨η₁⁻¹, rfl⟩)).mp
        h.eta2_mul_eta1_inv_mem_derangements,
    fun τ ↦ by simpa only [← fixedPointCount_inv_left, inv_one] using h.even_sum τ⁻¹⟩
lemma IsModularQuad.conj (γ : Perm (Fin 6)) :
    IsModularQuad (γ * δ * γ⁻¹) (γ * η₁ * γ⁻¹) (γ * η₂ * γ⁻¹) :=
  have hc {σ} (hσ : σ ∈ derangements (Fin 6)) : γ * σ * γ⁻¹ ∈ derangements (Fin 6) :=
    (Equiv.Perm.IsConj.mem_derangements_iff (isConj_iff.mpr ⟨γ, rfl⟩)).mp hσ
  have hn {σ} := (conj_mem_nearDerangements_iff (α := Fin 6) (γ := γ) (σ := σ)).mpr
  isModularQuad_iff.mpr ⟨hc h.1, hn h.2.1, hn h.2.2.1,
    (by group : (γ * η₁ * γ⁻¹) * (γ * δ * γ⁻¹)⁻¹ = γ * (η₁ * δ⁻¹) * γ⁻¹) ▸ hn h.2.2.2.1,
    (by group : (γ * η₂ * γ⁻¹) * (γ * δ * γ⁻¹)⁻¹ = γ * (η₂ * δ⁻¹) * γ⁻¹) ▸ hn h.2.2.2.2.1,
    (by group : (γ * η₁ * γ⁻¹) * (γ * η₂ * γ⁻¹)⁻¹ = γ * (η₁ * η₂⁻¹) * γ⁻¹) ▸ hc h.2.2.2.2.2.1,
    fun τ ↦ by
      have hf (σ) : fixedPointCount (γ * σ * γ⁻¹) τ = fixedPointCount σ (γ⁻¹ * τ * γ) := by
        simpa [mul_assoc] using fixedPointCount_conj γ σ (γ⁻¹ * τ * γ)
      rw [show (1 : Perm (Fin 6)) = γ * 1 * γ⁻¹ by simp, hf 1, hf δ, hf η₁, hf η₂]
      exact h.even_sum (γ⁻¹ * τ * γ)⟩
lemma IsModularQuad.mul_delta_inv : IsModularQuad δ⁻¹ (η₁ * δ⁻¹) (η₂ * δ⁻¹) :=
  isModularQuad_iff.mpr ⟨h.delta_inv_mem_derangements, h.2.2.2.1, h.2.2.2.2.1,
    by simpa [mul_assoc] using h.2.1, by simpa [mul_assoc] using h.2.2.1,
    (by group : (η₁ * δ⁻¹) * (η₂ * δ⁻¹)⁻¹ = η₁ * η₂⁻¹) ▸ h.2.2.2.2.2.1, fun τ ↦ by
      rw [fixedPointCount_add4_mul_right δ]; simp only [one_mul, inv_mul_cancel,
        inv_mul_cancel_right]; have := h.even_sum (τ * δ); omega⟩
lemma IsModularQuad.mul_eta1_inv : IsModularQuad (η₂ * η₁⁻¹) η₁⁻¹ (δ * η₁⁻¹) :=
  have hi {σ : Perm (Fin 6)} := (inv_mem_nearDerangements_iff (α := Fin 6) (σ := σ)).mpr
  isModularQuad_iff.mpr ⟨h.eta2_mul_eta1_inv_mem_derangements, hi h.2.1,
    (by group : δ * η₁⁻¹ = (η₁ * δ⁻¹)⁻¹) ▸ hi h.2.2.2.1,
    (by group : η₁⁻¹ * (η₂ * η₁⁻¹)⁻¹ = η₂⁻¹) ▸ hi h.2.2.1,
    (by group : (δ * η₁⁻¹) * (η₂ * η₁⁻¹)⁻¹ = (η₂ * δ⁻¹)⁻¹) ▸ hi h.2.2.2.2.1,
    (by group : η₁⁻¹ * (δ * η₁⁻¹)⁻¹ = δ⁻¹) ▸ h.delta_inv_mem_derangements, fun τ ↦ by
      rw [fixedPointCount_add4_mul_right η₁]; simp only [one_mul, inv_mul_cancel_right,
        inv_mul_cancel]; have := h.even_sum (τ * η₁); omega⟩
lemma IsModularQuad.mul_eta2_inv :
    IsModularQuad (η₁ * η₂⁻¹) (δ * η₂⁻¹) η₂⁻¹ := h.swap.mul_eta1_inv.swap

end ModularQuads

section FixedPointData

/-- The unique fixed point of a near-derangement `σ ∈ nearDerangements α`. -/
noncomputable def nearFixedPoint {α : Type*} (σ : Equiv.Perm α)
    (h : σ ∈ nearDerangements α) : α := (mem_nearDerangements_iff.mp h).choose
@[simp] lemma nearFixedPoint_spec {α : Type*} (σ : Perm α) (h : σ ∈ nearDerangements α) :
    σ (nearFixedPoint σ h) = nearFixedPoint σ h := (mem_nearDerangements_iff.mp h).choose_spec.1
lemma nearFixedPoint_unique {α : Type*} {σ : Perm α} (h : σ ∈ nearDerangements α) {x : α}
    (hx : σ x = x) : x = nearFixedPoint σ h := (mem_nearDerangements_iff.mp h).choose_spec.2 x hx
lemma nearFixedPoint_eq_iff {α : Type*} (σ : Perm α) (h : σ ∈ nearDerangements α) (x : α) :
    σ x = x ↔ x = nearFixedPoint σ h :=
  ⟨nearFixedPoint_unique h, fun hx ↦ hx ▸ nearFixedPoint_spec σ h⟩
lemma nearFixedPoint_inv {α : Type*} {σ : Perm α} (h : σ⁻¹ ∈ nearDerangements α)
    (h' : σ ∈ nearDerangements α) : nearFixedPoint σ⁻¹ h = nearFixedPoint σ h' := symm <|
  nearFixedPoint_unique h ((congrArg (⇑σ⁻¹) (nearFixedPoint_spec σ h').symm).trans
    (Equiv.symm_apply_apply σ _))
lemma nearFixedPoint_conj {α : Type*} {γ σ : Perm α} (h : γ * σ * γ⁻¹ ∈ nearDerangements α)
    (h' : σ ∈ nearDerangements α) : nearFixedPoint (γ * σ * γ⁻¹) h = γ (nearFixedPoint σ h') :=
  symm <| nearFixedPoint_unique h (by simp [Perm.mul_apply, nearFixedPoint_spec σ h'])
private lemma eta_eq_delta_iff {α : Type*} {δ η : Perm α} (h : η * δ⁻¹ ∈ nearDerangements α)
    (x : α) : η x = δ x ↔ x = δ⁻¹ (nearFixedPoint (η * δ⁻¹) h) :=
  ⟨fun hx ↦ by
    have hfix : (η * δ⁻¹) (δ x) = δ x := by simpa [Perm.mul_apply] using hx
    simpa [Perm.inv_def] using congrArg (⇑δ⁻¹) (nearFixedPoint_unique h hfix),
   fun hx ↦ by rw [hx, ← Perm.mul_apply]; exact (nearFixedPoint_spec (η * δ⁻¹) h).trans (by simp)⟩

variable {δ η₁ η₂ : Perm (Fin 6)} (h : IsModularQuad δ η₁ η₂)
include h
/-- Unique fixed point $a_1$ of $\eta_1$. -/
noncomputable def quadA1 : Fin 6 := nearFixedPoint η₁ h.2.1
/-- Unique fixed point $a_2$ of $\eta_2$. -/
noncomputable def quadA2 : Fin 6 := nearFixedPoint η₂ h.2.2.1
/-- Unique fixed point $c_1$ of $\eta_1 \delta^{-1}$. -/
noncomputable def quadC1 : Fin 6 := nearFixedPoint (η₁ * δ⁻¹) h.2.2.2.1
/-- Unique fixed point $c_2$ of $\eta_2 \delta^{-1}$. -/
noncomputable def quadC2 : Fin 6 := nearFixedPoint (η₂ * δ⁻¹) h.2.2.2.2.1
/-- Preimage $b_1 = \delta^{-1}(c_1)$ satisfying $\delta(b_1) = \eta_1(b_1) = c_1$. -/
noncomputable def quadB1 : Fin 6 := δ⁻¹ (quadC1 h)
/-- Preimage $b_2 = \delta^{-1}(c_2)$ satisfying $\delta(b_2) = \eta_2(b_2) = c_2$. -/
noncomputable def quadB2 : Fin 6 := δ⁻¹ (quadC2 h)
lemma quadA1_def : quadA1 h = nearFixedPoint η₁ h.eta1_mem_nearDerangements := (rfl)
lemma quadA2_def : quadA2 h = nearFixedPoint η₂ h.eta2_mem_nearDerangements := (rfl)
lemma quadC1_def :
    quadC1 h = nearFixedPoint (η₁ * δ⁻¹) h.eta1_mul_delta_inv_mem_nearDerangements := (rfl)
lemma quadC2_def :
    quadC2 h = nearFixedPoint (η₂ * δ⁻¹) h.eta2_mul_delta_inv_mem_nearDerangements := (rfl)
lemma quadB1_def : quadB1 h = δ⁻¹ (quadC1 h) := (rfl)
lemma quadB2_def : quadB2 h = δ⁻¹ (quadC2 h) := (rfl)

@[simp] lemma eta1_quadA1 : η₁ (quadA1 h) = quadA1 h := nearFixedPoint_spec η₁ h.2.1
@[simp] lemma eta1_inv_quadA1 : η₁⁻¹ (quadA1 h) = quadA1 h :=
  (congrArg (⇑η₁⁻¹) (eta1_quadA1 h).symm).trans (Equiv.symm_apply_apply η₁ _)
@[simp] lemma eta2_quadA2 : η₂ (quadA2 h) = quadA2 h := nearFixedPoint_spec η₂ h.2.2.1
@[simp] lemma eta2_inv_quadA2 : η₂⁻¹ (quadA2 h) = quadA2 h :=
  (congrArg (⇑η₂⁻¹) (eta2_quadA2 h).symm).trans (Equiv.symm_apply_apply η₂ _)
@[simp] lemma delta_quadB1 : δ (quadB1 h) = quadC1 h := by rw [quadB1_def]; simp
@[simp] lemma eta1_quadB1 : η₁ (quadB1 h) = quadC1 h := nearFixedPoint_spec _ h.2.2.2.1
@[simp] lemma eta1_inv_quadC1 : η₁⁻¹ (quadC1 h) = quadB1 h :=
  (congrArg (⇑η₁⁻¹) (eta1_quadB1 h).symm).trans (Equiv.symm_apply_apply η₁ _)
@[simp] lemma delta_quadB2 : δ (quadB2 h) = quadC2 h := by rw [quadB2_def]; simp
@[simp] lemma eta2_quadB2 : η₂ (quadB2 h) = quadC2 h := nearFixedPoint_spec _ h.2.2.2.2.1
@[simp] lemma eta2_inv_quadC2 : η₂⁻¹ (quadC2 h) = quadB2 h :=
  (congrArg (⇑η₂⁻¹) (eta2_quadB2 h).symm).trans (Equiv.symm_apply_apply η₂ _)
lemma eta1_apply_eq_iff_eq_quadA1 (x : Fin 6) :
    η₁ x = x ↔ x = quadA1 h := nearFixedPoint_eq_iff _ h.eta1_mem_nearDerangements x
lemma eta2_apply_eq_iff_eq_quadA2 (x : Fin 6) :
    η₂ x = x ↔ x = quadA2 h := nearFixedPoint_eq_iff _ h.eta2_mem_nearDerangements x
lemma eta1_eq_delta_iff_eq_quadB1 (x : Fin 6) :
    η₁ x = δ x ↔ x = quadB1 h := eta_eq_delta_iff h.eta1_mul_delta_inv_mem_nearDerangements x
lemma eta2_eq_delta_iff_eq_quadB2 (x : Fin 6) :
    η₂ x = δ x ↔ x = quadB2 h := eta_eq_delta_iff h.eta2_mul_delta_inv_mem_nearDerangements x

lemma quadA1_swap : quadA1 h.swap = quadA2 h := (rfl)
lemma quadA2_swap : quadA2 h.swap = quadA1 h := (rfl)
lemma quadC1_swap : quadC1 h.swap = quadC2 h := (rfl)
lemma quadC2_swap : quadC2 h.swap = quadC1 h := (rfl)
lemma quadB1_swap : quadB1 h.swap = quadB2 h := (rfl)
lemma quadB2_swap : quadB2 h.swap = quadB1 h := (rfl)
lemma quadA1_inv : quadA1 h.inv = quadA1 h := nearFixedPoint_inv _ h.2.1
lemma quadA2_inv : quadA2 h.inv = quadA2 h := nearFixedPoint_inv _ h.2.2.1
lemma quadC1_inv : quadC1 h.inv = quadB1 h :=
  symm <| nearFixedPoint_unique _ (by simp [Perm.mul_apply])
lemma quadC2_inv : quadC2 h.inv = quadB2 h :=
  symm <| nearFixedPoint_unique _ (by simp [Perm.mul_apply])
lemma quadB1_inv : quadB1 h.inv = quadC1 h := by
  rw [quadB1_def, inv_inv, quadC1_inv, delta_quadB1]
lemma quadB2_inv : quadB2 h.inv = quadC2 h := by
  rw [quadB2_def, inv_inv, quadC2_inv, delta_quadB2]
lemma quadA1_conj (γ : Perm (Fin 6)) :
    quadA1 (h.conj γ) = γ (quadA1 h) := nearFixedPoint_conj _ h.eta1_mem_nearDerangements
lemma quadA2_conj (γ : Perm (Fin 6)) :
    quadA2 (h.conj γ) = γ (quadA2 h) := nearFixedPoint_conj _ h.eta2_mem_nearDerangements
lemma quadC1_conj (γ : Perm (Fin 6)) : quadC1 (h.conj γ) = γ (quadC1 h) :=
  symm <| nearFixedPoint_unique _ (by simp [Perm.mul_apply, ← quadB1_def h])
lemma quadC2_conj (γ : Perm (Fin 6)) : quadC2 (h.conj γ) = γ (quadC2 h) :=
  symm <| nearFixedPoint_unique _ (by simp [Perm.mul_apply, ← quadB2_def h])
lemma quadB1_conj (γ : Perm (Fin 6)) : quadB1 (h.conj γ) = γ (quadB1 h) := by
  simp [quadB1_def, quadC1_conj h γ, Perm.mul_apply]
lemma quadB2_conj (γ : Perm (Fin 6)) : quadB2 (h.conj γ) = γ (quadB2 h) := by
  simp [quadB2_def, quadC2_conj h γ, Perm.mul_apply]
lemma quadA1_mul_delta_inv : quadA1 h.mul_delta_inv = quadC1 h := (rfl)
lemma quadA2_mul_delta_inv : quadA2 h.mul_delta_inv = quadC2 h := (rfl)
lemma quadC1_mul_delta_inv : quadC1 h.mul_delta_inv = quadA1 h :=
  symm <| nearFixedPoint_unique _ (by simp)
lemma quadC2_mul_delta_inv : quadC2 h.mul_delta_inv = quadA2 h :=
  symm <| nearFixedPoint_unique _ (by simp)
lemma quadB1_mul_delta_inv : quadB1 h.mul_delta_inv = δ (quadA1 h) := by
  rw [quadB1_def, inv_inv, quadC1_mul_delta_inv]
lemma quadB2_mul_delta_inv : quadB2 h.mul_delta_inv = δ (quadA2 h) := by
  rw [quadB2_def, inv_inv, quadC2_mul_delta_inv]
lemma quadA1_mul_eta1_inv : quadA1 h.mul_eta1_inv = quadA1 h := nearFixedPoint_inv _ h.2.1
lemma quadA2_mul_eta1_inv : quadA2 h.mul_eta1_inv = quadC1 h :=
  symm <| nearFixedPoint_unique _ (by simp [Perm.mul_apply])
lemma quadC1_mul_eta1_inv : quadC1 h.mul_eta1_inv = quadA2 h :=
  symm <| nearFixedPoint_unique _ (by simp)
lemma quadC2_mul_eta1_inv : quadC2 h.mul_eta1_inv = quadC2 h :=
  symm <| nearFixedPoint_unique _ (by simp [Perm.mul_apply])
lemma quadB1_mul_eta1_inv : quadB1 h.mul_eta1_inv = η₁ (quadA2 h) := by
  simp [quadB1_def, quadC1_mul_eta1_inv h, Perm.mul_apply]
lemma quadB2_mul_eta1_inv : quadB2 h.mul_eta1_inv = η₁ (quadB2 h) := by
  simp [quadB2_def, quadC2_mul_eta1_inv h, Perm.mul_apply]
lemma quadA1_mul_eta2_inv : quadA1 h.mul_eta2_inv = quadC2 h :=
  (quadA1_swap _).trans ((quadA2_mul_eta1_inv _).trans (quadC1_swap h))
lemma quadA2_mul_eta2_inv : quadA2 h.mul_eta2_inv = quadA2 h :=
  (quadA2_swap _).trans ((quadA1_mul_eta1_inv _).trans (quadA1_swap h))
lemma quadC1_mul_eta2_inv : quadC1 h.mul_eta2_inv = quadC1 h :=
  (quadC1_swap _).trans ((quadC2_mul_eta1_inv _).trans (quadC2_swap h))
lemma quadC2_mul_eta2_inv : quadC2 h.mul_eta2_inv = quadA1 h :=
  (quadC2_swap _).trans ((quadC1_mul_eta1_inv _).trans (quadA2_swap h))
lemma quadB1_mul_eta2_inv : quadB1 h.mul_eta2_inv = η₂ (quadB1 h) := by
  simp [quadB1_def, quadC1_mul_eta2_inv h, Perm.mul_apply]
lemma quadB2_mul_eta2_inv : quadB2 h.mul_eta2_inv = η₂ (quadA1 h) := by
  simp [quadB2_def, quadC2_mul_eta2_inv h, Perm.mul_apply]

end FixedPointData

section AllSixAndExclusions

private lemma pairwise_of_toFinset_card {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.toFinset.card = l.length → l.Pairwise (· ≠ ·)
  | [], _ => .nil
  | a :: l, h =>
    have ha : a ∉ l.toFinset := fun hm ↦ by
      have := List.toFinset_card_le l
      rw [List.toFinset_cons, Finset.insert_eq_of_mem hm, List.length_cons] at h; omega
    .cons (fun b hb e ↦ ha (e ▸ List.mem_toFinset.mpr hb)) <| pairwise_of_toFinset_card (by
      rw [List.toFinset_cons, Finset.card_insert_of_notMem ha, List.length_cons] at h; omega)
private lemma pairwise6_extract {α : Type*} {a b c d e f : α}
    (h : [a, b, c, d, e, f].Pairwise (· ≠ ·)) : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f) ∧
      (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f) ∧ (c ≠ d ∧ c ≠ e ∧ c ≠ f) ∧ (d ≠ e ∧ d ≠ f) ∧ e ≠ f := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private lemma fixedPointCount_swap_eq_zero {σ : Perm (Fin 6)} {a q : Fin 6} (hσa : σ a ≠ q)
    (hσq : σ q ≠ a) (hfix : ∀ x, x ≠ a → x ≠ q → σ x ≠ x) :
    fixedPointCount σ (Equiv.swap a q) = 0 := by
  rw [fixedPointCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x _
  by_cases hxa : x = a; · simpa [hxa] using hσa
  by_cases hxq : x = q; · simpa [hxq] using hσq
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxq]; exact hfix x hxa hxq

variable {δ η₁ η₂ : Perm (Fin 6)} (h : IsModularQuad δ η₁ η₂)
include h

/-- $D = \{a_1, a_2, b_1, b_2, c_1, c_2\}$. -/
noncomputable def quadD : Finset (Fin 6) :=
  {quadA1 h, quadA2 h, quadB1 h, quadB2 h, quadC1 h, quadC2 h}
/-- $E = \{\delta(a_1), \delta^{-1}(a_1), \eta_2(a_1), \eta_2^{-1}(a_1), a_1, a_2\}$. -/
noncomputable def quadE : Finset (Fin 6) :=
  {δ (quadA1 h), δ⁻¹ (quadA1 h), η₂ (quadA1 h), η₂⁻¹ (quadA1 h), quadA1 h, quadA2 h}
/-- $F = \{\delta(a_2), \delta^{-1}(a_2), \eta_1(a_2), \eta_1^{-1}(a_2), a_1, a_2\}$. -/
noncomputable def quadF : Finset (Fin 6) :=
  {δ (quadA2 h), δ⁻¹ (quadA2 h), η₁ (quadA2 h), η₁⁻¹ (quadA2 h), quadA1 h, quadA2 h}
/-- $G = \{c_1, c_2, b_2, \delta(c_2), \eta_1(b_2), \delta(\eta_1^{-1}(c_2))\}$. -/
noncomputable def quadG : Finset (Fin 6) :=
  {quadC1 h, quadC2 h, quadB2 h, δ (quadC2 h), η₁ (quadB2 h), δ (η₁⁻¹ (quadC2 h))}
/-- $H = \{c_1, c_2, b_1, \delta(c_1), \eta_2(b_1), \delta(\eta_2^{-1}(c_1))\}$. -/
noncomputable def quadH : Finset (Fin 6) :=
  {quadC1 h, quadC2 h, quadB1 h, δ (quadC1 h), η₂ (quadB1 h), δ (η₂⁻¹ (quadC1 h))}
lemma quadD_def : quadD h = {quadA1 h, quadA2 h, quadB1 h, quadB2 h, quadC1 h, quadC2 h} := (rfl)
lemma quadE_def : quadE h =
    {δ (quadA1 h), δ⁻¹ (quadA1 h), η₂ (quadA1 h), η₂⁻¹ (quadA1 h), quadA1 h, quadA2 h} := (rfl)
lemma quadF_def : quadF h =
    {δ (quadA2 h), δ⁻¹ (quadA2 h), η₁ (quadA2 h), η₁⁻¹ (quadA2 h), quadA1 h, quadA2 h} := (rfl)
lemma quadG_def : quadG h =
    {quadC1 h, quadC2 h, quadB2 h, δ (quadC2 h), η₁ (quadB2 h), δ (η₁⁻¹ (quadC2 h))} := (rfl)
lemma quadH_def : quadH h =
    {quadC1 h, quadC2 h, quadB1 h, δ (quadC1 h), η₂ (quadB1 h), δ (η₂⁻¹ (quadC1 h))} := (rfl)

lemma quadE_swap : quadE h.swap = quadF h := by
  ext x; simp [quadE_def, quadF_def, quadA1_swap h, quadA2_swap h]; tauto
lemma quadE_mul_delta_inv : quadE h.mul_delta_inv = quadH h := by
  ext x; simp only [quadE_def, quadH_def, quadA1_mul_delta_inv h, quadA2_mul_delta_inv h,
    Finset.mem_insert, Finset.mem_singleton, inv_inv, mul_inv_rev, Perm.mul_apply, ← quadB1_def]
  tauto
lemma quadF_mul_delta_inv : quadF h.mul_delta_inv = quadG h := by
  ext x; simp only [quadF_def, quadG_def, quadA1_mul_delta_inv h, quadA2_mul_delta_inv h,
    Finset.mem_insert, Finset.mem_singleton, inv_inv, mul_inv_rev, Perm.mul_apply, ← quadB2_def]
  tauto

/-- For any modular quad, `quadE h` has cardinality $6$. -/
theorem IsModularQuad.card_quadE : (quadE h).card = 6 := by
  by_contra hne; obtain ⟨q, _, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_ne (Finset.card_le_univ (quadE h)) (by simpa using hne))
  rw [quadE_def] at hq; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  rcases hq with ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩
  let τ := Equiv.swap (quadA1 h) q
  have ha12 : quadA1 h ≠ quadA2 h := fun e ↦ mem_derangements_iff_forall_ne.mp h.2.2.2.2.2.1
    (quadA1 h) (by rw [Perm.mul_apply, e, eta2_inv_quadA2, ← e, eta1_quadA1])
  have hδτ : fixedPointCount δ τ = 0 := fixedPointCount_swap_eq_zero (Ne.symm hq1)
    (fun e ↦ hq2 (by simpa [Perm.inv_def] using congrArg (⇑δ⁻¹) e))
    fun x _ _ ↦ mem_derangements_iff_forall_ne.mp h.delta_mem_derangements x
  have hη1τ : fixedPointCount η₁ τ = 0 :=
    fixedPointCount_swap_eq_zero (by simpa using Ne.symm hq5)
      (fun e ↦ hq5 (η₁.injective (e.trans (eta1_quadA1 h).symm)))
      fun x hxa _ hx ↦ hxa ((eta1_apply_eq_iff_eq_quadA1 h x).mp hx)
  have hη2τ : fixedPointCount η₂ τ = 1 := (fixedPointCount_eq_one_iff _ _).mpr <|
    mem_nearDerangements_iff.mpr ⟨quadA2 h, by simp [Perm.mul_apply, τ,
      Equiv.swap_apply_of_ne_of_ne ha12.symm (Ne.symm hq6)], fun x hx ↦ by
        simp only [Perm.mul_apply, τ, Equiv.swap_inv] at hx
        rcases eq_or_ne x (quadA1 h) with rfl | hxa1
        · exact absurd (by simpa [Perm.inv_def] using congrArg (⇑η₂⁻¹) hx) hq4
        rcases eq_or_ne x q with rfl | hxq; · exact absurd (by simpa using hx.symm) hq3
        rw [Equiv.swap_apply_of_ne_of_ne hxa1 hxq] at hx
        exact (eta2_apply_eq_iff_eq_quadA2 h x).mp hx⟩
  have hsum := h.even_sum τ
  rw [fixedPointCount_one_swap (Ne.symm hq5), hδτ, hη1τ, hη2τ] at hsum; omega

theorem IsModularQuad.card_quadF : (quadF h).card = 6 := quadE_swap h ▸ h.swap.card_quadE
theorem IsModularQuad.card_quadH : (quadH h).card = 6 :=
  quadE_mul_delta_inv h ▸ h.mul_delta_inv.card_quadE
theorem IsModularQuad.card_quadG : (quadG h).card = 6 :=
  quadF_mul_delta_inv h ▸ h.mul_delta_inv.card_quadF

lemma IsModularQuad.quadE_pairwise_ne : [δ (quadA1 h), δ⁻¹ (quadA1 h), η₂ (quadA1 h),
    η₂⁻¹ (quadA1 h), quadA1 h, quadA2 h].Pairwise (· ≠ ·) :=
  pairwise_of_toFinset_card (by simpa [quadE_def] using h.card_quadE)
lemma IsModularQuad.quadF_pairwise_ne : [δ (quadA2 h), δ⁻¹ (quadA2 h), η₁ (quadA2 h),
    η₁⁻¹ (quadA2 h), quadA1 h, quadA2 h].Pairwise (· ≠ ·) :=
  pairwise_of_toFinset_card (by simpa [quadF_def] using h.card_quadF)
lemma IsModularQuad.quadG_pairwise_ne : [quadC1 h, quadC2 h, quadB2 h, δ (quadC2 h),
    η₁ (quadB2 h), δ (η₁⁻¹ (quadC2 h))].Pairwise (· ≠ ·) :=
  pairwise_of_toFinset_card (by simpa [quadG_def] using h.card_quadG)
lemma IsModularQuad.quadH_pairwise_ne : [quadC1 h, quadC2 h, quadB1 h, δ (quadC1 h),
    η₂ (quadB1 h), δ (η₂⁻¹ (quadC1 h))].Pairwise (· ≠ ·) :=
  pairwise_of_toFinset_card (by simpa [quadH_def] using h.card_quadH)

private lemma a1_ne_d_core : quadA1 h ≠ quadA2 h ∧ quadA1 h ≠ quadB1 h ∧
    quadA1 h ≠ quadB2 h ∧ quadA1 h ≠ quadC1 h ∧ quadA1 h ≠ quadC2 h := by
  have hE := pairwise6_extract h.quadE_pairwise_ne
  have hG := pairwise6_extract h.quadG_pairwise_ne
  have ha1b1 : quadA1 h ≠ quadB1 h := fun e ↦ mem_derangements_iff_forall_ne.mp
    h.delta_mem_derangements (quadB1 h) (by rw [delta_quadB1, ← eta1_quadB1 h, ← e, eta1_quadA1])
  exact ⟨hE.2.2.2.2, ha1b1, fun e ↦ hG.2.2.1.2.1 (by rw [← e, eta1_quadA1]),
    fun e ↦ ha1b1 (by rw [← eta1_inv_quadA1 h, e, eta1_inv_quadC1]),
    fun e ↦ hG.2.2.2.1.2 (by rw [← e, eta1_inv_quadA1])⟩

/-- For any modular quad, `quadD h` has cardinality $6$. -/
theorem IsModularQuad.card_quadD : (quadD h).card = 6 := by
  have h1 := a1_ne_d_core h; have h2 := a1_ne_d_core h.swap
  rw [quadA1_swap h, quadA2_swap h, quadB1_swap h, quadB2_swap h, quadC1_swap h,
    quadC2_swap h] at h2
  have hG := pairwise6_extract h.quadG_pairwise_ne
  have hH := pairwise6_extract h.quadH_pairwise_ne
  have hb1b2 : quadB1 h ≠ quadB2 h := fun e ↦ hH.2.1.2.2.1 (by rw [← eta2_quadB2 h, ← e])
  rw [quadD_def, Finset.card_insert_of_notMem (by simp [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1,
      h1.2.2.2.2]), Finset.card_insert_of_notMem (by simp [h2.2.1, h2.2.2.1, h2.2.2.2.1,
      h2.2.2.2.2]), Finset.card_insert_of_notMem (by simp [hb1b2, hH.1.2.1.symm,
      hH.2.1.1.symm]), Finset.card_insert_of_notMem (by simp [hG.1.2.1.symm, hG.2.1.1.symm]),
    Finset.card_pair hG.1.1]

lemma IsModularQuad.quadD_pairwise_ne :
    [quadA1 h, quadA2 h, quadB1 h, quadB2 h, quadC1 h, quadC2 h].Pairwise (· ≠ ·) :=
  pairwise_of_toFinset_card (by simpa [quadD_def] using h.card_quadD)

/-- For any modular quad, the five sets `quadD`, `quadE`, `quadF`, `quadG`, `quadH` each have
six distinct elements. -/
theorem lem_allsix : (quadD h).card = 6 ∧ (quadE h).card = 6 ∧
    (quadF h).card = 6 ∧ (quadG h).card = 6 ∧ (quadH h).card = 6 :=
  ⟨h.card_quadD, h.card_quadE, h.card_quadF, h.card_quadG, h.card_quadH⟩

theorem IsModularQuad.not_forall_delta_delta_eq : ¬ ∀ x : Fin 6, δ (δ x) = x := fun h2 ↦
  (pairwise6_extract h.quadE_pairwise_ne).1.1 (by simpa [Perm.inv_def] using h2 (δ⁻¹ (quadA1 h)))
theorem IsModularQuad.not_orderOf_two : orderOf δ ≠ 2 := fun ho ↦
  h.not_forall_delta_delta_eq fun x ↦ by
    have hp : δ * δ = 1 := by rw [← sq, ← ho, pow_orderOf_eq_one]
    simpa [Perm.mul_apply] using congrArg (· x) hp
/-- Exclusion of $(2, 2, 2)$-cycles: $\delta.\mathrm{cycleType} \neq \{2, 2, 2\}$. -/
theorem IsModularQuad.cycleType_ne_two_two_two : δ.cycleType ≠ ({2, 2, 2} : Multiset ℕ) :=
  fun hcyc ↦ h.not_orderOf_two (by
    rw [← Equiv.Perm.lcm_cycleType, hcyc]; simp [Multiset.insert_eq_cons])

/-- Membership constraint $b_2 \in \{\delta(a_1), \eta_2(a_1)\}$. -/
theorem IsModularQuad.b2_mem : quadB2 h ∈ ({δ (quadA1 h), η₂ (quadA1 h)} : Finset (Fin 6)) := by
  have hmem : quadB2 h ∈ quadE h :=
    Finset.eq_univ_of_card _ (h.card_quadE.trans (Fintype.card_fin 6).symm) ▸ Finset.mem_univ _
  have hD := pairwise6_extract h.quadD_pairwise_ne
  rw [quadE_def] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  rcases hmem with h1 | h2 | h3 | h4 | h5 | h6
  exacts [Or.inl h1, absurd (by rw [← delta_quadB2 h, h2]; simp) hD.1.2.2.2.2.symm, Or.inr h3,
    absurd (by rw [← eta2_quadB2 h, h4]; simp) hD.1.2.2.2.2.symm,
    absurd h5 hD.1.2.2.1.symm, absurd h6 hD.2.1.2.1.symm]
theorem IsModularQuad.c2_mem :
    quadC2 h ∈ ({δ⁻¹ (quadA1 h), η₂⁻¹ (quadA1 h)} : Finset (Fin 6)) := by
  have hm := h.inv.b2_mem; rwa [quadB2_inv h, quadA1_inv h] at hm
theorem IsModularQuad.b1_mem : quadB1 h ∈ ({δ (quadA2 h), η₁ (quadA2 h)} : Finset (Fin 6)) := by
  have hm := h.swap.b2_mem; rwa [quadB2_swap h, quadA1_swap h] at hm
theorem IsModularQuad.c1_mem :
    quadC1 h ∈ ({δ⁻¹ (quadA2 h), η₁⁻¹ (quadA2 h)} : Finset (Fin 6)) := by
  have hm := h.swap.c2_mem; rwa [quadC2_swap h, quadA1_swap h] at hm

private lemma sigma_action_fst : δ (quadA1 h) = quadB2 h ∨ δ (quadC2 h) = quadA1 h := by
  by_contra! hcon
  have hm1 := h.b2_mem; have hm2 := h.c2_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  have hη2c2 : η₂ (quadC2 h) = quadA1 h := by
    simpa [Perm.inv_def] using
      congrArg η₂ (hm2.resolve_left fun e ↦ hcon.2 (by simpa using congrArg δ e))
  have hD := pairwise6_extract h.quadD_pairwise_ne
  have hb1D : η₂ (quadB1 h) ∈ quadD h :=
    Finset.eq_univ_of_card _ (h.card_quadD.trans (Fintype.card_fin 6).symm) ▸ Finset.mem_univ _
  simp only [quadD_def, Finset.mem_insert, Finset.mem_singleton] at hb1D
  rcases hb1D with h1 | h2 | h3 | h4 | h5 | h6
  exacts [absurd (η₂.injective (h1.trans hη2c2.symm)) hD.2.2.1.2.2,
    absurd (η₂.injective (h2.trans (eta2_quadA2 h).symm)) hD.2.1.1.symm,
    absurd ((eta2_apply_eq_iff_eq_quadA2 h _).mp h3) hD.2.1.1.symm,
    absurd (η₂.injective (h4.trans (hm1.resolve_left hcon.1.symm))) hD.1.2.1.symm,
    mem_derangements_iff_forall_ne.mp h.eta2_mul_eta1_inv_mem_derangements (quadC1 h)
      (by simp [Perm.mul_apply, h5]),
    absurd (η₂.injective (h6.trans (eta2_quadB2 h).symm)) hD.2.2.1.1]

/-- For any modular quad, $\delta(a_1) = b_2$ or $\delta(c_2) = a_1$, and $\delta(a_2) = b_1$ or
$\delta(c_1) = a_2$. -/
theorem IsModularQuad.sigma_action :
    (δ (quadA1 h) = quadB2 h ∨ δ (quadC2 h) = quadA1 h) ∧
      (δ (quadA2 h) = quadB1 h ∨ δ (quadC1 h) = quadA2 h) :=
  ⟨sigma_action_fst h, by
    simpa only [quadA1_swap h, quadB2_swap h, quadC2_swap h] using sigma_action_fst h.swap⟩

/-- Up to inverting all elements of the modular quad, we may assume $\delta(a_1) = b_2$,
preserving the cycle type and conjugacy class of $\delta$. -/
theorem IsModularQuad.exists_wlog_delta_a1_eq_b2 :
    ∃ δ' η₁' η₂' : Equiv.Perm (Fin 6), ∃ h' : IsModularQuad δ' η₁' η₂',
      (δ' = δ ∨ δ' = δ⁻¹) ∧ δ'.cycleType = δ.cycleType ∧ IsConj δ' δ ∧
        δ' (quadA1 h') = quadB2 h' := by
  rcases h.sigma_action.1 with h1 | h2
  · exact ⟨δ, η₁, η₂, h, Or.inl rfl, rfl, IsConj.refl δ, h1⟩
  · refine ⟨δ⁻¹, η₁⁻¹, η₂⁻¹, h.inv, Or.inr rfl, Equiv.Perm.cycleType_inv δ,
      Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv δ), ?_⟩
    rw [quadA1_inv h, quadB2_inv h]; simpa [Perm.inv_def] using congrArg (⇑δ⁻¹) h2.symm

/-- Exclusion of $(2, 4)$-cycles: $\delta.\mathrm{cycleType} \neq \{2, 4\}$. -/
theorem IsModularQuad.cycleType_ne_two_four : δ.cycleType ≠ ({2, 4} : Multiset ℕ) := by
  intro hcyc; obtain ⟨δ', _, _, h', _, hcyc', _, hδ'ab⟩ := h.exists_wlog_delta_a1_eq_b2
  have ho : orderOf δ' = 4 := by rw [← Equiv.Perm.lcm_cycleType, hcyc', hcyc]; simp only
    [Multiset.insert_eq_cons, Multiset.lcm_cons]; decide
  have hpow4 (x : Fin 6) : δ' (δ' (δ' (δ' x))) = x := by
    have hp : δ' ^ 2 * δ' ^ 2 = 1 := by
      rw [← pow_add, show 2 + 2 = orderOf δ' from ho.symm, pow_orderOf_eq_one]
    simpa [sq, Perm.mul_apply] using congrArg (· x) hp
  let a₁ := quadA1 h'; let a₂ := quadA2 h'
  have hδ'ne := mem_derangements_iff_forall_ne.mp h'.delta_mem_derangements
  have hE := pairwise6_extract h'.quadE_pairwise_ne
  let S : Finset (Fin 6) := {a₁, δ' a₁, δ' (δ' a₁), δ'⁻¹ a₁}
  have hS4 : S.card = 4 := by
    have hx23 : δ' (δ' a₁) ≠ δ'⁻¹ a₁ :=
      fun e ↦ hδ'ne a₁ (by simpa [hpow4] using (congrArg (fun z ↦ δ' (δ' z)) e).symm)
    rw [Finset.card_insert_of_notMem ?_, Finset.card_insert_of_notMem ?_, Finset.card_pair hx23]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨(hδ'ne _).symm, hE.1.1⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hδ'ne a₁).symm, fun (e : a₁ = δ' (δ' a₁)) ↦
        hE.1.1 (by simpa [a₁] using congrArg (⇑δ'⁻¹) e.symm),
        fun e ↦ hδ'ne a₁ (by simpa using congrArg (⇑δ') e)⟩
  have hSc {x} (hx : x ∉ S) : δ' x ∉ S := fun hδx ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hδx; push Not at hx
    rcases hδx with h0 | h1 | h2 | h3
    exacts [hx.2.2.2 (by simpa [Perm.inv_def] using congrArg (⇑δ'⁻¹) h0),
      hx.1 (δ'.injective h1), hx.2.1 (δ'.injective h2), hx.2.2.1 (δ'.injective (h3.trans
        (by simpa [Perm.inv_def] using congrArg (⇑δ'⁻¹) (hpow4 a₁).symm)))]
  have ha2_in_S : a₂ ∈ S := by
    by_contra ha2_nS
    have hle := Finset.card_le_card (show {a₂, δ' a₂, δ' (δ' a₂)} ⊆ Finset.univ \ S by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_sdiff,
        Finset.mem_univ, true_and]; exact ⟨ha2_nS, hSc ha2_nS, hSc (hSc ha2_nS)⟩)
    rw [Finset.card_insert_of_notMem ?_, Finset.card_pair (fun e ↦ hδ'ne a₂
      (δ'.injective e.symm)), Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hS4] at hle; · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hδ'ne a₂).symm, fun (e : a₂ = δ' (δ' a₂)) ↦
        (pairwise6_extract h'.quadF_pairwise_ne).1.1
          (by simpa [a₂] using congrArg (⇑δ'⁻¹) e.symm)⟩
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha2_in_S
  rcases ha2_in_S with h0 | h1 | h2 | h3
  exacts [absurd h0.symm hE.2.2.2.2, absurd h1.symm hE.1.2.2.2.2,
    (pairwise6_extract h'.quadD_pairwise_ne).2.1.2.2.2
      (by dsimp only [a₂, a₁] at h2; rw [h2, hδ'ab, delta_quadB2 h']),
    absurd h3.symm hE.2.1.2.2.2]

end AllSixAndExclusions
end Papers.arxiv_2407_14155
