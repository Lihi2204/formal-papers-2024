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

import PaperLib.Combinatorics.LatinSquare.Order5
import Mathlib.Tactic.FinCases

/-!
# Maximal Cliques in $X_5$

Formalizes Section 3.3 ("Maximal cliques in $X_5$") of `arXiv:2407.14155` (`s6proof.tex:629-711`).

## Source correspondence (`s6proof.tex`)
* `s6proof.tex:636-639` (`\label{cor:X5}`) — `cor_X5_nonClique`, `cor_X5`.
* `s6proof.tex:643-646` — `not_four_odd_derangements_fin5`, `not_forall_odd_derangements_fin5`.
* `s6proof.tex:660-668` — `not_two_odd_and_fiveCycle_fin5`,
  `not_odd_derangement_of_areDisconnected_fin5`.
* `s6proof.tex:673-697` — `not_forall_isMaximalClique_powers_fin5`,
  `eq_powers_fiveCycle_of_areDisconnected_fin5`,
  `exists_fiveCycle_translation_of_areDisconnected_fin5`.
* `s6proof.tex:699-710` — `fixedPointCountSpan`, `finrank_fixedPointCountSpan_powers_fin5`,
  `finrank_restrict_fixedPointCount_fin5`, `exists_areDisconnected_fin5`.

## Formalization notes
`s6proof.tex:673-678` omits the disconnected-partner hypothesis when claiming every maximal
clique in $X_5$ containing `1` is powers of a $5$-cycle. `not_forall_isMaximalClique_powers_fin5`
refutes this via `(rowClique (LatinSquare.order5Rep 1)).toFinset`;
`eq_powers_fiveCycle_of_areDisconnected_fin5` proves the sharp repair under `AreDisconnected`.
-/

public section

namespace Papers.arxiv_2407_14155

open Equiv SimpleGraph

private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Modular non-clique linear dependencies over `ZMod 5` for disconnected maximal cliques
`C, C'` in `derangementGraph 5`. -/
theorem cor_X5_nonClique {C C' : Finset (Equiv.Perm (Fin 5))}
    (hC : IsMaximalClique (derangementGraph 5) C)
    (hC' : IsMaximalClique (derangementGraph 5) C')
    (hdisc : AreDisconnected (derangementGraph 5) C C') :
    ∃ f : Fin 2 → ↥(C ∪ C') → ZMod 5, LinearIndependent (ZMod 5) f ∧
      Disjoint (Submodule.span (ZMod 5) (Set.range f))
        (Submodule.span (ZMod 5)
          {fun σ ↦ if σ.1 ∈ C then 1 else 0, fun σ ↦ if σ.1 ∈ C' then 1 else 0}) ∧
      ∀ i τ, ∑ σ : ↥(C ∪ C'), f i σ * (fixedPointCount σ.1 τ : ZMod 5) = 0 :=
  exists_nonClique_deps_of_areDisconnected (F := ZMod 5) (N := 5) (k := 2) (by decide)
    (by rw [ZMod.ringChar_zmod_n]) hC hC' hdisc (by decide)

/-- Disconnected maximal cliques `C, C'` in `derangementGraph 5` yield two distinct
non-constant functions `f₁, f₂ : ↥(C ∪ C') → Fin 5` annihilating all fixed-point-count vectors
modulo `5`. -/
theorem cor_X5 {C C' : Finset (Equiv.Perm (Fin 5))}
    (hC : IsMaximalClique (derangementGraph 5) C)
    (hC' : IsMaximalClique (derangementGraph 5) C')
    (hdisc : AreDisconnected (derangementGraph 5) C C') :
    ∃ f₁ f₂ : ↥(C ∪ C') → Fin 5,
      f₁ ≠ f₂ ∧ (∃ a b : ↥(C ∪ C'), f₁ a ≠ f₁ b) ∧ (∃ a b : ↥(C ∪ C'), f₂ a ≠ f₂ b) ∧
      (∀ τ : Equiv.Perm (Fin 5),
        (∑ σ : ↥(C ∪ C'), (f₁ σ : ℕ) * fixedPointCount σ.1 τ) % 5 = 0) ∧
      (∀ τ : Equiv.Perm (Fin 5),
        (∑ σ : ↥(C ∪ C'), (f₂ σ : ℕ) * fixedPointCount σ.1 τ) % 5 = 0) := by
  obtain ⟨f, hlin, hdisj, hsum⟩ := cor_X5_nonClique hC hC' hdisc
  have hdisjCC' := disjoint_of_areDisconnected_of_isMaximalClique (by decide) hC hdisc
  let lift : Fin 2 → ↥(C ∪ C') → Fin 5 := fun i σ ↦ ⟨(f i σ).val, ZMod.val_lt _⟩
  have hnc (i : Fin 2) : ∃ a b : ↥(C ∪ C'), lift i a ≠ lift i b := by
    by_contra! hconst
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by rw [card_eq_of_isMaximalClique hC]; decide)
    let c₀ := f i ⟨a₀, Finset.mem_union_left C' ha₀⟩
    have hconst' : f i = fun _ ↦ c₀ := funext fun x ↦
      ZMod.val_injective 5 (congrArg Fin.val (hconst x ⟨a₀, Finset.mem_union_left C' ha₀⟩))
    refine hlin.ne_zero i (Submodule.disjoint_def.mp hdisj _ (Submodule.subset_span ⟨i, rfl⟩)
      (hconst' ▸ by
        rw [show (fun _ : ↥(C ∪ C') ↦ c₀) = c₀ •
            ((fun σ ↦ if σ.1 ∈ C then 1 else 0) + (fun σ ↦ if σ.1 ∈ C' then 1 else 0)) by
          ext σ; rcases Finset.mem_union.mp σ.2 with h | h
          · simp [h, Finset.disjoint_left.mp hdisjCC' h]
          · simp [h, Finset.disjoint_right.mp hdisjCC' h]]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))))
  have hmod (i : Fin 2) (τ : Perm (Fin 5)) :
      (∑ σ : ↥(C ∪ C'), (lift i σ : ℕ) * fixedPointCount σ.1 τ) % 5 = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    simpa [lift, Nat.cast_sum, ZMod.natCast_zmod_val] using hsum i τ
  exact ⟨lift 0, lift 1, fun h ↦ absurd (hlin.injective (funext fun σ ↦
      ZMod.val_injective 5 (congrArg Fin.val (congrFun h σ)))) (by decide),
    hnc 0, hnc 1, hmod 0, hmod 1⟩

private abbrev fp5 (σ τ : Perm (Fin 5)) : ℕ := (Finset.univ.filter fun x ↦ σ x = τ x).card
private abbrev adj5 (σ τ : Perm (Fin 5)) : Prop := ∀ x : Fin 5, σ x ≠ τ x
private lemma adj5_iff {σ τ : Perm (Fin 5)} :
    (derangementGraph 5).Adj σ τ ↔ adj5 σ τ := derangementGraph_adj_iff_forall_ne
private lemma fp5_eq {σ τ} : fixedPointCount σ τ = fp5 σ τ := fixedPointCount_def σ τ
private lemma conj_pow_inv {G : Type*} [Group G] (γ x : G) (n : ℕ) :
    (γ⁻¹ * x * γ) ^ n = γ⁻¹ * x ^ n * γ := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, ih, pow_succ]; group

private def listAt5 (l : List (Fin 5)) (x : Fin 5) : Fin 5 := l.getD x.1 0
private lemma forall_perm5_of_list_all {P : (Fin 5 → Fin 5) → Bool}
    (hall : (List.finRange 5).permutations'.all (fun l ↦ P (listAt5 l)) = true)
    (τ : Perm (Fin 5)) : P τ = true := by
  have hmem := (List.all_eq_true.mp hall) _ (List.mem_permutations'.mpr τ.map_finRange_perm)
  rwa [show listAt5 (List.map τ (List.finRange 5)) = τ from
    funext fun x ↦ by fin_cases x <;> rfl] at hmem

private def isAdj5b (g f : Fin 5 → Fin 5) : Bool := (List.finRange 5).all fun x ↦ g x != f x
private def hasSq5b (f : Fin 5 → Fin 5) : Bool := (List.finRange 5).any fun x ↦ f (f x) == x
private def eq5b (f g : Fin 5 → Fin 5) : Bool := (List.finRange 5).all fun x ↦ f x == g x
private lemma isAdj5b_true_iff {g f : Fin 5 → Fin 5} : isAdj5b g f = true ↔ ∀ x, g x ≠ f x := by
  simp [isAdj5b, List.all_eq_true, List.mem_finRange]
private lemma hasSq5b_true_iff {f : Fin 5 → Fin 5} : hasSq5b f = true ↔ ∃ x, f (f x) = x := by
  simp [hasSq5b, List.any_eq_true, List.mem_finRange]
private lemma hasSq5b_false_iff {f : Fin 5 → Fin 5} : hasSq5b f = false ↔ ∀ x, f (f x) ≠ x := by
  simp [hasSq5b, List.mem_finRange]
private lemma eq5b_true_iff {τ σ : Perm (Fin 5)} : eq5b τ σ = true ↔ τ = σ := by
  simp [eq5b, List.all_eq_true, List.mem_finRange, Perm.ext_iff]

private lemma cycleType_fin5_of_mem_derangements {σ : Perm (Fin 5)}
    (hσ : σ ∈ derangements (Fin 5)) : σ.cycleType = {5} ∨ σ.cycleType = {2, 3} := by
  have hsum : σ.cycleType.sum = 5 := by
    simpa only [Fintype.card_fin] using Perm.mem_derangements_iff_sum_cycleType_eq_card.mp hσ
  have hge : ∀ c ∈ σ.cycleType, 2 ≤ c := fun _ hc ↦ Perm.two_le_of_mem_cycleType hc
  have hle := Multiset.card_nsmul_le_sum hge; simp only [smul_eq_mul, hsum] at hle
  have hne : σ.cycleType.card ≠ 0 := fun h ↦ by
    rw [Multiset.card_eq_zero.mp h, Multiset.sum_zero] at hsum; omega
  rcases (by omega : σ.cycleType.card = 1 ∨ σ.cycleType.card = 2) with h1 | h2
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1; rw [ha, Multiset.sum_singleton] at hsum
    exact Or.inl (by rw [ha, hsum])
  · obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp h2
    have ha := hge a (hab ▸ by simp); have hb := hge b (hab ▸ by simp)
    rw [hab, Multiset.sum_pair] at hsum
    rcases (by omega : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inr hab, Or.inr (hab.trans (Multiset.pair_comm 3 2))]

private lemma cycleType_eq_five_iff_sign_eq_one {σ : Perm (Fin 5)}
    (hσ : σ ∈ derangements (Fin 5)) : σ.cycleType = {5} ↔ Perm.sign σ = 1 :=
  ⟨fun h ↦ by rw [Perm.sign_of_cycleType, h]; decide, fun h ↦
    (cycleType_fin5_of_mem_derangements hσ).elim id fun h23 ↦ by
      rw [Perm.sign_of_cycleType, h23] at h; exact absurd h (by decide)⟩

private lemma cycleType_eq_two_three_iff_sign_eq_neg_one {σ : Perm (Fin 5)}
    (hσ : σ ∈ derangements (Fin 5)) : σ.cycleType = {2, 3} ↔ Perm.sign σ = -1 :=
  ⟨fun h ↦ by rw [Perm.sign_of_cycleType, h]; decide, fun h ↦
    (cycleType_fin5_of_mem_derangements hσ).elim (fun h5 ↦ by
      rw [Perm.sign_of_cycleType, h5] at h; exact absurd h (by decide)) id⟩

private lemma cycleType_eq_five_iff_forall_sq_ne {σ : Perm (Fin 5)}
    (hσ : σ ∈ derangements (Fin 5)) : σ.cycleType = {5} ↔ ∀ x : Fin 5, σ (σ x) ≠ x := by
  refine ⟨fun h5 x hx ↦ ?_, fun hne ↦ ?_⟩
  · have hp5 := Perm.pow_prime_eq_one_iff.mpr fun c hc ↦ by
      rw [h5, Multiset.mem_singleton] at hc; exact hc
    have h5x : σ (σ (σ (σ (σ x)))) = x := by
      simpa [pow_succ, Perm.mul_apply] using congrArg (· x) hp5
    rw [show σ (σ (σ (σ x))) = x by rw [hx, hx]] at h5x
    exact mem_derangements_iff_forall_ne.mp hσ x h5x
  · have h5b := forall_perm5_of_list_all (P := fun f ↦
      !(isAdj5b f ⇑(1 : Perm (Fin 5)) && !hasSq5b f) ||
        (List.finRange 5).all fun x ↦ f (f (f (f (f x)))) == x) (by decide) σ
    have hd : isAdj5b σ ⇑(1 : Perm (Fin 5)) = true :=
      isAdj5b_true_iff.mpr (mem_derangements_iff_forall_ne.mp hσ)
    simp only [hd, hasSq5b_false_iff.mpr hne, Bool.not_false, Bool.true_and, Bool.not_true,
      Bool.false_or, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at h5b
    have hsp := congrArg Perm.sign (Perm.ext fun x ↦ by
      simpa [pow_succ, Perm.mul_apply] using h5b x : σ ^ 5 = 1)
    rw [map_pow, map_one] at hsp
    exact (cycleType_eq_five_iff_sign_eq_one hσ).mpr ((Int.units_eq_one_or _).resolve_right
      fun h ↦ by rw [h] at hsp; exact absurd hsp (by decide))

private lemma mem_derangements_fin5_sign_neg_one_iff {σ : Perm (Fin 5)} :
    (σ ∈ derangements (Fin 5) ∧ Perm.sign σ = -1) ↔ adj5 σ 1 ∧ ∃ x : Fin 5, σ (σ x) = x := by
  refine ⟨fun ⟨hd, hs⟩ ↦ ⟨mem_derangements_iff_forall_ne.mp hd, by
      by_contra! hne
      exact absurd ((cycleType_eq_five_iff_sign_eq_one hd).mp
        ((cycleType_eq_five_iff_forall_sq_ne hd).mpr hne)) (by rw [hs]; decide)⟩,
    fun ⟨hd, ⟨x, hx⟩⟩ ↦ have hd' := mem_derangements_iff_forall_ne.mpr hd; ⟨hd',
      (Int.units_eq_one_or _).resolve_left fun h1 ↦ (cycleType_eq_five_iff_forall_sq_ne
        hd').mp ((cycleType_eq_five_iff_sign_eq_one hd').mpr h1) x hx⟩⟩

private lemma finRotate5_pow_eq_addRight (k : Fin 5) : finRotate 5 ^ k.1 = Equiv.addRight k :=
  Perm.ext fun x ↦ by fin_cases k <;> fin_cases x <;> rfl

private def oddRef5 : Perm (Fin 5) := Equiv.swap 4 0 * (Equiv.swap 1 2 * Equiv.swap 2 3)
private def oddAlphaVec : Fin 3 → Perm (Fin 5)
  | 0 => Equiv.swap 0 1 * (Equiv.swap 2 4 * Equiv.swap 4 3)
  | 1 => Equiv.swap 0 2 * (Equiv.swap 1 3 * Equiv.swap 3 4)
  | 2 => Equiv.swap 0 3 * (Equiv.swap 1 4 * Equiv.swap 4 2)
private def oddBetaVec : Fin 3 → Perm (Fin 5)
  | 0 => Equiv.swap 4 1 * (Equiv.swap 0 3 * Equiv.swap 3 2)
  | 1 => Equiv.swap 4 2 * (Equiv.swap 0 1 * Equiv.swap 1 3)
  | 2 => Equiv.swap 4 3 * (Equiv.swap 0 2 * Equiv.swap 2 1)

private lemma oddRef5_cycleType : oddRef5.cycleType = {2, 3} := by
  have h := (@mem_derangements_fin5_sign_neg_one_iff oddRef5).mpr ⟨by decide, ⟨0, by decide⟩⟩
  exact (cycleType_eq_two_three_iff_sign_eq_neg_one h.1).mpr h.2

private lemma odd_adj_oddRef5_mem (τ : Perm (Fin 5))
    (hder : adj5 τ 1) (h2 : ∃ x : Fin 5, τ (τ x) = x) (hadj : adj5 oddRef5 τ) :
    (∃ i : Fin 3, τ = oddAlphaVec i) ∨ (∃ j : Fin 3, τ = oddBetaVec j) := by
  have hall := forall_perm5_of_list_all (P := fun f ↦
    !(isAdj5b f ⇑(1 : Perm (Fin 5)) && hasSq5b f && isAdj5b oddRef5 f) ||
      ((List.finRange 3).any fun i ↦ eq5b f (oddAlphaVec i)) ||
      ((List.finRange 3).any fun j ↦ eq5b f (oddBetaVec j))) (by decide) τ
  simpa only [isAdj5b_true_iff.mpr hder, hasSq5b_true_iff.mpr h2, isAdj5b_true_iff.mpr hadj,
    Bool.true_and, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    List.mem_finRange, true_and, eq5b_true_iff] using hall

/-- If `C` and `C'` are disconnected maximal cliques in `derangementGraph 5` with `1 ∈ C`, then
`C` contains fewer than `4` odd permutations (hence fewer than `4` odd derangements). -/
theorem not_four_odd_derangements_fin5 {C C' : Finset (Equiv.Perm (Fin 5))}
    (hC : IsMaximalClique (derangementGraph 5) C)
    (hC' : IsMaximalClique (derangementGraph 5) C')
    (hdisc : AreDisconnected (derangementGraph 5) C C')
    (h1 : (1 : Equiv.Perm (Fin 5)) ∈ C) :
    (C.filter (fun σ ↦ Equiv.Perm.sign σ = -1)).card < 4 := by
  by_contra! hle
  let Codd := C.filter (fun σ ↦ Perm.sign σ = -1)
  have h1not : (1 : Perm (Fin 5)) ∉ Codd := by simp [Codd]
  have hCodd_eq : Codd = C.erase 1 := Finset.eq_of_subset_of_card_le
    (fun σ hσ ↦ Finset.mem_erase.mpr ⟨fun h ↦ h1not (h ▸ hσ), (Finset.mem_filter.mp hσ).1⟩)
    (by rw [Finset.card_erase_of_mem h1, card_eq_of_isMaximalClique hC]; omega)
  obtain ⟨σ₁, hσ₁_mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) hle)
  obtain ⟨hσ₁C, hσ₁s⟩ := Finset.mem_filter.mp hσ₁_mem
  have hσ₁der : σ₁ ∈ derangements (Fin 5) := by
    simpa using derangementGraph_adj_iff_mem_derangements.mp
      (hC.isClique hσ₁C h1 fun h ↦ h1not (h ▸ hσ₁_mem))
  obtain ⟨γ, hγ⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr
    (by rw [(cycleType_eq_two_three_iff_sign_eq_neg_one hσ₁der).mpr hσ₁s, oddRef5_cycleType] :
      σ₁.cycleType = oddRef5.cycleType))
  let C₁ := C.image (fun τ ↦ γ * τ * γ⁻¹); let C₁' := C'.image (fun τ ↦ γ * τ * γ⁻¹)
  have hC₁ := isMaximalClique_derangementGraph_image_conj hC γ
  have hC₁' := isMaximalClique_derangementGraph_image_conj hC' γ
  have h1₁ : (1 : Perm (Fin 5)) ∈ C₁ := Finset.mem_image.mpr ⟨1, h1, by group⟩
  have hoddRef₁ : oddRef5 ∈ C₁ := Finset.mem_image.mpr ⟨σ₁, hσ₁C, hγ⟩
  let R := (C₁.erase 1).erase oddRef5
  have hR_mem : ∀ τ ∈ R, (∃ i, τ = oddAlphaVec i) ∨ (∃ j, τ = oddBetaVec j) := fun τ hτ ↦ by
    obtain ⟨hτ_ref, hτ_1, hτC₁⟩ := by simpa only [Finset.mem_erase, R] using hτ
    obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hτC₁
    obtain ⟨hd, h2⟩ := mem_derangements_fin5_sign_neg_one_iff.mp
      ⟨by simpa using derangementGraph_adj_iff_mem_derangements.mp (hC₁.isClique hτC₁ h1₁ hτ_1),
       by simp [(Finset.mem_filter.mp (hCodd_eq.symm ▸ Finset.mem_erase.mpr
         ⟨fun h ↦ hτ_1 (by subst h; group), hσC⟩)).2]⟩
    exact odd_adj_oddRef5_mem _ hd h2 (adj5_iff.mp (hC₁.isClique hoddRef₁ hτC₁ hτ_ref.symm))
  have hsplit : (∀ τ ∈ R, ∃ i, τ = oddAlphaVec i) ∨ (∀ τ ∈ R, ∃ j, τ = oddBetaVec j) := by
    by_contra hmix; simp only [not_or, not_forall, not_exists] at hmix
    obtain ⟨⟨τ₁, hτ₁, hnotA⟩, ⟨τ₂, hτ₂, hnotB⟩⟩ := hmix
    rcases hR_mem τ₁ hτ₁ with ⟨i, hi⟩ | ⟨j, rfl⟩; · exact hnotA i hi
    rcases hR_mem τ₂ hτ₂ with ⟨i, rfl⟩ | ⟨k, hk⟩; swap; · exact hnotB k hk
    exact (by fin_cases i <;> fin_cases j <;> decide :
        ¬ adj5 (oddAlphaVec i) (oddBetaVec j))
      (adj5_iff.mp (hC₁.isClique (Finset.mem_erase.mp (Finset.mem_erase.mp hτ₂).2).2
        (Finset.mem_erase.mp (Finset.mem_erase.mp hτ₁).2).2 fun h ↦ hnotA i h.symm))
  have hfp : ∀ τ ∈ C₁, ∀ ω ∈ C₁', fp5 τ ω = 1 := fun τ hτ ω hω ↦ fp5_eq ▸
    (fixedPointCount_eq_one_iff τ ω).mpr (mul_inv_mem_nearDerangements_of_areDisconnected
      hC₁' (areDisconnected_derangementGraph_image_conj hdisc γ) hτ hω)
  have hcontra (V : Fin 3 → Perm (Fin 5)) (hV : ∀ τ ∈ R, ∃ i, τ = V i)
      (hle3 : (Finset.univ.filter fun ω ↦ fp5 1 ω = 1 ∧ fp5 oddRef5 ω = 1 ∧
        ∀ i, fp5 (V i) ω = 1).card ≤ 3) : False := by
    have hR_eq : R = Finset.univ.image V := Finset.eq_of_subset_of_card_le
      (fun τ hτ ↦ let ⟨i, hi⟩ := hV τ hτ; Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
      (by have := Finset.card_image_le (f := V) (s := Finset.univ)
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, hoddRef₁⟩),
            Finset.card_erase_of_mem h1₁, card_eq_of_isMaximalClique hC₁]
          simp only [Finset.card_fin] at this; omega)
    have := (Finset.card_le_card fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ ω,
      hfp 1 h1₁ ω hω, hfp oddRef5 hoddRef₁ ω hω, fun i ↦ hfp (V i) (Finset.mem_erase.mp
        (Finset.mem_erase.mp (hR_eq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).2).2
        ω hω⟩).trans hle3
    rw [card_eq_of_isMaximalClique hC₁'] at this; omega
  exact hsplit.elim (fun hA ↦ hcontra oddAlphaVec hA (by decide))
    (fun hB ↦ hcontra oddBetaVec hB (by decide))

/-- A maximal clique `C` in `derangementGraph 5` containing `1` with a disconnected partner `C'`
cannot have all four non-identity elements odd. -/
theorem not_forall_odd_derangements_fin5 {C C' : Finset (Equiv.Perm (Fin 5))}
    (hC : IsMaximalClique (derangementGraph 5) C)
    (hC' : IsMaximalClique (derangementGraph 5) C')
    (hdisc : AreDisconnected (derangementGraph 5) C C')
    (h1 : (1 : Equiv.Perm (Fin 5)) ∈ C) :
    ¬ (∀ σ ∈ C, σ ≠ 1 → Equiv.Perm.sign σ = -1) := fun h ↦ by
  have := (Finset.card_le_card fun σ hσ ↦ let ⟨hne, hσC⟩ := Finset.mem_erase.mp hσ
    Finset.mem_filter.mpr ⟨hσC, h σ hσC hne⟩).trans_lt
      (not_four_odd_derangements_fin5 hC hC' hdisc h1)
  rw [Finset.card_erase_of_mem h1, card_eq_of_isMaximalClique hC] at this; omega

private def oddNbrFinRotate5 (k : Fin 5) : Perm (Fin 5) :=
  Equiv.addRight k * (Equiv.swap 0 2 * (Equiv.swap 1 4 * Equiv.swap 4 3)) * (Equiv.addRight k)⁻¹

private lemma odd_adj_finRotate5_mem (τ : Perm (Fin 5))
    (hder : adj5 τ 1) (h2 : ∃ x : Fin 5, τ (τ x) = x) (hadj : adj5 (Equiv.addRight 1) τ) :
    ∃ k : Fin 5, τ = oddNbrFinRotate5 k := by
  have hall := forall_perm5_of_list_all (P := fun f ↦
    !(isAdj5b f ⇑(1 : Perm (Fin 5)) && hasSq5b f && isAdj5b (Equiv.addRight 1) f) ||
      ((List.finRange 5).any fun k ↦ eq5b f (oddNbrFinRotate5 k))) (by decide) τ
  simpa only [isAdj5b_true_iff.mpr hder, hasSq5b_true_iff.mpr h2, isAdj5b_true_iff.mpr hadj,
    Bool.true_and, Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_finRange, true_and,
    eq5b_true_iff] using hall

/-- A clique `C` in `derangementGraph 5` containing a `5`-cycle cannot contain two distinct odd
derangements. -/
theorem not_two_odd_and_fiveCycle_fin5 {C : Finset (Equiv.Perm (Fin 5))}
    (hC : (derangementGraph 5).IsClique (C : Set (Equiv.Perm (Fin 5))))
    {γ σ₁ σ₂ : Equiv.Perm (Fin 5)} (hγ : γ ∈ C) (hγ5 : γ.cycleType = {5})
    (hσ₁ : σ₁ ∈ C) (hσ₁der : σ₁ ∈ derangements (Fin 5)) (hσ₁sig : Equiv.Perm.sign σ₁ = -1)
    (hσ₂ : σ₂ ∈ C) (hσ₂der : σ₂ ∈ derangements (Fin 5)) (hσ₂sig : Equiv.Perm.sign σ₂ = -1) :
    σ₁ = σ₂ := by
  obtain ⟨ω, hω⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr
    (by rw [hγ5, cycleType_finRotate] : γ.cycleType = (finRotate 5).cycleType))
  let C₁ := C.image (fun τ ↦ ω * τ * ω⁻¹)
  have hC₁ := isClique_derangementGraph_image_conj hC ω
  have hstep {σ} (hσ : σ ∈ C) (hd : σ ∈ derangements (Fin 5)) (hs : Perm.sign σ = -1) :
      ∃ k : Fin 5, ω * σ * ω⁻¹ = oddNbrFinRotate5 k := by
    obtain ⟨h1, h2⟩ := mem_derangements_fin5_sign_neg_one_iff.mp
      ⟨(Perm.IsConj.mem_derangements_iff (isConj_iff.mpr ⟨ω, rfl⟩)).mp hd, by simp [hs]⟩
    refine odd_adj_finRotate5_mem _ h1 h2 (adj5_iff.mp ?_)
    rw [← finRotate5_pow_eq_addRight 1, show (1 : Fin 5).1 = 1 from rfl, pow_one]
    exact hC₁ (Finset.mem_image.mpr ⟨γ, hγ, hω⟩) (Finset.mem_image.mpr ⟨σ, hσ, rfl⟩)
      fun h ↦ by have h1 := congrArg Perm.sign h; rw [sign_finRotate, map_mul, map_mul,
                   map_inv, hs, mul_inv_cancel_comm] at h1; exact absurd h1 (by decide)
  obtain ⟨j, hj⟩ := hstep hσ₁ hσ₁der hσ₁sig; obtain ⟨k, hk⟩ := hstep hσ₂ hσ₂der hσ₂sig
  by_contra hne
  exact (by fin_cases j <;> fin_cases k <;> decide :
      ¬ adj5 (oddNbrFinRotate5 j) (oddNbrFinRotate5 k))
    (hj ▸ hk ▸ adj5_iff.mp (hC₁ (Finset.mem_image.mpr ⟨σ₁, hσ₁, rfl⟩)
      (Finset.mem_image.mpr ⟨σ₂, hσ₂, rfl⟩)
      fun h ↦ hne (mul_left_cancel (a := ω) (by simpa [mul_assoc] using congrArg (· * ω) h))))

/-- If `C` and `C'` are disconnected maximal cliques in `derangementGraph 5` with `1 ∈ C`, then
`C` contains no odd permutations (and hence no odd derangements). -/
theorem not_odd_derangement_of_areDisconnected_fin5 {C C' : Finset (Equiv.Perm (Fin 5))}
    (hC : IsMaximalClique (derangementGraph 5) C)
    (hC' : IsMaximalClique (derangementGraph 5) C')
    (hdisc : AreDisconnected (derangementGraph 5) C C')
    (h1 : (1 : Equiv.Perm (Fin 5)) ∈ C)
    {σ : Equiv.Perm (Fin 5)} (hσ : σ ∈ C) : Equiv.Perm.sign σ ≠ -1 := by
  intro hσsig
  let Codd := C.filter (fun τ ↦ Perm.sign τ = -1)
  have hσ_odd : σ ∈ Codd := Finset.mem_filter.mpr ⟨hσ, hσsig⟩
  have h1not : (1 : Perm (Fin 5)) ∉ Codd := by simp [Codd]
  by_cases hcard_le : Codd.card ≤ 1
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
      (Nat.le_antisymm hcard_le (Finset.card_pos.mpr ⟨σ, hσ_odd⟩))
    have hxs : x = σ := (Finset.mem_singleton.mp (hx ▸ hσ_odd)).symm
    have hCodd_eq : Codd = {σ} := by rw [hx, hxs]
    refine not_forall_odd_derangements_fin5
      (isMaximalClique_derangementGraph_image_mul_right hC σ⁻¹)
      (isMaximalClique_derangementGraph_image_mul_right hC' σ⁻¹)
      (areDisconnected_derangementGraph_image_mul_right hdisc σ⁻¹)
      (Finset.mem_image.mpr ⟨σ, hσ, mul_inv_cancel σ⟩) fun y hy hy1 ↦ ?_
    obtain ⟨τ, hτC, rfl⟩ := Finset.mem_image.mp hy
    have hτsig : Perm.sign τ = 1 := (Int.units_eq_one_or _).resolve_right fun h ↦ by
      have hτeq : τ = σ := Finset.mem_singleton.mp (hCodd_eq ▸ Finset.mem_filter.mpr ⟨hτC, h⟩)
      exact hy1 (by rw [hτeq, mul_inv_cancel])
    simp [hτsig, hσsig]
  · obtain ⟨σ₁, hσ₁, σ₂, hσ₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Codd.card)
    obtain ⟨hσ₁C, hσ₁s⟩ := Finset.mem_filter.mp hσ₁
    obtain ⟨hσ₂C, hσ₂s⟩ := Finset.mem_filter.mp hσ₂
    have hderC {τ} (hτ : τ ∈ C) (hτne : τ ≠ 1) : τ ∈ derangements (Fin 5) := by
      simpa using derangementGraph_adj_iff_mem_derangements.mp (hC.isClique hτ h1 hτne)
    exact not_forall_odd_derangements_fin5 hC hC' hdisc h1 fun γ hγ hγne ↦
      (Int.units_eq_one_or _).resolve_left fun hγsig ↦
        hne (not_two_odd_and_fiveCycle_fin5 hC.isClique hγ
          ((cycleType_eq_five_iff_sign_eq_one (hderC hγ hγne)).mpr hγsig)
          hσ₁C (hderC hσ₁C fun h ↦ h1not (h ▸ hσ₁)) hσ₁s
          hσ₂C (hderC hσ₂C fun h ↦ h1not (h ▸ hσ₂)) hσ₂s)

/-- Disproof of the unguarded statement: a maximal clique in `derangementGraph 5` containing `1`
need not consist of the powers of a `5`-cycle, witnessed by
`(rowClique (LatinSquare.order5Rep 1)).toFinset`. -/
theorem not_forall_isMaximalClique_powers_fin5 :
    ¬ (∀ C : Finset (Equiv.Perm (Fin 5)),
      IsMaximalClique (derangementGraph 5) C → (1 : Equiv.Perm (Fin 5)) ∈ C →
      ∃ σ : Equiv.Perm (Fin 5), σ.cycleType = {5} ∧
        C = Finset.univ.image (fun k : Fin 5 ↦ σ ^ k.1)) := by
  intro h; let C := (rowClique (LatinSquare.order5Rep 1)).toFinset
  obtain ⟨σ, hσ5, hCeq⟩ := h C (rowClique (LatinSquare.order5Rep 1)).isMaximalClique
    ((OrderedMaximalClique.mem_toFinset _).mpr ⟨0, Perm.ext fun x ↦ by
      simpa [rowClique_apply] using (LatinSquare.isReducedAt_order5Rep 1).1 x⟩)
  have hr1 : rowClique (LatinSquare.order5Rep 1) 1 ∈ C :=
    (OrderedMaximalClique.mem_toFinset _).mpr ⟨1, rfl⟩
  rw [hCeq] at hr1; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hr1
  have hrow1 : rowClique (LatinSquare.order5Rep 1) 1 =
      Equiv.swap 0 1 * (Equiv.swap 2 3 * Equiv.swap 3 4) := Perm.ext fun i ↦ by
    rw [rowClique_apply, LatinSquare.rowEquiv_apply, LatinSquare.order5Rep_one_apply]
    fin_cases i <;> rfl
  have hs : Perm.sign (rowClique (LatinSquare.order5Rep 1) 1) = -1 := hrow1 ▸ by decide
  have hsig : Perm.sign σ = 1 := by rw [Perm.sign_of_cycleType, hσ5]; decide
  rw [← hk, map_pow, hsig, one_pow] at hs; exact absurd hs (by decide)

private def nonPowSeed5 : Perm (Fin 5) :=
  Equiv.swap 0 2 * (Equiv.swap 2 4 * (Equiv.swap 4 3 * Equiv.swap 3 1))
private def nonPowNbrA : Perm (Fin 5) :=
  Equiv.swap 0 4 * (Equiv.swap 4 1 * (Equiv.swap 1 3 * Equiv.swap 3 2))
private def nonPowNbrB : Perm (Fin 5) :=
  Equiv.swap 0 4 * (Equiv.swap 4 2 * (Equiv.swap 2 1 * Equiv.swap 1 3))
private def fiveCycNonPow (k : Fin 5) : Perm (Fin 5) :=
  Equiv.addRight k * nonPowSeed5 * (Equiv.addRight k)⁻¹

private lemma fiveCyc_adj_finRotate5_mem (τ : Perm (Fin 5))
    (hder : adj5 τ 1) (h2 : ∀ x : Fin 5, τ (τ x) ≠ x) (hadj : adj5 (Equiv.addRight 1) τ) :
    ((τ = Equiv.addRight 2 ∨ τ = Equiv.addRight 3) ∨ τ = Equiv.addRight 4) ∨
      ∃ k : Fin 5, τ = fiveCycNonPow k := by
  have hall := forall_perm5_of_list_all (P := fun f ↦
    !(isAdj5b f ⇑(1 : Perm (Fin 5)) && !hasSq5b f && isAdj5b (Equiv.addRight 1) f) ||
      (eq5b f (Equiv.addRight 2) || eq5b f (Equiv.addRight 3) || eq5b f (Equiv.addRight 4)) ||
      ((List.finRange 5).any fun k ↦ eq5b f (fiveCycNonPow k))) (by decide) τ
  simpa only [isAdj5b_true_iff.mpr hder, hasSq5b_false_iff.mpr h2, isAdj5b_true_iff.mpr hadj,
    Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    List.any_eq_true, List.mem_finRange, true_and, eq5b_true_iff] using hall

private lemma fiveCyc_adj_finRotate5_and_nonPowSeed5_mem (τ : Perm (Fin 5))
    (hder : adj5 τ 1) (h2 : ∀ x : Fin 5, τ (τ x) ≠ x)
    (hadj1 : adj5 (Equiv.addRight 1) τ) (hadj2 : adj5 nonPowSeed5 τ) :
    τ = nonPowNbrA ∨ τ = nonPowNbrB := by
  have hall := forall_perm5_of_list_all (P := fun f ↦
    !(isAdj5b f ⇑(1 : Perm (Fin 5)) && !hasSq5b f && isAdj5b (Equiv.addRight 1) f &&
        isAdj5b nonPowSeed5 f) || eq5b f nonPowNbrA || eq5b f nonPowNbrB) (by decide) τ
  simpa only [isAdj5b_true_iff.mpr hder, hasSq5b_false_iff.mpr h2, isAdj5b_true_iff.mpr hadj1,
    isAdj5b_true_iff.mpr hadj2, Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, eq5b_true_iff] using hall

private lemma finRotate5_pow_injective : Function.Injective (fun k : Fin 5 ↦ finRotate 5 ^ k.1) :=
  fun _ _ h ↦ Fin.ext (pow_injOn_Iio_orderOf
    (by rw [← Perm.lcm_cycleType, cycleType_finRotate]; simp)
    (by rw [← Perm.lcm_cycleType, cycleType_finRotate]; simp) h)

/-- Sharp repair: if `C` and `C'` are disconnected maximal cliques in `derangementGraph 5` and
`1 ∈ C`, then `C` consists of the powers of some `5`-cycle `σ`. -/
theorem eq_powers_fiveCycle_of_areDisconnected_fin5
    {C C' : Finset (Equiv.Perm (Fin 5))}
    (hC : IsMaximalClique (derangementGraph 5) C)
    (hC' : IsMaximalClique (derangementGraph 5) C')
    (hdisc : AreDisconnected (derangementGraph 5) C C')
    (h1 : (1 : Equiv.Perm (Fin 5)) ∈ C) :
    ∃ σ : Equiv.Perm (Fin 5), σ.cycleType = {5} ∧
      C = Finset.univ.image (fun k : Fin 5 ↦ σ ^ k.1) := by
  have h5cyc : ∀ τ ∈ C, τ ≠ 1 → τ.cycleType = {5} := fun τ hτ hτne ↦
    (cycleType_eq_five_iff_sign_eq_one
      (by simpa using derangementGraph_adj_iff_mem_derangements.mp (hC.isClique hτ h1 hτne))).mpr
      ((Int.units_eq_one_or _).resolve_right
        (not_odd_derangement_of_areDisconnected_fin5 hC hC' hdisc h1 hτ))
  obtain ⟨σ, hσ_er⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem h1, card_eq_of_isMaximalClique hC]; decide :
      0 < (C.erase 1).card)
  obtain ⟨hσne, hσC⟩ := Finset.mem_erase.mp hσ_er
  obtain ⟨γ, hγ⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr
    (by rw [h5cyc σ hσC hσne, cycleType_finRotate] : σ.cycleType = (finRotate 5).cycleType))
  let C₁ := C.image (fun τ ↦ γ * τ * γ⁻¹)
  have hC₁_max := isMaximalClique_derangementGraph_image_conj hC γ
  have h1₁ : (1 : Perm (Fin 5)) ∈ C₁ := Finset.mem_image.mpr ⟨1, h1, by group⟩
  have hfr₁ : finRotate 5 ∈ C₁ := Finset.mem_image.mpr ⟨σ, hσC, hγ⟩
  have hC₁_five : ∀ τ ∈ C₁, τ ≠ 1 → adj5 τ 1 ∧ ∀ x : Fin 5, τ (τ x) ≠ x := fun τ hτ hτne ↦ by
    obtain ⟨η, hηC, rfl⟩ := Finset.mem_image.mp hτ
    have hτd : γ * η * γ⁻¹ ∈ derangements (Fin 5) := by
      simpa using derangementGraph_adj_iff_mem_derangements.mp (hC₁_max.isClique hτ h1₁ hτne)
    exact ⟨mem_derangements_iff_forall_ne.mp hτd, (cycleType_eq_five_iff_forall_sq_ne hτd).mp
      (by rw [← h5cyc η hηC fun h ↦ hτne (by subst h; group)]
          exact Perm.isConj_iff_cycleType_eq.mp (isConj_iff.mpr ⟨γ, rfl⟩).symm)⟩
  let powSet : Finset (Perm (Fin 5)) := {Equiv.addRight 2, Equiv.addRight 3, Equiv.addRight 4}
  have hR_sub : (C₁.erase 1).erase (finRotate 5) ⊆ powSet := fun τ hτ ↦ by
    obtain ⟨hτ_fr, hτ_1, hτC₁⟩ := by simpa only [Finset.mem_erase] using hτ
    obtain ⟨hd, hsq⟩ := hC₁_five τ hτC₁ hτ_1
    have hadj : adj5 (Equiv.addRight 1) τ := by
      rw [← finRotate5_pow_eq_addRight 1, show (1 : Fin 5).1 = 1 from rfl, pow_one]
      exact adj5_iff.mp (hC₁_max.isClique hfr₁ hτC₁ hτ_fr.symm)
    rcases fiveCyc_adj_finRotate5_mem τ hd hsq hadj with h | ⟨k, hkeq⟩
    · rcases h with (rfl | rfl) | rfl <;> simp [powSet]
    · exfalso; let α : Perm (Fin 5) := (Equiv.addRight k)⁻¹
      let C₂ := C₁.image (fun x ↦ α * x * α⁻¹)
      have hC₂_max := isMaximalClique_derangementGraph_image_conj hC₁_max α
      have h1₂ : (1 : Perm (Fin 5)) ∈ C₂ := Finset.mem_image.mpr ⟨1, h1₁, by group⟩
      have hfr₂ : finRotate 5 ∈ C₂ := Finset.mem_image.mpr ⟨finRotate 5, hfr₁, by
        dsimp [α]; rw [inv_inv]; fin_cases k <;> decide⟩
      have hseed₂ : nonPowSeed5 ∈ C₂ :=
        Finset.mem_image.mpr ⟨τ, hτC₁, by rw [hkeq, fiveCycNonPow]; dsimp [α]; group⟩
      let S₂ := ((C₂.erase 1).erase (finRotate 5)).erase nonPowSeed5
      have hS₂_card : S₂.card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
            ⟨by decide, hseed₂⟩⟩), Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide,
            hfr₂⟩), Finset.card_erase_of_mem h1₂, card_eq_of_isMaximalClique hC₂_max]
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S₂.card)
      have hpair : ∀ w ∈ S₂, w = nonPowNbrA ∨ w = nonPowNbrB := fun w hw ↦ by
        obtain ⟨hw_s, hw_fr, hw_1, hwC₂⟩ := by simpa only [Finset.mem_erase, S₂] using hw
        obtain ⟨y, hyC₁, rfl⟩ := Finset.mem_image.mp hwC₂
        obtain ⟨hyd, hysq⟩ := hC₁_five y hyC₁ (fun h ↦ hw_1 (by subst h; group))
        have hadj1 : adj5 (Equiv.addRight 1) (α * y * α⁻¹) := by
          rw [← finRotate5_pow_eq_addRight 1, show (1 : Fin 5).1 = 1 from rfl, pow_one]
          exact adj5_iff.mp (hC₂_max.isClique hfr₂ hwC₂ hw_fr.symm)
        exact fiveCyc_adj_finRotate5_and_nonPowSeed5_mem (α * y * α⁻¹)
          (fun x hx ↦ hyd (α⁻¹ x) (α.injective (by simpa [Perm.mul_apply] using hx)))
          (fun x hx ↦ hysq (α⁻¹ x) (α.injective (by simpa [Perm.mul_apply] using hx)))
          hadj1 (adj5_iff.mp (hC₂_max.isClique hseed₂ hwC₂ hw_s.symm))
      have hadj := adj5_iff.mp (hC₂_max.isClique
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2).2
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).2 huv)
      rcases hpair u hu with rfl | rfl <;> rcases hpair v hv with rfl | rfl
      exacts [hadj 0 rfl, (by decide : ¬ adj5 nonPowNbrA nonPowNbrB) hadj,
        (by decide : ¬ adj5 nonPowNbrA nonPowNbrB) (fun x h ↦ hadj x h.symm), hadj 0 rfl]
  have hR_eq : (C₁.erase 1).erase (finRotate 5) = powSet := Finset.eq_of_subset_of_card_le hR_sub
    (by have h3 : powSet.card ≤ 3 := (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, hfr₁⟩),
          Finset.card_erase_of_mem h1₁, card_eq_of_isMaximalClique hC₁_max]; omega)
  have hC₁_eq : C₁ = Finset.univ.image (fun k : Fin 5 ↦ finRotate 5 ^ k.1) :=
    (Finset.eq_of_subset_of_card_le (fun _ hk ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hk; fin_cases k
      · exact h1₁
      · exact hfr₁
      all_goals rw [finRotate5_pow_eq_addRight]; exact (Finset.mem_erase.mp (Finset.mem_erase.mp
        (hR_eq.symm ▸ (by simp [powSet] : Equiv.addRight _ ∈ powSet))).2).2)
      (by rw [card_eq_of_isMaximalClique hC₁_max,
            Finset.card_image_of_injective _ finRotate5_pow_injective, Finset.card_fin])).symm
  refine ⟨σ, h5cyc σ hσC hσne, ?_⟩
  have hC_img : C = C₁.image (fun τ ↦ γ⁻¹ * τ * γ) := by
    ext τ; simp only [C₁, Finset.mem_image]
    exact ⟨fun h ↦ ⟨γ * τ * γ⁻¹, ⟨τ, h, rfl⟩, by group⟩,
      fun ⟨_, ⟨η, hη, rfl⟩, h⟩ ↦ by rwa [← h, show γ⁻¹ * (γ * η * γ⁻¹) * γ = η by group]⟩
  rw [hC_img, hC₁_eq, Finset.image_image]; congr 1; ext k; dsimp only [Function.comp_apply]
  rw [← conj_pow_inv γ (finRotate 5) k.1, show γ⁻¹ * finRotate 5 * γ = σ by rw [← hγ]; group]

private lemma image_mul_right_cancel {S : Finset (Perm (Fin 5))} (α : Perm (Fin 5)) :
    (S.image (· * α⁻¹)).image (· * α) = S := by
  ext τ; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ by rwa [← h, inv_mul_cancel_right x α],
    fun h ↦ ⟨τ * α⁻¹, ⟨τ, h, rfl⟩, inv_mul_cancel_right τ α⟩⟩

/-- For disconnected maximal cliques `C, C'` in `derangementGraph 5` with `1 ∈ C`, `C` consists
of the powers of a `5`-cycle `σ` and `C'` is a right translate of the powers of a `5`-cycle
`ω`. -/
theorem exists_fiveCycle_translation_of_areDisconnected_fin5
    {C C' : Finset (Equiv.Perm (Fin 5))}
    (hC : IsMaximalClique (derangementGraph 5) C)
    (hC' : IsMaximalClique (derangementGraph 5) C')
    (hdisc : AreDisconnected (derangementGraph 5) C C')
    (h1 : (1 : Equiv.Perm (Fin 5)) ∈ C) :
    ∃ σ ω α : Equiv.Perm (Fin 5), σ.cycleType = {5} ∧ ω.cycleType = {5} ∧
      C = Finset.univ.image (fun k : Fin 5 ↦ σ ^ k.1) ∧
      C' = (Finset.univ.image (fun k : Fin 5 ↦ ω ^ k.1)).image (· * α) := by
  obtain ⟨σ, hσ5, hCeq⟩ := eq_powers_fiveCycle_of_areDisconnected_fin5 hC hC' hdisc h1
  obtain ⟨α, hα⟩ := Finset.card_pos.mp (by rw [card_eq_of_isMaximalClique hC']; decide)
  obtain ⟨ω, hω5, hC₁'eq⟩ := eq_powers_fiveCycle_of_areDisconnected_fin5
    (isMaximalClique_derangementGraph_image_mul_right hC' α⁻¹)
    (isMaximalClique_derangementGraph_image_mul_right hC α⁻¹)
    (areDisconnected_derangementGraph_image_mul_right hdisc.symm α⁻¹)
    (Finset.mem_image.mpr ⟨α, hα, mul_inv_cancel α⟩)
  exact ⟨σ, ω, α, hσ5, hω5, hCeq, by rw [← hC₁'eq, image_mul_right_cancel]⟩

/-- Subspace of `↥S → F` spanned by the restricted fixed-point counting functions
`τ ↦ (fixedPointCount τ.1 γ : F)` as `γ` ranges over `Equiv.Perm (Fin N)`. -/
def fixedPointCountSpan (F : Type*) [Semiring F] {N : ℕ}
    (S : Finset (Equiv.Perm (Fin N))) : Submodule F (↥S → F) :=
  Submodule.span F (Set.range fun γ : Equiv.Perm (Fin N) ↦
    fun τ : ↥S ↦ (fixedPointCount τ.1 γ : F))

/-- Unfolding lemma for `fixedPointCountSpan`. -/
lemma fixedPointCountSpan_def (F : Type*) [Semiring F] {N : ℕ}
    (S : Finset (Equiv.Perm (Fin N))) :
    fixedPointCountSpan F S = Submodule.span F (Set.range fun γ : Equiv.Perm (Fin N) ↦
      fun τ : ↥S ↦ (fixedPointCount τ.1 γ : F)) := (rfl)

/-- Every restricted fixed-point counting function belongs to `fixedPointCountSpan F S`. -/
@[simp]
lemma fixedPointCount_mem_fixedPointCountSpan (F : Type*) [Semiring F] {N : ℕ}
    (S : Finset (Equiv.Perm (Fin N))) (γ : Equiv.Perm (Fin N)) :
    (fun τ : ↥S ↦ (fixedPointCount τ.1 γ : F)) ∈ fixedPointCountSpan F S :=
  Submodule.subset_span ⟨γ, rfl⟩

private abbrev fpZ5 (k : Fin 5) (γ : Perm (Fin 5)) : ZMod 5 :=
  (fixedPointCount (finRotate 5 ^ k.1) γ : ZMod 5)
private def finRotatePowersSpan : Submodule (ZMod 5) (Fin 5 → ZMod 5) :=
  Submodule.span (ZMod 5) (Set.range fun γ : Perm (Fin 5) ↦ fun k : Fin 5 ↦ fpZ5 k γ)
private lemma fp_swap01 (k : Fin 5) : fpZ5 k (Equiv.swap 0 1) = ![3, 1, 0, 0, 1] k := by
  rw [fpZ5, fp5_eq, finRotate5_pow_eq_addRight]; fin_cases k <;> decide
private lemma fp_cycle012 (k : Fin 5) :
    fpZ5 k (Equiv.swap 0 1 * Equiv.swap 1 2) = ![2, 2, 0, 1, 0] k := by
  rw [fpZ5, fp5_eq, finRotate5_pow_eq_addRight]; fin_cases k <;> decide

private lemma fixedPointCount_finRotate_sums (γ : Perm (Fin 5)) :
    (∑ k : Fin 5, fpZ5 k γ) = 0 ∧ (∑ k : Fin 5, (k.1 : ZMod 5) * fpZ5 k γ) = 0 := by
  have hsum_w (w : Fin 5 → ZMod 5) :
      (∑ k : Fin 5, w k * fpZ5 k γ) = ∑ x : Fin 5, w (γ x - x) := by
    simp_rw [fpZ5, fixedPointCount_def, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_eq_single (γ x - x)
      (fun k _ hne ↦ by simp [show (finRotate 5 ^ k.1) x ≠ γ x from fun h ↦ hne
        (eq_sub_of_add_eq' (by simpa [finRotate5_pow_eq_addRight] using h))])
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp [finRotate5_pow_eq_addRight])
  have hsub (a b : Fin 5) : (((a - b : Fin 5).val : ℕ) : ZMod 5) = a.1 - b.1 := by
    fin_cases a <;> fin_cases b <;> decide
  refine ⟨by simpa using (hsum_w fun _ ↦ 1).trans (by decide), ?_⟩
  rw [hsum_w fun k ↦ (k.1 : ZMod 5)]; simp_rw [hsub, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp γ (fun x : Fin 5 ↦ (x.1 : ZMod 5)), sub_self]

private lemma fixedPointCount_finRotate_reconstruct (γ : Perm (Fin 5)) (k : Fin 5) :
    fpZ5 k γ = fpZ5 2 γ + (fpZ5 4 γ - fpZ5 2 γ) * fpZ5 k (Equiv.swap 0 1) +
      (fpZ5 3 γ - fpZ5 2 γ) * fpZ5 k (Equiv.swap 0 1 * Equiv.swap 1 2) := by
  let f : Fin 5 → ZMod 5 := fun j ↦ fpZ5 j γ
  obtain ⟨hs0, hs1⟩ := fixedPointCount_finRotate_sums γ
  change (∑ j : Fin 5, f j) = 0 at hs0; change (∑ j : Fin 5, (j.1 : ZMod 5) * f j) = 0 at hs1
  rw [Fin.sum_univ_five] at hs0 hs1
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Fin.val_one, Nat.cast_one, one_mul, zero_add,
    show ((2 : Fin 5).1 : ZMod 5) = 2 from rfl, show ((3 : Fin 5).1 : ZMod 5) = 3 from rfl,
    show ((4 : Fin 5).1 : ZMod 5) = 4 from rfl] at hs1
  have h00 : (5 : ZMod 5) = 0 := by decide
  rw [fp_swap01 k, fp_cycle012 k]; fin_cases k
  · change f 0 = f 2 + (f 4 - f 2) * 3 + (f 3 - f 2) * 2
    linear_combination hs0 - hs1 + f 2 * h00
  · change f 1 = f 2 + (f 4 - f 2) * 1 + (f 3 - f 2) * 2
    linear_combination hs1 - (f 3 + f 4) * h00
  all_goals simp

private lemma finrank_finRotatePowersSpan : Module.finrank (ZMod 5) finRotatePowersSpan = 3 := by
  let g₀ : Fin 5 → ZMod 5 := fun _ ↦ 1
  let g₁ : Fin 5 → ZMod 5 := fun k ↦ fpZ5 k (Equiv.swap 0 1)
  let g₂ : Fin 5 → ZMod 5 := fun k ↦ fpZ5 k (Equiv.swap 0 1 * Equiv.swap 1 2)
  have hg₀ : g₀ ∈ finRotatePowersSpan := by
    let ortho : Perm (Fin 5) := Equiv.swap 1 2 * (Equiv.swap 2 4 * Equiv.swap 4 3)
    rw [show g₀ = fun k ↦ fpZ5 k ortho from funext fun k ↦ by
      rw [fpZ5, fp5_eq, finRotate5_pow_eq_addRight]; fin_cases k <;> decide]
    exact Submodule.subset_span ⟨ortho, rfl⟩
  have heq : finRotatePowersSpan = Submodule.span (ZMod 5) (Set.range ![g₀, g₁, g₂]) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨γ, rfl⟩; change (fun k ↦ fpZ5 k γ) ∈ _
      rw [show (fun k ↦ fpZ5 k γ) = fpZ5 2 γ • g₀ + (fpZ5 4 γ - fpZ5 2 γ) • g₁ +
          (fpZ5 3 γ - fpZ5 2 γ) • g₂ by
        ext k; simpa [g₀, g₁, g₂] using fixedPointCount_finRotate_reconstruct γ k]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      exacts [Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩),
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩),
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)]
    · rintro _ ⟨i, rfl⟩; fin_cases i
      exacts [hg₀, Submodule.subset_span ⟨Equiv.swap 0 1, rfl⟩,
        Submodule.subset_span ⟨Equiv.swap 0 1 * Equiv.swap 1 2, rfl⟩]
  have hind : LinearIndependent (ZMod 5) ![g₀, g₁, g₂] := Fintype.linearIndependent_iff.mpr
    fun c hc i ↦ by
      have hc' (k : Fin 5) : c 0 * g₀ k + c 1 * g₁ k + c 2 * g₂ k = 0 := by
        simpa [Fin.sum_univ_three] using congrFun hc k
      have h2 : c 0 = 0 := by simpa [g₀, g₁, g₂, fp_swap01, fp_cycle012] using hc' 2
      have h4 : c 1 = 0 := by simpa [h2, g₀, g₁, g₂, fp_swap01, fp_cycle012] using hc' 4
      have h3 : c 2 = 0 := by simpa [h2, h4, g₀, g₁, g₂, fp_swap01, fp_cycle012] using hc' 3
      fin_cases i <;> assumption
  rw [heq, finrank_span_eq_card hind, Fintype.card_fin]

private lemma finrank_fixedPointCountSpan_image_mul_right
    (S : Finset (Perm (Fin 5))) (δ : Perm (Fin 5)) :
    Module.finrank (ZMod 5) (fixedPointCountSpan (ZMod 5) (S.image (· * δ))) =
      Module.finrank (ZMod 5) (fixedPointCountSpan (ZMod 5) S) := by
  let e : ↥(S.image (· * δ)) ≃ ↥S :=
    ⟨fun τ ↦ ⟨τ.1 * δ⁻¹, let ⟨_, hx, h⟩ := Finset.mem_image.mp τ.2; by simpa [← h] using hx⟩,
     fun τ ↦ ⟨τ.1 * δ, Finset.mem_image.mpr ⟨τ.1, τ.2, rfl⟩⟩,
     fun τ ↦ Subtype.ext (inv_mul_cancel_right τ.1 δ),
     fun τ ↦ Subtype.ext (mul_inv_cancel_right τ.1 δ)⟩
  let L : (↥S → ZMod 5) ≃ₗ[ZMod 5] (↥(S.image (· * δ)) → ZMod 5) :=
    LinearEquiv.funCongrLeft (ZMod 5) (ZMod 5) e
  have hfp (τ : ↥(S.image (· * δ))) (γ : Perm (Fin 5)) :
      fixedPointCount (e τ).1 γ = fixedPointCount τ.1 (γ * δ) := by
    change fixedPointCount (τ.1 * δ⁻¹) γ = fixedPointCount τ.1 (γ * δ)
    rw [← fixedPointCount_mul_right δ (τ.1 * δ⁻¹) γ, inv_mul_cancel_right]
  have hmap : (fixedPointCountSpan (ZMod 5) S).map L.toLinearMap =
      fixedPointCountSpan (ZMod 5) (S.image (· * δ)) := by
    rw [fixedPointCountSpan_def, fixedPointCountSpan_def, Submodule.map_span]; congr 1; ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ * δ, by rw [← hγ]; ext τ; dsimp [L]; rw [hfp]⟩,
      fun ⟨γ, hγ⟩ ↦ ⟨γ * δ⁻¹, by rw [← hγ]; ext τ; dsimp [L]; rw [hfp, inv_mul_cancel_right]⟩⟩
  rw [← hmap]; exact L.finrank_map_eq (fixedPointCountSpan (ZMod 5) S)

/-- For any `5`-cycle `σ`, the space `fixedPointCountSpan (ZMod 5) C` on the powers clique
`C = {1, σ, σ², σ³, σ⁴}` has dimension `3`. -/
theorem finrank_fixedPointCountSpan_powers_fin5 {σ : Equiv.Perm (Fin 5)}
    (hσ : σ.cycleType = {5}) :
    Module.finrank (ZMod 5)
      (fixedPointCountSpan (ZMod 5) (Finset.univ.image (fun k : Fin 5 ↦ σ ^ k.1))) = 3 := by
  obtain ⟨γ, hγ⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr
    (by rw [hσ, cycleType_finRotate] : σ.cycleType = (finRotate 5).cycleType))
  have ho : orderOf σ = 5 := by rw [← Perm.lcm_cycleType, hσ]; decide
  let e : Fin 5 ≃ ↥(Finset.univ.image (fun k : Fin 5 ↦ σ ^ k.1)) := Equiv.ofBijective
    (fun k ↦ ⟨σ ^ k.1, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩)
    ⟨fun _ _ h ↦ Fin.ext (pow_injOn_Iio_orderOf (by simp [ho]) (by simp [ho])
       (congrArg Subtype.val h)),
     fun ⟨_, hτ⟩ ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp hτ; ⟨k, Subtype.ext hk⟩⟩
  let L : (↥(Finset.univ.image (fun k : Fin 5 ↦ σ ^ k.1)) → ZMod 5) ≃ₗ[ZMod 5]
      (Fin 5 → ZMod 5) := LinearEquiv.funCongrLeft (ZMod 5) (ZMod 5) e
  have hconj (k : Fin 5) : γ * σ ^ k.1 * γ⁻¹ = finRotate 5 ^ k.1 := by
    rw [← hγ]; have := conj_pow_inv γ⁻¹ σ k.1; rw [inv_inv] at this; exact this.symm
  have heq (δ : Perm (Fin 5)) :
      L.toLinearMap (fun τ ↦ (fixedPointCount τ.1 δ : ZMod 5)) =
        fun k ↦ fpZ5 k (γ * δ * γ⁻¹) := by
    ext k; dsimp [L, fpZ5]
    rw [show (e k).1 = σ ^ k.1 from rfl, ← fixedPointCount_conj γ (σ ^ k.1), hconj k]
  have hmap : (fixedPointCountSpan (ZMod 5) _).map L.toLinearMap = finRotatePowersSpan := by
    rw [fixedPointCountSpan_def, finRotatePowersSpan, Submodule.map_span]; congr 1; ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨δ, hδ⟩ ↦ ⟨γ * δ * γ⁻¹, by rw [← hδ, ← heq]⟩,
      fun ⟨δ, hδ⟩ ↦ ⟨γ⁻¹ * δ * γ, by rw [← hδ, heq]; simp [mul_assoc]⟩⟩
  rw [← finrank_finRotatePowersSpan, ← hmap]; exact (L.finrank_map_eq _).symm

/-- For disconnected maximal cliques `C, C'` in `derangementGraph 5`, the restricted
fixed-point counting spaces on `C` and `C'` each have dimension `3`, and on `C ∪ C'` have
dimension at most `6`. -/
theorem finrank_restrict_fixedPointCount_fin5
    {C C' : Finset (Equiv.Perm (Fin 5))}
    (hC : IsMaximalClique (derangementGraph 5) C)
    (hC' : IsMaximalClique (derangementGraph 5) C')
    (hdisc : AreDisconnected (derangementGraph 5) C C') :
    Module.finrank (ZMod 5) (fixedPointCountSpan (ZMod 5) C) = 3 ∧
      Module.finrank (ZMod 5) (fixedPointCountSpan (ZMod 5) C') = 3 ∧
      Module.finrank (ZMod 5) (fixedPointCountSpan (ZMod 5) (C ∪ C')) ≤ 6 := by
  obtain ⟨β, hβ⟩ := Finset.card_pos.mp (by rw [card_eq_of_isMaximalClique hC]; decide)
  obtain ⟨σ, ω, α, hσ5, hω5, hC₀eq, hC₀'eq⟩ :=
    exists_fiveCycle_translation_of_areDisconnected_fin5
      (isMaximalClique_derangementGraph_image_mul_right hC β⁻¹)
      (isMaximalClique_derangementGraph_image_mul_right hC' β⁻¹)
      (areDisconnected_derangementGraph_image_mul_right hdisc β⁻¹)
      (Finset.mem_image.mpr ⟨β, hβ, mul_inv_cancel β⟩)
  have hdimC : Module.finrank (ZMod 5) (fixedPointCountSpan (ZMod 5) C) = 3 := by
    rw [show C = (Finset.univ.image (fun k : Fin 5 ↦ σ ^ k.1)).image (· * β) by
        rw [← hC₀eq, image_mul_right_cancel],
      finrank_fixedPointCountSpan_image_mul_right, finrank_fixedPointCountSpan_powers_fin5 hσ5]
  have hdimC' : Module.finrank (ZMod 5) (fixedPointCountSpan (ZMod 5) C') = 3 := by
    rw [show C' = (Finset.univ.image (fun k : Fin 5 ↦ ω ^ k.1)).image (· * (α * β)) by
        rw [← image_mul_right_cancel (S := C') β, hC₀'eq, Finset.image_image]
        simp only [Function.comp_def, mul_assoc],
      finrank_fixedPointCountSpan_image_mul_right, finrank_fixedPointCountSpan_powers_fin5 hω5]
  have hres (T : Finset (Perm (Fin 5))) (hT : T ⊆ C ∪ C') (g : ↥(C ∪ C') → ZMod 5)
      (hg : g ∈ fixedPointCountSpan (ZMod 5) (C ∪ C')) :
      (fun τ : ↥T ↦ g ⟨τ.1, hT τ.2⟩) ∈ fixedPointCountSpan (ZMod 5) T := by
    rw [fixedPointCountSpan_def] at hg ⊢
    induction hg using Submodule.span_induction with
    | mem _ h => obtain ⟨γ, rfl⟩ := h; exact Submodule.subset_span ⟨γ, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ x y => exact Submodule.add_mem _ x y
    | smul c _ _ x => exact Submodule.smul_mem _ c x
  let R : fixedPointCountSpan (ZMod 5) (C ∪ C') →ₗ[ZMod 5]
      fixedPointCountSpan (ZMod 5) C × fixedPointCountSpan (ZMod 5) C' :=
    { toFun := fun f ↦ (⟨_, hres C Finset.subset_union_left f.1 f.2⟩,
        ⟨_, hres C' Finset.subset_union_right f.1 f.2⟩)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hR_inj : Function.Injective R := fun f g hfg ↦ Subtype.ext <| funext fun τ ↦ by
    rcases Finset.mem_union.mp τ.2 with hm | hm
    · exact congrFun (congrArg Subtype.val (congrArg Prod.fst hfg)) ⟨τ.1, hm⟩
    · exact congrFun (congrArg Subtype.val (congrArg Prod.snd hfg)) ⟨τ.1, hm⟩
  exact ⟨hdimC, hdimC', (LinearMap.finrank_le_finrank_of_injective hR_inj).trans_eq
    (by rw [Module.finrank_prod, hdimC, hdimC'])⟩

/-- Non-vacuity witness for $N = 5$: `LatinSquare.linearField` on `ZMod 5` (`Fin 5`) yields
two orthogonal $5 \times 5$ Latin squares, which map under `gamma` to disconnected maximal
cliques in `derangementGraph 5` with `1 ∈ C.toFinset`. -/
theorem exists_areDisconnected_fin5 :
    ∃ C C' : OrderedMaximalClique 5,
      AreDisconnected (derangementGraph 5) (Set.range C) (Set.range C') ∧
      (1 : Equiv.Perm (Fin 5)) ∈ C.toFinset := by
  let A₀ : LatinSquare (Fin 5) :=
    LatinSquare.linearField (K := ZMod 5) (Units.mk0 (1 : ZMod 5) (by decide))
  let B₀ : LatinSquare (Fin 5) :=
    LatinSquare.linearField (K := ZMod 5) (Units.mk0 (2 : ZMod 5) (by decide))
  have hAB : A₀.Orthogonal B₀ := LatinSquare.orthogonal_linearField (K := ZMod 5)
    (fun h ↦ absurd (congrArg Units.val h) (by decide))
  let g := gamma ⟨(A₀, B₀), hAB⟩
  refine ⟨g.1.1, g.1.2, g.2, (OrderedMaximalClique.mem_toFinset _).mpr ⟨0, Perm.ext fun x ↦ ?_⟩⟩
  rw [gamma_fst_apply, Subtype.coe_mk, Perm.mul_apply, Perm.inv_def]
  have hrow (a : (ZMod 5)ˣ) : (LatinSquare.linearField a).rowEquiv 0 = 1 :=
    Equiv.Perm.ext fun y ↦ by
      rw [LatinSquare.rowEquiv_apply, LatinSquare.linearField_apply]; simp
  rw [show A₀.rowEquiv 0 = 1 from hrow _, show B₀.rowEquiv 0 = 1 from hrow _]; rfl

end Papers.arxiv_2407_14155
