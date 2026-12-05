module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Bardakov, A. L. Iskra, "Orders of
   products of horizontal class transpositions", arXiv:2409.13341,
   https://arxiv.org/abs/2409.13341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.ClassTransposition
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Open Questions, GAP Subgroup Orders, and Non-Standard Embedding

This module formalizes Question 2.1 (Kourovka Notebook Problem 18.48) and Section 6 (`Open
questions`) of Bardakov and Iskra, *Orders of products of horizontal class transpositions*
(`arXiv:2409.13341`), building on `PaperLib.GroupTheory.SpecificGroups.ClassTransposition` and
`TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic`.

## Main declarations

- **Subgroup decompositions & inclusions**: `cumulHorizClassTranspositionGroup_three`,
  `cumulHorizClassTranspositionGroup_four_eq_sup`,
  `cumulHorizClassTranspositionGroup_four_le_twelve`.
- **Non-standard embedding $S_5 \hookrightarrow S_6$ and $CT_{(3)}$**:
  `nonstandardEmbGenA`, `nonstandardEmbGenB`, `nonstandardEmbGenC`, `nonstandardEmbGenD`,
  `nonstandardS5Subgroup`, `nonstandardS5Subgroup_no_common_fixedPoint`,
  `horizRestrict_six_cumulThree_eq`, `nonempty_nonstandardS5Subgroup_mulEquiv_perm_five`,
  `nonempty_cumulHorizThree_mulEquiv_perm_five`, `card_horizTwo_sup_horizThree`,
  `card_cumulHorizThree`.
- **Exact GAP subgroup orders and symmetric group isomorphisms**:
  `nonempty_horizThree_sup_horizFour_mulEquiv_perm_twelve`, `card_horizThree_sup_horizFour`,
  `nonempty_cumulHorizFour_mulEquiv_perm_twelve`, `card_cumulHorizFour`,
  `nonempty_horizTwo_sup_horizFive_mulEquiv_perm_ten`, `card_horizTwo_sup_horizFive`,
  `horizThree_sup_horizFive_eq_horizFifteen`,
  `nonempty_horizThree_sup_horizFive_mulEquiv_perm_fifteen`, `card_horizThree_sup_horizFive`,
  `nonempty_horizTwo_sup_horizThree_sup_horizFive_mulEquiv_perm_thirty`,
  `card_horizTwo_sup_horizThree_sup_horizFive`.
- **Conjectures and open questions**: `canonicalClassTranspositions`, `Kourovka1848Question`,
  `CumulativeHorizConjecture`, `cumulativeHorizConjecture_at_four`, `HorizFiniteWidthQuestion`,
  `ThreeClassTranspositionsSubgroups`, `TwoCommutingThreeClassTranspositionsSubgroups`,
  `twoCommutingThreeClassTranspositions_subset`,
  `threeClassTranspositions_le_classTranspositionGroup`,
  `dihedral_closure_two_canonicalClassTranspositions`,
  `cumulHorizThree_mem_threeClassTranspositions`,
  `horizFour_mem_twoCommutingThreeClassTranspositions`.
-/

@[expose] public section

namespace Papers.arxiv_2409_13341

open Equiv (Perm)
open Equiv.Perm

/-! ### 1. Finite-block restriction and swap generation helpers -/

private lemma permCongr_finCongr_rfl {n : ℕ} (x : Perm (Fin n)) :
    Equiv.permCongr (finCongr (rfl : n = n)) x = x := by
  ext i; simp

private lemma perm_conj_swap {α : Type*} [DecidableEq α] (g : Perm α) (a b : α) :
    g * Equiv.swap a b * g⁻¹ = Equiv.swap (g a) (g b) := by
  ext x
  simp only [Perm.mul_apply, Equiv.swap_apply_def, Perm.inv_def, Equiv.symm_apply_eq]
  split_ifs <;> simp_all

private lemma swap_trans_mem {α : Type*} [DecidableEq α] (H : Subgroup (Perm α))
    {a b c : α} (hab : Equiv.swap a b ∈ H) (hbc : Equiv.swap b c ∈ H) :
    Equiv.swap a c ∈ H := by
  by_cases hac : a = c
  · subst hac; rw [Equiv.swap_self]; exact H.one_mem
  · by_cases hab' : a = b
    · subst hab'; exact hbc
    · by_cases hbc' : b = c
      · subst hbc'; exact hab
      · have heq : Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := by
          ext x; simp only [Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
        rw [← heq]; exact H.mul_mem (H.mul_mem hab hbc) hab

private lemma swap_conj_mem {α : Type*} [DecidableEq α] (H : Subgroup (Perm α))
    {g : Perm α} (hg : g ∈ H) {a b : α} (hab : Equiv.swap a b ∈ H) :
    Equiv.swap (g a) (g b) ∈ H := by
  rw [← perm_conj_swap]; exact H.mul_mem (H.mul_mem hg hab) (H.inv_mem hg)

private lemma swap_conj_eval {α : Type*} [DecidableEq α] (H : Subgroup (Perm α))
    {g : Perm α} (hg : g ∈ H) {a b a' b' : α} (hab : Equiv.swap a b ∈ H)
    (ha : g a = a') (hb : g b = b') : Equiv.swap a' b' ∈ H := by
  rw [← ha, ← hb]; exact swap_conj_mem H hg hab

private lemma subgroup_eq_top_of_swap_star {α : Type*} [DecidableEq α] [Finite α]
    (H : Subgroup (Perm α)) (v₀ : α) (hstar : ∀ v : α, Equiv.swap v₀ v ∈ H) : H = ⊤ := by
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  rintro σ ⟨u, v, _, rfl⟩
  exact swap_trans_mem H (by rw [Equiv.swap_comm]; exact hstar u) (hstar v)

private noncomputable def restrictSubgroupMulEquiv {N : ℕ} {K : Subgroup (Perm ℤ)}
    (hK : K ≤ horizontalClassTranspositionGroup N) :
    K ≃* ((K.subgroupOf (horizontalClassTranspositionGroup N)).map
      (horizClassTranspositionGroupMulEquivPerm N).toMonoidHom) :=
  (Subgroup.subgroupOfEquivOfLe hK).symm.trans
    ((horizClassTranspositionGroupMulEquivPerm N).subgroupMap _)

private lemma horizMulEquiv_eq_blockRestrict {N : ℕ}
    (g : horizontalClassTranspositionGroup N) :
    horizClassTranspositionGroupMulEquivPerm N g = blockRestrictHom N 0 g := rfl

private noncomputable def mulEquivPermOfMapEqTop {N : ℕ} {K : Subgroup (Perm ℤ)}
    (hK : K ≤ horizontalClassTranspositionGroup N)
    (htop : (K.subgroupOf (horizontalClassTranspositionGroup N)).map
      (horizClassTranspositionGroupMulEquivPerm N).toMonoidHom = ⊤) :
    K ≃* Perm (Fin N) :=
  (restrictSubgroupMulEquiv hK).trans ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)

private lemma natCard_eq_factorial_of_mulEquivPerm {N : ℕ} {K : Subgroup (Perm ℤ)}
    (e : K ≃* Perm (Fin N)) : Nat.card K = Nat.factorial N := by
  rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]

private lemma blockRestrict_horiz_of_mul (n l : ℕ) (hl : 0 < l) (hn : 0 < n)
    (r₁ r₂ : Fin n) :
    blockRestrictHom (l * n) 0
        ⟨horizClassTransposition n r₁ r₂,
          horizontalClassTranspositionGroup_le_of_dvd (Nat.mul_pos hl hn) ⟨l, Nat.mul_comm _ _⟩
            (horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂)⟩ =
      syncSwap n l r₁ r₂ := by
  rw [blockRestrictHom_of_dvd_eq_permCongr_prefixRestrictHom (Nat.mul_pos hl hn) hl rfl
      ⟨horizClassTransposition n r₁ r₂,
        horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂⟩,
    prefixRestrictHom_horizClassTransposition_eq_syncSwap, permCongr_finCongr_rfl]

private lemma syncSwap_mem_restrictImage_mul (n l : ℕ) (hl : 0 < l) (hn : 0 < n)
    {K : Subgroup (Perm ℤ)} (hK : K ≤ horizontalClassTranspositionGroup (l * n))
    (hnK : horizontalClassTranspositionGroup n ≤ K) (r₁ r₂ : Fin n) :
    syncSwap n l r₁ r₂ ∈ (K.subgroupOf (horizontalClassTranspositionGroup (l * n))).map
      (horizClassTranspositionGroupMulEquivPerm (l * n)).toMonoidHom := by
  have hmemℤ : horizClassTransposition n r₁ r₂ ∈ K :=
    hnK (horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂)
  exact ⟨⟨horizClassTransposition n r₁ r₂, hK hmemℤ⟩, hmemℤ,
    blockRestrict_horiz_of_mul n l hl hn r₁ r₂⟩

private lemma syncSwap_two_eq_swap_mul {n : ℕ} (r₁ r₂ : Fin n) :
    syncSwap n 2 r₁ r₂ =
      Equiv.swap ⟨r₁.1, by omega⟩ ⟨r₂.1, by omega⟩ *
        Equiv.swap ⟨n + r₁.1, by omega⟩ ⟨n + r₂.1, by omega⟩ := by
  ext x
  obtain ⟨⟨i, s⟩, rfl⟩ := finProdFinEquiv.surjective x
  rw [syncSwap_apply_finProdFinEquiv, Perm.mul_apply]
  fin_cases i <;> dsimp only
  · simp only [Fin.zero_eta]
    have h0 : finProdFinEquiv ((0 : Fin 2), s) = ⟨s.1, by omega⟩ :=
      Fin.ext (by simp [finProdFinEquiv])
    have hr : finProdFinEquiv ((0 : Fin 2), Equiv.swap r₁ r₂ s) =
        ⟨(Equiv.swap r₁ r₂ s).1, by omega⟩ :=
      Fin.ext (by simp [finProdFinEquiv])
    have hinner : Equiv.swap (⟨n + r₁.1, by omega⟩ : Fin (2 * n)) ⟨n + r₂.1, by omega⟩
        ⟨s.1, by omega⟩ = ⟨s.1, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
    rw [h0, hr, hinner]
    simp only [Equiv.swap_apply_def, Fin.ext_iff]; split_ifs <;> simp_all
  · simp only [Fin.mk_one]
    have h1 : finProdFinEquiv ((1 : Fin 2), s) = ⟨n + s.1, by omega⟩ :=
      Fin.ext (by simp [finProdFinEquiv]; omega)
    have hr : finProdFinEquiv ((1 : Fin 2), Equiv.swap r₁ r₂ s) =
        ⟨n + (Equiv.swap r₁ r₂ s).1, by omega⟩ :=
      Fin.ext (by simp [finProdFinEquiv]; omega)
    have hmid : Equiv.swap (⟨n + r₁.1, by omega⟩ : Fin (2 * n)) ⟨n + r₂.1, by omega⟩
        ⟨n + s.1, by omega⟩ = ⟨n + (Equiv.swap r₁ r₂ s).1, by omega⟩ := by
      simp only [Equiv.swap_apply_def, Fin.ext_iff]; split_ifs <;> simp_all
    have hout : Equiv.swap (⟨r₁.1, by omega⟩ : Fin (2 * n)) ⟨r₂.1, by omega⟩
        ⟨n + (Equiv.swap r₁ r₂ s).1, by omega⟩ = ⟨n + (Equiv.swap r₁ r₂ s).1, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
    have htot : Equiv.swap (⟨r₁.1, by omega⟩ : Fin (2 * n)) ⟨r₂.1, by omega⟩
        (Equiv.swap ⟨n + r₁.1, by omega⟩ ⟨n + r₂.1, by omega⟩ (finProdFinEquiv ((1 : Fin 2), s))) =
        finProdFinEquiv ((1 : Fin 2), Equiv.swap r₁ r₂ s) := by
      rw [h1, hmid, hout, hr]
    exact congrArg Fin.val htot.symm

private lemma horiz_eq_of_perm_eq {n : ℕ} {a b : Perm ℤ}
    (ha : a ∈ horizontalClassTranspositionGroup n)
    (hb : b ∈ horizontalClassTranspositionGroup n)
    (heq : blockRestrictHom n 0 ⟨a, ha⟩ = blockRestrictHom n 0 ⟨b, hb⟩) : a = b :=
  congrArg Subtype.val ((horizClassTranspositionGroupMulEquivPerm n).injective heq)

/-! ### 2. Subgroup decompositions and non-standard embedding $S_5 \hookrightarrow S_6$ -/

/-- The cumulative horizontal group $CT_{(3)}$ equals $\langle CT_2, CT_3 \rangle$. -/
theorem cumulHorizClassTranspositionGroup_three :
    cumulHorizClassTranspositionGroup 3 =
      horizontalClassTranspositionGroup 2 ⊔ horizontalClassTranspositionGroup 3 := by
  simp [cumulHorizClassTranspositionGroup_succ]

/-- The cumulative horizontal group $CT_{(4)}$ equals $\langle CT_3, CT_4 \rangle$, since
$CT_2 \le CT_4$. -/
theorem cumulHorizClassTranspositionGroup_four_eq_sup :
    cumulHorizClassTranspositionGroup 4 =
      horizontalClassTranspositionGroup 3 ⊔ horizontalClassTranspositionGroup 4 := by
  have h24 : horizontalClassTranspositionGroup 2 ≤ horizontalClassTranspositionGroup 4 :=
    horizontalClassTranspositionGroup_le_of_dvd (by omega) ⟨2, rfl⟩
  rw [cumulHorizClassTranspositionGroup_succ, cumulHorizClassTranspositionGroup_three,
    sup_assoc, sup_comm (horizontalClassTranspositionGroup 3), ← sup_assoc,
    sup_eq_right.mpr h24, sup_comm]

/-- $CT_{(4)} \le CT_{12}$ by divisibility (`2, 3, 4 ∣ 12`). -/
theorem cumulHorizClassTranspositionGroup_four_le_twelve :
    cumulHorizClassTranspositionGroup 4 ≤ horizontalClassTranspositionGroup 12 :=
  cumulHorizClassTranspositionGroup_le_horizontal_lcm (by omega) fun m hm ↦ by
    rcases hm with ⟨h2, h4⟩; interval_cases m <;> decide

/-- First generator `a = (0, 1)(2, 3)(4, 5)` of the non-standard copy of $S_5$ in $S_6$. -/
def nonstandardEmbGenA : Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5

/-- Second generator `b = (0, 1)(3, 4)` of the non-standard copy of $S_5$ in $S_6$. -/
def nonstandardEmbGenB : Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 3 4

/-- Third generator `c = (0, 2)(3, 5)` of the non-standard copy of $S_5$ in $S_6$. -/
def nonstandardEmbGenC : Perm (Fin 6) :=
  Equiv.swap 0 2 * Equiv.swap 3 5

/-- Fourth generator `d = (1, 2)(4, 5)` of the non-standard copy of $S_5$ in $S_6$. -/
def nonstandardEmbGenD : Perm (Fin 6) :=
  Equiv.swap 1 2 * Equiv.swap 4 5

theorem nonstandardEmbGenA_eq_syncSwap : nonstandardEmbGenA = syncSwap 2 3 0 1 := by
  ext x; fin_cases x <;> decide

theorem nonstandardEmbGenB_eq_syncSwap : nonstandardEmbGenB = syncSwap 3 2 0 1 := by
  ext x; fin_cases x <;> decide

theorem nonstandardEmbGenC_eq_syncSwap : nonstandardEmbGenC = syncSwap 3 2 0 2 := by
  ext x; fin_cases x <;> decide

theorem nonstandardEmbGenD_eq_syncSwap : nonstandardEmbGenD = syncSwap 3 2 1 2 := by
  ext x; fin_cases x <;> decide

/-- The non-standard $S_5$ subgroup of $S_6$ generated by `a, b, c, d`. -/
def nonstandardS5Subgroup : Subgroup (Perm (Fin 6)) :=
  Subgroup.closure
    {nonstandardEmbGenA, nonstandardEmbGenB, nonstandardEmbGenC, nonstandardEmbGenD}

/-- `nonstandardS5Subgroup` fixes no point of `Fin 6`, so it is a non-standard embedding of $S_5$
into $S_6$. -/
theorem nonstandardS5Subgroup_no_common_fixedPoint :
    ¬ ∃ x : Fin 6, ∀ g ∈ nonstandardS5Subgroup, g x = x := by
  rintro ⟨x, hx⟩
  have hax := hx nonstandardEmbGenA (Subgroup.subset_closure (by simp))
  fin_cases x <;> revert hax <;> decide

private lemma syncSwap_two_three_mem_nonstandard (r₁ r₂ : Fin 2) :
    syncSwap 2 3 r₁ r₂ ∈ nonstandardS5Subgroup := by
  have ha : syncSwap 2 3 0 1 ∈ nonstandardS5Subgroup := by
    rw [← nonstandardEmbGenA_eq_syncSwap]; exact Subgroup.subset_closure (by simp)
  fin_cases r₁ <;> fin_cases r₂
  · rw [syncSwap_self]; exact nonstandardS5Subgroup.one_mem
  · exact ha
  · rw [syncSwap_comm]; exact ha
  · rw [syncSwap_self]; exact nonstandardS5Subgroup.one_mem

private lemma syncSwap_three_two_mem_nonstandard (r₁ r₂ : Fin 3) :
    syncSwap 3 2 r₁ r₂ ∈ nonstandardS5Subgroup := by
  have hb : syncSwap 3 2 0 1 ∈ nonstandardS5Subgroup := by
    rw [← nonstandardEmbGenB_eq_syncSwap]; exact Subgroup.subset_closure (by simp)
  have hc : syncSwap 3 2 0 2 ∈ nonstandardS5Subgroup := by
    rw [← nonstandardEmbGenC_eq_syncSwap]; exact Subgroup.subset_closure (by simp)
  have hd : syncSwap 3 2 1 2 ∈ nonstandardS5Subgroup := by
    rw [← nonstandardEmbGenD_eq_syncSwap]; exact Subgroup.subset_closure (by simp)
  fin_cases r₁ <;> fin_cases r₂
  · rw [syncSwap_self]; exact nonstandardS5Subgroup.one_mem
  · exact hb
  · exact hc
  · rw [syncSwap_comm]; exact hb
  · rw [syncSwap_self]; exact nonstandardS5Subgroup.one_mem
  · exact hd
  · rw [syncSwap_comm]; exact hc
  · rw [syncSwap_comm]; exact hd
  · rw [syncSwap_self]; exact nonstandardS5Subgroup.one_mem

/-- Under the restriction $CT_6 \xrightarrow{\sim} S_6$, the subgroup $CT_{(3)} \le CT_6$ maps
exactly onto `nonstandardS5Subgroup`. -/
theorem horizRestrict_six_cumulThree_eq :
    ((cumulHorizClassTranspositionGroup 3).subgroupOf
        (horizontalClassTranspositionGroup 6)).map
      (horizClassTranspositionGroupMulEquivPerm 6).toMonoidHom = nonstandardS5Subgroup := by
  have hle6 : cumulHorizClassTranspositionGroup 3 ≤ horizontalClassTranspositionGroup 6 :=
    cumulHorizClassTranspositionGroup_le_horizontal_lcm (by omega) fun m hm ↦ by
      rcases hm with ⟨h2, h3⟩; interval_cases m <;> decide
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩
    let pre : Subgroup (Perm ℤ) :=
      (nonstandardS5Subgroup.comap (blockRestrictHom 6 0)).map
        (horizontalClassTranspositionGroup 6).subtype
    have hsub : cumulHorizClassTranspositionGroup 3 ≤ pre := by
      rw [cumulHorizClassTranspositionGroup_three]
      refine sup_le ?_ ?_ <;> rw [horizontalClassTranspositionGroup_def, Subgroup.closure_le] <;>
        rintro _ ⟨⟨r₁, r₂⟩, rfl⟩
      · have hmem6 := horizontalClassTranspositionGroup_le_of_dvd (by omega) ⟨3, rfl⟩
          (horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂)
        refine ⟨⟨_, hmem6⟩, ?_, rfl⟩
        change blockRestrictHom 6 0 ⟨_, hmem6⟩ ∈ nonstandardS5Subgroup
        rw [blockRestrict_horiz_of_mul 2 3 (by omega) (by omega) r₁ r₂]
        exact syncSwap_two_three_mem_nonstandard r₁ r₂
      · have hmem6 := horizontalClassTranspositionGroup_le_of_dvd (by omega) ⟨2, rfl⟩
          (horizClassTransposition_mem_horizClassTranspositionGroup r₁ r₂)
        refine ⟨⟨_, hmem6⟩, ?_, rfl⟩
        change blockRestrictHom 6 0 ⟨_, hmem6⟩ ∈ nonstandardS5Subgroup
        rw [blockRestrict_horiz_of_mul 3 2 (by omega) (by omega) r₁ r₂]
        exact syncSwap_three_two_mem_nonstandard r₁ r₂
    obtain ⟨x, hx, hxg⟩ := hsub hg
    have hx' : x = g := Subtype.ext hxg
    subst hx'; exact hx
  · rw [nonstandardS5Subgroup, Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl | rfl)
    · rw [nonstandardEmbGenA_eq_syncSwap]
      exact syncSwap_mem_restrictImage_mul 2 3 (by omega) (by omega) hle6
        (horizontalClassTranspositionGroup_le_cumul (by omega)) 0 1
    · rw [nonstandardEmbGenB_eq_syncSwap]
      exact syncSwap_mem_restrictImage_mul 3 2 (by omega) (by omega) hle6
        (horizontalClassTranspositionGroup_le_cumul (by omega)) 0 1
    · rw [nonstandardEmbGenC_eq_syncSwap]
      exact syncSwap_mem_restrictImage_mul 3 2 (by omega) (by omega) hle6
        (horizontalClassTranspositionGroup_le_cumul (by omega)) 0 2
    · rw [nonstandardEmbGenD_eq_syncSwap]
      exact syncSwap_mem_restrictImage_mul 3 2 (by omega) (by omega) hle6
        (horizontalClassTranspositionGroup_le_cumul (by omega)) 1 2

private def synthInvolution : Fin 5 → Perm (Fin 6)
  | 0 => Equiv.swap 0 1 * Equiv.swap 2 5 * Equiv.swap 3 4
  | 1 => Equiv.swap 0 2 * Equiv.swap 1 4 * Equiv.swap 3 5
  | 2 => Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 4 5
  | 3 => Equiv.swap 0 4 * Equiv.swap 1 5 * Equiv.swap 2 3
  | 4 => Equiv.swap 0 5 * Equiv.swap 1 3 * Equiv.swap 2 4

private lemma synthInvolution_injective : Function.Injective synthInvolution := by
  intro i j hij
  have h0 := congrArg (fun σ : Perm (Fin 6) ↦ σ 0) hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h0 (by decide)

private lemma eq_one_of_commute_synthInvolution {g : Perm (Fin 6)}
    (hcomm : ∀ k : Fin 5, g * synthInvolution k * g⁻¹ = synthInvolution k) : g = 1 := by
  have hact : ∀ (k : Fin 5) (x : Fin 6), g (synthInvolution k x) = synthInvolution k (g x) := by
    intro k x; simpa [Perm.mul_apply] using congrArg (fun σ : Perm (Fin 6) ↦ σ (g x)) (hcomm k)
  have hval : ∀ k : Fin 5, g ⟨k.1 + 1, by omega⟩ = synthInvolution k (g 0) := by
    intro k
    have h0 : synthInvolution k 0 = ⟨k.1 + 1, by omega⟩ := by fin_cases k <;> decide
    rw [← h0, hact]
  have hv1 : g 1 = synthInvolution 0 (g 0) := hval 0
  have hv2 : g 2 = synthInvolution 1 (g 0) := hval 1
  have hv3 : g 3 = synthInvolution 2 (g 0) := hval 2
  have hv4 : g 4 = synthInvolution 3 (g 0) := hval 3
  have hv5 : g 5 = synthInvolution 4 (g 0) := hval 4
  generalize h0 : g 0 = y
  fin_cases y
  · refine Equiv.ext fun x ↦ ?_
    fin_cases x
    · exact h0
    · change g 1 = 1; rw [hv1, h0]; decide
    · change g 2 = 2; rw [hv2, h0]; decide
    · change g 3 = 3; rw [hv3, h0]; decide
    · change g 4 = 4; rw [hv4, h0]; decide
    · change g 5 = 5; rw [hv5, h0]; decide
  · have h := hact 1 3
    rw [show synthInvolution 1 3 = 5 by decide, hv5, hv3, h0] at h
    exact absurd h (by decide)
  · have h := hact 3 3
    rw [show synthInvolution 3 3 = 2 by decide, hv2, hv3, h0] at h
    exact absurd h (by decide)
  · have h := hact 1 1
    rw [show synthInvolution 1 1 = 4 by decide, hv4, hv1, h0] at h
    exact absurd h (by decide)
  · have h := hact 2 1
    rw [show synthInvolution 2 1 = 2 by decide, hv2, hv1, h0] at h
    exact absurd h (by decide)
  · have h := hact 2 1
    rw [show synthInvolution 2 1 = 2 by decide, hv2, hv1, h0] at h
    exact absurd h (by decide)

private def synthNormalizer : Subgroup (Perm (Fin 6)) where
  carrier := {g : Perm (Fin 6) |
    (∀ k : Fin 5, ∃ k' : Fin 5, g * synthInvolution k * g⁻¹ = synthInvolution k') ∧
    (∀ k : Fin 5, ∃ k' : Fin 5, g⁻¹ * synthInvolution k * g = synthInvolution k')}
  one_mem' := ⟨fun k ↦ ⟨k, by simp⟩, fun k ↦ ⟨k, by simp⟩⟩
  mul_mem' {g h} hg hh := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · obtain ⟨k₁, hk₁⟩ := hh.1 k; obtain ⟨k₂, hk₂⟩ := hg.1 k₁
      refine ⟨k₂, ?_⟩
      calc (g * h) * synthInvolution k * (g * h)⁻¹
          = g * (h * synthInvolution k * h⁻¹) * g⁻¹ := by simp only [mul_inv_rev, mul_assoc]
        _ = g * synthInvolution k₁ * g⁻¹ := by rw [hk₁]
        _ = synthInvolution k₂ := hk₂
    · obtain ⟨k₁, hk₁⟩ := hg.2 k; obtain ⟨k₂, hk₂⟩ := hh.2 k₁
      refine ⟨k₂, ?_⟩
      calc (g * h)⁻¹ * synthInvolution k * (g * h)
          = h⁻¹ * (g⁻¹ * synthInvolution k * g) * h := by simp only [mul_inv_rev, mul_assoc]
        _ = h⁻¹ * synthInvolution k₁ * h := by rw [hk₁]
        _ = synthInvolution k₂ := hk₂
  inv_mem' {g} hg := ⟨fun k ↦ by simpa using hg.2 k, fun k ↦ by simpa using hg.1 k⟩

private lemma nonstandardS5Subgroup_le_synthNormalizer :
    nonstandardS5Subgroup ≤ synthNormalizer := by
  rw [nonstandardS5Subgroup, Subgroup.closure_le]
  rintro g (rfl | rfl | rfl | rfl) <;>
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;>
    first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
      exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩

/-- The non-standard subgroup `nonstandardS5Subgroup ≤ Perm (Fin 6)` is isomorphic to $S_5$ via
its conjugation action on five pairwise non-commuting fixed-point-free involutions. -/
theorem nonempty_nonstandardS5Subgroup_mulEquiv_perm_five :
    Nonempty (nonstandardS5Subgroup ≃* Perm (Fin 5)) := by
  classical
  let fwd (g : nonstandardS5Subgroup) (k : Fin 5) : Fin 5 :=
    Classical.choose ((nonstandardS5Subgroup_le_synthNormalizer g.2).1 k)
  have hfwd (g : nonstandardS5Subgroup) (k : Fin 5) :
      g.1 * synthInvolution k * g.1⁻¹ = synthInvolution (fwd g k) :=
    Classical.choose_spec ((nonstandardS5Subgroup_le_synthNormalizer g.2).1 k)
  have hmul (g h : nonstandardS5Subgroup) (k : Fin 5) : fwd (g * h) k = fwd g (fwd h k) :=
    synthInvolution_injective (by rw [← hfwd, Subgroup.coe_mul, ← hfwd, ← hfwd]; group)
  have hone (k : Fin 5) : fwd 1 k = k :=
    synthInvolution_injective (by rw [← hfwd]; simp)
  let ψ : nonstandardS5Subgroup →* Perm (Fin 5) :=
    { toFun := fun g ↦ ⟨fwd g, fwd g⁻¹,
        fun k ↦ by rw [← hmul, inv_mul_cancel, hone],
        fun k ↦ by rw [← hmul, mul_inv_cancel, hone]⟩
      map_one' := Equiv.ext hone
      map_mul' := fun g h ↦ Equiv.ext (hmul g h) }
  have hinj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro g hg; rw [MonoidHom.mem_ker] at hg
    apply Subgroup.mem_bot.mpr; apply Subtype.ext; apply eq_one_of_commute_synthInvolution
    intro k; have h := hfwd g k
    change g.1 * synthInvolution k * g.1⁻¹ = synthInvolution (ψ g k) at h
    rw [hg, Perm.one_apply] at h; exact h
  have ha : ψ ⟨nonstandardEmbGenA, Subgroup.subset_closure (by simp)⟩ = Equiv.swap 1 4 :=
    Equiv.ext fun k ↦ synthInvolution_injective (by
      change synthInvolution (fwd _ k) = _; rw [← hfwd]; fin_cases k <;> decide)
  have hb : ψ ⟨nonstandardEmbGenB, Subgroup.subset_closure (by simp)⟩ =
      Equiv.swap 1 2 * Equiv.swap 3 4 :=
    Equiv.ext fun k ↦ synthInvolution_injective (by
      change synthInvolution (fwd _ k) = _; rw [← hfwd]; fin_cases k <;> decide)
  have hc : ψ ⟨nonstandardEmbGenC, Subgroup.subset_closure (by simp)⟩ =
      Equiv.swap 0 2 * Equiv.swap 3 4 :=
    Equiv.ext fun k ↦ synthInvolution_injective (by
      change synthInvolution (fwd _ k) = _; rw [← hfwd]; fin_cases k <;> decide)
  have hd : ψ ⟨nonstandardEmbGenD, Subgroup.subset_closure (by simp)⟩ =
      Equiv.swap 0 1 * Equiv.swap 3 4 :=
    Equiv.ext fun k ↦ synthInvolution_injective (by
      change synthInvolution (fwd _ k) = _; rw [← hfwd]; fin_cases k <;> decide)
  have hsurj : Function.Surjective ψ := by
    rw [← MonoidHom.range_eq_top]
    refine subgroup_eq_top_of_swap_star ψ.range 3 ?_
    have h14 : Equiv.swap (1 : Fin 5) 4 ∈ ψ.range := ⟨_, ha⟩
    have h41 : Equiv.swap (4 : Fin 5) 1 ∈ ψ.range := by rw [Equiv.swap_comm]; exact h14
    have h30 : Equiv.swap (3 : Fin 5) 0 ∈ ψ.range :=
      swap_conj_eval ψ.range ⟨_, hd⟩ h41 (by decide) (by decide)
    have h31 : Equiv.swap (3 : Fin 5) 1 ∈ ψ.range :=
      swap_conj_eval ψ.range ⟨_, hc⟩ h41 (by decide) (by decide)
    have h32 : Equiv.swap (3 : Fin 5) 2 ∈ ψ.range :=
      swap_conj_eval ψ.range ⟨_, hb⟩ h41 (by decide) (by decide)
    have h34 : Equiv.swap (3 : Fin 5) 4 ∈ ψ.range := swap_trans_mem ψ.range h31 h14
    intro v; fin_cases v
    · exact h30
    · exact h31
    · exact h32
    · change Equiv.swap (3 : Fin 5) 3 ∈ _; rw [Equiv.swap_self]; exact Subgroup.one_mem _
    · exact h34
  exact ⟨MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩⟩

/-- Isomorphism $CT_{(3)} \simeq* S_5$. -/
theorem nonempty_cumulHorizThree_mulEquiv_perm_five :
    Nonempty (cumulHorizClassTranspositionGroup 3 ≃* Perm (Fin 5)) := by
  have hle6 : cumulHorizClassTranspositionGroup 3 ≤ horizontalClassTranspositionGroup 6 :=
    cumulHorizClassTranspositionGroup_le_horizontal_lcm (by omega) fun m hm ↦ by
      rcases hm with ⟨h2, h3⟩; interval_cases m <;> decide
  obtain ⟨e5⟩ := nonempty_nonstandardS5Subgroup_mulEquiv_perm_five
  exact ⟨(restrictSubgroupMulEquiv hle6).trans
    ((MulEquiv.subgroupCongr horizRestrict_six_cumulThree_eq).trans e5)⟩

/-- Exact order $|\langle CT_2, CT_3 \rangle| = 5!$. -/
theorem card_horizTwo_sup_horizThree :
    Nat.card (horizontalClassTranspositionGroup 2 ⊔ horizontalClassTranspositionGroup 3 :
      Subgroup (Perm ℤ)) = Nat.factorial 5 := by
  obtain ⟨e⟩ := nonempty_cumulHorizThree_mulEquiv_perm_five
  rw [← cumulHorizClassTranspositionGroup_three]
  exact natCard_eq_factorial_of_mulEquivPerm e

/-- Exact order $|CT_{(3)}| = 5!$. -/
theorem card_cumulHorizThree :
    Nat.card (cumulHorizClassTranspositionGroup 3) = Nat.factorial 5 := by
  rw [cumulHorizClassTranspositionGroup_three]; exact card_horizTwo_sup_horizThree

/-! ### 3. Exact GAP subgroup orders for `Fin 12`, `Fin 10`, `Fin 15`, and `Fin 30` -/

/-- Isomorphism $\langle CT_3, CT_4 \rangle \simeq* S_{12}$. -/
theorem nonempty_horizThree_sup_horizFour_mulEquiv_perm_twelve :
    Nonempty (↥(horizontalClassTranspositionGroup 3 ⊔ horizontalClassTranspositionGroup 4) ≃*
      Perm (Fin 12)) := by
  let K := horizontalClassTranspositionGroup 3 ⊔ horizontalClassTranspositionGroup 4
  have hK : K ≤ horizontalClassTranspositionGroup 12 := sup_le
    (horizontalClassTranspositionGroup_le_of_dvd (by omega) ⟨4, rfl⟩)
    (horizontalClassTranspositionGroup_le_of_dvd (by omega) ⟨3, rfl⟩)
  let H := (K.subgroupOf (horizontalClassTranspositionGroup 12)).map
    (horizClassTranspositionGroupMulEquivPerm 12).toMonoidHom
  have s3 : ∀ r₁ r₂ : Fin 3, syncSwap 3 4 r₁ r₂ ∈ H :=
    syncSwap_mem_restrictImage_mul 3 4 (by omega) (by omega) hK le_sup_left
  have s4 : ∀ r₁ r₂ : Fin 4, syncSwap 4 3 r₁ r₂ ∈ H :=
    syncSwap_mem_restrictImage_mul 4 3 (by omega) (by omega) hK le_sup_right
  have h67 : Equiv.swap (6 : Fin 12) 7 ∈ H := by
    have hid : (syncSwap 3 4 0 1 * syncSwap 4 3 0 1) ^ 3 = Equiv.swap (6 : Fin 12) 7 := by
      ext x; fin_cases x <;> decide
    exact hid ▸ H.pow_mem (H.mul_mem (s3 0 1) (s4 0 1)) 3
  have h68 : Equiv.swap (6 : Fin 12) 8 ∈ H :=
    swap_conj_eval H (s3 1 2) h67 (by decide) (by decide)
  have h65 : Equiv.swap (6 : Fin 12) 5 ∈ H :=
    swap_conj_eval H (s4 1 3) h67 (by decide) (by decide)
  have h47 : Equiv.swap (4 : Fin 12) 7 ∈ H :=
    swap_conj_eval H (s4 0 2) h67 (by decide) (by decide)
  have h64 : Equiv.swap (6 : Fin 12) 4 ∈ H :=
    swap_trans_mem H h67 (by rw [Equiv.swap_comm]; exact h47)
  have h57 : Equiv.swap (5 : Fin 12) 7 ∈ H :=
    swap_trans_mem H (by rw [Equiv.swap_comm]; exact h65) h67
  have h37 : Equiv.swap (3 : Fin 12) 7 ∈ H :=
    swap_conj_eval H (s3 0 2) h57 (by decide) (by decide)
  have h63 : Equiv.swap (6 : Fin 12) 3 ∈ H :=
    swap_trans_mem H h67 (by rw [Equiv.swap_comm]; exact h37)
  have h60 : Equiv.swap (6 : Fin 12) 0 ∈ H :=
    swap_conj_eval H (s4 0 3) h63 (by decide) (by decide)
  have h61 : Equiv.swap (6 : Fin 12) 1 ∈ H :=
    swap_conj_eval H (s4 1 3) h63 (by decide) (by decide)
  have h52 : Equiv.swap (5 : Fin 12) 2 ∈ H :=
    swap_conj_eval H (s4 2 3) (swap_trans_mem H (by rw [Equiv.swap_comm]; exact h65) h63)
      (by decide) (by decide)
  have h62 : Equiv.swap (6 : Fin 12) 2 ∈ H := swap_trans_mem H h65 h52
  have h69 : Equiv.swap (6 : Fin 12) 9 ∈ H :=
    swap_conj_eval H (s4 0 1) h68 (by decide) (by decide)
  have h7_10 : Equiv.swap (7 : Fin 12) 10 ∈ H :=
    swap_conj_eval H (s4 0 2) (swap_trans_mem H (by rw [Equiv.swap_comm]; exact h67) h68)
      (by decide) (by decide)
  have h6_10 : Equiv.swap (6 : Fin 12) 10 ∈ H := swap_trans_mem H h67 h7_10
  have h6_11 : Equiv.swap (6 : Fin 12) 11 ∈ H :=
    swap_conj_eval H (s4 0 3) h68 (by decide) (by decide)
  refine ⟨mulEquivPermOfMapEqTop hK (subgroup_eq_top_of_swap_star H 6 fun v ↦ ?_)⟩
  fin_cases v
  · exact h60
  · exact h61
  · exact h62
  · exact h63
  · exact h64
  · exact h65
  · change Equiv.swap (6 : Fin 12) 6 ∈ _; rw [Equiv.swap_self]; exact Subgroup.one_mem _
  · exact h67
  · exact h68
  · exact h69
  · exact h6_10
  · exact h6_11

/-- Exact order $|\langle CT_3, CT_4 \rangle| = 12!$. -/
theorem card_horizThree_sup_horizFour :
    Nat.card (horizontalClassTranspositionGroup 3 ⊔ horizontalClassTranspositionGroup 4 :
      Subgroup (Perm ℤ)) = Nat.factorial 12 := by
  obtain ⟨e⟩ := nonempty_horizThree_sup_horizFour_mulEquiv_perm_twelve
  exact natCard_eq_factorial_of_mulEquivPerm e

/-- Isomorphism $CT_{(4)} \simeq* S_{12}$. -/
theorem nonempty_cumulHorizFour_mulEquiv_perm_twelve :
    Nonempty (cumulHorizClassTranspositionGroup 4 ≃* Perm (Fin 12)) := by
  rw [cumulHorizClassTranspositionGroup_four_eq_sup]
  exact nonempty_horizThree_sup_horizFour_mulEquiv_perm_twelve

/-- Exact order $|CT_{(4)}| = 12!$. -/
theorem card_cumulHorizFour :
    Nat.card (cumulHorizClassTranspositionGroup 4) = Nat.factorial 12 := by
  rw [cumulHorizClassTranspositionGroup_four_eq_sup]; exact card_horizThree_sup_horizFour

/-- Isomorphism $\langle CT_2, CT_5 \rangle \simeq* S_{10}$. -/
theorem nonempty_horizTwo_sup_horizFive_mulEquiv_perm_ten :
    Nonempty (↥(horizontalClassTranspositionGroup 2 ⊔ horizontalClassTranspositionGroup 5) ≃*
      Perm (Fin 10)) := by
  let K := horizontalClassTranspositionGroup 2 ⊔ horizontalClassTranspositionGroup 5
  have hK : K ≤ horizontalClassTranspositionGroup 10 := sup_le
    (horizontalClassTranspositionGroup_le_of_dvd (by omega) ⟨5, rfl⟩)
    (horizontalClassTranspositionGroup_le_of_dvd (by omega) ⟨2, rfl⟩)
  let H := (K.subgroupOf (horizontalClassTranspositionGroup 10)).map
    (horizClassTranspositionGroupMulEquivPerm 10).toMonoidHom
  have s2 : ∀ r₁ r₂ : Fin 2, syncSwap 2 5 r₁ r₂ ∈ H :=
    syncSwap_mem_restrictImage_mul 2 5 (by omega) (by omega) hK le_sup_left
  have s5 : ∀ r₁ r₂ : Fin 5, syncSwap 5 2 r₁ r₂ ∈ H :=
    syncSwap_mem_restrictImage_mul 5 2 (by omega) (by omega) hK le_sup_right
  have h89 : Equiv.swap (8 : Fin 10) 9 ∈ H := by
    have hid : (syncSwap 2 5 0 1 * syncSwap 5 2 0 1 * syncSwap 5 2 0 2) ^ 3 =
        Equiv.swap (8 : Fin 10) 9 := by ext x; fin_cases x <;> decide
    exact hid ▸ H.pow_mem (H.mul_mem (H.mul_mem (s2 0 1) (s5 0 1)) (s5 0 2)) 3
  have h85 : Equiv.swap (8 : Fin 10) 5 ∈ H :=
    swap_conj_eval H (s5 0 4) h89 (by decide) (by decide)
  have h86 : Equiv.swap (8 : Fin 10) 6 ∈ H :=
    swap_conj_eval H (s5 1 4) h89 (by decide) (by decide)
  have h87 : Equiv.swap (8 : Fin 10) 7 ∈ H :=
    swap_conj_eval H (s5 2 4) h89 (by decide) (by decide)
  have h94 : Equiv.swap (9 : Fin 10) 4 ∈ H :=
    swap_conj_eval H (s2 0 1) h85 (by decide) (by decide)
  have h84 : Equiv.swap (8 : Fin 10) 4 ∈ H := swap_trans_mem H h89 h94
  have h80 : Equiv.swap (8 : Fin 10) 0 ∈ H :=
    swap_conj_eval H (s5 0 4) h84 (by decide) (by decide)
  have h81 : Equiv.swap (8 : Fin 10) 1 ∈ H :=
    swap_conj_eval H (s5 1 4) h84 (by decide) (by decide)
  have h82 : Equiv.swap (8 : Fin 10) 2 ∈ H :=
    swap_conj_eval H (s5 2 4) h84 (by decide) (by decide)
  have h53 : Equiv.swap (5 : Fin 10) 3 ∈ H :=
    swap_conj_eval H (s5 3 4) (swap_trans_mem H (by rw [Equiv.swap_comm]; exact h85) h84)
      (by decide) (by decide)
  have h83 : Equiv.swap (8 : Fin 10) 3 ∈ H := swap_trans_mem H h85 h53
  refine ⟨mulEquivPermOfMapEqTop hK (subgroup_eq_top_of_swap_star H 8 fun v ↦ ?_)⟩
  fin_cases v
  · exact h80
  · exact h81
  · exact h82
  · exact h83
  · exact h84
  · exact h85
  · exact h86
  · exact h87
  · change Equiv.swap (8 : Fin 10) 8 ∈ _; rw [Equiv.swap_self]; exact Subgroup.one_mem _
  · exact h89

/-- Exact order $|\langle CT_2, CT_5 \rangle| = 10!$. -/
theorem card_horizTwo_sup_horizFive :
    Nat.card (horizontalClassTranspositionGroup 2 ⊔ horizontalClassTranspositionGroup 5 :
      Subgroup (Perm ℤ)) = Nat.factorial 10 := by
  obtain ⟨e⟩ := nonempty_horizTwo_sup_horizFive_mulEquiv_perm_ten
  exact natCard_eq_factorial_of_mulEquivPerm e

private lemma horizThree_sup_horizFive_map_eq_top :
    (((horizontalClassTranspositionGroup 3 ⊔ horizontalClassTranspositionGroup 5).subgroupOf
        (horizontalClassTranspositionGroup 15)).map
      (horizClassTranspositionGroupMulEquivPerm 15).toMonoidHom) = ⊤ := by
  let K := horizontalClassTranspositionGroup 3 ⊔ horizontalClassTranspositionGroup 5
  have hK : K ≤ horizontalClassTranspositionGroup 15 := sup_le
    (horizontalClassTranspositionGroup_le_of_dvd (by omega) ⟨5, rfl⟩)
    (horizontalClassTranspositionGroup_le_of_dvd (by omega) ⟨3, rfl⟩)
  let H := (K.subgroupOf (horizontalClassTranspositionGroup 15)).map
    (horizClassTranspositionGroupMulEquivPerm 15).toMonoidHom
  have s3 : ∀ r₁ r₂ : Fin 3, syncSwap 3 5 r₁ r₂ ∈ H :=
    syncSwap_mem_restrictImage_mul 3 5 (by omega) (by omega) hK le_sup_left
  have s5 : ∀ r₁ r₂ : Fin 5, syncSwap 5 3 r₁ r₂ ∈ H :=
    syncSwap_mem_restrictImage_mul 5 3 (by omega) (by omega) hK le_sup_right
  have h58 : Equiv.swap (5 : Fin 15) 8 ∈ H := by
    have hid : (syncSwap 3 5 0 1 * syncSwap 5 3 0 3 * syncSwap 5 3 1 2) ^ 5 =
        Equiv.swap (5 : Fin 15) 8 := by ext x; fin_cases x <;> decide
    exact hid ▸ H.pow_mem (H.mul_mem (H.mul_mem (s3 0 1) (s5 0 3)) (s5 1 2)) 5
  have h56 : Equiv.swap (5 : Fin 15) 6 ∈ H := swap_conj_eval H (s5 1 3) h58 (by decide) (by decide)
  have h57 : Equiv.swap (5 : Fin 15) 7 ∈ H := swap_conj_eval H (s5 2 3) h58 (by decide) (by decide)
  have h59 : Equiv.swap (5 : Fin 15) 9 ∈ H := swap_conj_eval H (s5 3 4) h58 (by decide) (by decide)
  have h5_10 : Equiv.swap (5 : Fin 15) 10 ∈ H :=
    swap_conj_eval H (s3 0 1) h59 (by decide) (by decide)
  have h48 : Equiv.swap (4 : Fin 15) 8 ∈ H :=
    swap_conj_eval H (s3 1 2) h57 (by decide) (by decide)
  have h54 : Equiv.swap (5 : Fin 15) 4 ∈ H :=
    swap_trans_mem H h58 (by rw [Equiv.swap_comm]; exact h48)
  have h6_11 : Equiv.swap (6 : Fin 15) 11 ∈ H :=
    swap_conj_eval H (s3 1 2) (swap_trans_mem H (by rw [Equiv.swap_comm]; exact h56) h5_10)
      (by decide) (by decide)
  have h5_11 : Equiv.swap (5 : Fin 15) 11 ∈ H := swap_trans_mem H h56 h6_11
  have h34 : Equiv.swap (3 : Fin 15) 4 ∈ H :=
    swap_conj_eval H (s3 0 2) h54 (by decide) (by decide)
  have h53 : Equiv.swap (5 : Fin 15) 3 ∈ H :=
    swap_trans_mem H h54 (by rw [Equiv.swap_comm]; exact h34)
  have h04 : Equiv.swap (0 : Fin 15) 4 ∈ H := swap_conj_eval H (s5 0 3) h34 (by decide) (by decide)
  have h50 : Equiv.swap (5 : Fin 15) 0 ∈ H :=
    swap_trans_mem H h54 (by rw [Equiv.swap_comm]; exact h04)
  have h14 : Equiv.swap (1 : Fin 15) 4 ∈ H := swap_conj_eval H (s5 1 3) h34 (by decide) (by decide)
  have h51 : Equiv.swap (5 : Fin 15) 1 ∈ H :=
    swap_trans_mem H h54 (by rw [Equiv.swap_comm]; exact h14)
  have h24 : Equiv.swap (2 : Fin 15) 4 ∈ H := swap_conj_eval H (s5 2 3) h34 (by decide) (by decide)
  have h52 : Equiv.swap (5 : Fin 15) 2 ∈ H :=
    swap_trans_mem H h54 (by rw [Equiv.swap_comm]; exact h24)
  have h10_11 : Equiv.swap (10 : Fin 15) 11 ∈ H :=
    swap_trans_mem H (by rw [Equiv.swap_comm]; exact h5_10) h5_11
  have h12_11 : Equiv.swap (12 : Fin 15) 11 ∈ H :=
    swap_conj_eval H (s5 0 2) h10_11 (by decide) (by decide)
  have h5_12 : Equiv.swap (5 : Fin 15) 12 ∈ H :=
    swap_trans_mem H h5_11 (by rw [Equiv.swap_comm]; exact h12_11)
  have h13_11 : Equiv.swap (13 : Fin 15) 11 ∈ H :=
    swap_conj_eval H (s5 0 3) h10_11 (by decide) (by decide)
  have h5_13 : Equiv.swap (5 : Fin 15) 13 ∈ H :=
    swap_trans_mem H h5_11 (by rw [Equiv.swap_comm]; exact h13_11)
  have h14_11 : Equiv.swap (14 : Fin 15) 11 ∈ H :=
    swap_conj_eval H (s5 0 4) h10_11 (by decide) (by decide)
  have h5_14 : Equiv.swap (5 : Fin 15) 14 ∈ H :=
    swap_trans_mem H h5_11 (by rw [Equiv.swap_comm]; exact h14_11)
  exact subgroup_eq_top_of_swap_star H 5 fun v ↦ by
    fin_cases v
    · exact h50
    · exact h51
    · exact h52
    · exact h53
    · exact h54
    · change Equiv.swap (5 : Fin 15) 5 ∈ _; rw [Equiv.swap_self]; exact Subgroup.one_mem _
    · exact h56
    · exact h57
    · exact h58
    · exact h59
    · exact h5_10
    · exact h5_11
    · exact h5_12
    · exact h5_13
    · exact h5_14

/-- Equality $\langle CT_3, CT_5 \rangle = CT_{15}$. -/
theorem horizThree_sup_horizFive_eq_horizFifteen :
    horizontalClassTranspositionGroup 3 ⊔ horizontalClassTranspositionGroup 5 =
      horizontalClassTranspositionGroup 15 := by
  refine le_antisymm (sup_le (horizontalClassTranspositionGroup_le_of_dvd (by omega) ⟨5, rfl⟩)
    (horizontalClassTranspositionGroup_le_of_dvd (by omega) ⟨3, rfl⟩)) ?_
  intro g hg
  have hmem : horizClassTranspositionGroupMulEquivPerm 15 ⟨g, hg⟩ ∈
      ((horizontalClassTranspositionGroup 3 ⊔ horizontalClassTranspositionGroup 5).subgroupOf
        (horizontalClassTranspositionGroup 15)).map
        (horizClassTranspositionGroupMulEquivPerm 15).toMonoidHom := by
    rw [horizThree_sup_horizFive_map_eq_top]; trivial
  obtain ⟨x, hx, hxeq⟩ := hmem
  have hxg : (x : Perm ℤ) = g :=
    congrArg Subtype.val ((horizClassTranspositionGroupMulEquivPerm 15).injective hxeq)
  rw [← hxg]; exact Subgroup.mem_subgroupOf.mp hx

/-- Isomorphism $\langle CT_3, CT_5 \rangle \simeq* S_{15}$. -/
theorem nonempty_horizThree_sup_horizFive_mulEquiv_perm_fifteen :
    Nonempty (↥(horizontalClassTranspositionGroup 3 ⊔ horizontalClassTranspositionGroup 5) ≃*
      Perm (Fin 15)) := by
  rw [horizThree_sup_horizFive_eq_horizFifteen]
  exact ⟨horizClassTranspositionGroupMulEquivPerm 15⟩

/-- Exact order $|\langle CT_3, CT_5 \rangle| = 15!$. -/
theorem card_horizThree_sup_horizFive :
    Nat.card (horizontalClassTranspositionGroup 3 ⊔ horizontalClassTranspositionGroup 5 :
      Subgroup (Perm ℤ)) = Nat.factorial 15 := by
  obtain ⟨e⟩ := nonempty_horizThree_sup_horizFive_mulEquiv_perm_fifteen
  exact natCard_eq_factorial_of_mulEquivPerm e

/-- Isomorphism $\langle CT_2, CT_3, CT_5 \rangle \simeq* S_{30}$. -/
theorem nonempty_horizTwo_sup_horizThree_sup_horizFive_mulEquiv_perm_thirty :
    Nonempty (↥(horizontalClassTranspositionGroup 2 ⊔ horizontalClassTranspositionGroup 3 ⊔
      horizontalClassTranspositionGroup 5) ≃* Perm (Fin 30)) := by
  let K := horizontalClassTranspositionGroup 2 ⊔ horizontalClassTranspositionGroup 3 ⊔
    horizontalClassTranspositionGroup 5
  have h15_le : horizontalClassTranspositionGroup 15 ≤ K := by
    rw [← horizThree_sup_horizFive_eq_horizFifteen]
    exact sup_le (le_sup_of_le_left le_sup_right) le_sup_right
  have hK : K ≤ horizontalClassTranspositionGroup 30 := sup_le
    (sup_le (horizontalClassTranspositionGroup_le_of_dvd (by omega) ⟨15, rfl⟩)
      (horizontalClassTranspositionGroup_le_of_dvd (by omega) ⟨10, rfl⟩))
    (horizontalClassTranspositionGroup_le_of_dvd (by omega) ⟨6, rfl⟩)
  let H := (K.subgroupOf (horizontalClassTranspositionGroup 30)).map
    (horizClassTranspositionGroupMulEquivPerm 30).toMonoidHom
  have s2 : syncSwap 2 15 0 1 ∈ H :=
    syncSwap_mem_restrictImage_mul 2 15 (by omega) (by omega) hK (le_sup_of_le_left le_sup_left) 0 1
  have s5 : ∀ r₁ r₂ : Fin 5, syncSwap 5 6 r₁ r₂ ∈ H :=
    syncSwap_mem_restrictImage_mul 5 6 (by omega) (by omega) hK le_sup_right
  have s15 : ∀ r₁ r₂ : Fin 15, syncSwap 15 2 r₁ r₂ ∈ H :=
    syncSwap_mem_restrictImage_mul 15 2 (by omega) (by omega) hK h15_le
  let w10 : Perm (Fin 30) := (syncSwap 2 15 0 1 * syncSwap 5 6 0 1 * syncSwap 5 6 0 2) ^ 3
  have hw10 : w10 ∈ H := H.pow_mem (H.mul_mem (H.mul_mem s2 (s5 0 1)) (s5 0 2)) 3
  have hw10_eq : w10 = Equiv.swap (8 : Fin 30) 9 * Equiv.swap 18 19 * Equiv.swap 28 29 := by
    decide
  let c0 : Perm (Fin 30) := w10 * (syncSwap 15 2 0 8 * w10 * syncSwap 15 2 0 8)
  have hc0 : c0 ∈ H := H.mul_mem hw10 (H.mul_mem (H.mul_mem (s15 0 8) hw10) (s15 0 8))
  have hc0_eq : c0 = Equiv.swap (0 : Fin 30) 9 * Equiv.swap 0 8 := by
    dsimp only [c0]; rw [hw10_eq]; decide
  let c1 : Perm (Fin 30) := syncSwap 15 2 0 14 * c0 * syncSwap 15 2 0 14
  have hc1 : c1 ∈ H := H.mul_mem (H.mul_mem (s15 0 14) hc0) (s15 0 14)
  have hc1_eq : c1 = Equiv.swap (14 : Fin 30) 9 * Equiv.swap 14 8 := by
    dsimp only [c1]; rw [hc0_eq]; decide
  let c2 : Perm (Fin 30) := syncSwap 15 2 8 13 * c1 * syncSwap 15 2 8 13
  have hc2 : c2 ∈ H := H.mul_mem (H.mul_mem (s15 8 13) hc1) (s15 8 13)
  have hc2_eq : c2 = Equiv.swap (14 : Fin 30) 9 * Equiv.swap 14 13 := by
    dsimp only [c2]; rw [hc1_eq]; decide
  have h34 : Equiv.swap (3 : Fin 30) 4 ∈ H := by
    have hid : w10 * syncSwap 15 2 13 14 * syncSwap 15 2 3 4 * (c1 * c2) =
        Equiv.swap (3 : Fin 30) 4 := by
      rw [hw10_eq, hc1_eq, hc2_eq]
      decide
    exact hid ▸ H.mul_mem (H.mul_mem (H.mul_mem hw10 (s15 13 14)) (s15 3 4)) (H.mul_mem hc1 hc2)
  have hlo : ∀ i : Fin 15, Equiv.swap (3 : Fin 30) ⟨i.1, by have := i.isLt; omega⟩ ∈ H := by
    intro i; have hi := i.isLt
    by_cases hi3 : i.1 = 3
    · have : (⟨i.1, by omega⟩ : Fin 30) = 3 := Fin.ext hi3
      rw [this, Equiv.swap_self]; exact H.one_mem
    · have hsync : syncSwap 15 2 4 i =
          Equiv.swap (4 : Fin 30) ⟨i.1, by omega⟩ *
            Equiv.swap (19 : Fin 30) ⟨15 + i.1, by omega⟩ := syncSwap_two_eq_swap_mul 4 i
      have ha : syncSwap 15 2 4 i 3 = 3 := by
        have hinner : Equiv.swap (19 : Fin 30) ⟨15 + i.1, by omega⟩ 3 = 3 :=
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
        rw [hsync, Perm.mul_apply, hinner, Equiv.swap_apply_of_ne_of_ne (by decide)
          (fun h ↦ hi3 (congrArg Fin.val h).symm)]
      have hb : syncSwap 15 2 4 i 4 = ⟨i.1, by omega⟩ := by
        have hinner : Equiv.swap (19 : Fin 30) ⟨15 + i.1, by omega⟩ 4 = 4 :=
          Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
        rw [hsync, Perm.mul_apply, hinner, Equiv.swap_apply_left]
      exact swap_conj_eval H (s15 4 i) h34 ha hb
  have hlo_pair : ∀ i j : Fin 15,
      Equiv.swap (⟨i.1, by have := i.isLt; omega⟩ : Fin 30)
        ⟨j.1, by have := j.isLt; omega⟩ ∈ H := fun i j ↦
    swap_trans_mem H (by rw [Equiv.swap_comm]; exact hlo i) (hlo j)
  have hhi_pair : ∀ i j : Fin 15,
      Equiv.swap (⟨15 + i.1, by have := i.isLt; omega⟩ : Fin 30)
        ⟨15 + j.1, by have := j.isLt; omega⟩ ∈ H := by
    intro i j; have hi := i.isLt; have hj := j.isLt
    have hmul := H.mul_mem (hlo_pair i j) (s15 i j)
    rw [syncSwap_two_eq_swap_mul i j, ← mul_assoc, Equiv.swap_mul_self, one_mul] at hmul
    exact hmul
  have h12_14 : Equiv.swap (12 : Fin 30) 14 ∈ H := hlo_pair 12 14
  have h13_15 : Equiv.swap (13 : Fin 30) 15 ∈ H := by
    have hid : Equiv.swap (12 : Fin 30) 14 * (syncSwap 2 15 0 1 *
        (Equiv.swap 12 14 * syncSwap 2 15 0 1 * Equiv.swap 12 14)) =
        Equiv.swap (13 : Fin 30) 15 := by ext x; fin_cases x <;> decide
    exact hid ▸ H.mul_mem h12_14 (H.mul_mem s2 (H.mul_mem (H.mul_mem h12_14 s2) h12_14))
  have h3_15 : Equiv.swap (3 : Fin 30) 15 ∈ H := swap_trans_mem H (hlo 13) h13_15
  refine ⟨mulEquivPermOfMapEqTop hK (subgroup_eq_top_of_swap_star H 3 fun v ↦ ?_)⟩
  by_cases hv : v.1 < 15
  · exact hlo ⟨v.1, hv⟩
  · have hv' : v = ⟨15 + (v.1 - 15), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hv']
    exact swap_trans_mem H h3_15 (hhi_pair 0 ⟨v.1 - 15, by omega⟩)

/-- Exact order $|\langle CT_2, CT_3, CT_5 \rangle| = 30!$. -/
theorem card_horizTwo_sup_horizThree_sup_horizFive :
    Nat.card (horizontalClassTranspositionGroup 2 ⊔ horizontalClassTranspositionGroup 3 ⊔
      horizontalClassTranspositionGroup 5 : Subgroup (Perm ℤ)) = Nat.factorial 30 := by
  obtain ⟨e⟩ := nonempty_horizTwo_sup_horizThree_sup_horizFive_mulEquiv_perm_thirty
  exact natCard_eq_factorial_of_mulEquivPerm e

/-! ### 4. Conjecture and open questions -/

/-- The set of all canonical class transpositions
$\tau_{r_1(m_1), r_2(m_2)} \in \mathrm{Perm}(\mathbb{Z})$
with $0 \le r_1 < m_1$, $0 \le r_2 < m_2$, and $r_1(m_1) \cap r_2(m_2) = \emptyset$. -/
def canonicalClassTranspositions : Set (Perm ℤ) :=
  {σ : Perm ℤ |
    ∃ (m₁ m₂ : ℕ) (r₁ : Fin m₁) (r₂ : Fin m₂)
      (hdisj : Disjoint (Int.residueClass (r₁ : ℤ) m₁) (Int.residueClass (r₂ : ℤ) m₂)),
      σ = classTransposition (r₁ : ℤ) m₁ (r₂ : ℤ) m₂ r₁.pos r₂.pos hdisj}

/-- Kourovka Notebook Problem 18.48: are there only finitely many positive integers occurring as
orders of products of two class transpositions? -/
def Kourovka1848Question : Prop :=
  {n : ℕ | 0 < n ∧ ∃ σ ∈ canonicalClassTranspositions,
    ∃ η ∈ canonicalClassTranspositions, orderOf (σ * η) = n}.Finite

/-- Cumulative horizontal conjecture: for every $k > 3$, the group $CT_{(k)}$ is isomorphic to
the symmetric group $S_N$, where $N = \mathrm{lcm}(2, 3, \dots, k)$. -/
def CumulativeHorizConjecture : Prop :=
  ∀ k > 3, Nonempty (cumulHorizClassTranspositionGroup k ≃* Perm (Fin ((Finset.Icc 2 k).lcm id)))

/-- Base case $k = 4$ of `CumulativeHorizConjecture`:
$CT_{(4)} \simeq* S_{\mathrm{lcm}(2,3,4)} = S_{12}$. -/
theorem cumulativeHorizConjecture_at_four :
    Nonempty (cumulHorizClassTranspositionGroup 4 ≃* Perm (Fin ((Finset.Icc 2 4).lcm id))) := by
  have hlcm : (Finset.Icc 2 4).lcm id = 12 := by decide
  rw [hlcm]; exact nonempty_cumulHorizFour_mulEquiv_perm_twelve

/-- Finite-width question for $CT_{\infty} = \bigsqcup_{m} CT_m$: is there a uniform bound $n$
such that every element of $CT_{\infty}$ is a product of at most $n$ horizontal class
transpositions? -/
def HorizFiniteWidthQuestion : Prop :=
  ∃ n : ℕ, ∀ g ∈ ⨆ m : ℕ, horizontalClassTranspositionGroup m,
    ∃ l : List {σ : Perm ℤ // ∃ (m : ℕ) (r₁ r₂ : Fin m), σ = horizClassTransposition m r₁ r₂},
      l.length ≤ n ∧ (l.map Subtype.val).prod = g

/-- The family of subgroups of $\mathrm{Perm}(\mathbb{Z})$ generated by three canonical class
transpositions. -/
def ThreeClassTranspositionsSubgroups : Set (Subgroup (Perm ℤ)) :=
  {H : Subgroup (Perm ℤ) |
    ∃ σ₁ ∈ canonicalClassTranspositions, ∃ σ₂ ∈ canonicalClassTranspositions,
      ∃ σ₃ ∈ canonicalClassTranspositions, H = Subgroup.closure {σ₁, σ₂, σ₃}}

/-- The sub-family of subgroups of $\mathrm{Perm}(\mathbb{Z})$ generated by three canonical class
transpositions, two of which commute. -/
def TwoCommutingThreeClassTranspositionsSubgroups : Set (Subgroup (Perm ℤ)) :=
  {H : Subgroup (Perm ℤ) |
    ∃ σ₁ ∈ canonicalClassTranspositions, ∃ σ₂ ∈ canonicalClassTranspositions,
      ∃ σ₃ ∈ canonicalClassTranspositions,
      Commute σ₁ σ₂ ∧ H = Subgroup.closure {σ₁, σ₂, σ₃}}

/-- Inclusion between the two three-generator class transposition subgroup families. -/
theorem twoCommutingThreeClassTranspositions_subset :
    TwoCommutingThreeClassTranspositionsSubgroups ⊆ ThreeClassTranspositionsSubgroups :=
  fun _ ⟨σ₁, h₁, σ₂, h₂, σ₃, h₃, _, hH⟩ ↦ ⟨σ₁, h₁, σ₂, h₂, σ₃, h₃, hH⟩

/-- Every subgroup generated by three canonical class transpositions lies inside $CT(\mathbb{Z})$.
-/
theorem threeClassTranspositions_le_classTranspositionGroup
    {H : Subgroup (Perm ℤ)} (hH : H ∈ ThreeClassTranspositionsSubgroups) :
    H ≤ classTranspositionGroup := by
  rcases hH with ⟨σ₁, ⟨m₁, m₁', r₁, r₁', hd₁, rfl⟩,
    σ₂, ⟨m₂, m₂', r₂, r₂', hd₂, rfl⟩, σ₃, ⟨m₃, m₃', r₃, r₃', hd₃, rfl⟩, rfl⟩
  rw [Subgroup.closure_le]
  rintro τ (rfl | rfl | rfl) <;> exact classTransposition_mem_classTranspositionGroup _ _ _

/-- Any two canonical class transpositions generate a dihedral group of order
$2 \cdot \mathrm{orderOf}(\sigma_1 \sigma_2)$ (infinite dihedral when
$\mathrm{orderOf}(\sigma_1 \sigma_2) = 0$). -/
theorem dihedral_closure_two_canonicalClassTranspositions
    {σ₁ σ₂ : Perm ℤ} (h₁ : σ₁ ∈ canonicalClassTranspositions)
    (h₂ : σ₂ ∈ canonicalClassTranspositions) :
    Nonempty (DihedralGroup (orderOf (σ₁ * σ₂)) ≃* Subgroup.closure ({σ₁, σ₂} : Set (Perm ℤ))) := by
  rcases h₁ with ⟨m₁, n₁, r₁, s₁, hd₁, rfl⟩
  rcases h₂ with ⟨m₂, n₂, r₂, s₂, hd₂, rfl⟩
  let H := Subgroup.closure
    ({classTransposition (r₁ : ℤ) m₁ (s₁ : ℤ) n₁ r₁.pos s₁.pos hd₁,
      classTransposition (r₂ : ℤ) m₂ (s₂ : ℤ) n₂ r₂.pos s₂.pos hd₂} : Set (Perm ℤ))
  let a : H := ⟨classTransposition (r₁ : ℤ) m₁ (s₁ : ℤ) n₁ r₁.pos s₁.pos hd₁,
    Subgroup.subset_closure (by simp)⟩
  let b : H := ⟨classTransposition (r₂ : ℤ) m₂ (s₂ : ℤ) n₂ r₂.pos s₂.pos hd₂,
    Subgroup.subset_closure (by simp)⟩
  have ha2 : a * a = 1 := Subtype.ext (classTransposition_mul_self _ _ _ _ r₁.pos s₁.pos hd₁)
  have hb2 : b * b = 1 := Subtype.ext (classTransposition_mul_self _ _ _ _ r₂.pos s₂.pos hd₂)
  have ha1 : a ≠ 1 := fun h ↦
    classTransposition_ne_one _ _ _ _ r₁.pos s₁.pos hd₁ (congrArg Subtype.val h)
  have hb1 : b ≠ 1 := fun h ↦
    classTransposition_ne_one _ _ _ _ r₂.pos s₂.pos hd₂ (congrArg Subtype.val h)
  have hord : orderOf (a * b) = orderOf
      (classTransposition (r₁ : ℤ) m₁ (s₁ : ℤ) n₁ r₁.pos s₁.pos hd₁ *
       classTransposition (r₂ : ℤ) m₂ (s₂ : ℤ) n₂ r₂.pos s₂.pos hd₂) :=
    (orderOf_injective H.subtype Subtype.val_injective (a * b)).symm
  have hgen : Subgroup.closure ({a, b} : Set H) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact Subgroup.subset_closure (by simp [a])
      · exact Subgroup.subset_closure (by simp [b])
    | one => exact Subgroup.one_mem _
    | mul _ _ _ _ ihx ihy => exact Subgroup.mul_mem _ ihx ihy
    | inv _ _ ih => exact Subgroup.inv_mem _ ih
  exact TauCeti.nonempty_dihedralGroup_mulEquiv ha2 hb2 ha1 hb1 hord hgen

/-- Concrete member of `ThreeClassTranspositionsSubgroups`: $CT_{(3)} \simeq* S_5$ is generated by
$\tau_{0(2),1(2)}, \tau_{0(3),1(3)}, \tau_{0(3),2(3)}$. -/
theorem cumulHorizThree_mem_threeClassTranspositions :
    cumulHorizClassTranspositionGroup 3 ∈ ThreeClassTranspositionsSubgroups := by
  refine ⟨horizClassTransposition 2 0 1, ?_, horizClassTransposition 3 0 1, ?_,
    horizClassTransposition 3 0 2, ?_, ?_⟩
  · rw [horizClassTransposition_eq_classTransposition (by decide)]; exact ⟨2, 2, 0, 1, _, rfl⟩
  · rw [horizClassTransposition_eq_classTransposition (by decide)]; exact ⟨3, 3, 0, 1, _, rfl⟩
  · rw [horizClassTransposition_eq_classTransposition (by decide)]; exact ⟨3, 3, 0, 2, _, rfl⟩
  · rw [cumulHorizClassTranspositionGroup_three]
    let S := Subgroup.closure ({horizClassTransposition 2 0 1,
      horizClassTransposition 3 0 1, horizClassTransposition 3 0 2} : Set (Perm ℤ))
    have h201 : horizClassTransposition 2 0 1 ∈ S := Subgroup.subset_closure (by simp)
    have h301 : horizClassTransposition 3 0 1 ∈ S := Subgroup.subset_closure (by simp)
    have h302 : horizClassTransposition 3 0 2 ∈ S := Subgroup.subset_closure (by simp)
    change horizontalClassTranspositionGroup 2 ⊔ horizontalClassTranspositionGroup 3 = S
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rw [horizontalClassTranspositionGroup_def, Subgroup.closure_le]
      rintro _ ⟨⟨r₁, r₂⟩, rfl⟩
      fin_cases r₁ <;> fin_cases r₂ <;> dsimp only
      · simp [horizClassTransposition_self]
      · exact h201
      · rw [horizClassTransposition_comm]; exact h201
      · simp [horizClassTransposition_self]
    · rw [horizontalClassTranspositionGroup_def, Subgroup.closure_le]
      rintro _ ⟨⟨r₁, r₂⟩, rfl⟩
      have h12 : horizClassTransposition 3 1 2 =
          horizClassTransposition 3 0 2 * horizClassTransposition 3 0 1 *
            horizClassTransposition 3 0 2 :=
        horiz_eq_of_perm_eq (horizClassTransposition_mem_horizClassTranspositionGroup _ _)
          (Subgroup.mul_mem _ (Subgroup.mul_mem _
            (horizClassTransposition_mem_horizClassTranspositionGroup _ _)
            (horizClassTransposition_mem_horizClassTranspositionGroup _ _))
            (horizClassTransposition_mem_horizClassTranspositionGroup _ _))
          (by simp only [blockRestrictHom_horizClassTransposition]; decide)
      fin_cases r₁ <;> fin_cases r₂ <;> dsimp only
      · simp [horizClassTransposition_self]
      · exact h301
      · exact h302
      · rw [horizClassTransposition_comm]; exact h301
      · simp [horizClassTransposition_self]
      · change horizClassTransposition 3 1 2 ∈ S
        rw [h12]; exact S.mul_mem (S.mul_mem h302 h301) h302
      · rw [horizClassTransposition_comm]; exact h302
      · change horizClassTransposition 3 2 1 ∈ S
        rw [horizClassTransposition_comm, h12]; exact S.mul_mem (S.mul_mem h302 h301) h302
      · simp [horizClassTransposition_self]
    · rw [Subgroup.closure_le]
      rintro τ (rfl | rfl | rfl)
      · exact (le_sup_left : horizontalClassTranspositionGroup 2 ≤ _)
          (horizClassTransposition_mem_horizClassTranspositionGroup _ _)
      · exact (le_sup_right : horizontalClassTranspositionGroup 3 ≤ _)
          (horizClassTransposition_mem_horizClassTranspositionGroup _ _)
      · exact (le_sup_right : horizontalClassTranspositionGroup 3 ≤ _)
          (horizClassTransposition_mem_horizClassTranspositionGroup _ _)

/-- Concrete member of `TwoCommutingThreeClassTranspositionsSubgroups`: $CT_4 \simeq* S_4$ is
generated by $\tau_{0(4),1(4)}, \tau_{2(4),3(4)}, \tau_{1(4),2(4)}$, where the first two commute.
-/
theorem horizFour_mem_twoCommutingThreeClassTranspositions :
    horizontalClassTranspositionGroup 4 ∈ TwoCommutingThreeClassTranspositionsSubgroups := by
  refine ⟨horizClassTransposition 4 0 1, ?_, horizClassTransposition 4 2 3, ?_,
    horizClassTransposition 4 1 2, ?_, ?_, ?_⟩
  · rw [horizClassTransposition_eq_classTransposition (by decide)]; exact ⟨4, 4, 0, 1, _, rfl⟩
  · rw [horizClassTransposition_eq_classTransposition (by decide)]; exact ⟨4, 4, 2, 3, _, rfl⟩
  · rw [horizClassTransposition_eq_classTransposition (by decide)]; exact ⟨4, 4, 1, 2, _, rfl⟩
  · rw [commute_iff_eq]
    exact horiz_eq_of_perm_eq
      (Subgroup.mul_mem _ (horizClassTransposition_mem_horizClassTranspositionGroup _ _)
        (horizClassTransposition_mem_horizClassTranspositionGroup _ _))
      (Subgroup.mul_mem _ (horizClassTransposition_mem_horizClassTranspositionGroup _ _)
        (horizClassTransposition_mem_horizClassTranspositionGroup _ _))
      (by decide)
  · let S := Subgroup.closure ({horizClassTransposition 4 0 1,
      horizClassTransposition 4 2 3, horizClassTransposition 4 1 2} : Set (Perm ℤ))
    change horizontalClassTranspositionGroup 4 = S
    refine le_antisymm ?_ ?_
    · rw [horizontalClassTranspositionGroup_def, Subgroup.closure_le]
      rintro _ ⟨⟨r₁, r₂⟩, rfl⟩
      have h01 : horizClassTransposition 4 0 1 ∈ S := Subgroup.subset_closure (by simp)
      have h23 : horizClassTransposition 4 2 3 ∈ S := Subgroup.subset_closure (by simp)
      have h12 : horizClassTransposition 4 1 2 ∈ S := Subgroup.subset_closure (by simp)
      have h02_eq : horizClassTransposition 4 0 2 =
          horizClassTransposition 4 0 1 * horizClassTransposition 4 1 2 *
            horizClassTransposition 4 0 1 :=
        horiz_eq_of_perm_eq (horizClassTransposition_mem_horizClassTranspositionGroup _ _)
          (Subgroup.mul_mem _ (Subgroup.mul_mem _
            (horizClassTransposition_mem_horizClassTranspositionGroup _ _)
            (horizClassTransposition_mem_horizClassTranspositionGroup _ _))
            (horizClassTransposition_mem_horizClassTranspositionGroup _ _))
          (by simp only [blockRestrictHom_horizClassTransposition]; decide)
      have h02 : horizClassTransposition 4 0 2 ∈ S := by
        rw [h02_eq]; exact S.mul_mem (S.mul_mem h01 h12) h01
      have h13_eq : horizClassTransposition 4 1 3 =
          horizClassTransposition 4 1 2 * horizClassTransposition 4 2 3 *
            horizClassTransposition 4 1 2 :=
        horiz_eq_of_perm_eq (horizClassTransposition_mem_horizClassTranspositionGroup _ _)
          (Subgroup.mul_mem _ (Subgroup.mul_mem _
            (horizClassTransposition_mem_horizClassTranspositionGroup _ _)
            (horizClassTransposition_mem_horizClassTranspositionGroup _ _))
            (horizClassTransposition_mem_horizClassTranspositionGroup _ _))
          (by simp only [blockRestrictHom_horizClassTransposition]; decide)
      have h13 : horizClassTransposition 4 1 3 ∈ S := by
        rw [h13_eq]; exact S.mul_mem (S.mul_mem h12 h23) h12
      have h03_eq : horizClassTransposition 4 0 3 =
          horizClassTransposition 4 0 1 * horizClassTransposition 4 1 3 *
            horizClassTransposition 4 0 1 :=
        horiz_eq_of_perm_eq (horizClassTransposition_mem_horizClassTranspositionGroup _ _)
          (Subgroup.mul_mem _ (Subgroup.mul_mem _
            (horizClassTransposition_mem_horizClassTranspositionGroup _ _)
            (horizClassTransposition_mem_horizClassTranspositionGroup _ _))
            (horizClassTransposition_mem_horizClassTranspositionGroup _ _))
          (by simp only [blockRestrictHom_horizClassTransposition]; decide)
      have h03 : horizClassTransposition 4 0 3 ∈ S := by
        rw [h03_eq]; exact S.mul_mem (S.mul_mem h01 h13) h01
      fin_cases r₁ <;> fin_cases r₂ <;> dsimp only <;> first
        | (rw [horizClassTransposition_self]; exact S.one_mem)
        | exact h01 | (rw [horizClassTransposition_comm]; exact h01)
        | exact h23 | (rw [horizClassTransposition_comm]; exact h23)
        | exact h12 | (rw [horizClassTransposition_comm]; exact h12)
        | exact h02 | (rw [horizClassTransposition_comm]; exact h02)
        | exact h13 | (rw [horizClassTransposition_comm]; exact h13)
        | exact h03 | (rw [horizClassTransposition_comm]; exact h03)
    · rw [Subgroup.closure_le]
      rintro τ (rfl | rfl | rfl) <;>
        exact horizClassTransposition_mem_horizClassTranspositionGroup _ _

end Papers.arxiv_2409_13341
