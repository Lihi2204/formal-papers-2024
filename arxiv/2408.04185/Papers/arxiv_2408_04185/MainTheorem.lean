module

/- Source paper attribution (adapted work):
   Adapted from: Kaimei Huang, Zhicong Lin, and Sherry H. F. Yan,
   "On a conjecture concerning the r-Euler-Mahonian statistic on permutations",
   arXiv:2408.04185 (https://arxiv.org/abs/2408.04185) and J. Combin. Theory Ser. A
   213 (2025), 106008 (https://doi.org/10.1016/j.jcta.2025.106008).
   Copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the source; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2408_04185.Alpha
public import Papers.arxiv_2408_04185.Beta
public import Papers.arxiv_2408_04185.Rawlings

/-!
# Section 3 (Part 5): Theorem `\ref{thden}` and Proof of Conjecture `\ref{con1}`

This module combines Lemmas `\ref{Han}`, `\ref{lemalpha}`, `\ref{lembeta}`, and `\ref{lemtheta}`
to establish Theorem `\ref{thden}` (the bijection $\phi^{\mathrm{den}}_{r, n}$ with its two
statistic laws `\eqref{eqprop1}` and `\eqref{eqprop2}`) and combines Theorem `\ref{thden}` with
Lemma `\ref{Raw}` to prove Conjecture `\ref{con1}` (`\eqref{rden-rmaj}`), confirming that
$(\mathrm{exc}_r, \mathrm{den}_r)$ is $r$-Euler-Mahonian for all $r \ge 1$.

## Main declarations

- `rDenMap`, `rDenMapEquiv`, `rDenMapEquiv_apply`,
  `rDenMap_injective`: the bijection
  $\phi^{\mathrm{den}}_{r, m+1} : \mathfrak{S}_m \times \{0, \dots, m\} \to \mathfrak{S}_{m+1}$
  for $1 \le r \le m$ (Theorem `\ref{thden}`).
- `rExcedanceCount_rDenMap`, `rDenert_rDenMap`: equations `\eqref{eqprop1}`
  and `\eqref{eqprop2}` of Theorem `\ref{thden}`.
- `rExcedanceCount_rDenert_isREulerMahonian`: proof of Conjecture `\ref{con1}`,
  establishing that `(rExcedanceCount · r, rDenert · r)` is $r$-Euler-Mahonian for every `r ≥ 1`.
- `sum_perm_mul_pow_rExcedanceCount_rDenert`: bivariate generating-polynomial identity
  `\eqref{rden-rmaj}` of Conjecture `\ref{con1}` over any commutative semiring `R`.
- `sum_perm_mul_pow_excedanceCount_denert`: specialization `r = 1` recovering
  Denert's equidistribution `\eqref{den-maj}`.

## Source correspondence

- `main.tex` (Section 1, lines 233–238; Section 3, lines 403–419
  and 811–833):
  - Definition of $\phi^{\mathrm{den}}_{r, n}$ (lines 813–820): `rDenMap`.
  - Theorem `\ref{thden}` (lines 403–419, 822–826): `rDenMapEquiv`,
    `rExcedanceCount_rDenMap`, `rDenert_rDenMap`.
  - Conjecture `\ref{con1}` / equation `\eqref{rden-rmaj}` (lines 233–238, 830–833):
    `rExcedanceCount_rDenert_isREulerMahonian`, `sum_perm_mul_pow_rExcedanceCount_rDenert`.

## Formalization Notes

See `README.md#formalization-notes` (and `Papers/arxiv_2408_04185/Defs.lean`): at the
boundary $r = n$, $\mathrm{den}_r(\pi) = \mathrm{inv}(\pi)$ does not hold pointwise for every
$\pi \in \mathfrak{S}_n$ (e.g. $\mathrm{den}_3(132) = 2 \ne 1 = \mathrm{inv}(132)$), though
$(\mathrm{exc}_r, \mathrm{den}_r)$ and $(\mathrm{rdes}, \mathrm{rmaj})$ remain equidistributed
over $\mathfrak{S}_n$ for all $r \ge n$ (proved here via `insertValueTop` and `flipSpace`).
-/

@[expose] public section

namespace Papers.arxiv_2408_04185

open Equiv (Perm)
open Equiv.Perm

section TheoremDen

variable {m : ℕ}

private lemma disjoint_rAlphaDomain_rBetaDomain (m r : ℕ) :
    _root_.Disjoint (rAlphaDomain m r) (rBetaDomain m r) := by
  rw [Finset.disjoint_left]
  intro ⟨π, c⟩ hcA hcB
  obtain ⟨_, x₁, hx₁, hxc₁⟩ := (mem_rAlphaDomain_iff (π, c)).mp hcA
  obtain ⟨_, x₂, hx₂, hxc₂⟩ := (mem_rBetaDomain_iff (π, c)).mp hcB
  have hx_eq : x₁ = x₂ := Fin.castSucc_inj.mp (hxc₁.symm.trans hxc₂)
  subst hx_eq
  exact Finset.disjoint_left.mp (disjoint_rLowExcedancePlaces_rLowNonExcedancePlaces π r) hx₁ hx₂

private lemma not_ge_of_mem_rAlphaDomain {m r : ℕ} {π : Perm (Fin m)} {c : Fin (m + 1)}
    (hc : (π, c) ∈ rAlphaDomain m r) :
    ¬ (c = 0 ∨ ∃ x : Fin m, ((rDenLabelEquiv π) r).symm c = x.castSucc ∧ r ≤ (x : ℕ) + 1) := by
  obtain ⟨hc0, x, hx, hxc⟩ := (mem_rAlphaDomain_iff (π, c)).mp hc
  rintro (rfl | ⟨y, hyc, hyr⟩)
  · exact hc0 rfl
  · have hxy : x = y := Fin.castSucc_inj.mp (hxc.symm.trans hyc)
    subst hxy
    have hxr := ((mem_rLowExcedancePlaces_iff π r x).mp hx).1
    omega

private lemma not_ge_of_mem_rBetaDomain {m r : ℕ} {π : Perm (Fin m)} {c : Fin (m + 1)}
    (hc : (π, c) ∈ rBetaDomain m r) :
    ¬ (c = 0 ∨ ∃ x : Fin m, ((rDenLabelEquiv π) r).symm c = x.castSucc ∧ r ≤ (x : ℕ) + 1) := by
  obtain ⟨hc0, x, hx, hxc⟩ := (mem_rBetaDomain_iff (π, c)).mp hc
  rintro (rfl | ⟨y, hyc, hyr⟩)
  · exact hc0 rfl
  · have hxy : x = y := Fin.castSucc_inj.mp (hxc.symm.trans hyc)
    subst hxy
    have hxr := ((mem_rLowNonExcedancePlaces_iff π r x).mp hx).1
    omega

private lemma rDen_branch_trichotomy (π : Perm (Fin m)) (r : ℕ) (c : Fin (m + 1)) :
    (π, c) ∈ rAlphaDomain m r ∨
      (π, c) ∈ rBetaDomain m r ∨
      (c = 0 ∨ ∃ x : Fin m, ((rDenLabelEquiv π) r).symm c = x.castSucc ∧ r ≤ (x : ℕ) + 1) := by
  by_cases hc0 : c = 0
  · exact Or.inr (Or.inr (Or.inl hc0))
  · obtain ⟨x, hxc⟩ := exists_castSucc_rDenLabelEquiv_symm_of_ne_zero π r hc0
    rcases lt_or_ge ((x : ℕ) + 1) r with hxr | hxr
    · rcases lt_or_ge ((π x : ℕ) + 1) r with hπx | hπx
      · exact Or.inr (Or.inl ((mem_rBetaDomain_iff (π, c)).mpr
          ⟨hc0, x, (mem_rLowNonExcedancePlaces_iff π r x).mpr ⟨hxr, hπx⟩, hxc⟩))
      · exact Or.inl ((mem_rAlphaDomain_iff (π, c)).mpr
          ⟨hc0, x, (mem_rLowExcedancePlaces_iff π r x).mpr ⟨hxr, hπx⟩, hxc⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨x, hxc, hxr⟩))

/-- The $r$-level Denert insertion map
$\phi^{\mathrm{den}}_{r, m + 1} : \mathfrak{S}_m \times \{0, \dots, m\} \to \mathfrak{S}_{m + 1}$
for $1 \le r \le m$ (Section 3, lines 813–820 of `main.tex`). -/
noncomputable def rDenMap {m r : ℕ} (hrm : r ≤ m) (π : Perm (Fin m)) (c : Fin (m + 1)) :
    Perm (Fin (m + 1)) :=
  if hcA : (π, c) ∈ rAlphaDomain m r then
    rAlphaMap hrm π c hcA
  else if hcB : (π, c) ∈ rBetaDomain m r then
    rBetaMap hrm π c hcB
  else
    hanMap π c

theorem rDenMap_of_mem_rAlphaDomain {m r : ℕ} (hrm : r ≤ m) {π : Perm (Fin m)} {c : Fin (m + 1)}
    (hc : (π, c) ∈ rAlphaDomain m r) :
    rDenMap hrm π c = rAlphaMap hrm π c hc := by
  dsimp only [rDenMap]
  rw [dite_eq_left hc]

theorem rDenMap_of_mem_rBetaDomain {m r : ℕ} (hrm : r ≤ m) {π : Perm (Fin m)} {c : Fin (m + 1)}
    (hc : (π, c) ∈ rBetaDomain m r) :
    rDenMap hrm π c = rBetaMap hrm π c hc := by
  have hnotA : (π, c) ∉ rAlphaDomain m r :=
    Finset.disjoint_right.mp (disjoint_rAlphaDomain_rBetaDomain m r) hc
  dsimp only [rDenMap]
  rw [dite_eq_right hnotA, dite_eq_left hc]

theorem rDenMap_of_notMem {m r : ℕ} (hrm : r ≤ m) {π : Perm (Fin m)} {c : Fin (m + 1)}
    (hnotA : (π, c) ∉ rAlphaDomain m r) (hnotB : (π, c) ∉ rBetaDomain m r) :
    rDenMap hrm π c = hanMap π c := by
  dsimp only [rDenMap]
  rw [dite_eq_right hnotA, dite_eq_right hnotB]

/-- **Theorem `\ref{thden}`, equation `\eqref{eqprop1}`**: for `1 ≤ r ≤ m`,
$\mathrm{exc}_r(\phi^{\mathrm{den}}_{r, m+1}(\pi, c))$ equals $\mathrm{exc}_r(\pi)$ when
$0 \le c \le \mathrm{exc}_r(\pi) + r - 1$ and $\mathrm{exc}_r(\pi) + 1$ otherwise. -/
theorem rExcedanceCount_rDenMap {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (π : Perm (Fin m))
    (c : Fin (m + 1)) :
    (rExcedanceCount (rDenMap hrm π c)) r =
      if (c : ℕ) ≤ (rExcedanceCount π) r + r - 1 then
        (rExcedanceCount π) r
      else
        (rExcedanceCount π) r + 1 := by
  rcases rDen_branch_trichotomy π r c with hcA | hcB | hcGe
  · have hgt := lt_of_mem_rAlphaDomain (by omega) hcA
    rw [rDenMap_of_mem_rAlphaDomain hrm hcA, rExcedanceCount_rAlphaMap,
      ite_eq_right (not_le.mpr hgt)]
  · have hle := le_of_mem_rBetaDomain (by omega) hcB
    rw [rDenMap_of_mem_rBetaDomain hrm hcB, rExcedanceCount_rBetaMap, ite_eq_left hle]
  · have hnotA : (π, c) ∉ rAlphaDomain m r := fun h ↦ not_ge_of_mem_rAlphaDomain h hcGe
    have hnotB : (π, c) ∉ rBetaDomain m r := fun h ↦ not_ge_of_mem_rBetaDomain h hcGe
    rw [rDenMap_of_notMem hrm hnotA hnotB, rExcedanceCount_hanMap_of_ge hr1 hrm π c hcGe]

/-- **Theorem `\ref{thden}`, equation `\eqref{eqprop2}`**: for `1 ≤ r ≤ m`,
$\mathrm{den}_r(\phi^{\mathrm{den}}_{r, m+1}(\pi, c)) = \mathrm{den}_r(\pi) + c$. -/
theorem rDenert_rDenMap {m r : ℕ} (hrm : r ≤ m) (π : Perm (Fin m)) (c : Fin (m + 1)) :
    (rDenert (rDenMap hrm π c)) r = (rDenert π) r + (c : ℕ) := by
  rcases rDen_branch_trichotomy π r c with hcA | hcB | hcGe
  · rw [rDenMap_of_mem_rAlphaDomain hrm hcA, rDenert_rAlphaMap]
  · rw [rDenMap_of_mem_rBetaDomain hrm hcB, rDenert_rBetaMap]
  · have hnotA : (π, c) ∉ rAlphaDomain m r := fun h ↦ not_ge_of_mem_rAlphaDomain h hcGe
    have hnotB : (π, c) ∉ rBetaDomain m r := fun h ↦ not_ge_of_mem_rBetaDomain h hcGe
    rw [rDenMap_of_notMem hrm hnotA hnotB, rDenert_hanMap_of_ge r π c hcGe]

/-- **Theorem `\ref{thden}`, injectivity**: $\phi^{\mathrm{den}}_{r, m+1}$ is injective for
$1 \le r \le m$. -/
theorem rDenMap_injective {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    Function.Injective (Function.uncurry (@rDenMap m r hrm)) := by
  rintro ⟨π₁, c₁⟩ ⟨π₂, c₂⟩ h
  dsimp only [Function.uncurry] at h
  rcases rDen_branch_trichotomy π₁ r c₁ with hcA₁ | hcB₁ | hcGe₁
  · have hmem₁ := rAlphaMap_mem_rGrandeFixedComplStar hrm π₁ c₁ hcA₁
    rw [rDenMap_of_mem_rAlphaDomain hrm hcA₁] at h
    rcases rDen_branch_trichotomy π₂ r c₂ with hcA₂ | hcB₂ | hcGe₂
    · rw [rDenMap_of_mem_rAlphaDomain hrm hcA₂] at h
      obtain ⟨rfl, rfl⟩ := rAlphaMap_injective hrm hcA₁ hcA₂ h
      rfl
    · rw [rDenMap_of_mem_rBetaDomain hrm hcB₂] at h
      have hnot₂ := (Finset.mem_sdiff.mp
        (rBetaMap_mem_rGrandeFixedCompl_sdiff hr1 hrm π₂ c₂ hcB₂)).2
      exact absurd (h ▸ hmem₁) hnot₂
    · have hnotA₂ : (π₂, c₂) ∉ rAlphaDomain m r := fun h' ↦ not_ge_of_mem_rAlphaDomain h' hcGe₂
      have hnotB₂ : (π₂, c₂) ∉ rBetaDomain m r := fun h' ↦ not_ge_of_mem_rBetaDomain h' hcGe₂
      rw [rDenMap_of_notMem hrm hnotA₂ hnotB₂] at h
      have hmem₁' := (mem_rGrandeFixedComplStar_iff hr1 (by omega) _).mp hmem₁
      exact absurd (h ▸ hmem₁'.1) (hanMap_not_mem_rGrandeFixedCompl_of_ge hrm π₂ c₂ hcGe₂)
  · have hmem₁ := rBetaMap_mem_rGrandeFixedCompl_sdiff hr1 hrm π₁ c₁ hcB₁
    rw [rDenMap_of_mem_rBetaDomain hrm hcB₁] at h
    rcases rDen_branch_trichotomy π₂ r c₂ with hcA₂ | hcB₂ | hcGe₂
    · rw [rDenMap_of_mem_rAlphaDomain hrm hcA₂] at h
      have hmem₂ := rAlphaMap_mem_rGrandeFixedComplStar hrm π₂ c₂ hcA₂
      exact absurd (h.symm ▸ hmem₂) (Finset.mem_sdiff.mp hmem₁).2
    · rw [rDenMap_of_mem_rBetaDomain hrm hcB₂] at h
      obtain ⟨rfl, rfl⟩ := rBetaMap_injective hrm hcB₁ hcB₂ h
      rfl
    · have hnotA₂ : (π₂, c₂) ∉ rAlphaDomain m r := fun h' ↦ not_ge_of_mem_rAlphaDomain h' hcGe₂
      have hnotB₂ : (π₂, c₂) ∉ rBetaDomain m r := fun h' ↦ not_ge_of_mem_rBetaDomain h' hcGe₂
      rw [rDenMap_of_notMem hrm hnotA₂ hnotB₂] at h
      exact absurd (h ▸ (Finset.mem_sdiff.mp hmem₁).1)
        (hanMap_not_mem_rGrandeFixedCompl_of_ge hrm π₂ c₂ hcGe₂)
  · have hnotA₁ : (π₁, c₁) ∉ rAlphaDomain m r := fun h' ↦ not_ge_of_mem_rAlphaDomain h' hcGe₁
    have hnotB₁ : (π₁, c₁) ∉ rBetaDomain m r := fun h' ↦ not_ge_of_mem_rBetaDomain h' hcGe₁
    rw [rDenMap_of_notMem hrm hnotA₁ hnotB₁] at h
    rcases rDen_branch_trichotomy π₂ r c₂ with hcA₂ | hcB₂ | hcGe₂
    · rw [rDenMap_of_mem_rAlphaDomain hrm hcA₂] at h
      have hmem₂ := (mem_rGrandeFixedComplStar_iff hr1 (by omega) _).mp
        (rAlphaMap_mem_rGrandeFixedComplStar hrm π₂ c₂ hcA₂)
      exact absurd (h.symm ▸ hmem₂.1) (hanMap_not_mem_rGrandeFixedCompl_of_ge hrm π₁ c₁ hcGe₁)
    · rw [rDenMap_of_mem_rBetaDomain hrm hcB₂] at h
      have hmem₂ := rBetaMap_mem_rGrandeFixedCompl_sdiff hr1 hrm π₂ c₂ hcB₂
      exact absurd (h.symm ▸ (Finset.mem_sdiff.mp hmem₂).1)
        (hanMap_not_mem_rGrandeFixedCompl_of_ge hrm π₁ c₁ hcGe₁)
    · have hnotA₂ : (π₂, c₂) ∉ rAlphaDomain m r := fun h' ↦ not_ge_of_mem_rAlphaDomain h' hcGe₂
      have hnotB₂ : (π₂, c₂) ∉ rBetaDomain m r := fun h' ↦ not_ge_of_mem_rBetaDomain h' hcGe₂
      rw [rDenMap_of_notMem hrm hnotA₂ hnotB₂] at h
      have hpair : (π₁, c₁) = (π₂, c₂) := @hanMap_injective m (π₁, c₁) (π₂, c₂) h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      rfl

/-- **Theorem `\ref{thden}`**: for $1 \le r < n$ (written $n = m + 1$, $1 \le r \le m$),
$\phi^{\mathrm{den}}_{r, m+1} : \mathfrak{S}_m \times \{0, \dots, m\} \to \mathfrak{S}_{m+1}$
is a bijection. -/
noncomputable def rDenMapEquiv (m r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    Perm (Fin m) × Fin (m + 1) ≃ Perm (Fin (m + 1)) :=
  have hcard : Fintype.card (Perm (Fin m) × Fin (m + 1)) = Fintype.card (Perm (Fin (m + 1))) := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin, Nat.factorial_succ, mul_comm]
  Equiv.ofBijective (Function.uncurry (@rDenMap m r hrm))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨rDenMap_injective hr1 hrm, hcard⟩)

@[simp]
theorem rDenMapEquiv_apply (m r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (x : Perm (Fin m) × Fin (m + 1)) :
    rDenMapEquiv m r hr1 hrm x = rDenMap hrm x.1 x.2 :=
  rfl

end TheoremDen

section BoundaryCase

private lemma rDenert_insertValueTop_last {m : ℕ} (π : Perm (Fin m)) :
    (rDenert (insertValueTop (Fin.last m) π)) (m + 1) = (invCount π) := by
  set σ := insertValueTop (Fin.last m) π
  have hExc : (rExcedancePlaces σ) (m + 1) = ∅ := by
    ext i
    simp only [mem_rExcedancePlaces_iff, Finset.notMem_empty, iff_false, not_and]
    intro hlt
    have hi_ne : i ≠ Fin.last m := by
      intro hi_eq
      subst hi_eq
      dsimp only [σ] at hlt
      rw [insertValueTop_apply_same] at hlt
      exact (lt_irrefl _) hlt
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi_ne
    have hval : σ j.castSucc = (π j).castSucc := by
      dsimp only [σ]
      rw [← Fin.succAbove_last_apply]
      exact insertValueTop_apply_succAbove (Fin.last m) π j
    rw [hval, Fin.val_castSucc]
    omega
  have hNexc : (rNonExcedancePlaces σ) (m + 1) = Finset.univ := by
    rw [rNonExcedancePlaces_def, hExc, Finset.compl_empty]
  have hinv : (Finset.univ.inversions σ).card = (invCount σ) := by
    rw [invCount_def, Finset.inversions_univ]
  rw [rDenert_def, hExc, hNexc, Finset.sum_empty, Finset.inversions_empty, Finset.card_empty,
    zero_add, zero_add, hinv, invCount_insertValueTop, Fin.val_last, Nat.sub_self, add_zero]

private lemma rDenert_insertValueTop_castSucc {m : ℕ} (j : Fin m) (π : Perm (Fin m)) :
    (rDenert (insertValueTop j.castSucc π)) (m + 1) = (invCount π) + ((j : ℕ) + 1) := by
  set σ := insertValueTop j.castSucc π
  have hExc : (rExcedancePlaces σ) (m + 1) = {j.castSucc} := by
    ext i
    simp only [mem_rExcedancePlaces_iff, Finset.mem_singleton]
    induction i using Fin.succAboveCases j.castSucc with
    | x =>
      rw [insertValueTop_apply_same]
      exact iff_of_true ⟨Fin.lt_def.mpr (by simp), by simp⟩ rfl
    | p u =>
      rw [insertValueTop_apply_succAbove]
      exact iff_of_false (by simp) (Fin.succAbove_ne j.castSucc u)
  have hNexc : (rNonExcedancePlaces σ) (m + 1) = Finset.univ.map j.castSucc.succAboveEmb := by
    ext i
    rw [rNonExcedancePlaces_def, Finset.mem_compl, hExc, Finset.mem_singleton, Finset.mem_map]
    induction i using Fin.succAboveCases j.castSucc with
    | x =>
      simp only [not_true_eq_false, Fin.coe_succAboveEmb, false_iff, not_exists, not_and]
      intro u _ h
      exact Fin.succAbove_ne j.castSucc u h
    | p u =>
      simp only [Fin.coe_succAboveEmb, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ ⟨u, rfl⟩, fun _ ↦ Fin.succAbove_ne j.castSucc u⟩
  have hinv_nexc : (((rNonExcedancePlaces σ) (m + 1)).inversions σ).card = (invCount π) := by
    rw [hNexc, invCount_def, Finset.inversions_univ]
    symm
    refine Finset.card_bij (fun p _ ↦ (j.castSucc.succAbove p.1, j.castSucc.succAbove p.2))
      ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_inversions]
      refine ⟨Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩,
        Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩,
        Fin.succAbove_lt_succAbove_iff.mpr hp.1, ?_⟩
      rw [insertValueTop_apply_succAbove, insertValueTop_apply_succAbove,
        Fin.castSucc_lt_castSucc_iff]
      exact hp.2
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.succAbove_right_injective h.1) (Fin.succAbove_right_injective h.2)
    · rintro ⟨u, v⟩ huv
      rw [Finset.mem_inversions] at huv
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp huv.1
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp huv.2.1
      refine ⟨(a, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlt := huv.2.2.2
      simp only [Fin.coe_succAboveEmb] at hlt
      rw [insertValueTop_apply_succAbove, insertValueTop_apply_succAbove,
        Fin.castSucc_lt_castSucc_iff] at hlt
      exact ⟨Fin.succAbove_lt_succAbove_iff.mp huv.2.2.1, hlt⟩
  have hinv_exc : (({j.castSucc} : Finset (Fin (m + 1))).inversions σ).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ hab
    simp only [Finset.mem_inversions, Finset.mem_singleton] at hab
    obtain ⟨rfl, rfl, hlt, _⟩ := hab
    exact (lt_irrefl _) hlt
  rw [rDenert_def, hExc, Finset.sum_singleton, hinv_exc, hinv_nexc, Fin.val_castSucc]
  omega

private def flipBoundarySpace {m : ℕ} : Fin (m + 1) → Fin (m + 1) :=
  Fin.lastCases (Fin.last m) fun j ↦ ⟨m - ((j : ℕ) + 1), by omega⟩

private lemma flipBoundarySpace_involutive {m : ℕ} :
    Function.Involutive (@flipBoundarySpace m) := by
  intro p
  refine Fin.lastCases ?_ (fun j ↦ ?_) p
  · dsimp only [flipBoundarySpace]
    rw [Fin.lastCases_last, Fin.lastCases_last]
  · dsimp only [flipBoundarySpace]
    rw [Fin.lastCases_castSucc]
    have hlt : m - ((j : ℕ) + 1) < m := by omega
    have heq : (⟨m - ((j : ℕ) + 1), by omega⟩ : Fin (m + 1)) =
        (⟨m - ((j : ℕ) + 1), hlt⟩ : Fin m).castSucc := rfl
    rw [heq, Fin.lastCases_castSucc]
    ext
    simp only [Fin.val_castSucc]
    omega

private lemma rDenert_eq_invCount_insertValueTop_flipBoundarySpace {m : ℕ} (p : Fin (m + 1))
    (π : Perm (Fin m)) :
    (rDenert (insertValueTop p π)) (m + 1) =
      (invCount (insertValueTop (flipBoundarySpace p) π)) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) p
  · dsimp only [flipBoundarySpace]
    rw [Fin.lastCases_last, rDenert_insertValueTop_last, invCount_insertValueTop, Fin.val_last,
      Nat.sub_self, add_zero]
  · dsimp only [flipBoundarySpace]
    rw [Fin.lastCases_castSucc, rDenert_insertValueTop_castSucc, invCount_insertValueTop]
    change (invCount π) + ((j : ℕ) + 1) = (invCount π) + (m - (m - ((j : ℕ) + 1)))
    omega

private lemma equidist_of_le (n r k d : ℕ) (hnr : n ≤ r) :
    (Finset.univ.filter fun σ : Perm (Fin n) ↦
      (rExcedanceCount σ) r = k ∧ (rDenert σ) r = d).card =
    (Finset.univ.filter fun σ : Perm (Fin n) ↦
      (rDescentCount σ) r = k ∧ (rMajorIndex σ) r = d).card := by
  rcases lt_or_eq_of_le hnr with hlt | rfl
  · congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rExcedanceCount_eq_zero_of_le σ hnr,
      rDescentCount_eq_zero_of_le σ hnr, rDenert_eq_invCount_of_lt σ hlt,
      rMajorIndex_eq_invCount_of_le σ hnr]
  · cases n with
    | zero =>
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rExcedanceCount_zero,
        rDescentCount_zero, rDenert_zero, rMajorIndex_zero]
    | succ m =>
      let e : Perm (Fin (m + 1)) ≃ Perm (Fin (m + 1)) :=
        insertValueTopEquiv.symm.trans
          ((Equiv.prodCongr
              (Function.Involutive.toPerm flipBoundarySpace flipBoundarySpace_involutive)
              (Equiv.refl (Perm (Fin m)))).trans insertValueTopEquiv)
      refine Finset.card_bij (fun σ _ ↦ e σ) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        obtain ⟨⟨p, π⟩, rfl⟩ := insertValueTopEquiv.surjective σ
        have he : e (insertValueTopEquiv (p, π)) =
            insertValueTop (flipBoundarySpace p) π := by
          dsimp only [e]
          rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
          rfl
        rw [insertValueTopEquiv_apply] at hσ
        rw [he, rDescentCount_eq_zero_of_le _ le_rfl, rMajorIndex_eq_invCount_of_le _ le_rfl,
          ← rDenert_eq_invCount_insertValueTop_flipBoundarySpace]
        rw [rExcedanceCount_eq_zero_of_le _ le_rfl] at hσ
        exact hσ
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        refine ⟨e.symm τ, ?_, e.apply_symm_apply τ⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨⟨q, π⟩, rfl⟩ := insertValueTopEquiv.surjective τ
        have he_symm : e.symm (insertValueTopEquiv (q, π)) =
            insertValueTop (flipBoundarySpace q) π := by
          dsimp only [e]
          rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
            Equiv.symm_apply_apply]
          rfl
        rw [insertValueTopEquiv_apply] at hτ
        rw [he_symm, rExcedanceCount_eq_zero_of_le _ le_rfl,
          rDenert_eq_invCount_insertValueTop_flipBoundarySpace, flipBoundarySpace_involutive]
        rw [rDescentCount_eq_zero_of_le _ le_rfl, rMajorIndex_eq_invCount_of_le _ le_rfl] at hτ
        exact hτ

end BoundaryCase

section Conjecture1

/-- **Conjecture `\ref{con1}` (Liu's conjecture)**: for every $r \ge 1$, the pair
$(\mathrm{exc}_r, \mathrm{den}_r)$ is $r$-Euler-Mahonian, i.e., for all $n, k, d \ge 0$, the
number of permutations $\pi \in \mathfrak{S}_n$ with $(\mathrm{exc}_r(\pi), \mathrm{den}_r(\pi))
= (k, d)$ equals the number of permutations $\pi \in \mathfrak{S}_n$ with
$(\mathrm{rdes}(\pi), \mathrm{rmaj}(\pi)) = (k, d)$. -/
theorem rExcedanceCount_rDenert_isREulerMahonian {r : ℕ} (hr1 : 1 ≤ r) :
    IsREulerMahonian (fun σ ↦ (rExcedanceCount σ) r) (fun σ ↦ (rDenert σ) r) r := by
  intro n
  induction n with
  | zero =>
    intro k d
    exact equidist_of_le 0 r k d (Nat.zero_le r)
  | succ m ih =>
    intro k d
    rcases le_or_gt (m + 1) r with hnr | hrm
    · exact equidist_of_le (m + 1) r k d hnr
    · have hrm' : r ≤ m := by omega
      have hcard_prod (st₁ st₂ : Perm (Fin m) → ℕ)
          (hstep₁ : ∀ (π : Perm (Fin m)) (c : Fin (m + 1)),
            (if (c : ℕ) ≤ st₁ π + r - 1 then st₁ π else st₁ π + 1) = k ∧
              st₂ π + (c : ℕ) = d ↔
              ((c : ℕ) ≤ k + r - 1 ∧ (c : ℕ) ≤ d ∧ st₁ π = k ∧ st₂ π = d - (c : ℕ)) ∨
                (k - 1 + r - 1 < (c : ℕ) ∧ (c : ℕ) ≤ d ∧ 1 ≤ k ∧
                  st₁ π = k - 1 ∧ st₂ π = d - (c : ℕ))) :
          (Finset.univ.filter fun x : Perm (Fin m) × Fin (m + 1) ↦
            (if (x.2 : ℕ) ≤ st₁ x.1 + r - 1 then st₁ x.1 else st₁ x.1 + 1) = k ∧
              st₂ x.1 + (x.2 : ℕ) = d).card =
          ∑ c : Fin (m + 1),
            ((if (c : ℕ) ≤ k + r - 1 ∧ (c : ℕ) ≤ d then
              (Finset.univ.filter fun π : Perm (Fin m) ↦ st₁ π = k ∧ st₂ π = d - (c : ℕ)).card
            else 0) +
            (if k - 1 + r - 1 < (c : ℕ) ∧ (c : ℕ) ≤ d ∧ 1 ≤ k then
              (Finset.univ.filter fun π : Perm (Fin m) ↦
                st₁ π = k - 1 ∧ st₂ π = d - (c : ℕ)).card
            else 0)) := by
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hdisj : ∀ π : Perm (Fin m),
            ¬ (((c : ℕ) ≤ k + r - 1 ∧ (c : ℕ) ≤ d ∧ st₁ π = k ∧ st₂ π = d - (c : ℕ)) ∧
              (k - 1 + r - 1 < (c : ℕ) ∧ (c : ℕ) ≤ d ∧ 1 ≤ k ∧
                st₁ π = k - 1 ∧ st₂ π = d - (c : ℕ))) := by
          intro π h
          omega
        have hsum_pi :
            (∑ π : Perm (Fin m),
              if (if (c : ℕ) ≤ st₁ π + r - 1 then st₁ π else st₁ π + 1) = k ∧
                st₂ π + (c : ℕ) = d then 1 else 0) =
            (∑ π : Perm (Fin m),
              ((if (c : ℕ) ≤ k + r - 1 ∧ (c : ℕ) ≤ d ∧ st₁ π = k ∧ st₂ π = d - (c : ℕ) then 1
                else 0) +
              (if k - 1 + r - 1 < (c : ℕ) ∧ (c : ℕ) ≤ d ∧ 1 ≤ k ∧
                st₁ π = k - 1 ∧ st₂ π = d - (c : ℕ) then 1 else 0))) := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          by_cases h1 : (c : ℕ) ≤ k + r - 1 ∧ (c : ℕ) ≤ d ∧ st₁ π = k ∧ st₂ π = d - (c : ℕ)
          · have h2 : ¬ (k - 1 + r - 1 < (c : ℕ) ∧ (c : ℕ) ≤ d ∧ 1 ≤ k ∧
                st₁ π = k - 1 ∧ st₂ π = d - (c : ℕ)) := fun h2 ↦ hdisj π ⟨h1, h2⟩
            have hlhs : (if (c : ℕ) ≤ st₁ π + r - 1 then st₁ π else st₁ π + 1) = k ∧
                st₂ π + (c : ℕ) = d := (hstep₁ π c).mpr (Or.inl h1)
            rw [ite_eq_left hlhs, ite_eq_left h1, ite_eq_right h2, add_zero]
          · by_cases h2 : k - 1 + r - 1 < (c : ℕ) ∧ (c : ℕ) ≤ d ∧ 1 ≤ k ∧
                st₁ π = k - 1 ∧ st₂ π = d - (c : ℕ)
            · have hlhs : (if (c : ℕ) ≤ st₁ π + r - 1 then st₁ π else st₁ π + 1) = k ∧
                  st₂ π + (c : ℕ) = d := (hstep₁ π c).mpr (Or.inr h2)
              rw [ite_eq_left hlhs, ite_eq_right h1, ite_eq_left h2, zero_add]
            · have hlhs : ¬ ((if (c : ℕ) ≤ st₁ π + r - 1 then st₁ π else st₁ π + 1) = k ∧
                  st₂ π + (c : ℕ) = d) := by
                intro h
                rcases (hstep₁ π c).mp h with h1' | h2'
                · exact h1 h1'
                · exact h2 h2'
              rw [ite_eq_right hlhs, ite_eq_right h1, ite_eq_right h2, add_zero]
        rw [hsum_pi, Finset.sum_add_distrib]
        congr 1
        · by_cases hc : (c : ℕ) ≤ k + r - 1 ∧ (c : ℕ) ≤ d
          · rw [ite_eq_left hc, Finset.card_filter]
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            simp [hc]
          · rw [ite_eq_right hc]
            refine Finset.sum_eq_zero fun π _ ↦ ?_
            have hfalse : ¬ ((c : ℕ) ≤ k + r - 1 ∧ (c : ℕ) ≤ d ∧ st₁ π = k ∧ st₂ π = d - (c : ℕ)) :=
              fun h ↦ hc ⟨h.1, h.2.1⟩
            rw [ite_eq_right hfalse]
        · by_cases hc : k - 1 + r - 1 < (c : ℕ) ∧ (c : ℕ) ≤ d ∧ 1 ≤ k
          · rw [ite_eq_left hc, Finset.card_filter]
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            simp [hc]
          · rw [ite_eq_right hc]
            refine Finset.sum_eq_zero fun π _ ↦ ?_
            have hfalse : ¬ (k - 1 + r - 1 < (c : ℕ) ∧ (c : ℕ) ≤ d ∧ 1 ≤ k ∧
                st₁ π = k - 1 ∧ st₂ π = d - (c : ℕ)) := fun h ↦ hc ⟨h.1, h.2.1, h.2.2.1⟩
            rw [ite_eq_right hfalse]
      have hstep_gen (st₁ st₂ : Perm (Fin m) → ℕ) (π : Perm (Fin m)) (c : Fin (m + 1)) :
          (if (c : ℕ) ≤ st₁ π + r - 1 then st₁ π else st₁ π + 1) = k ∧
            st₂ π + (c : ℕ) = d ↔
            ((c : ℕ) ≤ k + r - 1 ∧ (c : ℕ) ≤ d ∧ st₁ π = k ∧ st₂ π = d - (c : ℕ)) ∨
              (k - 1 + r - 1 < (c : ℕ) ∧ (c : ℕ) ≤ d ∧ 1 ≤ k ∧
                st₁ π = k - 1 ∧ st₂ π = d - (c : ℕ)) := by
        split_ifs with hcle
        · constructor
          · rintro ⟨rfl, rfl⟩
            exact Or.inl ⟨hcle, by omega, rfl, by omega⟩
          · rintro (⟨_, hcd, rfl, hst2⟩ | ⟨hgt, _, _, hst1, _⟩)
            · exact ⟨rfl, by omega⟩
            · omega
        · have hcgt : st₁ π + r - 1 < (c : ℕ) := not_le.mp hcle
          constructor
          · rintro ⟨hk_eq, hd_eq⟩
            have hk1 : 1 ≤ k := by omega
            have hst1 : st₁ π = k - 1 := by omega
            rw [hst1] at hcgt
            exact Or.inr ⟨hcgt, by omega, hk1, hst1, by omega⟩
          · rintro (⟨hle, _, rfl, _⟩ | ⟨_, hcd, hk1, hst1, hst2⟩)
            · omega
            · exact ⟨by omega, by omega⟩
      have hLHS :
          (Finset.univ.filter fun σ : Perm (Fin (m + 1)) ↦
            (rExcedanceCount σ) r = k ∧ (rDenert σ) r = d).card =
          (Finset.univ.filter fun x : Perm (Fin m) × Fin (m + 1) ↦
            (if (x.2 : ℕ) ≤ (rExcedanceCount x.1) r + r - 1 then
              (rExcedanceCount x.1) r else (rExcedanceCount x.1) r + 1) = k ∧
              (rDenert x.1) r + (x.2 : ℕ) = d).card := by
        refine Finset.card_bij (fun σ _ ↦ (rDenMapEquiv m r hr1 hrm').symm σ)
          ?_ (fun _ _ _ _ h ↦ (rDenMapEquiv m r hr1 hrm').symm.injective h) ?_
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          have happly : rDenMap hrm' ((rDenMapEquiv m r hr1 hrm').symm σ).1
              ((rDenMapEquiv m r hr1 hrm').symm σ).2 = σ :=
            (rDenMapEquiv m r hr1 hrm').apply_symm_apply σ
          rw [← rExcedanceCount_rDenMap hr1 hrm', ← rDenert_rDenMap hrm', happly]
          exact hσ
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          refine ⟨rDenMapEquiv m r hr1 hrm' x, ?_,
            (rDenMapEquiv m r hr1 hrm').symm_apply_apply x⟩
          rw [rDenMapEquiv_apply, rExcedanceCount_rDenMap hr1 hrm', rDenert_rDenMap hrm']
          exact hx
      have hRHS :
          (Finset.univ.filter fun σ : Perm (Fin (m + 1)) ↦
            (rDescentCount σ) r = k ∧ (rMajorIndex σ) r = d).card =
          (Finset.univ.filter fun x : Perm (Fin m) × Fin (m + 1) ↦
            (if (x.2 : ℕ) ≤ (rDescentCount x.1) r + r - 1 then
              (rDescentCount x.1) r else (rDescentCount x.1) r + 1) = k ∧
              (rMajorIndex x.1) r + (x.2 : ℕ) = d).card := by
        refine Finset.card_bij (fun σ _ ↦ (rawlingsMapEquiv m r).symm σ)
          ?_ (fun _ _ _ _ h ↦ (rawlingsMapEquiv m r).symm.injective h) ?_
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          have happly : rawlingsMap r ((rawlingsMapEquiv m r).symm σ).1
              ((rawlingsMapEquiv m r).symm σ).2 = σ :=
            (rawlingsMapEquiv m r).apply_symm_apply σ
          rw [← rDescentCount_rawlingsMap r hr1 (by omega), ← rMajorIndex_rawlingsMap r, happly]
          exact hσ
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          refine ⟨rawlingsMapEquiv m r x, ?_, (rawlingsMapEquiv m r).symm_apply_apply x⟩
          rw [rawlingsMapEquiv_apply, rDescentCount_rawlingsMap r hr1 (by omega),
            rMajorIndex_rawlingsMap r]
          exact hx
      rw [hLHS, hRHS,
        hcard_prod (fun π ↦ (rExcedanceCount π) r) (fun π ↦ (rDenert π) r) (hstep_gen _ _),
        hcard_prod (fun π ↦ (rDescentCount π) r) (fun π ↦ (rMajorIndex π) r) (hstep_gen _ _)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [ih k (d - (c : ℕ)), ih (k - 1) (d - (c : ℕ))]

/-- **Conjecture `\ref{con1}`, equation `\eqref{rden-rmaj}`**: for every $r \ge 1$, $n \ge 0$, and
elements $t, q$ of a commutative semiring $R$,
$$\sum_{\pi \in \mathfrak{S}_n} t^{\mathrm{exc}_r(\pi)} q^{\mathrm{den}_r(\pi)} =
\sum_{\pi \in \mathfrak{S}_n} t^{\mathrm{rdes}(\pi)} q^{\mathrm{rmaj}(\pi)}.$$ -/
theorem sum_perm_mul_pow_rExcedanceCount_rDenert {r : ℕ} (hr1 : 1 ≤ r) (n : ℕ)
    {R : Type*} [CommSemiring R] (t q : R) :
    ∑ π : Perm (Fin n), t ^ (rExcedanceCount π) r * q ^ (rDenert π) r =
      ∑ π : Perm (Fin n), t ^ (rDescentCount π) r * q ^ (rMajorIndex π) r :=
  (rExcedanceCount_rDenert_isREulerMahonian hr1).sum_pow n t q

/-- Specialization $r = 1$ of Conjecture `\ref{con1}`, recovering Denert's equidistribution
`\eqref{den-maj}`:
$$\sum_{\pi \in \mathfrak{S}_n} t^{\mathrm{exc}(\pi)} q^{\mathrm{den}(\pi)} =
\sum_{\pi \in \mathfrak{S}_n} t^{\mathrm{des}(\pi)} q^{\mathrm{maj}(\pi)}.$$ -/
theorem sum_perm_mul_pow_excedanceCount_denert (n : ℕ) {R : Type*} [CommSemiring R] (t q : R) :
    ∑ π : Perm (Fin n), t ^ π.excedanceCount * q ^ (denert π) =
      ∑ π : Perm (Fin n), t ^ π.descentCount * q ^ π.majorIndex := by
  simpa only [rExcedanceCount_one, rDenert_one, rDescentCount_one, rMajorIndex_one] using
    sum_perm_mul_pow_rExcedanceCount_rDenert (le_refl 1) n t q

end Conjecture1

end Papers.arxiv_2408_04185
