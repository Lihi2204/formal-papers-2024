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

public import Papers.arxiv_2408_04185.Theta

/-!
# Section 3 (Part 4): The Injection $\beta_{r,n}$ and Lemma `\ref{lembeta}`

This module formalizes the domain $\mathcal{Y}_{n,r}$, the three-step map
$\beta_{r,n} : \mathcal{Y}_{n,r} \to \mathfrak{S}_{n,r} \setminus \mathfrak{S}^*_{n,r}$, Lemma
`\ref{lembeta}`, and its running example from Section 3 of
`main.tex` on `Equiv.Perm (Fin m)` and `Equiv.Perm (Fin (m + 1))`
(0-indexed in correspondence with 1-indexed $\{1, \dots, n\}$ for $n = m + 1$):

1. **Domain $\mathcal{Y}_{n,r}$**: `rBetaDomain`, consisting of pairs `(π, c)` with
   `c ≠ 0` whose space `((rDenLabelEquiv π) r).symm c` is `x.castSucc` for some
   `x ∈ (rLowNonExcedancePlaces π) r` ($\mathcal{B}(\pi)$).
2. **Cyclic value shifts on finite sets**: `rCycleDown` and `rCycleUp`,
   implementing the Step 3 cyclic downward replacement on low $r$-level excedance letters and its
   inverse recovery cycle.
3. **Construction of $\beta_{r,n}$**: `rBetaMidAt` ($\sigma'$ in Step 2),
   `rBetaAt` ($\tau$ in Step 3), and `rBetaMap` ($\beta_{r,n}$), together
   with Facts $1'$–$4'$ characterizing $r$-level excedance places and letters of $\sigma'$ and
   $\tau$.
4. **Lemma `\ref{lembeta}`**: `rExcedanceCount_rBetaMap`,
   `rDenert_rBetaMap`, `rBetaMap_mem_rGrandeFixedCompl_sdiff`, and
   `rBetaMap_injective`.
5. **Running example**: `fin9_beta_running_example` verifying $\beta_{5,10}(\pi, 4) =
   89632(10)5417$ for $\pi = 836295417$.

## Main declarations

- `rBetaDomain`, `rBetaDomain_def`, `mem_rBetaDomain_iff`,
  `le_of_mem_rBetaDomain`.
- `rCycleDown`, `rCycleUp`, `rCycleDown_symm`.
- `rBetaMidAt`, `rBetaAt`, `rBetaMap`,
  `rBetaMap_eq_rBetaAt`.
- `rExcedanceCount_rBetaMap`, `rDenert_rBetaMap`,
  `rBetaMap_mem_rGrandeFixedCompl_sdiff`, `rBetaMap_injective`.
- `fin9_beta_running_example`.

## Source correspondence

- `main.tex` (Section 3, lines 427–431 and 567–717):
  - Domain $\mathcal{Y}_{n,r}$ (line 431): `rBetaDomain`.
  - Definition of $\beta_{r,n}$ (lines 567–584): `rBetaMidAt`, `rCycleDown`, `rBetaAt`, `rBetaMap`.
  - Running example $\beta_{5,10}(836295417, 4) = 89632(10)5417$ (lines 590–596):
    `fin9_beta_running_example`.
  - Lemma `\ref{lembeta}` (lines 602–717): `rExcedanceCount_rBetaMap`, `rDenert_rBetaMap`,
    `rBetaMap_mem_rGrandeFixedCompl_sdiff`, `rBetaMap_injective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04185

open Equiv (Perm)
open Equiv.Perm

section RBetaDomain

/-- Computable decidability for membership in $\mathcal{Y}_{m+1,r}$. -/
@[instance_reducible]
def instDecidablePredRBetaDomain (m r : ℕ) :
    DecidablePred fun p : Perm (Fin m) × Fin (m + 1) ↦
      p.2 ≠ 0 ∧ ∃ x ∈ (rLowNonExcedancePlaces p.1) r,
        ((rDenLabelEquiv p.1) r).symm p.2 = x.castSucc :=
  fun p ↦ decidable_of_iff
    (p.2 ≠ 0 ∧ ∃ x ∈ (rLowNonExcedancePlaces p.1) r, (rDenLabel p.1) r x.castSucc = p.2) <| by
    refine and_congr_right fun _ ↦ exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    rw [Equiv.symm_apply_eq, rDenLabelEquiv_apply, eq_comm]

attribute [local instance] instDecidablePredRBetaDomain

/-- The domain $\mathcal{Y}_{m+1, r}$ of $\beta_{r, m+1}$: pairs `(π, c)` with `c ≠ 0` such that
the space labeled by `c` under `(rDenLabelEquiv π) r` is `x.castSucc` for some
`x ∈ (rLowNonExcedancePlaces π) r` ($\mathcal{B}(\pi)$). -/
def rBetaDomain (m r : ℕ) : Finset (Perm (Fin m) × Fin (m + 1)) :=
  let _ := instDecidablePredRBetaDomain m r
  Finset.univ.filter fun p : Perm (Fin m) × Fin (m + 1) ↦
    p.2 ≠ 0 ∧ ∃ x ∈ (rLowNonExcedancePlaces p.1) r,
      ((rDenLabelEquiv p.1) r).symm p.2 = x.castSucc

theorem rBetaDomain_def (m r : ℕ) :
    rBetaDomain m r =
      Finset.univ.filter fun p : Perm (Fin m) × Fin (m + 1) ↦
        p.2 ≠ 0 ∧ ∃ x ∈ (rLowNonExcedancePlaces p.1) r,
          ((rDenLabelEquiv p.1) r).symm p.2 = x.castSucc :=
  rfl

@[simp, grind =]
theorem mem_rBetaDomain_iff {m r : ℕ} (p : Perm (Fin m) × Fin (m + 1)) :
    p ∈ rBetaDomain m r ↔
      p.2 ≠ 0 ∧ ∃ x ∈ (rLowNonExcedancePlaces p.1) r,
        ((rDenLabelEquiv p.1) r).symm p.2 = x.castSucc := by
  simp [rBetaDomain_def]

attribute [irreducible] rBetaDomain

/-- Every pair `(π, c) ∈ rBetaDomain m r` satisfies `(c : ℕ) ≤ (rExcedanceCount π) r + r - 1` when
`r ≤ m + 1`. -/
theorem le_of_mem_rBetaDomain {m r : ℕ} (hrm : r ≤ m + 1) {π : Perm (Fin m)} {c : Fin (m + 1)}
    (hc : (π, c) ∈ rBetaDomain m r) : (c : ℕ) ≤ (rExcedanceCount π) r + r - 1 := by
  obtain ⟨_, x, hx, hxc⟩ := (mem_rBetaDomain_iff (π, c)).mp hc
  have hr1 : 1 ≤ r := by have := ((mem_rLowNonExcedancePlaces_iff π r x).mp hx).1; omega
  have hc_eq : c = (rDenLabel π) r x.castSucc := by
    simpa [rDenLabelEquiv_apply] using ((Equiv.symm_apply_eq ((rDenLabelEquiv π) r)).mp hxc)
  rw [hc_eq]
  exact (rDenLabel_le_iff π hr1 hrm x.castSucc).mpr (Or.inr ⟨x, Finset.mem_union_right _ hx, rfl⟩)

end RBetaDomain

section RCycleDown

variable {α : Type*} [LinearOrder α]

private lemma max'_filter_lt_min'_filter_gt {S : Finset α} {u : α} (hu : u ∈ S)
    (hgt : (S.filter (u < ·)).Nonempty)
    (hlt : (S.filter (· < (S.filter (u < ·)).min' hgt)).Nonempty) :
    (S.filter (· < (S.filter (u < ·)).min' hgt)).max' hlt = u := by
  have huk : u < (S.filter (u < ·)).min' hgt :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hgt)).2
  refine le_antisymm ?_ (Finset.le_max' _ u (Finset.mem_filter.mpr ⟨hu, huk⟩))
  have hm := Finset.mem_filter.mp (Finset.max'_mem _ hlt)
  by_contra hnot
  exact hm.2.not_ge (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hm.1, not_le.mp hnot⟩))

private lemma min'_filter_gt_max'_filter_lt {S : Finset α} {k : α} (hk : k ∈ S)
    (hlt : (S.filter (· < k)).Nonempty)
    (hgt : (S.filter ((S.filter (· < k)).max' hlt < ·)).Nonempty) :
    (S.filter ((S.filter (· < k)).max' hlt < ·)).min' hgt = k := by
  have huk : (S.filter (· < k)).max' hlt < k :=
    (Finset.mem_filter.mp (Finset.max'_mem _ hlt)).2
  refine le_antisymm (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨hk, huk⟩)) ?_
  have hm := Finset.mem_filter.mp (Finset.min'_mem _ hgt)
  by_contra hnot
  exact hm.2.not_ge
    (Finset.le_max' (S.filter (· < k)) _ (Finset.mem_filter.mpr ⟨hm.1, not_le.mp hnot⟩))

/-- Cyclic downward shift on a finite set `S = {e'_1 < ... < e'_k}`: maps `e'_j ↦ e'_{j-1}` for
`1 < j ≤ k`, maps `e'_1 ↦ e'_k`, and fixes every `a ∉ S`. -/
def rCycleDown (S : Finset α) : Perm α where
  toFun a :=
    if ha : a ∈ S then
      if h : (S.filter (· < a)).Nonempty then (S.filter (· < a)).max' h else S.max' ⟨a, ha⟩
    else a
  invFun a :=
    if ha : a ∈ S then
      if h : (S.filter (a < ·)).Nonempty then (S.filter (a < ·)).min' h else S.min' ⟨a, ha⟩
    else a
  left_inv a := by
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceDIte]
      split_ifs with hlt hb hgt hb' hgt'
      · exact min'_filter_gt_max'_filter_lt ha hlt hgt
      · have hua : (S.filter (· < a)).max' hlt < a :=
          (Finset.mem_filter.mp (Finset.max'_mem _ hlt)).2
        exact absurd ⟨a, Finset.mem_filter.mpr ⟨ha, hua⟩⟩ hgt
      · exact absurd (Finset.mem_filter.mp (Finset.max'_mem _ hlt)).1 hb
      · obtain ⟨z, hz⟩ := hgt'
        obtain ⟨hzS, hMz⟩ := Finset.mem_filter.mp hz
        exact absurd (Finset.le_max' S z hzS) hMz.not_ge
      · refine le_antisymm (Finset.min'_le S a ha) (Finset.le_min' S ⟨a, ha⟩ a fun z hz ↦ ?_)
        by_contra hnot
        exact hlt ⟨z, Finset.mem_filter.mpr ⟨hz, not_le.mp hnot⟩⟩
      · exact absurd (Finset.max'_mem S ⟨a, ha⟩) hb'
    · simp [ha]
  right_inv a := by
    by_cases ha : a ∈ S
    · simp only [ha, ↓reduceDIte]
      split_ifs with hgt hb hlt hb' hlt'
      · exact max'_filter_lt_min'_filter_gt ha hgt hlt
      · have hak : a < (S.filter (a < ·)).min' hgt :=
          (Finset.mem_filter.mp (Finset.min'_mem _ hgt)).2
        exact absurd ⟨a, Finset.mem_filter.mpr ⟨ha, hak⟩⟩ hlt
      · exact absurd (Finset.mem_filter.mp (Finset.min'_mem _ hgt)).1 hb
      · obtain ⟨z, hz⟩ := hlt'
        obtain ⟨hzS, hzm⟩ := Finset.mem_filter.mp hz
        exact absurd (Finset.min'_le S z hzS) hzm.not_ge
      · refine le_antisymm ?_ (Finset.le_max' S a ha)
        refine Finset.max'_le S ⟨a, ha⟩ a fun z hz ↦ ?_
        by_contra hnot
        exact hgt ⟨z, Finset.mem_filter.mpr ⟨hz, not_le.mp hnot⟩⟩
      · exact absurd (Finset.min'_mem S ⟨a, ha⟩) hb'
    · simp [ha]

/-- Cyclic upward shift on `S = {f_1 < ... < f_t}`, inverse to `rCycleDown S`: maps
`f_{i-1} ↦ f_i` for `1 < i ≤ t`, maps `f_t ↦ f_1`, and fixes every `a ∉ S`. -/
def rCycleUp (S : Finset α) : Perm α :=
  (rCycleDown S).symm

theorem rCycleDown_apply (S : Finset α) (a : α) :
    rCycleDown S a =
      if ha : a ∈ S then
        if h : (S.filter (· < a)).Nonempty then (S.filter (· < a)).max' h else S.max' ⟨a, ha⟩
      else a :=
  rfl

theorem rCycleUp_def (S : Finset α) : rCycleUp S = (rCycleDown S).symm :=
  rfl

theorem rCycleUp_apply (S : Finset α) (a : α) :
    rCycleUp S a =
      if ha : a ∈ S then
        if h : (S.filter (a < ·)).Nonempty then (S.filter (a < ·)).min' h else S.min' ⟨a, ha⟩
      else a :=
  rfl

@[simp, grind =]
theorem rCycleDown_symm (S : Finset α) : (rCycleDown S).symm = rCycleUp S :=
  rfl

@[simp, grind =]
theorem rCycleUp_symm (S : Finset α) : (rCycleUp S).symm = rCycleDown S :=
  rfl

theorem rCycleDown_of_notMem {S : Finset α} {a : α} (ha : a ∉ S) :
    rCycleDown S a = a := by
  simp [rCycleDown_apply, ha]

@[simp, grind =]
theorem rCycleDown_mem_iff (S : Finset α) (a : α) :
    rCycleDown S a ∈ S ↔ a ∈ S := by
  by_cases ha : a ∈ S
  · refine iff_of_true ?_ ha
    rw [rCycleDown_apply]
    split_ifs with h
    · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
    · exact Finset.max'_mem S ⟨a, ha⟩
  · rw [rCycleDown_of_notMem ha]

theorem rCycleDown_min' {S : Finset α} (hS : S.Nonempty) :
    rCycleDown S (S.min' hS) = S.max' hS := by
  rw [rCycleDown_apply]
  split_ifs with hm h
  · obtain ⟨z, hz⟩ := h
    obtain ⟨hzS, hlt⟩ := Finset.mem_filter.mp hz
    exact absurd (Finset.min'_le S z hzS) hlt.not_ge
  · rfl
  · exact absurd (Finset.min'_mem S hS) hm

theorem rCycleDown_of_min'_lt {S : Finset α} (hS : S.Nonempty) {a : α} (ha : a ∈ S)
    (hlt : S.min' hS < a) :
    rCycleDown S a =
      (S.filter (· < a)).max' ⟨S.min' hS, Finset.mem_filter.mpr ⟨Finset.min'_mem S hS, hlt⟩⟩ := by
  rw [rCycleDown_apply]
  split_ifs with h
  · rfl
  · exact absurd ⟨S.min' hS, Finset.mem_filter.mpr ⟨Finset.min'_mem S hS, hlt⟩⟩ h

theorem rCycleDown_lt_self_of_min'_lt {S : Finset α} (hS : S.Nonempty) {a : α} (ha : a ∈ S)
    (hlt : S.min' hS < a) : rCycleDown S a < a := by
  rw [rCycleDown_of_min'_lt hS ha hlt]
  exact (Finset.mem_filter.mp (Finset.max'_mem (S.filter (· < a)) _)).2

theorem rCycleDown_lt_rCycleDown_iff_of_min'_lt {S : Finset α} (hS : S.Nonempty) {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hla : S.min' hS < a) (hlb : S.min' hS < b) :
    rCycleDown S a < rCycleDown S b ↔ a < b := by
  have hmono : ∀ {u v : α}, u ∈ S → v ∈ S → S.min' hS < u → S.min' hS < v → u < v →
      rCycleDown S u < rCycleDown S v := by
    intro u v hu hv hlu hlv huv
    have h1 := rCycleDown_lt_self_of_min'_lt hS hu hlu
    rw [rCycleDown_of_min'_lt hS hv hlv]
    exact h1.trans_le (Finset.le_max' _ u (Finset.mem_filter.mpr ⟨hu, huv⟩))
  refine ⟨fun h ↦ ?_, hmono ha hb hla hlb⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hab
  · exact absurd h (lt_irrefl _)
  · exact absurd (hmono hb ha hlb hla hba) (asymm h)

end RCycleDown

section RBetaConstruction

variable {m : ℕ}

/-- Pre-insertion word of `Step 2` of $\beta_{r, m+1}$: maps `x` to `(rMinExcl π) r`, maps each
`k ∈ (rLowNonExcedancePlaces π) r` with `x < k` to `(rShift π) r` at the predecessor of `k` in
`(rLowNonExcedancePlaces π) r`, and leaves all other positions at `(rShift π) r k`. -/
def rBetaPreShift (r : ℕ) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) (k : Fin m) : Fin (m + 1) :=
  if k = x then
    (rMinExcl π) r
  else if h : k ∈ (rLowNonExcedancePlaces π) r ∧ x < k then
    (rShift π) r ((((rLowNonExcedancePlaces π) r).filter (· < k)).max'
      ⟨x, Finset.mem_filter.mpr ⟨hx, h.2⟩⟩)
  else
    (rShift π) r k

theorem rBetaPreShift_def (r : ℕ) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) (k : Fin m) :
    rBetaPreShift r π x hx k =
      if k = x then
        (rMinExcl π) r
      else if h : k ∈ (rLowNonExcedancePlaces π) r ∧ x < k then
        (rShift π) r ((((rLowNonExcedancePlaces π) r).filter (· < k)).max'
          ⟨x, Finset.mem_filter.mpr ⟨hx, h.2⟩⟩)
      else
        (rShift π) r k :=
  rfl

@[simp, grind =]
theorem rBetaPreShift_self (r : ℕ) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    rBetaPreShift r π x hx x = (rMinExcl π) r := by
  simp [rBetaPreShift_def]

theorem rBetaPreShift_of_mem_of_lt (r : ℕ) (π : Perm (Fin m)) {x k : Fin m}
    (hx : x ∈ (rLowNonExcedancePlaces π) r) (hk : k ∈ (rLowNonExcedancePlaces π) r) (hxk : x < k) :
    rBetaPreShift r π x hx k =
      (rShift π) r ((((rLowNonExcedancePlaces π) r).filter (· < k)).max'
        ⟨x, Finset.mem_filter.mpr ⟨hx, hxk⟩⟩) := by
  rw [rBetaPreShift_def, ite_eq_right hxk.ne']
  split_ifs with h
  · rfl
  · exact absurd ⟨hk, hxk⟩ h

theorem rBetaPreShift_of_not (r : ℕ) (π : Perm (Fin m)) {x k : Fin m}
    (hx : x ∈ (rLowNonExcedancePlaces π) r) (hne : k ≠ x)
    (hnot : ¬ (k ∈ (rLowNonExcedancePlaces π) r ∧ x < k)) :
    rBetaPreShift r π x hx k = (rShift π) r k := by
  rw [rBetaPreShift_def, ite_eq_right hne]
  split_ifs
  rfl

/-- Intermediate permutation $\sigma' \in \mathfrak{S}_{m+1}$ (`Step 1` and `Step 2` of
$\beta_{r, m+1}$), inserting `(rShift π) r (((rLowNonExcedancePlaces π) r).max' ⟨x, hx⟩)` at
`r₀ = ⟨r - 1, _⟩` into `rBetaPreShift r π x hx`. -/
noncomputable def rBetaMidAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) : Perm (Fin (m + 1)) :=
  let r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  let B := (rLowNonExcedancePlaces π) r
  Equiv.ofBijective
    (r₀.insertNth (α := fun _ ↦ Fin (m + 1))
      ((rShift π) r (B.max' ⟨x, hx⟩)) (rBetaPreShift r π x hx)) <| by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun v ↦ ?_, rfl⟩
    by_cases hv : v = (rMinExcl π) r
    · exact ⟨r₀.succAbove x, by simp [hv]⟩
    · obtain ⟨u, rfl⟩ := rShift_mem_range_of_ne π r hv
      by_cases huB : u ∈ B ∧ x ≤ u
      · by_cases hgt : (B.filter (u < ·)).Nonempty
        · let k := (B.filter (u < ·)).min' hgt
          have hk_mem := Finset.mem_filter.mp (Finset.min'_mem _ hgt)
          have hxk : x < k := huB.2.trans_lt hk_mem.2
          refine ⟨r₀.succAbove k, ?_⟩
          rw [Fin.insertNth_apply_succAbove, rBetaPreShift_of_mem_of_lt r π hx hk_mem.1 hxk]
          congr 1
          exact max'_filter_lt_min'_filter_gt huB.1 hgt ⟨x, Finset.mem_filter.mpr ⟨hx, hxk⟩⟩
        · refine ⟨r₀, ?_⟩
          rw [Fin.insertNth_apply_same]
          congr 1
          refine le_antisymm (Finset.max'_le B ⟨x, hx⟩ _ fun z hz ↦ ?_) (Finset.le_max' B u huB.1)
          by_contra hnot
          exact hgt ⟨z, Finset.mem_filter.mpr ⟨hz, not_le.mp hnot⟩⟩
      · refine ⟨r₀.succAbove u, ?_⟩
        rw [Fin.insertNth_apply_succAbove, rBetaPreShift_of_not r π hx]
        · rintro rfl; exact huB ⟨hx, le_rfl⟩
        · exact fun h ↦ huB ⟨h.1, h.2.le⟩

theorem rBetaMidAt_apply (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) (i : Fin (m + 1)) :
    rBetaMidAt r hrm π x hx i =
      (⟨r - 1, by omega⟩ : Fin (m + 1)).insertNth (α := fun _ ↦ Fin (m + 1))
        ((rShift π) r (((rLowNonExcedancePlaces π) r).max' ⟨x, hx⟩))
        (rBetaPreShift r π x hx) i :=
  rfl

@[simp, grind =]
theorem rBetaMidAt_apply_rZero (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    rBetaMidAt r hrm π x hx ⟨r - 1, by omega⟩ =
      (rShift π) r (((rLowNonExcedancePlaces π) r).max' ⟨x, hx⟩) := by
  rw [rBetaMidAt_apply, Fin.insertNth_apply_same]

@[simp, grind =]
theorem rBetaMidAt_apply_succAbove (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) (k : Fin m) :
    rBetaMidAt r hrm π x hx ((⟨r - 1, by omega⟩ : Fin (m + 1)).succAbove k) =
      rBetaPreShift r π x hx k := by
  rw [rBetaMidAt_apply, Fin.insertNth_apply_succAbove]

theorem rBetaMidAt_apply_castSucc_of_lt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) {k : Fin m} (hk : (k : ℕ) + 1 < r) :
    rBetaMidAt r hrm π x hx k.castSucc = rBetaPreShift r π x hx k := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  have hlt : k.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
  rw [← Fin.succAbove_of_castSucc_lt r₀ k hlt, rBetaMidAt_apply_succAbove]

@[simp, grind =]
theorem rBetaMidAt_apply_castSucc_self (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    rBetaMidAt r hrm π x hx x.castSucc = (rMinExcl π) r := by
  rw [rBetaMidAt_apply_castSucc_of_lt r hrm π x hx
    ((mem_rLowNonExcedancePlaces_iff π r x).mp hx).1, rBetaPreShift_self]

theorem rBetaMidAt_apply_succ_of_le (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) {k : Fin m} (hk : r ≤ (k : ℕ) + 1) :
    rBetaMidAt r hrm π x hx k.succ = (rShift π) r k := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  have hxr : (x : ℕ) + 1 < r := ((mem_rLowNonExcedancePlaces_iff π r x).mp hx).1
  have hle : r₀ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
  have hkB : k ∉ (rLowNonExcedancePlaces π) r := notMem_rLowNonExcedancePlaces_of_le π hk
  rw [← Fin.succAbove_of_le_castSucc r₀ k hle, rBetaMidAt_apply_succAbove,
    rBetaPreShift_of_not r π hx (by intro h; subst h; omega) (fun h ↦ hkB h.1)]

/-- For every `k ∈ (rExcedancePlaces π) r`, `rBetaMidAt` maps `r₀.succAbove k` to
`(rShift π) r k`. -/
theorem rBetaMidAt_apply_succAbove_of_mem_rExcedancePlaces (r : ℕ) (hrm : r ≤ m)
    (π : Perm (Fin m)) (x : Fin m) (hx : x ∈ (rLowNonExcedancePlaces π) r) {k : Fin m}
    (hk : k ∈ (rExcedancePlaces π) r) :
    rBetaMidAt r hrm π x hx ((⟨r - 1, by omega⟩ : Fin (m + 1)).succAbove k) = (rShift π) r k := by
  have hkB : k ∉ (rLowNonExcedancePlaces π) r :=
    fun hB ↦ mem_rLowNonExcedancePlaces_implies_notMem_rExcedancePlaces π r hB hk
  rw [rBetaMidAt_apply_succAbove,
    rBetaPreShift_of_not r π hx (by rintro rfl; exact hkB hx) (fun h ↦ hkB h.1)]

/-- **Fact $3'$ (part 2)**: position `⟨r - 1, _⟩` (1-indexed $r$) satisfies
`(σ' ⟨r - 1, _⟩ : ℕ) + 1 < r`, so it is not an $r$-level excedance place of `σ'`. -/
theorem rBetaMidAt_rZero_lt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    (rBetaMidAt r hrm π x hx ⟨r - 1, by omega⟩ : ℕ) + 1 < r := by
  have huB : ((rLowNonExcedancePlaces π) r).max' ⟨x, hx⟩ ∈ (rLowNonExcedancePlaces π) r :=
    Finset.max'_mem _ ⟨x, hx⟩
  have huE := mem_rLowNonExcedancePlaces_implies_notMem_rExcedancePlaces π r huB
  rw [rBetaMidAt_apply_rZero, rShift_of_notMem huE, Fin.val_castSucc]
  exact ((mem_rLowNonExcedancePlaces_iff π r _).mp huB).2

theorem notMem_rExcedancePlaces_rBetaMidAt_rZero (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m))
    (x : Fin m) (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    ⟨r - 1, by omega⟩ ∉ (rExcedancePlaces (rBetaMidAt r hrm π x hx)) r := by
  rw [mem_rExcedancePlaces_iff]
  have hlt := rBetaMidAt_rZero_lt r hrm π x hx
  omega

/-- **Facts $1'$, $2'$, $3'$**: exact `rExcedancePlaces` of `rBetaMidAt r hrm π x hx`. -/
theorem rExcedancePlaces_rBetaMidAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    (rExcedancePlaces (rBetaMidAt r hrm π x hx)) r =
      insert x.castSucc
        (((rExcedancePlaces π) r).map (⟨r - 1, by omega⟩ : Fin (m + 1)).succAboveEmb) := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  set σ' := rBetaMidAt r hrm π x hx
  have hxr : (x : ℕ) + 1 < r := ((mem_rLowNonExcedancePlaces_iff π r x).mp hx).1
  have hx_lt_r₀ : x.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
  have hsa_x : r₀.succAbove x = x.castSucc := Fin.succAbove_of_castSucc_lt r₀ x hx_lt_r₀
  ext i
  induction i using Fin.succAboveCases r₀ with
  | x =>
    simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_succAboveEmb]
    refine ⟨fun hi ↦ absurd hi (notMem_rExcedancePlaces_rBetaMidAt_rZero r hrm π x hx), ?_⟩
    rintro (heq | ⟨k, _, hk⟩)
    · exact absurd heq hx_lt_r₀.ne'
    · exact absurd hk (Fin.succAbove_ne r₀ k)
  | p k =>
    by_cases hkx : k = x
    · subst k
      rw [hsa_x, Finset.mem_insert]
      refine iff_of_true ?_ (Or.inl rfl)
      rw [mem_rExcedancePlaces_iff]
      have hmin : r ≤ ((rMinExcl π) r : ℕ) + 1 := le_rMinExcl_add_one π (by omega)
      have hval : σ' x.castSucc = (rMinExcl π) r := rBetaMidAt_apply_castSucc_self r hrm π x hx
      rw [hval]
      exact ⟨Fin.lt_def.mpr (by simp; omega), hmin⟩
    · have hne_cast : r₀.succAbove k ≠ x.castSucc := by
        rw [← hsa_x]
        exact fun h ↦ hkx (Fin.succAbove_right_injective h)
      have hrhs :
          r₀.succAbove k ∈ insert x.castSucc (((rExcedancePlaces π) r).map r₀.succAboveEmb) ↔
            k ∈ (rExcedancePlaces π) r := by
        simp [hne_cast]
      rw [hrhs]
      rcases lt_or_ge ((k : ℕ) + 1) r with hkr | hkr
      · have hk_lt_r₀ : k.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
        rw [Fin.succAbove_of_castSucc_lt r₀ k hk_lt_r₀, mem_rExcedancePlaces_iff,
          rBetaMidAt_apply_castSucc_of_lt r hrm π x hx hkr]
        by_cases hkB : k ∈ (rLowNonExcedancePlaces π) r ∧ x < k
        · rw [rBetaPreShift_of_mem_of_lt r π hx hkB.1 hkB.2]
          have huB : (((rLowNonExcedancePlaces π) r).filter (· < k)).max'
              ⟨x, Finset.mem_filter.mpr ⟨hx, hkB.2⟩⟩ ∈ (rLowNonExcedancePlaces π) r :=
            (Finset.mem_filter.mp (Finset.max'_mem _ _)).1
          have huE := mem_rLowNonExcedancePlaces_implies_notMem_rExcedancePlaces π r huB
          have hkE := mem_rLowNonExcedancePlaces_implies_notMem_rExcedancePlaces π r hkB.1
          rw [rShift_of_notMem huE, Fin.val_castSucc]
          have hur := ((mem_rLowNonExcedancePlaces_iff π r _).mp huB).2
          exact iff_of_false (by omega) hkE
        · rw [rBetaPreShift_of_not r π hx hkx hkB, le_rShift_iff, mem_rExcedancePlaces_iff]
          refine ⟨fun ⟨_, hr⟩ ↦ ⟨Fin.lt_def.mpr (by omega), hr⟩, fun ⟨_, hr⟩ ↦ ?_⟩
          have hle : (π k : ℕ) ≤ ((rShift π) r k : ℕ) := castSucc_le_rShift π r k
          exact ⟨Fin.lt_def.mpr (by simp; omega), hr⟩
      · have hr₀_le : r₀ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
        rw [Fin.succAbove_of_le_castSucc r₀ k hr₀_le, mem_rExcedancePlaces_iff,
          rBetaMidAt_apply_succ_of_le r hrm π x hx hkr, ← succ_lt_rShift_iff_mem_of_le π hkr]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by have : (k : ℕ) + 1 < ((rShift π) r k : ℕ) := h; omega⟩⟩

/-- Low $r$-level excedance places of `rBetaMidAt`: `x.castSucc` is adjoined to
`((rLowExcedancePlaces π) r).map Fin.castSuccEmb`. -/
theorem rLowExcedancePlaces_rBetaMidAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    (rLowExcedancePlaces (rBetaMidAt r hrm π x hx)) r =
      insert x.castSucc (((rLowExcedancePlaces π) r).map Fin.castSuccEmb) := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  have hxr : (x : ℕ) + 1 < r := ((mem_rLowNonExcedancePlaces_iff π r x).mp hx).1
  ext j
  have hj_iff : j ∈ (rLowExcedancePlaces (rBetaMidAt r hrm π x hx)) r ↔
      (j : ℕ) + 1 < r ∧ j ∈ (rExcedancePlaces (rBetaMidAt r hrm π x hx)) r := by
    rw [mem_rLowExcedancePlaces_iff, mem_rExcedancePlaces_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Fin.lt_def.mpr (by omega), h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [hj_iff, rExcedancePlaces_rBetaMidAt]
  simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_succAboveEmb, Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨hjr, rfl | ⟨k, hk, rfl⟩⟩
    · exact Or.inl rfl
    · have hkr : (k : ℕ) + 1 < r := by
        by_contra hnot
        have hr₀_le : r₀ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
        rw [Fin.succAbove_of_le_castSucc r₀ k hr₀_le, Fin.val_succ] at hjr
        omega
      have hk_lt : k.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
      exact Or.inr ⟨k, (mem_rLowExcedancePlaces_iff π r k).mpr
        ⟨hkr, ((mem_rExcedancePlaces_iff π r k).mp hk).2⟩,
        (Fin.succAbove_of_castSucc_lt r₀ k hk_lt).symm⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨by simpa using hxr, Or.inl rfl⟩
    · obtain ⟨hkr, _⟩ := (mem_rLowExcedancePlaces_iff π r k).mp hk
      have hk_lt : k.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
      exact ⟨by simpa using hkr, Or.inr ⟨k, rLowExcedancePlaces_subset_rExcedancePlaces π r hk,
        Fin.succAbove_of_castSucc_lt r₀ k hk_lt⟩⟩

/-- High $r$-level excedance places (`rExcedanceSet`) of `rBetaMidAt`. -/
theorem rExcedanceSet_rBetaMidAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    (rExcedanceSet (rBetaMidAt r hrm π x hx)) r = ((rExcedanceSet π) r).map (Fin.succEmb m) := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  have hxr : (x : ℕ) + 1 < r := ((mem_rLowNonExcedancePlaces_iff π r x).mp hx).1
  ext j
  have hj_iff : j ∈ (rExcedanceSet (rBetaMidAt r hrm π x hx)) r ↔
      r ≤ (j : ℕ) + 1 ∧ j ∈ (rExcedancePlaces (rBetaMidAt r hrm π x hx)) r := by
    rw [mem_rExcedanceSet_iff, mem_rExcedancePlaces_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by have : (j : ℕ) < _ := h1; omega⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩⟩
  rw [hj_iff, rExcedancePlaces_rBetaMidAt]
  simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_succAboveEmb, Fin.coe_succEmb]
  constructor
  · rintro ⟨hjr, rfl | ⟨k, hk, rfl⟩⟩
    · simp only [Fin.val_castSucc] at hjr; omega
    · have hkr : r ≤ (k : ℕ) + 1 := by
        by_contra hnot
        have hk_lt : k.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
        rw [Fin.succAbove_of_castSucc_lt r₀ k hk_lt, Fin.val_castSucc] at hjr
        omega
      have hr₀_le : r₀ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
      exact ⟨k, (mem_rExcedanceSet_iff π r k).mpr ⟨((mem_rExcedancePlaces_iff π r k).mp hk).1, hkr⟩,
        (Fin.succAbove_of_le_castSucc r₀ k hr₀_le).symm⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨_, hkr⟩ := (mem_rExcedanceSet_iff π r k).mp hk
    have hr₀_le : r₀ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
    exact ⟨by simp; omega, Or.inr ⟨k, rExcedanceSet_subset_rExcedancePlaces π r hk,
      Fin.succAbove_of_le_castSucc r₀ k hr₀_le⟩⟩

/-- **Fact $4'$**: `(rExcedanceLetters (rBetaMidAt r hrm π x hx)) r` equals `{e_1, ..., e_s, n}`
(i.e. `insert (Fin.last m) (((rExcedanceLetters π) r).image Fin.castSuccEmb)`). -/
theorem rExcedanceLetters_rBetaMidAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    (rExcedanceLetters (rBetaMidAt r hrm π x hx)) r =
      insert (Fin.last m) (((rExcedanceLetters π) r).image Fin.castSuccEmb) := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  let A : Finset (Fin (m + 1)) :=
    insert (Fin.last m) (((rExcedanceLetters π) r).image Fin.castSuccEmb)
  let B : Finset (Fin (m + 1)) := ((rExcedancePlaces π) r).image ((rShift π) r)
  have hBsub : B ⊆ A.erase ((rMinExcl π) r) := fun u hu ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    exact (rShift_mem_image_erase π r k).mpr hk
  have hBcard : B.card = (A.erase ((rMinExcl π) r)).card := by
    have hlast : Fin.last m ∉ ((rExcedanceLetters π) r).image Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    rw [Finset.card_image_of_injective _ (rShift_injective π r),
      Finset.card_erase_of_mem (rMinExcl_mem_insert π r), Finset.card_insert_of_notMem hlast,
      Finset.card_image_of_injective _ Fin.castSuccEmb.injective, card_rExcedanceLetters,
      Nat.add_sub_cancel]
  have hBeq : B = A.erase ((rMinExcl π) r) := Finset.eq_of_subset_of_card_le hBsub hBcard.ge
  have hmap :
      ((((rExcedancePlaces π) r).map r₀.succAboveEmb).image (rBetaMidAt r hrm π x hx)) = B := by
    ext u
    simp only [Finset.mem_image, Finset.mem_map, Fin.coe_succAboveEmb, B]
    exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, hu⟩ ↦
        ⟨k, hk, (rBetaMidAt_apply_succAbove_of_mem_rExcedancePlaces r hrm π x hx hk).symm.trans hu⟩,
      fun ⟨k, hk, hu⟩ ↦ ⟨r₀.succAbove k, ⟨k, hk, rfl⟩,
        (rBetaMidAt_apply_succAbove_of_mem_rExcedancePlaces r hrm π x hx hk).trans hu⟩⟩
  rw [rExcedanceLetters_def, rExcedancePlaces_rBetaMidAt, Finset.image_insert,
    rBetaMidAt_apply_castSucc_self, hmap, hBeq, Finset.insert_erase (rMinExcl_mem_insert π r)]

/-- `Step 3` of $\beta_{r, m+1}$ at space index `x`: applies `rCycleDown` on the low $r$-level
excedance letters of `σ' := rBetaMidAt r hrm π x hx` on the left of `σ'`. -/
noncomputable def rBetaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) : Perm (Fin (m + 1)) :=
  let σ' := rBetaMidAt r hrm π x hx
  rCycleDown (((rLowExcedancePlaces σ') r).image σ') * σ'

theorem rBetaAt_def (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    rBetaAt r hrm π x hx =
      rCycleDown (((rLowExcedancePlaces (rBetaMidAt r hrm π x hx)) r).image
        (rBetaMidAt r hrm π x hx)) * rBetaMidAt r hrm π x hx :=
  rfl

theorem rBetaAt_apply (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) (i : Fin (m + 1)) :
    rBetaAt r hrm π x hx i =
      rCycleDown (((rLowExcedancePlaces (rBetaMidAt r hrm π x hx)) r).image
        (rBetaMidAt r hrm π x hx)) (rBetaMidAt r hrm π x hx i) :=
  rfl

/-- The injection $\beta_{r, m+1} : \mathcal{Y}_{m+1, r} \to \mathfrak{S}_{m+1, r} \setminus
\mathfrak{S}^*_{m+1, r}$. -/
noncomputable def rBetaMap {m r : ℕ} (hrm : r ≤ m) (π : Perm (Fin m)) (c : Fin (m + 1))
    (hc : (π, c) ∈ rBetaDomain m r) : Perm (Fin (m + 1)) :=
  let hex := ((mem_rBetaDomain_iff (π, c)).mp hc).2
  rBetaAt r hrm π hex.choose hex.choose_spec.1

theorem rBetaMap_def {m r : ℕ} (hrm : r ≤ m) (π : Perm (Fin m)) (c : Fin (m + 1))
    (hc : (π, c) ∈ rBetaDomain m r) :
    rBetaMap hrm π c hc =
      let hex := ((mem_rBetaDomain_iff (π, c)).mp hc).2
      rBetaAt r hrm π hex.choose hex.choose_spec.1 :=
  rfl

/-- Characterization of `rBetaMap` in terms of `rBetaAt` at the unique index `x` with
`((rDenLabelEquiv π) r).symm c = x.castSucc`. -/
theorem rBetaMap_eq_rBetaAt {m r : ℕ} (hrm : r ≤ m) (π : Perm (Fin m)) (c : Fin (m + 1))
    (hc : (π, c) ∈ rBetaDomain m r) {x : Fin m} (hx : x ∈ (rLowNonExcedancePlaces π) r)
    (hxc : ((rDenLabelEquiv π) r).symm c = x.castSucc) :
    rBetaMap hrm π c hc = rBetaAt r hrm π x hx := by
  let hex := ((mem_rBetaDomain_iff (π, c)).mp hc).2
  have hx_eq : hex.choose = x := Fin.castSucc_inj.mp (hex.choose_spec.2.symm.trans hxc)
  change rBetaAt r hrm π hex.choose hex.choose_spec.1 = rBetaAt r hrm π x hx
  cases hx_eq
  rfl

end RBetaConstruction

section LemmaBeta

variable {m : ℕ}

/-- `rBetaAt` agrees with `rBetaMidAt` at every index outside
`(rLowExcedancePlaces (rBetaMidAt r hrm π x hx)) r`. -/
theorem rBetaAt_apply_of_notMem_rLowExcedancePlaces (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m))
    (x : Fin m) (hx : x ∈ (rLowNonExcedancePlaces π) r) {j : Fin (m + 1)}
    (hj : j ∉ (rLowExcedancePlaces (rBetaMidAt r hrm π x hx)) r) :
    rBetaAt r hrm π x hx j = rBetaMidAt r hrm π x hx j := by
  set σ' := rBetaMidAt r hrm π x hx
  have hnot : σ' j ∉ ((rLowExcedancePlaces σ') r).image σ' := by
    rw [Finset.mem_image]
    rintro ⟨i, hi, hij⟩
    exact hj (σ'.injective hij ▸ hi)
  rw [rBetaAt_apply]
  exact rCycleDown_of_notMem hnot

theorem rLowExcedancePlaces_rBetaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    (rLowExcedancePlaces (rBetaAt r hrm π x hx)) r =
      (rLowExcedancePlaces (rBetaMidAt r hrm π x hx)) r := by
  set σ' := rBetaMidAt r hrm π x hx
  set E' := ((rLowExcedancePlaces σ') r).image σ'
  ext j
  by_cases hj : j ∈ (rLowExcedancePlaces σ') r
  · refine iff_of_true ?_ hj
    have hjr := ((mem_rLowExcedancePlaces_iff σ' r j).mp hj).1
    obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp
      ((rCycleDown_mem_iff E' (σ' j)).mpr (Finset.mem_image_of_mem σ' hj))
    rw [mem_rLowExcedancePlaces_iff, rBetaAt_apply]
    exact ⟨hjr, hi_eq ▸ ((mem_rLowExcedancePlaces_iff σ' r i).mp hi).2⟩
  · rw [mem_rLowExcedancePlaces_iff, rBetaAt_apply_of_notMem_rLowExcedancePlaces r hrm π x hx hj,
      ← mem_rLowExcedancePlaces_iff]

theorem image_rLowExcedancePlaces_rBetaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    ((rLowExcedancePlaces (rBetaAt r hrm π x hx)) r).image (rBetaAt r hrm π x hx) =
      ((rLowExcedancePlaces (rBetaMidAt r hrm π x hx)) r).image (rBetaMidAt r hrm π x hx) := by
  set σ' := rBetaMidAt r hrm π x hx
  set E' := ((rLowExcedancePlaces σ') r).image σ'
  rw [rLowExcedancePlaces_rBetaAt]
  ext v
  constructor
  · intro hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [rBetaAt_apply]
    exact (rCycleDown_mem_iff E' (σ' j)).mpr (Finset.mem_image_of_mem σ' hj)
  · intro hvE'
    have huE' : rCycleUp E' v ∈ E' := by
      rw [← rCycleDown_mem_iff E', ← rCycleDown_symm, Equiv.apply_symm_apply]
      exact hvE'
    obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp huE'
    refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
    rw [rBetaAt_apply, hi_eq, ← rCycleDown_symm, Equiv.apply_symm_apply]

theorem rExcedancePlaces_rBetaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    (rExcedancePlaces (rBetaAt r hrm π x hx)) r =
      (rExcedancePlaces (rBetaMidAt r hrm π x hx)) r := by
  ext j
  by_cases hj : j ∈ (rLowExcedancePlaces (rBetaMidAt r hrm π x hx)) r
  · exact iff_of_true
      (rLowExcedancePlaces_subset_rExcedancePlaces _ r
        ((rLowExcedancePlaces_rBetaAt r hrm π x hx).symm ▸ hj))
      (rLowExcedancePlaces_subset_rExcedancePlaces _ r hj)
  · rw [mem_rExcedancePlaces_iff, rBetaAt_apply_of_notMem_rLowExcedancePlaces r hrm π x hx hj,
      ← mem_rExcedancePlaces_iff]

theorem rNonExcedancePlaces_rBetaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    (rNonExcedancePlaces (rBetaAt r hrm π x hx)) r =
      (rNonExcedancePlaces (rBetaMidAt r hrm π x hx)) r := by
  rw [rNonExcedancePlaces_def, rNonExcedancePlaces_def, rExcedancePlaces_rBetaAt]

theorem rExcedanceSet_rBetaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    (rExcedanceSet (rBetaAt r hrm π x hx)) r = ((rExcedanceSet π) r).map (Fin.succEmb m) := by
  rw [← rExcedanceSet_rBetaMidAt r hrm π x hx]
  ext j
  by_cases hj : j ∈ (rLowExcedancePlaces (rBetaMidAt r hrm π x hx)) r
  · have hjr := ((mem_rLowExcedancePlaces_iff _ r j).mp hj).1
    rw [mem_rExcedanceSet_iff, mem_rExcedanceSet_iff]
    exact iff_of_false (by omega) (by omega)
  · rw [mem_rExcedanceSet_iff, rBetaAt_apply_of_notMem_rLowExcedancePlaces r hrm π x hx hj,
      ← mem_rExcedanceSet_iff]

theorem rExcedanceLetters_rBetaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    (rExcedanceLetters (rBetaAt r hrm π x hx)) r =
      (rExcedanceLetters (rBetaMidAt r hrm π x hx)) r := by
  set σ' := rBetaMidAt r hrm π x hx
  set τ := rBetaAt r hrm π x hx
  have hset : (rExcedanceSet τ) r = (rExcedanceSet σ') r :=
    (rExcedanceSet_rBetaAt r hrm π x hx).trans (rExcedanceSet_rBetaMidAt r hrm π x hx).symm
  rw [rExcedanceLetters_def, rExcedanceLetters_def,
    ← rLowExcedancePlaces_union_rExcedanceSet τ r,
    ← rLowExcedancePlaces_union_rExcedanceSet σ' r,
    Finset.image_union, Finset.image_union, image_rLowExcedancePlaces_rBetaAt, hset]
  congr 1
  refine Finset.image_congr fun j hj ↦ rBetaAt_apply_of_notMem_rLowExcedancePlaces r hrm π x hx ?_
  exact Finset.disjoint_right.mp (disjoint_rLowExcedancePlaces_rExcedanceSet σ' r) hj

/-- **Lemma `\ref{lembeta}`, equation `\eqref{betare1}`**:
$\mathrm{exc}_r(\beta_{r, m+1}(\pi, c)) = \mathrm{exc}_r(\pi)$. -/
theorem rExcedanceCount_rBetaMap {m r : ℕ} (hrm : r ≤ m) (π : Perm (Fin m)) (c : Fin (m + 1))
    (hc : (π, c) ∈ rBetaDomain m r) :
    (rExcedanceCount (rBetaMap hrm π c hc)) r = (rExcedanceCount π) r := by
  obtain ⟨_, x, hx, hxc⟩ := (mem_rBetaDomain_iff (π, c)).mp hc
  rw [rBetaMap_eq_rBetaAt hrm π c hc hx hxc, rExcedanceCount_def,
    rExcedanceSet_rBetaAt, Finset.card_map, rExcedanceCount_def]

private lemma card_inversions_nexc_rBetaMidAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    (((rNonExcedancePlaces (rBetaMidAt r hrm π x hx)) r).inversions
        (rBetaMidAt r hrm π x hx)).card =
      (((rNonExcedancePlaces π) r).inversions π).card := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  set B := (rLowNonExcedancePlaces π) r
  set σ' := rBetaMidAt r hrm π x hx
  let φLow : Fin m → Fin (m + 1) := fun u ↦
    if x ≤ u then
      if h : (B.filter (u < ·)).Nonempty then ((B.filter (u < ·)).min' h).castSucc else r₀
    else u.castSucc
  let φ : Fin m → Fin (m + 1) := fun u ↦ if (u : ℕ) + 1 < r then φLow u else u.succ
  have hN_low : ∀ {u : Fin m}, u ∈ (rNonExcedancePlaces π) r → (u : ℕ) + 1 < r → u ∈ B := by
    intro u hu hur
    rw [mem_rLowNonExcedancePlaces_iff]
    rw [mem_rNonExcedancePlaces_iff] at hu
    exact ⟨hur, by by_contra hge; exact hu ⟨Fin.lt_def.mpr (by omega), by omega⟩⟩
  have hφ_val : ∀ {u : Fin m}, u ∈ (rNonExcedancePlaces π) r → σ' (φ u) = (π u).castSucc := by
    intro u hu
    have huE : u ∉ (rExcedancePlaces π) r := Finset.mem_compl.mp (rNonExcedancePlaces_def π r ▸ hu)
    dsimp only [φ, φLow]
    split_ifs with hur hxu hgt
    · have huB : u ∈ B := hN_low hu hur
      let k := (B.filter (u < ·)).min' hgt
      have hk_mem := Finset.mem_filter.mp (Finset.min'_mem _ hgt)
      have hxk : x < k := hxu.trans_lt hk_mem.2
      have hkr : (k : ℕ) + 1 < r := ((mem_rLowNonExcedancePlaces_iff π r k).mp hk_mem.1).1
      rw [rBetaMidAt_apply_castSucc_of_lt r hrm π x hx hkr,
        rBetaPreShift_of_mem_of_lt r π hx hk_mem.1 hxk,
        max'_filter_lt_min'_filter_gt huB hgt ⟨x, Finset.mem_filter.mpr ⟨hx, hxk⟩⟩,
        rShift_of_notMem huE]
    · have huB : u ∈ B := hN_low hu hur
      have hu_max : B.max' ⟨x, hx⟩ = u := by
        refine le_antisymm (Finset.max'_le B ⟨x, hx⟩ _ fun z hz ↦ ?_) (Finset.le_max' B u huB)
        by_contra hnot
        exact hgt ⟨z, Finset.mem_filter.mpr ⟨hz, not_le.mp hnot⟩⟩
      rw [rBetaMidAt_apply_rZero, hu_max, rShift_of_notMem huE]
    · have hux : u < x := not_le.mp hxu
      rw [rBetaMidAt_apply_castSucc_of_lt r hrm π x hx hur,
        rBetaPreShift_of_not r π hx hux.ne (fun h ↦ hux.not_gt h.2), rShift_of_notMem huE]
    · rw [rBetaMidAt_apply_succ_of_le r hrm π x hx (not_lt.mp hur), rShift_of_notMem huE]
  have hφLow_le : ∀ {u : Fin m}, (u : ℕ) + 1 < r → φLow u ≤ r₀ := by
    intro u hur
    dsimp only [φLow]
    split_ifs with hxu hgt
    · have hkB := (Finset.mem_filter.mp (Finset.min'_mem _ hgt)).1
      have hkr := ((mem_rLowNonExcedancePlaces_iff π r _).mp hkB).1
      exact Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
    · exact le_rfl
    · exact Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
  have hφ_mono : ∀ {u v : Fin m}, u ∈ (rNonExcedancePlaces π) r → v ∈ (rNonExcedancePlaces π) r →
      u < v → φ u < φ v := by
    intro u v hu hv huv
    by_cases hur : (u : ℕ) + 1 < r
    · by_cases hvr : (v : ℕ) + 1 < r
      · have hvB : v ∈ B := hN_low hv hvr
        dsimp only [φ]
        rw [ite_eq_left hur, ite_eq_left hvr]
        by_cases hxu : x ≤ u
        · have hxv : x ≤ v := hxu.trans huv.le
          dsimp only [φLow]
          rw [ite_eq_left hxu, ite_eq_left hxv]
          split_ifs with hgt_u hgt_v hgt_v
          · have hku_le : (B.filter (u < ·)).min' hgt_u ≤ v :=
              Finset.min'_le _ v (Finset.mem_filter.mpr ⟨hvB, huv⟩)
            exact Fin.castSucc_lt_castSucc_iff.mpr
              (hku_le.trans_lt (Finset.mem_filter.mp (Finset.min'_mem _ hgt_v)).2)
          · have hkB := (Finset.mem_filter.mp (Finset.min'_mem _ hgt_u)).1
            have hkr := ((mem_rLowNonExcedancePlaces_iff π r _).mp hkB).1
            exact Fin.lt_def.mpr (by simp [r₀]; omega)
          · exact absurd ⟨v, Finset.mem_filter.mpr ⟨hvB, huv⟩⟩ hgt_u
          · exact absurd ⟨v, Finset.mem_filter.mpr ⟨hvB, huv⟩⟩ hgt_u
        · dsimp only [φLow]
          rw [ite_eq_right hxu]
          by_cases hxv : x ≤ v
          · rw [ite_eq_left hxv]
            split_ifs with hgt_v
            · exact Fin.castSucc_lt_castSucc_iff.mpr
                (huv.trans (Finset.mem_filter.mp (Finset.min'_mem _ hgt_v)).2)
            · exact Fin.lt_def.mpr (by simp [r₀]; omega)
          · rw [ite_eq_right hxv]
            exact Fin.castSucc_lt_castSucc_iff.mpr huv
      · dsimp only [φ]
        rw [ite_eq_left hur, ite_eq_right hvr]
        exact (hφLow_le hur).trans_lt (Fin.lt_def.mpr (by simp [r₀]; omega))
    · have hvr : ¬ ((v : ℕ) + 1 < r) := by have : (u : ℕ) < (v : ℕ) := huv; omega
      dsimp only [φ]
      rw [ite_eq_right hur, ite_eq_right hvr]
      exact Fin.succ_lt_succ_iff.mpr huv
  have hφ_inj : Set.InjOn φ ((rNonExcedancePlaces π) r) := fun u hu v hv heq ↦ by
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact absurd heq (hφ_mono hu hv hlt).ne
    · rfl
    · exact absurd heq (hφ_mono hv hu hgt).ne'
  have hφ_mem :
      ∀ {u : Fin m}, u ∈ (rNonExcedancePlaces π) r → φ u ∈ (rNonExcedancePlaces σ') r := by
    intro u hu
    rw [mem_rNonExcedancePlaces_iff, hφ_val hu, Fin.val_castSucc]
    rw [mem_rNonExcedancePlaces_iff] at hu
    rintro ⟨hlt, hr⟩
    refine hu ⟨?_, hr⟩
    by_cases hur : (u : ℕ) + 1 < r
    · exact Fin.lt_def.mpr (by omega)
    · dsimp only [φ] at hlt
      rw [ite_eq_right hur] at hlt
      exact Fin.lt_def.mpr (by have : (u : ℕ) + 1 < (π u : ℕ) := hlt; omega)
  have himg_eq : ((rNonExcedancePlaces π) r).image φ = (rNonExcedancePlaces σ') r := by
    refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
      exact hφ_mem hu
    · have hxnot : x.castSucc ∉ ((rExcedancePlaces π) r).map r₀.succAboveEmb := by
        have hx_lt : x.castSucc < r₀ := by
          have := ((mem_rLowNonExcedancePlaces_iff π r x).mp hx).1
          exact Fin.lt_def.mpr (by simp [r₀]; omega)
        rw [← Fin.succAbove_of_castSucc_lt r₀ x hx_lt, Finset.mem_map]
        rintro ⟨k, hk, hkx⟩
        exact mem_rLowNonExcedancePlaces_implies_notMem_rExcedancePlaces π r hx
          (Fin.succAbove_right_injective hkx ▸ hk)
      have hcard_exc : ((rExcedancePlaces σ') r).card = ((rExcedancePlaces π) r).card + 1 := by
        rw [rExcedancePlaces_rBetaMidAt, Finset.card_insert_of_notMem hxnot, Finset.card_map]
      have h1 : ((rExcedancePlaces π) r).card + ((rNonExcedancePlaces π) r).card = m := by
        rw [rNonExcedancePlaces_def, Finset.card_add_card_compl, Fintype.card_fin]
      have h2 : ((rExcedancePlaces σ') r).card + ((rNonExcedancePlaces σ') r).card = m + 1 := by
        rw [rNonExcedancePlaces_def, Finset.card_add_card_compl, Fintype.card_fin]
      rw [Finset.card_image_of_injOn hφ_inj]
      omega
  symm
  refine Finset.card_bij (fun p _ ↦ (φ p.1, φ p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_inversions] at hp ⊢
    refine ⟨hφ_mem hp.1, hφ_mem hp.2.1, hφ_mono hp.1 hp.2.1 hp.2.2.1, ?_⟩
    rw [hφ_val hp.1, hφ_val hp.2.1, Fin.castSucc_lt_castSucc_iff]
    exact hp.2.2.2
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
    rw [Finset.mem_inversions] at hp₁ hp₂
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hφ_inj hp₁.1 hp₂.1 h.1) (hφ_inj hp₁.2.1 hp₂.2.1 h.2)
  · rintro ⟨u, v⟩ huv
    rw [Finset.mem_inversions, ← himg_eq] at huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp huv.1
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp huv.2.1
    refine ⟨(a, b), ?_, rfl⟩
    rw [Finset.mem_inversions]
    have hab : a < b := by
      rcases lt_trichotomy a b with h | rfl | h
      · exact h
      · exact absurd huv.2.2.1 (lt_irrefl _)
      · exact absurd (hφ_mono hb ha h) (asymm huv.2.2.1)
    have hlt := huv.2.2.2
    rw [hφ_val ha, hφ_val hb, Fin.castSucc_lt_castSucc_iff] at hlt
    exact ⟨ha, hb, hab, hlt⟩

/-- Equation `\eqref{eqbeta1}`: exact `rDenert` formula for `rBetaMidAt`. -/
private lemma rDenert_rBetaMidAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    (rDenert (rBetaMidAt r hrm π x hx)) r =
      (rDenert π) r + (rExcedanceCount π) r + ((x : ℕ) + 1) +
        (((rLowExcedancePlaces π) r).filter (· < x)).card := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  set σ' := rBetaMidAt r hrm π x hx
  set S₀ := ((rExcedancePlaces π) r).map r₀.succAboveEmb
  have hxr : (x : ℕ) + 1 < r := ((mem_rLowNonExcedancePlaces_iff π r x).mp hx).1
  have hx_lt_r₀ : x.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
  have hsa_x : r₀.succAbove x = x.castSucc := Fin.succAbove_of_castSucc_lt r₀ x hx_lt_r₀
  have hxnot : x.castSucc ∉ S₀ := by
    rw [← hsa_x, Finset.mem_map]
    rintro ⟨k, hk, hkx⟩
    exact mem_rLowNonExcedancePlaces_implies_notMem_rExcedancePlaces π r hx
      (Fin.succAbove_right_injective hkx ▸ hk)
  have hsum : (∑ j ∈ (rExcedancePlaces σ') r, ((j : ℕ) + 1)) =
      ((x : ℕ) + 1) + (∑ k ∈ (rExcedancePlaces π) r, ((k : ℕ) + 1)) + (rExcedanceCount π) r := by
    rw [rExcedancePlaces_rBetaMidAt, Finset.sum_insert hxnot, Finset.sum_map]
    simp only [Fin.coe_succAboveEmb]
    have hterm : ∀ k ∈ (rExcedancePlaces π) r,
        ((r₀.succAbove k : Fin (m + 1)) : ℕ) + 1 =
          ((k : ℕ) + 1) + if k ∈ (rExcedanceSet π) r then 1 else 0 := by
      intro k hk
      rcases lt_or_ge ((k : ℕ) + 1) r with hkr | hkr
      · have hk_lt : k.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
        have hk_not : k ∉ (rExcedanceSet π) r := by rw [mem_rExcedanceSet_iff]; omega
        rw [Fin.succAbove_of_castSucc_lt r₀ k hk_lt, Fin.val_castSucc, ite_eq_right hk_not,
          add_zero]
      · have hr₀_le : r₀ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
        have hk_mem : k ∈ (rExcedanceSet π) r :=
          (mem_rExcedanceSet_iff π r k).mpr ⟨((mem_rExcedancePlaces_iff π r k).mp hk).1, hkr⟩
        rw [Fin.succAbove_of_le_castSucc r₀ k hr₀_le, Fin.val_succ, ite_eq_left hk_mem]
    rw [Finset.sum_congr rfl fun k hk ↦ hterm k hk, Finset.sum_add_distrib, Finset.sum_boole,
      Nat.cast_id]
    have hfilt :
        ((rExcedancePlaces π) r).filter (· ∈ (rExcedanceSet π) r) = (rExcedanceSet π) r := by
      ext k
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hk ↦ rExcedanceSet_subset_rExcedancePlaces π r hk
    rw [hfilt, rExcedanceCount_def, Fin.val_castSucc]
    omega
  have hinv_S₀ : (S₀.inversions σ').card = (((rExcedancePlaces π) r).inversions π).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (r₀.succAbove p.1, r₀.succAbove p.2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      rw [Finset.mem_inversions] at hp ⊢
      refine ⟨Finset.mem_map.mpr ⟨a, hp.1, rfl⟩, Finset.mem_map.mpr ⟨b, hp.2.1, rfl⟩,
        Fin.succAbove_lt_succAbove_iff.mpr hp.2.2.1, ?_⟩
      rw [rBetaMidAt_apply_succAbove_of_mem_rExcedancePlaces r hrm π x hx hp.1,
        rBetaMidAt_apply_succAbove_of_mem_rExcedancePlaces r hrm π x hx hp.2.1,
        rShift_lt_rShift_iff_of_mem π r hp.2.1 hp.1]
      exact hp.2.2.2
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.succAbove_right_injective h.1) (Fin.succAbove_right_injective h.2)
    · rintro ⟨u, v⟩ huv
      rw [Finset.mem_inversions] at huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp huv.1
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp huv.2.1
      refine ⟨(a, b), ?_, rfl⟩
      rw [Finset.mem_inversions]
      have hlt := huv.2.2.2
      simp only [Fin.coe_succAboveEmb] at hlt
      rw [rBetaMidAt_apply_succAbove_of_mem_rExcedancePlaces r hrm π x hx ha,
        rBetaMidAt_apply_succAbove_of_mem_rExcedancePlaces r hrm π x hx hb,
        rShift_lt_rShift_iff_of_mem π r hb ha] at hlt
      exact ⟨ha, hb, Fin.succAbove_lt_succAbove_iff.mp huv.2.2.1, hlt⟩
  have hinv_left : (S₀.filter fun b ↦ b < x.castSucc ∧ σ' x.castSucc < σ' b).card =
      (((rLowExcedancePlaces π) r).filter (· < x)).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext k
    simp only [Finset.mem_filter]
    change k ∈ (rExcedancePlaces π) r ∧
        (r₀.succAbove k < x.castSucc ∧ σ' x.castSucc < σ' (r₀.succAbove k)) ↔
      k ∈ (rLowExcedancePlaces π) r ∧ k < x
    rw [← hsa_x, Fin.succAbove_lt_succAbove_iff, hsa_x]
    constructor
    · rintro ⟨hk, hkx, _⟩
      have hkr : (k : ℕ) + 1 < r := by have : (k : ℕ) < (x : ℕ) := hkx; omega
      exact ⟨(mem_rLowExcedancePlaces_iff π r k).mpr
        ⟨hkr, ((mem_rExcedancePlaces_iff π r k).mp hk).2⟩, hkx⟩
    · rintro ⟨hkA, hkx⟩
      have hk := rLowExcedancePlaces_subset_rExcedancePlaces π r hkA
      refine ⟨hk, hkx, ?_⟩
      rw [rBetaMidAt_apply_castSucc_self,
        rBetaMidAt_apply_succAbove_of_mem_rExcedancePlaces r hrm π x hx hk]
      exact rMinExcl_lt_rShift_of_mem hk
  have hinv_right : (S₀.filter fun b ↦ x.castSucc < b ∧ σ' b < σ' x.castSucc) = ∅ := by
    ext b
    simp only [S₀, Finset.mem_filter, Finset.mem_map, Fin.coe_succAboveEmb, Finset.notMem_empty,
      iff_false, not_and]
    rintro ⟨k, hk, rfl⟩ _ hlt
    rw [rBetaMidAt_apply_castSucc_self,
      rBetaMidAt_apply_succAbove_of_mem_rExcedancePlaces r hrm π x hx hk] at hlt
    exact (rMinExcl_lt_rShift_of_mem hk).not_gt hlt
  rw [rDenert_def, rDenert_def, hsum, card_inversions_nexc_rBetaMidAt]
  have hinv_exc : (((rExcedancePlaces σ') r).inversions σ').card =
      (((rExcedancePlaces π) r).inversions π).card +
        (((rLowExcedancePlaces π) r).filter (· < x)).card := by
    rw [rExcedancePlaces_rBetaMidAt, Finset.card_inversions_insert σ' hxnot, hinv_S₀, hinv_left,
      hinv_right, Finset.card_empty, add_zero]
  rw [hinv_exc]
  omega

private lemma card_inversions_union_ordered {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) {A B : Finset α} (hlt_all : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    ((A ∪ B).inversions f).card =
      (A.inversions f).card + (B.inversions f).card +
        ((A ×ˢ B).filter fun q : α × α ↦ f q.2 < f q.1).card := by
  have hdisj : _root_.Disjoint A B :=
    Finset.disjoint_left.mpr fun a ha hb ↦ (hlt_all a ha a hb).false
  let S3 := (A ×ˢ B).filter fun q : α × α ↦ f q.2 < f q.1
  have hun : (A ∪ B).inversions f = A.inversions f ∪ B.inversions f ∪ S3 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_inversions, Finset.mem_filter, Finset.mem_product, S3]
    refine ⟨?_, ?_⟩
    · rintro ⟨ha | ha, hb | hb, hab, hfab⟩
      · exact Or.inl (Or.inl ⟨ha, hb, hab, hfab⟩)
      · exact Or.inr ⟨⟨ha, hb⟩, hfab⟩
      · exact absurd (hlt_all b hb a ha) (asymm hab)
      · exact Or.inl (Or.inr ⟨ha, hb, hab, hfab⟩)
    · rintro ((⟨ha, hb, hab, hfab⟩ | ⟨ha, hb, hab, hfab⟩) | ⟨⟨ha, hb⟩, hfab⟩)
      · exact ⟨Or.inl ha, Or.inl hb, hab, hfab⟩
      · exact ⟨Or.inr ha, Or.inr hb, hab, hfab⟩
      · exact ⟨Or.inl ha, Or.inr hb, hlt_all a ha b hb, hfab⟩
  have h12 : _root_.Disjoint (A.inversions f) (B.inversions f) :=
    Finset.disjoint_left.mpr fun _ hp1 hp2 ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_inversions.mp hp1).1
        (Finset.mem_inversions.mp hp2).1
  have h123 : _root_.Disjoint (A.inversions f ∪ B.inversions f) S3 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp3).1
    rcases Finset.mem_union.mp hp12 with hp1 | hp2
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_inversions.mp hp1).2.1 hpB
    · exact Finset.disjoint_left.mp hdisj hpA (Finset.mem_inversions.mp hp2).1
  rw [hun, Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12]

/-- Equation `\eqref{eqbeta3}`: Step 3 changes the inversion count on `rExcedancePlaces` by
$-p + q$. -/
private lemma card_inversions_rExcedancePlaces_rBetaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m))
    (x : Fin m) (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    (((rExcedancePlaces (rBetaAt r hrm π x hx)) r).inversions (rBetaAt r hrm π x hx)).card +
        (((rLowExcedancePlaces π) r).filter (· < x)).card =
      (((rExcedancePlaces (rBetaMidAt r hrm π x hx)) r).inversions (rBetaMidAt r hrm π x hx)).card +
        (((rLowExcedancePlaces π) r).filter (x < ·)).card := by
  set σ' := rBetaMidAt r hrm π x hx
  set τ := rBetaAt r hrm π x hx
  set A' := (rLowExcedancePlaces σ') r
  set H := (rExcedanceSet σ') r
  set E' := A'.image σ'
  set A₀ := ((rLowExcedancePlaces π) r).map Fin.castSuccEmb
  have hxA : x ∉ (rLowExcedancePlaces π) r :=
    Finset.disjoint_right.mp (disjoint_rLowExcedancePlaces_rLowNonExcedancePlaces π r) hx
  have hxnot : x.castSucc ∉ A₀ := by
    simp only [A₀, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
    exact hxA
  have hA'_eq : A' = insert x.castSucc A₀ := rLowExcedancePlaces_rBetaMidAt r hrm π x hx
  have hxA' : x.castSucc ∈ A' := by rw [hA'_eq]; exact Finset.mem_insert_self _ _
  have hE'_ne : E'.Nonempty := ⟨σ' x.castSucc, Finset.mem_image_of_mem σ' hxA'⟩
  have hσ'x_val : σ' x.castSucc = (rMinExcl π) r := rBetaMidAt_apply_castSucc_self r hrm π x hx
  have hmin_E' : E'.min' hE'_ne = (rMinExcl π) r := by
    refine le_antisymm ?_ (Finset.le_min' E' hE'_ne ((rMinExcl π) r) fun v hv ↦ ?_)
    · rw [← hσ'x_val]
      exact Finset.min'_le E' _ (Finset.mem_image_of_mem σ' hxA')
    · obtain ⟨j, hjA', rfl⟩ := Finset.mem_image.mp hv
      rw [hA'_eq] at hjA'
      rcases Finset.mem_insert.mp hjA' with rfl | hj
      · exact hσ'x_val.ge
      · obtain ⟨k, hkA, rfl⟩ := Finset.mem_map.mp hj
        have hkr := ((mem_rLowExcedancePlaces_iff π r k).mp hkA).1
        have hkE := rLowExcedancePlaces_subset_rExcedancePlaces π r hkA
        have hval : σ' k.castSucc = (rShift π) r k := by
          set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
          have hk_lt : k.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
          rw [← Fin.succAbove_of_castSucc_lt r₀ k hk_lt]
          exact rBetaMidAt_apply_succAbove_of_mem_rExcedancePlaces r hrm π x hx hkE
        rw [Fin.castSuccEmb_apply, hval]
        exact (rMinExcl_lt_rShift_of_mem hkE).le
  have hσ'x : σ' x.castSucc = E'.min' hE'_ne := hσ'x_val.trans hmin_E'.symm
  have hA₀_gt : ∀ j ∈ A₀, E'.min' hE'_ne < σ' j := by
    intro j hj
    have hjA' : j ∈ A' := hA'_eq ▸ Finset.mem_insert_of_mem hj
    have hne : σ' j ≠ σ' x.castSucc := fun h ↦ hxnot (σ'.injective h ▸ hj)
    exact lt_of_le_of_ne (Finset.min'_le E' _ (Finset.mem_image_of_mem σ' hjA'))
      (hne.trans_eq hσ'x).symm
  have hA₀_inv : (A₀.inversions τ).card = (A₀.inversions σ').card := by
    refine congrArg Finset.card ?_
    ext ⟨a, b⟩
    simp only [Finset.mem_inversions]
    refine and_congr_right fun ha ↦ and_congr_right fun hb ↦ and_congr_right fun _ ↦ ?_
    have haE' : σ' a ∈ E' := Finset.mem_image_of_mem σ' (hA'_eq ▸ Finset.mem_insert_of_mem ha)
    have hbE' : σ' b ∈ E' := Finset.mem_image_of_mem σ' (hA'_eq ▸ Finset.mem_insert_of_mem hb)
    change rCycleDown E' (σ' b) < rCycleDown E' (σ' a) ↔ σ' b < σ' a
    exact rCycleDown_lt_rCycleDown_iff_of_min'_lt hE'_ne hbE' haE' (hA₀_gt b hb) (hA₀_gt a ha)
  have hσ'_left : (A₀.filter fun b ↦ b < x.castSucc ∧ σ' x.castSucc < σ' b).card =
      (((rLowExcedancePlaces π) r).filter (· < x)).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext k
    simp only [Finset.mem_filter, Function.comp_apply, Fin.castSuccEmb_apply,
      Fin.castSucc_lt_castSucc_iff]
    refine and_congr_right fun hk ↦ ?_
    have hlt : σ' x.castSucc < σ' k.castSucc := by
      rw [hσ'x]
      exact hA₀_gt k.castSucc (Finset.mem_map.mpr ⟨k, hk, rfl⟩)
    exact ⟨fun h ↦ h.1, fun hkx ↦ ⟨hkx, hlt⟩⟩
  have hσ'_right : (A₀.filter fun b ↦ x.castSucc < b ∧ σ' b < σ' x.castSucc) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hb _ hlt
    exact (hσ'x ▸ hA₀_gt b hb).not_gt hlt
  have hτ_lt_max : ∀ b ∈ A₀, τ b < τ x.castSucc := by
    intro b hb
    have hbE' : σ' b ∈ E' := Finset.mem_image_of_mem σ' (hA'_eq ▸ Finset.mem_insert_of_mem hb)
    have hτx_max : τ x.castSucc = E'.max' hE'_ne := by
      change rCycleDown E' (σ' x.castSucc) = E'.max' hE'_ne
      rw [hσ'x, rCycleDown_min']
    rw [hτx_max]
    exact (rCycleDown_lt_self_of_min'_lt hE'_ne hbE' (hA₀_gt b hb)).trans_le
      (Finset.le_max' E' _ hbE')
  have hτ_left : (A₀.filter fun b ↦ b < x.castSucc ∧ τ x.castSucc < τ b) = ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    exact fun hb _ hlt ↦ (hτ_lt_max b hb).not_gt hlt
  have hτ_right : (A₀.filter fun b ↦ x.castSucc < b ∧ τ b < τ x.castSucc).card =
      (((rLowExcedancePlaces π) r).filter (x < ·)).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    ext k
    simp only [Finset.mem_filter, Function.comp_apply, Fin.castSuccEmb_apply,
      Fin.castSucc_lt_castSucc_iff]
    refine and_congr_right fun hk ↦ ⟨fun h ↦ h.1,
      fun hxk ↦ ⟨hxk, hτ_lt_max k.castSucc (Finset.mem_map.mpr ⟨k, hk, rfl⟩)⟩⟩
  have hA'_lt_H : ∀ a ∈ A', ∀ b ∈ H, a < b := fun a ha b hb ↦ by
    have har := ((mem_rLowExcedancePlaces_iff σ' r a).mp ha).1
    have hbr := ((mem_rExcedanceSet_iff σ' r b).mp hb).2
    exact Fin.lt_def.mpr (by omega)
  have hH_inv : (H.inversions τ).card = (H.inversions σ').card :=
    congrArg Finset.card (Finset.inversions_congr fun j hj ↦
      rBetaAt_apply_of_notMem_rLowExcedancePlaces r hrm π x hx
        (Finset.disjoint_right.mp (disjoint_rLowExcedancePlaces_rExcedanceSet σ' r) hj))
  have hA'_img : A'.image τ = E' := by
    have h1 := image_rLowExcedancePlaces_rBetaAt r hrm π x hx
    rwa [rLowExcedancePlaces_rBetaAt] at h1
  have hcross : ((A' ×ˢ H).filter fun q ↦ τ q.2 < τ q.1).card =
      ((A' ×ˢ H).filter fun q ↦ σ' q.2 < σ' q.1).card := by
    symm
    refine Finset.card_bij (fun q _ ↦ (τ.symm (σ' q.1), q.2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      have ha_img : σ' a ∈ A'.image τ := hA'_img.symm ▸ Finset.mem_image_of_mem σ' hq.1.1
      obtain ⟨a', ha', ha'_eq⟩ := Finset.mem_image.mp ha_img
      have hτb : τ b = σ' b := rBetaAt_apply_of_notMem_rLowExcedancePlaces r hrm π x hx
        (Finset.disjoint_right.mp (disjoint_rLowExcedancePlaces_rExcedanceSet σ' r) hq.1.2)
      rw [τ.symm_apply_eq.mpr ha'_eq.symm, ha'_eq, hτb]
      exact ⟨⟨ha', hq.1.2⟩, hq.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (σ'.injective (τ.symm.injective h.1)) h.2
    · rintro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, Finset.mem_product] at huv
      obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp (hA'_img ▸ Finset.mem_image_of_mem τ huv.1.1)
      have hτv : τ v = σ' v := rBetaAt_apply_of_notMem_rLowExcedancePlaces r hrm π x hx
        (Finset.disjoint_right.mp (disjoint_rLowExcedancePlaces_rExcedanceSet σ' r) huv.1.2)
      refine ⟨(a, v), ?_, by simp [ha_eq]⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha, huv.1.2⟩, by rw [ha_eq, ← hτv]; exact huv.2⟩
  have hE_union : (rExcedancePlaces σ') r = A' ∪ H :=
    (rLowExcedancePlaces_union_rExcedanceSet σ' r).symm
  rw [rExcedancePlaces_rBetaAt, hE_union, card_inversions_union_ordered τ hA'_lt_H,
    card_inversions_union_ordered σ' hA'_lt_H, hH_inv, hcross]
  have hA'_τ : (A'.inversions τ).card =
      (A₀.inversions σ').card + (((rLowExcedancePlaces π) r).filter (x < ·)).card := by
    rw [hA'_eq, Finset.card_inversions_insert τ hxnot, hA₀_inv, hτ_left, Finset.card_empty,
      add_zero, hτ_right]
  have hA'_σ' : (A'.inversions σ').card =
      (A₀.inversions σ').card + (((rLowExcedancePlaces π) r).filter (· < x)).card := by
    rw [hA'_eq, Finset.card_inversions_insert σ' hxnot, hσ'_left, hσ'_right, Finset.card_empty,
      add_zero]
  rw [hA'_τ, hA'_σ']
  omega

/-- Exact `rDenert` formula for `rBetaAt`. -/
theorem rDenert_rBetaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    (rDenert (rBetaAt r hrm π x hx)) r = (rDenert π) r + ((rDenLabel π) r x.castSucc : ℕ) := by
  set σ' := rBetaMidAt r hrm π x hx
  set τ := rBetaAt r hrm π x hx
  have hnexc_inv : (((rNonExcedancePlaces τ) r).inversions τ).card =
      (((rNonExcedancePlaces σ') r).inversions σ').card := by
    rw [rNonExcedancePlaces_rBetaAt]
    refine congrArg Finset.card (Finset.inversions_congr fun j hj ↦ ?_)
    refine rBetaAt_apply_of_notMem_rLowExcedancePlaces r hrm π x hx fun hjA ↦ ?_
    exact (Finset.mem_compl.mp (rNonExcedancePlaces_def σ' r ▸ hj))
      (rLowExcedancePlaces_subset_rExcedancePlaces σ' r hjA)
  have hden_mid : (rDenert σ') r = (rDenert π) r + (rExcedanceCount π) r + ((x : ℕ) + 1) +
      (((rLowExcedancePlaces π) r).filter (· < x)).card := rDenert_rBetaMidAt r hrm π x hx
  have hinv_step3 : (((rExcedancePlaces τ) r).inversions τ).card +
      (((rLowExcedancePlaces π) r).filter (· < x)).card =
      (((rExcedancePlaces σ') r).inversions σ').card +
      (((rLowExcedancePlaces π) r).filter (x < ·)).card :=
    card_inversions_rExcedancePlaces_rBetaAt r hrm π x hx
  obtain ⟨hlabel, hx_eq⟩ := rDenLabel_of_mem_rLowNonExcedancePlaces_eq π hx
  have hsum_eq : (∑ i ∈ (rExcedancePlaces τ) r, ((i : ℕ) + 1)) =
      ∑ i ∈ (rExcedancePlaces σ') r, ((i : ℕ) + 1) := by rw [rExcedancePlaces_rBetaAt]
  have hden_τ := rDenert_def τ r
  have hden_σ' := rDenert_def σ' r
  omega

/-- **Lemma `\ref{lembeta}`, equation `\eqref{betare2}`**:
$\mathrm{den}_r(\beta_{r, m+1}(\pi, c)) = \mathrm{den}_r(\pi) + c$. -/
theorem rDenert_rBetaMap {m r : ℕ} (hrm : r ≤ m) (π : Perm (Fin m)) (c : Fin (m + 1))
    (hc : (π, c) ∈ rBetaDomain m r) :
    (rDenert (rBetaMap hrm π c hc)) r = (rDenert π) r + (c : ℕ) := by
  obtain ⟨_, x, hx, hxc⟩ := (mem_rBetaDomain_iff (π, c)).mp hc
  have hc_eq : c = (rDenLabel π) r x.castSucc := by
    simpa [rDenLabelEquiv_apply] using ((Equiv.symm_apply_eq ((rDenLabelEquiv π) r)).mp hxc)
  rw [rBetaMap_eq_rBetaAt hrm π c hc hx hxc, rDenert_rBetaAt, hc_eq]

/-- `rBetaAt r hrm π x hx` has no $r$-level grande-fixed places
(`∈ rGrandeFixedCompl (m + 1) r`). -/
theorem rBetaAt_mem_rGrandeFixedCompl (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowNonExcedancePlaces π) r) :
    rBetaAt r hrm π x hx ∈ rGrandeFixedCompl (m + 1) r := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  set τ := rBetaAt r hrm π x hx
  have hxr : (x : ℕ) + 1 < r := ((mem_rLowNonExcedancePlaces_iff π r x).mp hx).1
  rw [mem_rGrandeFixedCompl_iff, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rw [mem_rGrandeFixedSet_iff, isRGrandeFixedAt_iff_not_mem_rExcedanceLetters] at hi
  obtain ⟨hri, hgf⟩ := hi
  have hτi : τ i = rBetaMidAt r hrm π x hx i :=
    rBetaAt_apply_of_notMem_rLowExcedancePlaces r hrm π x hx
      (notMem_rLowExcedancePlaces_of_le _ hri)
  induction i using Fin.succAboveCases r₀ with
  | x =>
    have hlt : (τ r₀ : ℕ) + 1 < r := hτi ▸ rBetaMidAt_rZero_lt r hrm π x hx
    have hr₀_val : (r₀ : ℕ) + 1 = r := by simp [r₀]; omega
    rcases hgf with heq | ⟨hlt_r₀, _⟩
    · rw [heq] at hlt; omega
    · have : (r₀ : ℕ) < (τ r₀ : ℕ) := hlt_r₀; omega
  | p k =>
    have hkr : r ≤ (k : ℕ) + 1 := by
      by_contra hnot
      have hk_lt : k.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
      rw [Fin.succAbove_of_castSucc_lt r₀ k hk_lt, Fin.val_castSucc] at hri
      omega
    have hr₀_le : r₀ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
    rw [Fin.succAbove_of_le_castSucc r₀ k hr₀_le] at hτi hgf
    rw [rBetaMidAt_apply_succ_of_le r hrm π x hx hkr] at hτi
    rcases hgf with heq | ⟨hlt_succ, hfor⟩
    · rw [hτi] at heq
      by_cases hkE : k ∈ (rExcedancePlaces π) r
      · exact ((succ_lt_rShift_iff_mem_of_le π hkr).mpr hkE).ne' heq
      · rw [rShift_of_notMem hkE] at heq
        have hval := congrArg Fin.val heq
        have hk_lt : k < π k := Fin.lt_def.mpr (by simp at hval; omega)
        exact hkE ((mem_rExcedancePlaces_iff π r k).mpr ⟨hk_lt, by omega⟩)
    · rw [hτi] at hlt_succ hfor
      have hkE : k ∈ (rExcedancePlaces π) r := (succ_lt_rShift_iff_mem_of_le π hkr).mp hlt_succ
      have hk_lt : k < π k := ((mem_rExcedancePlaces_iff π r k).mp hkE).1
      have hv_mem : (π k).castSucc ∈ (rExcedanceLetters τ) r := by
        rw [rExcedanceLetters_rBetaAt, rExcedanceLetters_rBetaMidAt]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨π k, (apply_mem_rExcedanceLetters_iff π r k).mpr hkE, rfl⟩)
      exact hfor (π k).castSucc hv_mem
        ⟨Fin.succ_le_castSucc_iff.mpr hk_lt, castSucc_lt_rShift_of_mem hkE⟩

/-- **Lemma `\ref{lembeta}`, image membership**:
$\beta_{r, m+1}(\pi, c) \in \mathfrak{S}_{m+1, r} \setminus \mathfrak{S}^*_{m+1, r}$. -/
theorem rBetaMap_mem_rGrandeFixedCompl_sdiff {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (π : Perm (Fin m)) (c : Fin (m + 1)) (hc : (π, c) ∈ rBetaDomain m r) :
    rBetaMap hrm π c hc ∈
      rGrandeFixedCompl (m + 1) r \ rGrandeFixedComplStar (m + 1) r hr1 (by omega) := by
  obtain ⟨_, x, hx, hxc⟩ := (mem_rBetaDomain_iff (π, c)).mp hc
  rw [Finset.mem_sdiff, mem_rGrandeFixedComplStar_iff,
    rBetaMap_eq_rBetaAt hrm π c hc hx hxc]
  refine ⟨rBetaAt_mem_rGrandeFixedCompl r hrm π x hx, fun hstar ↦ ?_⟩
  exact notMem_rExcedancePlaces_rBetaMidAt_rZero r hrm π x hx
    ((rExcedancePlaces_rBetaAt r hrm π x hx) ▸ hstar.2)

/-- Injectivity of `rBetaAt` in `(π, x)`. -/
theorem rBetaAt_injective {r : ℕ} (hrm : r ≤ m) {π₁ π₂ : Perm (Fin m)} {x₁ x₂ : Fin m}
    (hx₁ : x₁ ∈ (rLowNonExcedancePlaces π₁) r) (hx₂ : x₂ ∈ (rLowNonExcedancePlaces π₂) r)
    (h : rBetaAt r hrm π₁ x₁ hx₁ = rBetaAt r hrm π₂ x₂ hx₂) :
    π₁ = π₂ ∧ x₁ = x₂ := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  set σ'₁ := rBetaMidAt r hrm π₁ x₁ hx₁
  set σ'₂ := rBetaMidAt r hrm π₂ x₂ hx₂
  have hE' : ((rLowExcedancePlaces σ'₁) r).image σ'₁ = ((rLowExcedancePlaces σ'₂) r).image σ'₂ := by
    rw [← image_rLowExcedancePlaces_rBetaAt r hrm π₁ x₁ hx₁,
      ← image_rLowExcedancePlaces_rBetaAt r hrm π₂ x₂ hx₂, h]
  have hσ' : σ'₁ = σ'₂ := by
    rw [rBetaAt_def, rBetaAt_def, hE'] at h
    exact mul_left_cancel h
  have hMin : (rMinExcl π₁) r = (rMinExcl π₂) r := by
    have hExcl_mid : (rExcedanceLetters σ'₁) r = (rExcedanceLetters σ'₂) r := by rw [hσ']
    rw [rExcedanceLetters_rBetaMidAt, rExcedanceLetters_rBetaMidAt] at hExcl_mid
    rw [rMinExcl_def, rMinExcl_def]
    congr 1
  have hx_eq : x₁ = x₂ := by
    have h1 : σ'₁ x₁.castSucc = (rMinExcl π₁) r := rBetaMidAt_apply_castSucc_self r hrm π₁ x₁ hx₁
    have h2 : σ'₂ x₂.castSucc = (rMinExcl π₂) r := rBetaMidAt_apply_castSucc_self r hrm π₂ x₂ hx₂
    rw [hσ', hMin, ← h2] at h1
    exact Fin.castSucc_inj.mp (σ'₂.injective h1)
  subst hx_eq
  have hLowA : (rLowExcedancePlaces π₁) r = (rLowExcedancePlaces π₂) r := by
    have hlow : (rLowExcedancePlaces σ'₁) r = (rLowExcedancePlaces σ'₂) r := by rw [hσ']
    rw [rLowExcedancePlaces_rBetaMidAt, rLowExcedancePlaces_rBetaMidAt] at hlow
    have hxA₁ : x₁.castSucc ∉ ((rLowExcedancePlaces π₁) r).map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
      exact Finset.disjoint_right.mp (disjoint_rLowExcedancePlaces_rLowNonExcedancePlaces π₁ r) hx₁
    have hxA₂ : x₁.castSucc ∉ ((rLowExcedancePlaces π₂) r).map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
      exact Finset.disjoint_right.mp (disjoint_rLowExcedancePlaces_rLowNonExcedancePlaces π₂ r) hx₂
    have herase := congrArg (fun S : Finset (Fin (m + 1)) ↦ S.erase x₁.castSucc) hlow
    rw [Finset.erase_insert hxA₁, Finset.erase_insert hxA₂] at herase
    ext k
    simpa using congrArg (fun S : Finset (Fin (m + 1)) ↦ k.castSucc ∈ S) herase
  have hLowB : (rLowNonExcedancePlaces π₁) r = (rLowNonExcedancePlaces π₂) r := by
    ext k
    have hcompl (π : Perm (Fin m)) :
        k ∈ (rLowNonExcedancePlaces π) r ↔ (k : ℕ) + 1 < r ∧ k ∉ (rLowExcedancePlaces π) r := by
      rw [mem_rLowNonExcedancePlaces_iff, mem_rLowExcedancePlaces_iff]; omega
    rw [hcompl π₁, hcompl π₂, hLowA]
  have hExcl : (rExcedanceLetters π₁) r = (rExcedanceLetters π₂) r := by
    have hExcl_mid : (rExcedanceLetters σ'₁) r = (rExcedanceLetters σ'₂) r := by rw [hσ']
    rw [rExcedanceLetters_rBetaMidAt, rExcedanceLetters_rBetaMidAt] at hExcl_mid
    ext v
    have hv (π : Perm (Fin m)) :
        v.castSucc ∈ insert (Fin.last m) (((rExcedanceLetters π) r).image Fin.castSuccEmb) ↔
          v ∈ (rExcedanceLetters π) r := by simp [Fin.castSucc_ne_last]
    rw [← hv π₁, ← hv π₂, hExcl_mid]
  have hShift : ∀ k : Fin m, (rShift π₁) r k = (rShift π₂) r k := by
    intro k
    set B := (rLowNonExcedancePlaces π₂) r
    by_cases hkB : k ∈ B ∧ x₁ ≤ k
    · have hkB₁ : k ∈ (rLowNonExcedancePlaces π₁) r := hLowB.symm ▸ hkB.1
      by_cases hgt : (B.filter (k < ·)).Nonempty
      · let j := (B.filter (k < ·)).min' hgt
        have hj_mem := Finset.mem_filter.mp (Finset.min'_mem _ hgt)
        have hxj : x₁ < j := hkB.2.trans_lt hj_mem.2
        have hjB₁ : j ∈ (rLowNonExcedancePlaces π₁) r := hLowB.symm ▸ hj_mem.1
        have heval : σ'₁ (r₀.succAbove j) = σ'₂ (r₀.succAbove j) := by rw [hσ']
        rw [rBetaMidAt_apply_succAbove, rBetaMidAt_apply_succAbove,
          rBetaPreShift_of_mem_of_lt r π₁ hx₁ hjB₁ hxj,
          rBetaPreShift_of_mem_of_lt r π₂ hx₂ hj_mem.1 hxj] at heval
        have hmax₂ : (B.filter (· < j)).max' ⟨x₁, Finset.mem_filter.mpr ⟨hx₂, hxj⟩⟩ = k :=
          max'_filter_lt_min'_filter_gt hkB.1 hgt ⟨x₁, Finset.mem_filter.mpr ⟨hx₂, hxj⟩⟩
        have hmax₁ : (((rLowNonExcedancePlaces π₁) r).filter (· < j)).max'
            ⟨x₁, Finset.mem_filter.mpr ⟨hx₁, hxj⟩⟩ = k := by simp_rw [hLowB]; exact hmax₂
        rwa [hmax₁, hmax₂] at heval
      · have hk_max₂ : B.max' ⟨x₁, hx₂⟩ = k := by
          refine le_antisymm (Finset.max'_le B ⟨x₁, hx₂⟩ _ fun z hz ↦ ?_)
            (Finset.le_max' B k hkB.1)
          by_contra hnot
          exact hgt ⟨z, Finset.mem_filter.mpr ⟨hz, not_le.mp hnot⟩⟩
        have hk_max₁ : ((rLowNonExcedancePlaces π₁) r).max' ⟨x₁, hx₁⟩ = k := by
          simp_rw [hLowB]; exact hk_max₂
        have heval : σ'₁ r₀ = σ'₂ r₀ := by rw [hσ']
        rwa [rBetaMidAt_apply_rZero, rBetaMidAt_apply_rZero, hk_max₁, hk_max₂] at heval
    · have hk_ne : k ≠ x₁ := fun heq ↦ hkB ⟨heq ▸ hx₂, heq.symm.le⟩
      have hnot₂ : ¬ (k ∈ (rLowNonExcedancePlaces π₂) r ∧ x₁ < k) := fun h ↦ hkB ⟨h.1, h.2.le⟩
      have hnot₁ : ¬ (k ∈ (rLowNonExcedancePlaces π₁) r ∧ x₁ < k) := by rw [hLowB]; exact hnot₂
      have heval : σ'₁ (r₀.succAbove k) = σ'₂ (r₀.succAbove k) := by rw [hσ']
      rwa [rBetaMidAt_apply_succAbove, rBetaMidAt_apply_succAbove,
        rBetaPreShift_of_not r π₁ hx₁ hk_ne hnot₁,
        rBetaPreShift_of_not r π₂ hx₂ hk_ne hnot₂] at heval
  refine ⟨Equiv.ext fun k ↦ ?_, rfl⟩
  have hk := hShift k
  rw [rShift_def, rShift_def, hExcl] at hk
  exact rShiftVal_injective ((rExcedanceLetters π₂) r) hk

/-- **Lemma `\ref{lembeta}`, injectivity**: $\beta_{r, m+1}$ is injective on
$\mathcal{Y}_{m+1, r}$. -/
theorem rBetaMap_injective {m r : ℕ} (hrm : r ≤ m) {π₁ π₂ : Perm (Fin m)}
    {c₁ c₂ : Fin (m + 1)} (hc₁ : (π₁, c₁) ∈ rBetaDomain m r)
    (hc₂ : (π₂, c₂) ∈ rBetaDomain m r)
    (h : rBetaMap hrm π₁ c₁ hc₁ = rBetaMap hrm π₂ c₂ hc₂) :
    π₁ = π₂ ∧ c₁ = c₂ := by
  obtain ⟨_, x₁, hx₁, hxc₁⟩ := (mem_rBetaDomain_iff (π₁, c₁)).mp hc₁
  obtain ⟨_, x₂, hx₂, hxc₂⟩ := (mem_rBetaDomain_iff (π₂, c₂)).mp hc₂
  rw [rBetaMap_eq_rBetaAt hrm π₁ c₁ hc₁ hx₁ hxc₁,
    rBetaMap_eq_rBetaAt hrm π₂ c₂ hc₂ hx₂ hxc₂] at h
  obtain ⟨rfl, rfl⟩ := rBetaAt_injective hrm hx₁ hx₂ h
  exact ⟨rfl, ((rDenLabelEquiv π₁) r).symm.injective (hxc₁.trans hxc₂.symm)⟩

end LemmaBeta

section Witnesses

/-- Verification of the paper's running example $\pi = 836295417 \in \mathfrak{S}_9$, $r = 5$,
$c = 4$: $\mathcal{B}(\pi) = \{1, 3\}$ (1-indexed $\{2, 4\}$), $\sigma' = 96832(10)5417$, and
$\beta_{5,10}(\pi, 4) = 89632(10)5417$. -/
theorem fin9_beta_running_example :
    let π : Perm (Fin 9) := (PatternPerm.ofList [8, 3, 6, 2, 9, 5, 4, 1, 7]
      (by decide) (by decide) (by decide)).perm
    let σ' : Perm (Fin 10) := (PatternPerm.ofList [9, 6, 8, 3, 2, 10, 5, 4, 1, 7]
      (by decide) (by decide) (by decide)).perm
    let τ : Perm (Fin 10) := (PatternPerm.ofList [8, 9, 6, 3, 2, 10, 5, 4, 1, 7]
      (by decide) (by decide) (by decide)).perm
    (rLowNonExcedancePlaces π) 5 = {1, 3} ∧
      rBetaMidAt 5 (by omega) π 1 (by decide) = σ' ∧
      ∃ hc : (π, (4 : Fin 10)) ∈ rBetaDomain 9 5,
        rBetaMap (by omega) π 4 hc = τ := by
  intro π σ' τ
  have hmid : rBetaMidAt 5 (by omega) π 1 (by decide) = σ' := by
    ext i
    rw [rBetaMidAt_apply]
    fin_cases i <;> decide
  have hxc : ((rDenLabelEquiv π) 5).symm 4 = (1 : Fin 9).castSucc :=
    ((rDenLabelEquiv π) 5).symm_apply_eq.mpr (by decide)
  have hc : (π, (4 : Fin 10)) ∈ rBetaDomain 9 5 :=
    (mem_rBetaDomain_iff (π, 4)).mpr ⟨by decide, 1, by decide, hxc⟩
  refine ⟨by decide, hmid, hc, ?_⟩
  rw [rBetaMap_eq_rBetaAt (by omega) π 4 hc (by decide) hxc, rBetaAt_def, hmid]
  ext i
  fin_cases i <;> decide

end Witnesses

end Papers.arxiv_2408_04185
