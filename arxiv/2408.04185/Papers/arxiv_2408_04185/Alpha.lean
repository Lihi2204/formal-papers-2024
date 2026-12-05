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
# Section 3 (Part 3): The Injection $\alpha_{r,n}$ and Lemma `\ref{lemalpha}`

This module formalizes the domain $\mathcal{X}_{n,r}$, the two-step map
$\alpha_{r,n} : \mathcal{X}_{n,r} \to \mathfrak{S}^*_{n,r}$, Lemma `\ref{lemalpha}`, and its
running example from Section 3 of `main.tex` on
`Equiv.Perm (Fin m)` and `Equiv.Perm (Fin (m + 1))` (0-indexed in correspondence with
1-indexed $\{1, \dots, n\}$ for $n = m + 1$):

1. **Domain $\mathcal{X}_{n,r}$**: `rAlphaDomain`, consisting of pairs `(π, c)` with
   `c ≠ 0` whose space `((rDenLabelEquiv π) r).symm c` is `x.castSucc` for some
   `x ∈ (rLowExcedancePlaces π) r` ($\mathcal{A}(\pi)$), together with the exact label formula
   `c = (rExcedanceCount π) r + r + (((rLowExcedancePlaces π) r).filter (· < x)).card`.
2. **Construction of $\alpha_{r,n}$**: `rAlphaPreShift`, `rAlphaAt`, and
   `rAlphaMap`, together with Facts 1–4 characterizing the $r$-level excedance places
   and letters of $\tau = \alpha_{r,n}(\pi, c)$.
3. **Lemma `\ref{lemalpha}`**: `rExcedanceCount_rAlphaMap`,
   `rDenert_rAlphaMap`, `rAlphaMap_mem_rGrandeFixedComplStar`, and
   `rAlphaMap_injective`.
4. **Running example**: `fin9_alpha_running_example` verifying $\alpha_{5,10}(\pi, 6) =
   63928(10)5417$ for $\pi = 836295417$.

## Main declarations

- `rAlphaDomain`, `rAlphaDomain_def`, `mem_rAlphaDomain_iff`,
  `rDenLabel_castSucc_of_mem_rLowExcedancePlaces`,
  `lt_of_mem_rAlphaDomain`.
- `rAlphaPreShift`, `rAlphaAt`, `rAlphaMap`,
  `rAlphaMap_eq_rAlphaAt`.
- `rExcedanceCount_rAlphaMap`, `rDenert_rAlphaMap`,
  `rAlphaMap_mem_rGrandeFixedComplStar`, `rAlphaMap_injective`.
- `fin9_alpha_running_example`.

## Source correspondence

- `main.tex` (Section 3, lines 427–564):
  - Domain $\mathcal{X}_{n,r}$ (line 431): `rAlphaDomain`.
  - Definition of $\alpha_{r,n}$ (lines 435–446): `rAlphaPreShift`, `rAlphaAt`, `rAlphaMap`.
  - Running example $\alpha_{5,10}(836295417, 6) = 63928(10)5417$ (lines 448–454):
    `fin9_alpha_running_example`.
  - Lemma `\ref{lemalpha}` (lines 460–564): `rExcedanceCount_rAlphaMap`,
    `rDenert_rAlphaMap`, `rAlphaMap_mem_rGrandeFixedComplStar`, `rAlphaMap_injective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04185

open Equiv (Perm)
open Equiv.Perm

section RAlphaDomain

private lemma max'_filter_lt_min'_filter_gt {α : Type*} [LinearOrder α] {S : Finset α} {u : α}
    (hu : u ∈ S) (hgt : (S.filter (u < ·)).Nonempty)
    (hlt : (S.filter (· < (S.filter (u < ·)).min' hgt)).Nonempty) :
    (S.filter (· < (S.filter (u < ·)).min' hgt)).max' hlt = u := by
  have huk : u < (S.filter (u < ·)).min' hgt :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hgt)).2
  refine le_antisymm ?_ (Finset.le_max' _ u (Finset.mem_filter.mpr ⟨hu, huk⟩))
  have hm := Finset.mem_filter.mp (Finset.max'_mem _ hlt)
  by_contra hnot
  exact hm.2.not_ge (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hm.1, not_le.mp hnot⟩))

/-- Computable decidability for membership in $\mathcal{X}_{m+1,r}$. -/
@[instance_reducible]
def instDecidablePredRAlphaDomain (m r : ℕ) :
    DecidablePred fun p : Perm (Fin m) × Fin (m + 1) ↦
      p.2 ≠ 0 ∧ ∃ x ∈ (rLowExcedancePlaces p.1) r,
        ((rDenLabelEquiv p.1) r).symm p.2 = x.castSucc :=
  fun p ↦ decidable_of_iff
    (p.2 ≠ 0 ∧ ∃ x ∈ (rLowExcedancePlaces p.1) r, (rDenLabel p.1) r x.castSucc = p.2) <| by
    refine and_congr_right fun _ ↦ exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    rw [Equiv.symm_apply_eq, rDenLabelEquiv_apply, eq_comm]

attribute [local instance] instDecidablePredRAlphaDomain

/-- The domain $\mathcal{X}_{m+1, r}$ of $\alpha_{r, m+1}$: pairs `(π, c)` with `c ≠ 0` such that
the space labeled by `c` under `(rDenLabelEquiv π) r` is `x.castSucc` for some
`x ∈ (rLowExcedancePlaces π) r` ($\mathcal{A}(\pi)$). -/
def rAlphaDomain (m r : ℕ) : Finset (Perm (Fin m) × Fin (m + 1)) :=
  let _ := instDecidablePredRAlphaDomain m r
  Finset.univ.filter fun p : Perm (Fin m) × Fin (m + 1) ↦
    p.2 ≠ 0 ∧ ∃ x ∈ (rLowExcedancePlaces p.1) r,
      ((rDenLabelEquiv p.1) r).symm p.2 = x.castSucc

theorem rAlphaDomain_def (m r : ℕ) :
    rAlphaDomain m r =
      Finset.univ.filter fun p : Perm (Fin m) × Fin (m + 1) ↦
        p.2 ≠ 0 ∧ ∃ x ∈ (rLowExcedancePlaces p.1) r,
          ((rDenLabelEquiv p.1) r).symm p.2 = x.castSucc :=
  rfl

@[simp, grind =]
theorem mem_rAlphaDomain_iff {m r : ℕ} (p : Perm (Fin m) × Fin (m + 1)) :
    p ∈ rAlphaDomain m r ↔
      p.2 ≠ 0 ∧ ∃ x ∈ (rLowExcedancePlaces p.1) r,
        ((rDenLabelEquiv p.1) r).symm p.2 = x.castSucc := by
  simp [rAlphaDomain_def]

attribute [irreducible] rAlphaDomain

/-- Exact $r$-level den-label formula for `x ∈ (rLowExcedancePlaces π) r`:
`c = exc_r(π) + r + y - 1` where `y - 1 = (((rLowExcedancePlaces π) r).filter (· < x)).card`. -/
theorem rDenLabel_castSucc_of_mem_rLowExcedancePlaces {m r : ℕ} (π : Perm (Fin m))
    (hr1 : 1 ≤ r) (hrm : r ≤ m + 1) {x : Fin m} (hx : x ∈ (rLowExcedancePlaces π) r) :
    ((rDenLabel π) r x.castSucc : ℕ) =
      (rExcedanceCount π) r + r + (((rLowExcedancePlaces π) r).filter (· < x)).card := by
  have hxr : (x : ℕ) + 1 < r := ((mem_rLowExcedancePlaces_iff π r x).mp hx).1
  have hxE : x ∉ (rExcedanceLetters π) r := fun h ↦ by
    have := le_of_mem_rExcedanceLetters h; omega
  have hxB : x ∉ (rLowNonExcedancePlaces π) r :=
    Finset.disjoint_left.mp (disjoint_rLowExcedancePlaces_rLowNonExcedancePlaces π r) hx
  rw [rDenLabel_castSucc_of_notMem hxE hxB]
  have hEB := card_rLowNonExcedancePlaces_add_card_rExcedanceLetters π hr1 hrm
  have hfilt : (((rExcedanceLetters π) r ∪ (rLowNonExcedancePlaces π) r)ᶜ).filter (· ≤ x) =
      insert x (((rLowExcedancePlaces π) r).filter (· < x)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_union, Finset.mem_insert,
      mem_rLowExcedancePlaces_iff, mem_rLowNonExcedancePlaces_iff, mem_rExcedanceLetters_iff]
    constructor
    · rintro ⟨hknot, hkx⟩
      rcases eq_or_lt_of_le hkx with rfl | hlt
      · exact Or.inl rfl
      · push Not at hknot
        have hkr : (k : ℕ) + 1 < r := by
          have hkx_nat : (k : ℕ) < (x : ℕ) := hlt
          omega
        exact Or.inr ⟨⟨hkr, hknot.2 hkr⟩, hlt⟩
    · rintro (rfl | ⟨⟨hkr, hπk⟩, hlt⟩)
      · refine ⟨?_, le_rfl⟩
        push Not
        have hkπ : r ≤ (π k : ℕ) + 1 := ((mem_rLowExcedancePlaces_iff π r k).mp hx).2
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
      · refine ⟨?_, hlt.le⟩
        push Not
        exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
  have hx_not_lt : x ∉ ((rLowExcedancePlaces π) r).filter (· < x) := by simp
  rw [hfilt, Finset.card_insert_of_notMem hx_not_lt]
  omega

/-- Every pair `(π, c) ∈ rAlphaDomain m r` satisfies `(rExcedanceCount π) r + r - 1 < (c : ℕ)`
when `r ≤ m + 1`. -/
theorem lt_of_mem_rAlphaDomain {m r : ℕ} (hrm : r ≤ m + 1) {π : Perm (Fin m)} {c : Fin (m + 1)}
    (hc : (π, c) ∈ rAlphaDomain m r) : (rExcedanceCount π) r + r - 1 < (c : ℕ) := by
  obtain ⟨_, x, hx, hxc⟩ := (mem_rAlphaDomain_iff (π, c)).mp hc
  have hr1 : 1 ≤ r := by have := ((mem_rLowExcedancePlaces_iff π r x).mp hx).1; omega
  have hc_eq : (c : ℕ) = ((rDenLabel π) r x.castSucc : ℕ) :=
    congrArg Fin.val ((Equiv.symm_apply_eq ((rDenLabelEquiv π) r)).mp hxc)
  rw [hc_eq, rDenLabel_castSucc_of_mem_rLowExcedancePlaces π hr1 hrm hx]
  omega

end RAlphaDomain

section RAlphaConstruction

variable {m : ℕ}

/-- Pre-insertion word of `Step 2` of $\alpha_{r, m+1}$: maps `x` to `(rMinExcl π) r`, maps each
`k ∈ (rLowExcedancePlaces π) r` with `x < k` to `(rShift π) r` at the predecessor of `k` in
`(rLowExcedancePlaces π) r`, and leaves all other positions at `(rShift π) r k`. -/
def rAlphaPreShift (r : ℕ) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) (k : Fin m) : Fin (m + 1) :=
  if k = x then
    (rMinExcl π) r
  else if h : k ∈ (rLowExcedancePlaces π) r ∧ x < k then
    (rShift π) r ((((rLowExcedancePlaces π) r).filter (· < k)).max'
      ⟨x, Finset.mem_filter.mpr ⟨hx, h.2⟩⟩)
  else
    (rShift π) r k

theorem rAlphaPreShift_def (r : ℕ) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) (k : Fin m) :
    rAlphaPreShift r π x hx k =
      if k = x then
        (rMinExcl π) r
      else if h : k ∈ (rLowExcedancePlaces π) r ∧ x < k then
        (rShift π) r ((((rLowExcedancePlaces π) r).filter (· < k)).max'
          ⟨x, Finset.mem_filter.mpr ⟨hx, h.2⟩⟩)
      else
        (rShift π) r k :=
  rfl

@[simp, grind =]
theorem rAlphaPreShift_self (r : ℕ) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) :
    rAlphaPreShift r π x hx x = (rMinExcl π) r := by
  simp [rAlphaPreShift_def]

theorem rAlphaPreShift_of_mem_of_lt (r : ℕ) (π : Perm (Fin m)) {x k : Fin m}
    (hx : x ∈ (rLowExcedancePlaces π) r) (hk : k ∈ (rLowExcedancePlaces π) r) (hxk : x < k) :
    rAlphaPreShift r π x hx k =
      (rShift π) r ((((rLowExcedancePlaces π) r).filter (· < k)).max'
        ⟨x, Finset.mem_filter.mpr ⟨hx, hxk⟩⟩) := by
  rw [rAlphaPreShift_def, ite_eq_right hxk.ne']
  split_ifs with h
  · rfl
  · exact absurd ⟨hk, hxk⟩ h

theorem rAlphaPreShift_of_not (r : ℕ) (π : Perm (Fin m)) {x k : Fin m}
    (hx : x ∈ (rLowExcedancePlaces π) r) (hne : k ≠ x)
    (hnot : ¬ (k ∈ (rLowExcedancePlaces π) r ∧ x < k)) :
    rAlphaPreShift r π x hx k = (rShift π) r k := by
  rw [rAlphaPreShift_def, ite_eq_right hne]
  split_ifs
  rfl

/-- Permutation $\tau = \alpha_{r, m+1}(\pi, c) \in \mathfrak{S}_{m+1}$ at space index
`x ∈ (rLowExcedancePlaces π) r`, inserting
`(rShift π) r (((rLowExcedancePlaces π) r).max' ⟨x, hx⟩)` at `r₀ = ⟨r - 1, _⟩` into
`rAlphaPreShift r π x hx`. -/
noncomputable def rAlphaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) : Perm (Fin (m + 1)) :=
  let r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  let A := (rLowExcedancePlaces π) r
  Equiv.ofBijective
    (r₀.insertNth (α := fun _ ↦ Fin (m + 1))
      ((rShift π) r (A.max' ⟨x, hx⟩)) (rAlphaPreShift r π x hx)) <| by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun v ↦ ?_, rfl⟩
    by_cases hv : v = (rMinExcl π) r
    · exact ⟨r₀.succAbove x, by simp [hv]⟩
    · obtain ⟨u, rfl⟩ := rShift_mem_range_of_ne π r hv
      by_cases huA : u ∈ A ∧ x ≤ u
      · by_cases hgt : (A.filter (u < ·)).Nonempty
        · let k := (A.filter (u < ·)).min' hgt
          have hk_mem := Finset.mem_filter.mp (Finset.min'_mem _ hgt)
          have hxk : x < k := huA.2.trans_lt hk_mem.2
          refine ⟨r₀.succAbove k, ?_⟩
          rw [Fin.insertNth_apply_succAbove, rAlphaPreShift_of_mem_of_lt r π hx hk_mem.1 hxk]
          congr 1
          exact max'_filter_lt_min'_filter_gt huA.1 hgt ⟨x, Finset.mem_filter.mpr ⟨hx, hxk⟩⟩
        · refine ⟨r₀, ?_⟩
          rw [Fin.insertNth_apply_same]
          congr 1
          refine le_antisymm (Finset.max'_le A ⟨x, hx⟩ _ fun z hz ↦ ?_) (Finset.le_max' A u huA.1)
          by_contra hnot
          exact hgt ⟨z, Finset.mem_filter.mpr ⟨hz, not_le.mp hnot⟩⟩
      · refine ⟨r₀.succAbove u, ?_⟩
        rw [Fin.insertNth_apply_succAbove, rAlphaPreShift_of_not r π hx]
        · rintro rfl; exact huA ⟨hx, le_rfl⟩
        · exact fun h ↦ huA ⟨h.1, h.2.le⟩

theorem rAlphaAt_apply (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) (i : Fin (m + 1)) :
    rAlphaAt r hrm π x hx i =
      (⟨r - 1, by omega⟩ : Fin (m + 1)).insertNth (α := fun _ ↦ Fin (m + 1))
        ((rShift π) r (((rLowExcedancePlaces π) r).max' ⟨x, hx⟩))
        (rAlphaPreShift r π x hx) i :=
  rfl

@[simp, grind =]
theorem rAlphaAt_apply_rZero (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) :
    rAlphaAt r hrm π x hx ⟨r - 1, by omega⟩ =
      (rShift π) r (((rLowExcedancePlaces π) r).max' ⟨x, hx⟩) := by
  rw [rAlphaAt_apply, Fin.insertNth_apply_same]

@[simp, grind =]
theorem rAlphaAt_apply_succAbove (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) (k : Fin m) :
    rAlphaAt r hrm π x hx ((⟨r - 1, by omega⟩ : Fin (m + 1)).succAbove k) =
      rAlphaPreShift r π x hx k := by
  rw [rAlphaAt_apply, Fin.insertNth_apply_succAbove]

theorem rAlphaAt_apply_castSucc_of_lt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) {k : Fin m} (hk : (k : ℕ) + 1 < r) :
    rAlphaAt r hrm π x hx k.castSucc = rAlphaPreShift r π x hx k := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  have hlt : k.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
  rw [← Fin.succAbove_of_castSucc_lt r₀ k hlt, rAlphaAt_apply_succAbove]

@[simp, grind =]
theorem rAlphaAt_apply_castSucc_self (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) :
    rAlphaAt r hrm π x hx x.castSucc = (rMinExcl π) r := by
  rw [rAlphaAt_apply_castSucc_of_lt r hrm π x hx
    ((mem_rLowExcedancePlaces_iff π r x).mp hx).1, rAlphaPreShift_self]

theorem rAlphaAt_apply_succ_of_le (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) {k : Fin m} (hk : r ≤ (k : ℕ) + 1) :
    rAlphaAt r hrm π x hx k.succ = (rShift π) r k := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  have hxr : (x : ℕ) + 1 < r := ((mem_rLowExcedancePlaces_iff π r x).mp hx).1
  have hle : r₀ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
  have hkA : k ∉ (rLowExcedancePlaces π) r := notMem_rLowExcedancePlaces_of_le π hk
  rw [← Fin.succAbove_of_le_castSucc r₀ k hle, rAlphaAt_apply_succAbove,
    rAlphaPreShift_of_not r π hx (by intro h; subst h; omega) (fun h ↦ hkA h.1)]

/-- For every `k ∈ (rNonExcedancePlaces π) r`, `rAlphaAt` maps `r₀.succAbove k` to
`(rShift π) r k`. -/
theorem rAlphaAt_apply_succAbove_of_mem_rNonExcedancePlaces (r : ℕ) (hrm : r ≤ m)
    (π : Perm (Fin m)) (x : Fin m) (hx : x ∈ (rLowExcedancePlaces π) r) {k : Fin m}
    (hk : k ∈ (rNonExcedancePlaces π) r) :
    rAlphaAt r hrm π x hx ((⟨r - 1, by omega⟩ : Fin (m + 1)).succAbove k) = (rShift π) r k := by
  have hkA : k ∉ (rLowExcedancePlaces π) r := fun hA ↦
    Finset.mem_compl.mp (rNonExcedancePlaces_def π r ▸ hk)
      (rLowExcedancePlaces_subset_rExcedancePlaces π r hA)
  rw [rAlphaAt_apply_succAbove,
    rAlphaPreShift_of_not r π hx (by rintro rfl; exact hkA hx) (fun h ↦ hkA h.1)]

/-- **Fact 3**: position `⟨r - 1, _⟩` (1-indexed $r$) is an $r$-level excedance place of
`rAlphaAt r hrm π x hx`. -/
theorem rZero_mem_rExcedancePlaces_rAlphaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) :
    ⟨r - 1, by omega⟩ ∈ (rExcedancePlaces (rAlphaAt r hrm π x hx)) r := by
  have huA : ((rLowExcedancePlaces π) r).max' ⟨x, hx⟩ ∈ (rLowExcedancePlaces π) r :=
    Finset.max'_mem _ ⟨x, hx⟩
  have huE := rLowExcedancePlaces_subset_rExcedancePlaces π r huA
  have hlt := castSucc_lt_rShift_of_mem huE
  have hπu := (mem_rExcedancePlaces_iff π r _).mp huE
  rw [mem_rExcedancePlaces_iff, rAlphaAt_apply_rZero]
  refine ⟨Fin.lt_def.mpr ?_, ?_⟩
  · have : ((π (((rLowExcedancePlaces π) r).max' ⟨x, hx⟩) : Fin m) : ℕ) <
        ((rShift π) r (((rLowExcedancePlaces π) r).max' ⟨x, hx⟩) : ℕ) := hlt
    simp only
    omega
  · have : ((π (((rLowExcedancePlaces π) r).max' ⟨x, hx⟩) : Fin m) : ℕ) <
        ((rShift π) r (((rLowExcedancePlaces π) r).max' ⟨x, hx⟩) : ℕ) := hlt
    omega

/-- **Facts 1, 2, 3**: exact `rExcedancePlaces` of `rAlphaAt r hrm π x hx`. -/
theorem rExcedancePlaces_rAlphaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) :
    (rExcedancePlaces (rAlphaAt r hrm π x hx)) r =
      insert ⟨r - 1, by omega⟩
        (((rExcedancePlaces π) r).map (⟨r - 1, by omega⟩ : Fin (m + 1)).succAboveEmb) := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  set τ := rAlphaAt r hrm π x hx
  ext i
  induction i using Fin.succAboveCases r₀ with
  | x =>
    simp only [Finset.mem_insert, true_or, iff_true]
    exact rZero_mem_rExcedancePlaces_rAlphaAt r hrm π x hx
  | p k =>
    have hrhs :
        r₀.succAbove k ∈ insert r₀ (((rExcedancePlaces π) r).map r₀.succAboveEmb) ↔
          k ∈ (rExcedancePlaces π) r := by
      simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_succAboveEmb]
      exact ⟨by
        rintro (heq | ⟨j, hj, hj_eq⟩)
        · exact absurd heq (Fin.succAbove_ne r₀ k)
        · exact Fin.succAbove_right_injective hj_eq ▸ hj,
        fun hk ↦ Or.inr ⟨k, hk, rfl⟩⟩
    rw [hrhs]
    rcases lt_or_ge ((k : ℕ) + 1) r with hkr | hkr
    · have hk_lt_r₀ : k.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
      rw [Fin.succAbove_of_castSucc_lt r₀ k hk_lt_r₀, mem_rExcedancePlaces_iff,
        rAlphaAt_apply_castSucc_of_lt r hrm π x hx hkr]
      by_cases hkx : k = x
      · subst k
        rw [rAlphaPreShift_self]
        have hmin : r ≤ ((rMinExcl π) r : ℕ) + 1 := le_rMinExcl_add_one π (by omega)
        exact iff_of_true ⟨Fin.lt_def.mpr (by simp; omega), hmin⟩
          (rLowExcedancePlaces_subset_rExcedancePlaces π r hx)
      · by_cases hkA : k ∈ (rLowExcedancePlaces π) r ∧ x < k
        · rw [rAlphaPreShift_of_mem_of_lt r π hx hkA.1 hkA.2]
          set u := (((rLowExcedancePlaces π) r).filter (· < k)).max'
            ⟨x, Finset.mem_filter.mpr ⟨hx, hkA.2⟩⟩
          have huA : u ∈ (rLowExcedancePlaces π) r :=
            (Finset.mem_filter.mp (Finset.max'_mem _ _)).1
          have huE := rLowExcedancePlaces_subset_rExcedancePlaces π r huA
          have hlt : (π u : ℕ) < ((rShift π) r u : ℕ) := castSucc_lt_rShift_of_mem huE
          obtain ⟨_, hπu2⟩ := (mem_rExcedancePlaces_iff π r u).mp huE
          exact iff_of_true ⟨Fin.lt_def.mpr (by simp; omega), by omega⟩
            (rLowExcedancePlaces_subset_rExcedancePlaces π r hkA.1)
        · rw [rAlphaPreShift_of_not r π hx hkx hkA, le_rShift_iff, mem_rExcedancePlaces_iff]
          refine ⟨fun ⟨_, hr⟩ ↦ ⟨Fin.lt_def.mpr (by omega), hr⟩, fun ⟨_, hr⟩ ↦ ?_⟩
          have hle : (π k : ℕ) ≤ ((rShift π) r k : ℕ) := castSucc_le_rShift π r k
          exact ⟨Fin.lt_def.mpr (by simp; omega), hr⟩
    · have hr₀_le : r₀ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
      rw [Fin.succAbove_of_le_castSucc r₀ k hr₀_le, mem_rExcedancePlaces_iff,
        rAlphaAt_apply_succ_of_le r hrm π x hx hkr, ← succ_lt_rShift_iff_mem_of_le π hkr]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by have : (k : ℕ) + 1 < ((rShift π) r k : ℕ) := h; omega⟩⟩

/-- High $r$-level excedance places (`rExcedanceSet`) of `rAlphaAt`: `r₀` is adjoined to
`((rExcedanceSet π) r).map (Fin.succEmb m)`. -/
theorem rExcedanceSet_rAlphaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) :
    (rExcedanceSet (rAlphaAt r hrm π x hx)) r =
      insert ⟨r - 1, by omega⟩ (((rExcedanceSet π) r).map (Fin.succEmb m)) := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  have hr1 : 1 ≤ r := by have := ((mem_rLowExcedancePlaces_iff π r x).mp hx).1; omega
  ext j
  have hj_iff : j ∈ (rExcedanceSet (rAlphaAt r hrm π x hx)) r ↔
      r ≤ (j : ℕ) + 1 ∧ j ∈ (rExcedancePlaces (rAlphaAt r hrm π x hx)) r := by
    rw [mem_rExcedanceSet_iff, mem_rExcedancePlaces_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by have : (j : ℕ) < _ := h1; omega⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩⟩
  rw [hj_iff, rExcedancePlaces_rAlphaAt]
  simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_succAboveEmb, Fin.coe_succEmb]
  constructor
  · rintro ⟨hjr, rfl | ⟨k, hk, rfl⟩⟩
    · exact Or.inl rfl
    · have hkr : r ≤ (k : ℕ) + 1 := by
        by_contra hnot
        have hk_lt : k.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
        rw [Fin.succAbove_of_castSucc_lt r₀ k hk_lt, Fin.val_castSucc] at hjr
        omega
      have hr₀_le : r₀ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
      exact Or.inr ⟨k,
        (mem_rExcedanceSet_iff π r k).mpr ⟨((mem_rExcedancePlaces_iff π r k).mp hk).1, hkr⟩,
        (Fin.succAbove_of_le_castSucc r₀ k hr₀_le).symm⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨by simp [r₀]; omega, Or.inl rfl⟩
    · obtain ⟨_, hkr⟩ := (mem_rExcedanceSet_iff π r k).mp hk
      have hr₀_le : r₀ ≤ k.castSucc := Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
      exact ⟨by simp; omega, Or.inr ⟨k, rExcedanceSet_subset_rExcedancePlaces π r hk,
        Fin.succAbove_of_le_castSucc r₀ k hr₀_le⟩⟩

/-- **Fact 4**: `(rExcedanceLetters (rAlphaAt r hrm π x hx)) r` equals `{e_1, ..., e_s, n}`
(i.e. `insert (Fin.last m) (((rExcedanceLetters π) r).image Fin.castSuccEmb)`). -/
theorem rExcedanceLetters_rAlphaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) :
    (rExcedanceLetters (rAlphaAt r hrm π x hx)) r =
      insert (Fin.last m) (((rExcedanceLetters π) r).image Fin.castSuccEmb) := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  set τ := rAlphaAt r hrm π x hx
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
  have himg_eq : ((rExcedancePlaces τ) r).image τ = insert ((rMinExcl π) r) B := by
    ext u
    simp only [Finset.mem_image, Finset.mem_insert, B]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Finset.mem_insert.mp (rExcedancePlaces_rAlphaAt r hrm π x hx ▸ hj) with rfl | hmap
      · exact Or.inr ⟨_, rLowExcedancePlaces_subset_rExcedancePlaces π r
          (Finset.max'_mem _ ⟨x, hx⟩), (rAlphaAt_apply_rZero r hrm π x hx).symm⟩
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hmap
        simp only [Fin.coe_succAboveEmb, τ]
        rw [rAlphaAt_apply_succAbove]
        dsimp only [rAlphaPreShift]
        split_ifs with hkx hcond
        · exact Or.inl rfl
        · exact Or.inr ⟨_, rLowExcedancePlaces_subset_rExcedancePlaces π r
            (Finset.mem_filter.mp (Finset.max'_mem _ _)).1, rfl⟩
        · exact Or.inr ⟨k, hk, rfl⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · refine ⟨x.castSucc, ?_, rAlphaAt_apply_castSucc_self r hrm π x hx⟩
        rw [rExcedancePlaces_rAlphaAt]
        exact Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨x, rLowExcedancePlaces_subset_rExcedancePlaces π r hx,
            Fin.succAbove_of_castSucc_lt r₀ x (Fin.lt_def.mpr (by
              have := ((mem_rLowExcedancePlaces_iff π r x).mp hx).1; simp [r₀]; omega))⟩)
      · by_cases hkA : k ∈ (rLowExcedancePlaces π) r ∧ x ≤ k
        · by_cases hgt : (((rLowExcedancePlaces π) r).filter (k < ·)).Nonempty
          · let j := (((rLowExcedancePlaces π) r).filter (k < ·)).min' hgt
            have hj_mem := Finset.mem_filter.mp (Finset.min'_mem _ hgt)
            have hxj : x < j := hkA.2.trans_lt hj_mem.2
            have hjr : (j : ℕ) + 1 < r := ((mem_rLowExcedancePlaces_iff π r j).mp hj_mem.1).1
            refine ⟨j.castSucc, ?_, ?_⟩
            · rw [rExcedancePlaces_rAlphaAt]
              exact Finset.mem_insert_of_mem
                (Finset.mem_map.mpr ⟨j, rLowExcedancePlaces_subset_rExcedancePlaces π r hj_mem.1,
                  Fin.succAbove_of_castSucc_lt r₀ j (Fin.lt_def.mpr (by simp [r₀]; omega))⟩)
            · rw [rAlphaAt_apply_castSucc_of_lt r hrm π x hx hjr,
                rAlphaPreShift_of_mem_of_lt r π hx hj_mem.1 hxj,
                max'_filter_lt_min'_filter_gt hkA.1 hgt ⟨x, Finset.mem_filter.mpr ⟨hx, hxj⟩⟩]
          · have hk_max : ((rLowExcedancePlaces π) r).max' ⟨x, hx⟩ = k := by
              refine le_antisymm (Finset.max'_le _ ⟨x, hx⟩ _ fun z hz ↦ ?_)
                (Finset.le_max' _ k hkA.1)
              by_contra hnot
              exact hgt ⟨z, Finset.mem_filter.mpr ⟨hz, not_le.mp hnot⟩⟩
            refine ⟨r₀, rZero_mem_rExcedancePlaces_rAlphaAt r hrm π x hx, ?_⟩
            rw [rAlphaAt_apply_rZero, hk_max]
        · refine ⟨r₀.succAbove k, ?_, ?_⟩
          · rw [rExcedancePlaces_rAlphaAt]
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨k, hk, rfl⟩)
          · rw [rAlphaAt_apply_succAbove, rAlphaPreShift_of_not r π hx]
            · rintro rfl; exact hkA ⟨hx, le_rfl⟩
            · exact fun h ↦ hkA ⟨h.1, h.2.le⟩
  rw [rExcedanceLetters_def, himg_eq, hBeq, Finset.insert_erase (rMinExcl_mem_insert π r)]

/-- The injection $\alpha_{r, m+1} : \mathcal{X}_{m+1, r} \to \mathfrak{S}^*_{m+1, r}$. -/
noncomputable def rAlphaMap {m r : ℕ} (hrm : r ≤ m) (π : Perm (Fin m)) (c : Fin (m + 1))
    (hc : (π, c) ∈ rAlphaDomain m r) : Perm (Fin (m + 1)) :=
  let hex := ((mem_rAlphaDomain_iff (π, c)).mp hc).2
  rAlphaAt r hrm π hex.choose hex.choose_spec.1

theorem rAlphaMap_def {m r : ℕ} (hrm : r ≤ m) (π : Perm (Fin m)) (c : Fin (m + 1))
    (hc : (π, c) ∈ rAlphaDomain m r) :
    rAlphaMap hrm π c hc =
      let hex := ((mem_rAlphaDomain_iff (π, c)).mp hc).2
      rAlphaAt r hrm π hex.choose hex.choose_spec.1 :=
  rfl

/-- Characterization of `rAlphaMap` in terms of `rAlphaAt` at the unique index `x` with
`((rDenLabelEquiv π) r).symm c = x.castSucc`. -/
theorem rAlphaMap_eq_rAlphaAt {m r : ℕ} (hrm : r ≤ m) (π : Perm (Fin m)) (c : Fin (m + 1))
    (hc : (π, c) ∈ rAlphaDomain m r) {x : Fin m} (hx : x ∈ (rLowExcedancePlaces π) r)
    (hxc : ((rDenLabelEquiv π) r).symm c = x.castSucc) :
    rAlphaMap hrm π c hc = rAlphaAt r hrm π x hx := by
  let hex := ((mem_rAlphaDomain_iff (π, c)).mp hc).2
  have hx_eq : hex.choose = x := Fin.castSucc_inj.mp (hex.choose_spec.2.symm.trans hxc)
  change rAlphaAt r hrm π hex.choose hex.choose_spec.1 = rAlphaAt r hrm π x hx
  cases hx_eq
  rfl

end RAlphaConstruction

section LemmaAlpha

variable {m : ℕ}

/-- **Lemma `\ref{lemalpha}`, equation `\eqref{alphare1}`**:
$\mathrm{exc}_r(\alpha_{r, m+1}(\pi, c)) = \mathrm{exc}_r(\pi) + 1$. -/
theorem rExcedanceCount_rAlphaMap {m r : ℕ} (hrm : r ≤ m) (π : Perm (Fin m)) (c : Fin (m + 1))
    (hc : (π, c) ∈ rAlphaDomain m r) :
    (rExcedanceCount (rAlphaMap hrm π c hc)) r = (rExcedanceCount π) r + 1 := by
  obtain ⟨_, x, hx, hxc⟩ := (mem_rAlphaDomain_iff (π, c)).mp hc
  have hr1 : 1 ≤ r := by have := ((mem_rLowExcedancePlaces_iff π r x).mp hx).1; omega
  rw [rAlphaMap_eq_rAlphaAt hrm π c hc hx hxc, rExcedanceCount_def, rExcedanceSet_rAlphaAt]
  have hnot : (⟨r - 1, by omega⟩ : Fin (m + 1)) ∉ ((rExcedanceSet π) r).map (Fin.succEmb m) := by
    simp only [Finset.mem_map, Fin.coe_succEmb]
    rintro ⟨k, hk, heq⟩
    have hkr := ((mem_rExcedanceSet_iff π r k).mp hk).2
    have hval := congrArg Fin.val heq
    simp only [Fin.val_succ] at hval
    omega
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map, rExcedanceCount_def]

private lemma card_inversions_nexc_rAlphaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) :
    (((rNonExcedancePlaces (rAlphaAt r hrm π x hx)) r).inversions (rAlphaAt r hrm π x hx)).card =
      (((rNonExcedancePlaces π) r).inversions π).card := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  set τ := rAlphaAt r hrm π x hx
  have hnexc_eq : (rNonExcedancePlaces τ) r = ((rNonExcedancePlaces π) r).map r₀.succAboveEmb := by
    ext i
    rw [rNonExcedancePlaces_def, rNonExcedancePlaces_def, Finset.mem_compl, Finset.mem_map,
      rExcedancePlaces_rAlphaAt]
    induction i using Fin.succAboveCases r₀ with
    | x =>
      simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_succAboveEmb, Finset.mem_compl]
      exact ⟨fun h ↦ absurd (Or.inl rfl) h, by
        rintro ⟨a, _, heq⟩
        exact absurd heq (Fin.succAbove_ne r₀ a)⟩
    | p k =>
      simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_succAboveEmb, Finset.mem_compl]
      exact ⟨fun h ↦ ⟨k, fun hk ↦ h (Or.inr ⟨k, hk, rfl⟩), rfl⟩, by
        rintro ⟨a, ha, heq⟩ (h0 | ⟨j, hj, hj_eq⟩)
        · exact Fin.succAbove_ne r₀ k h0
        · obtain rfl := Fin.succAbove_right_injective heq
          obtain rfl := Fin.succAbove_right_injective hj_eq
          exact ha hj⟩
  rw [hnexc_eq]
  symm
  refine Finset.card_bij (fun p _ ↦ (r₀.succAbove p.1, r₀.succAbove p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_inversions] at hp ⊢
    refine ⟨Finset.mem_map.mpr ⟨a, hp.1, rfl⟩, Finset.mem_map.mpr ⟨b, hp.2.1, rfl⟩,
      Fin.succAbove_lt_succAbove_iff.mpr hp.2.2.1, ?_⟩
    rw [rAlphaAt_apply_succAbove_of_mem_rNonExcedancePlaces r hrm π x hx hp.1,
      rAlphaAt_apply_succAbove_of_mem_rNonExcedancePlaces r hrm π x hx hp.2.1,
      rShift_lt_rShift_iff_of_notMem π r
        (Finset.mem_compl.mp (rNonExcedancePlaces_def π r ▸ hp.2.1))
        (Finset.mem_compl.mp (rNonExcedancePlaces_def π r ▸ hp.1))]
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
    rw [rAlphaAt_apply_succAbove_of_mem_rNonExcedancePlaces r hrm π x hx ha,
      rAlphaAt_apply_succAbove_of_mem_rNonExcedancePlaces r hrm π x hx hb,
      rShift_lt_rShift_iff_of_notMem π r
        (Finset.mem_compl.mp (rNonExcedancePlaces_def π r ▸ hb))
        (Finset.mem_compl.mp (rNonExcedancePlaces_def π r ▸ ha))] at hlt
    exact ⟨ha, hb, Fin.succAbove_lt_succAbove_iff.mp huv.2.2.1, hlt⟩

private lemma card_inversions_exc_rAlphaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) :
    (((rExcedancePlaces (rAlphaAt r hrm π x hx)) r).inversions (rAlphaAt r hrm π x hx)).card =
      (((rExcedancePlaces π) r).inversions π).card +
        (((rLowExcedancePlaces π) r).filter (· < x)).card := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  set A := (rLowExcedancePlaces π) r
  set τ := rAlphaAt r hrm π x hx
  have hxr : (x : ℕ) + 1 < r := ((mem_rLowExcedancePlaces_iff π r x).mp hx).1
  have hx_lt_r₀ : x.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
  let φLow : Fin m → Fin (m + 1) := fun u ↦
    if x ≤ u then
      if h : (A.filter (u < ·)).Nonempty then ((A.filter (u < ·)).min' h).castSucc else r₀
    else u.castSucc
  let φ : Fin m → Fin (m + 1) := fun u ↦ if (u : ℕ) + 1 < r then φLow u else u.succ
  have hE_low : ∀ {u : Fin m}, u ∈ (rExcedancePlaces π) r → (u : ℕ) + 1 < r → u ∈ A := by
    intro u hu hur
    exact (mem_rLowExcedancePlaces_iff π r u).mpr ⟨hur, ((mem_rExcedancePlaces_iff π r u).mp hu).2⟩
  have hφ_val : ∀ {u : Fin m}, u ∈ (rExcedancePlaces π) r → τ (φ u) = (rShift π) r u := by
    intro u hu
    dsimp only [φ, φLow]
    split_ifs with hur hxu hgt
    · have huA : u ∈ A := hE_low hu hur
      let k := (A.filter (u < ·)).min' hgt
      have hk_mem := Finset.mem_filter.mp (Finset.min'_mem _ hgt)
      have hxk : x < k := hxu.trans_lt hk_mem.2
      have hkr : (k : ℕ) + 1 < r := ((mem_rLowExcedancePlaces_iff π r k).mp hk_mem.1).1
      rw [rAlphaAt_apply_castSucc_of_lt r hrm π x hx hkr,
        rAlphaPreShift_of_mem_of_lt r π hx hk_mem.1 hxk,
        max'_filter_lt_min'_filter_gt huA hgt ⟨x, Finset.mem_filter.mpr ⟨hx, hxk⟩⟩]
    · have huA : u ∈ A := hE_low hu hur
      have hu_max : A.max' ⟨x, hx⟩ = u := by
        refine le_antisymm (Finset.max'_le A ⟨x, hx⟩ _ fun z hz ↦ ?_) (Finset.le_max' A u huA)
        by_contra hnot
        exact hgt ⟨z, Finset.mem_filter.mpr ⟨hz, not_le.mp hnot⟩⟩
      rw [rAlphaAt_apply_rZero, hu_max]
    · have hux : u < x := not_le.mp hxu
      rw [rAlphaAt_apply_castSucc_of_lt r hrm π x hx hur,
        rAlphaPreShift_of_not r π hx hux.ne (fun h ↦ hux.not_gt h.2)]
    · rw [rAlphaAt_apply_succ_of_le r hrm π x hx (not_lt.mp hur)]
  have hφLow_le : ∀ {u : Fin m}, (u : ℕ) + 1 < r → φLow u ≤ r₀ := by
    intro u hur
    dsimp only [φLow]
    split_ifs with hxu hgt
    · have hkA := (Finset.mem_filter.mp (Finset.min'_mem _ hgt)).1
      have hkr := ((mem_rLowExcedancePlaces_iff π r _).mp hkA).1
      exact Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
    · exact le_rfl
    · exact Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
  have hφ_mono : ∀ {u v : Fin m}, u ∈ (rExcedancePlaces π) r → v ∈ (rExcedancePlaces π) r →
      u < v → φ u < φ v := by
    intro u v hu hv huv
    by_cases hur : (u : ℕ) + 1 < r
    · by_cases hvr : (v : ℕ) + 1 < r
      · have hvA : v ∈ A := hE_low hv hvr
        dsimp only [φ]
        rw [ite_eq_left hur, ite_eq_left hvr]
        by_cases hxu : x ≤ u
        · have hxv : x ≤ v := hxu.trans huv.le
          dsimp only [φLow]
          rw [ite_eq_left hxu, ite_eq_left hxv]
          split_ifs with hgt_u hgt_v hgt_v
          · have hku_le : (A.filter (u < ·)).min' hgt_u ≤ v :=
              Finset.min'_le _ v (Finset.mem_filter.mpr ⟨hvA, huv⟩)
            exact Fin.castSucc_lt_castSucc_iff.mpr
              (hku_le.trans_lt (Finset.mem_filter.mp (Finset.min'_mem _ hgt_v)).2)
          · have hkA := (Finset.mem_filter.mp (Finset.min'_mem _ hgt_u)).1
            have hkr := ((mem_rLowExcedancePlaces_iff π r _).mp hkA).1
            exact Fin.lt_def.mpr (by simp [r₀]; omega)
          · exact absurd ⟨v, Finset.mem_filter.mpr ⟨hvA, huv⟩⟩ hgt_u
          · exact absurd ⟨v, Finset.mem_filter.mpr ⟨hvA, huv⟩⟩ hgt_u
        · have hux : u < x := not_le.mp hxu
          dsimp only [φLow]
          rw [ite_eq_right hxu]
          by_cases hxv : x ≤ v
          · rw [ite_eq_left hxv]
            split_ifs with hgt_v
            · exact Fin.castSucc_lt_castSucc_iff.mpr
                (hux.trans_le (hxv.trans (Finset.mem_filter.mp (Finset.min'_mem _ hgt_v)).2.le))
            · exact Fin.lt_def.mpr (by simp [r₀]; omega)
          · rw [ite_eq_right hxv]
            exact Fin.castSucc_lt_castSucc_iff.mpr huv
      · have hr₀_lt : r₀ < v.succ := Fin.lt_def.mpr (by simp [r₀]; omega)
        dsimp only [φ]
        rw [ite_eq_left hur, ite_eq_right hvr]
        exact (hφLow_le hur).trans_lt hr₀_lt
    · have hvr : ¬ ((v : ℕ) + 1 < r) := by have : (u : ℕ) < (v : ℕ) := huv; omega
      dsimp only [φ]
      rw [ite_eq_right hur, ite_eq_right hvr]
      exact Fin.succ_lt_succ_iff.mpr huv
  let S' := ((rExcedancePlaces π) r).image φ
  have hx_not_S' : x.castSucc ∉ S' := by
    simp only [S', Finset.mem_image]
    rintro ⟨u, _, hu_eq⟩
    dsimp only [φ, φLow] at hu_eq
    split_ifs at hu_eq with hur hxu hgt
    · have hxk : x < (A.filter (u < ·)).min' hgt :=
        hxu.trans_lt (Finset.mem_filter.mp (Finset.min'_mem _ hgt)).2
      exact hxk.ne' (Fin.castSucc_inj.mp hu_eq)
    · exact hx_lt_r₀.ne' hu_eq
    · exact hxu (Fin.castSucc_inj.mp hu_eq ▸ le_rfl)
    · have hval := congrArg Fin.val hu_eq
      simp only [Fin.val_castSucc, Fin.val_succ] at hval
      omega
  have hE_eq : (rExcedancePlaces τ) r = insert x.castSucc S' := by
    have hcard : (insert x.castSucc S').card = ((rExcedancePlaces τ) r).card := by
      rw [Finset.card_insert_of_notMem hx_not_S',
        Finset.card_image_of_injOn fun u hu v hv h ↦ by
          rcases lt_trichotomy u v with hlt | rfl | hgt
          · exact absurd h (hφ_mono hu hv hlt).ne
          · rfl
          · exact absurd h.symm (hφ_mono hv hu hgt).ne,
        rExcedancePlaces_rAlphaAt, Finset.card_insert_of_notMem (by
          simp only [Finset.mem_map, Fin.coe_succAboveEmb]
          rintro ⟨k, _, hk⟩
          exact Fin.succAbove_ne r₀ k hk), Finset.card_map]
    refine (Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) hcard.ge).symm
    rcases Finset.mem_insert.mp hi with rfl | himg
    · rw [rExcedancePlaces_rAlphaAt]
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
        ⟨x, rLowExcedancePlaces_subset_rExcedancePlaces π r hx,
          Fin.succAbove_of_castSucc_lt r₀ x hx_lt_r₀⟩)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp himg
      rw [rExcedancePlaces_rAlphaAt]
      dsimp only [φ, φLow]
      split_ifs with hur hxu hgt
      · let k := (A.filter (u < ·)).min' hgt
        have hkA := (Finset.mem_filter.mp (Finset.min'_mem _ hgt)).1
        have hkr := ((mem_rLowExcedancePlaces_iff π r k).mp hkA).1
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨k, rLowExcedancePlaces_subset_rExcedancePlaces π r hkA,
            Fin.succAbove_of_castSucc_lt r₀ k (Fin.lt_def.mpr (by simp [r₀]; omega))⟩)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨u, hu, Fin.succAbove_of_castSucc_lt r₀ u (Fin.lt_def.mpr (by simp [r₀]; omega))⟩)
      · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨u, hu, Fin.succAbove_of_le_castSucc r₀ u
            (Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega))⟩)
  have hinv_S' : (S'.inversions τ).card = (((rExcedancePlaces π) r).inversions π).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ (φ p.1, φ p.2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      rw [Finset.mem_inversions] at hp ⊢
      refine ⟨Finset.mem_image.mpr ⟨a, hp.1, rfl⟩, Finset.mem_image.mpr ⟨b, hp.2.1, rfl⟩,
        hφ_mono hp.1 hp.2.1 hp.2.2.1, ?_⟩
      rw [hφ_val hp.1, hφ_val hp.2.1, rShift_lt_rShift_iff_of_mem π r hp.2.1 hp.1]
      exact hp.2.2.2
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ h
      rw [Finset.mem_inversions] at hp₁ hp₂
      simp only [Prod.mk.injEq] at h
      have ha : a₁ = a₂ := by
        rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
        · exact absurd h.1 (hφ_mono hp₁.1 hp₂.1 hlt).ne
        · rfl
        · exact absurd h.1.symm (hφ_mono hp₂.1 hp₁.1 hgt).ne
      have hb : b₁ = b₂ := by
        rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
        · exact absurd h.2 (hφ_mono hp₁.2.1 hp₂.2.1 hlt).ne
        · rfl
        · exact absurd h.2.symm (hφ_mono hp₂.2.1 hp₁.2.1 hgt).ne
      exact Prod.ext ha hb
    · rintro ⟨u, v⟩ huv
      rw [Finset.mem_inversions] at huv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp huv.1
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp huv.2.1
      refine ⟨(a, b), ?_, rfl⟩
      rw [Finset.mem_inversions]
      have hlt := huv.2.2.2
      rw [hφ_val ha, hφ_val hb, rShift_lt_rShift_iff_of_mem π r hb ha] at hlt
      have hab : a < b := by
        rcases lt_trichotomy a b with h1 | rfl | h2
        · exact h1
        · exact absurd huv.2.2.1 (lt_irrefl _)
        · exact absurd huv.2.2.1 (hφ_mono hb ha h2).asymm
      exact ⟨ha, hb, hab, hlt⟩
  have hinv_left : (S'.filter fun b ↦ b < x.castSucc ∧ τ x.castSucc < τ b).card =
      (A.filter (· < x)).card := by
    refine Finset.card_bij (fun b hb ↦ ⟨(b : ℕ), by
      have hbx_nat : (b : ℕ) < (x.castSucc : ℕ) := (Finset.mem_filter.mp hb).2.1
      simp only [Fin.val_castSucc] at hbx_nat
      omega⟩) ?_ ?_ ?_
    · intro b hb
      simp only [S', Finset.mem_filter, Finset.mem_image] at hb ⊢
      obtain ⟨⟨u, hu, rfl⟩, hbx, _⟩ := hb
      have hux : u < x := by
        by_contra hxu
        have hxu' : x ≤ u := not_lt.mp hxu
        dsimp only [φ, φLow] at hbx
        by_cases hur : (u : ℕ) + 1 < r
        · rw [ite_eq_left hur, ite_eq_left hxu'] at hbx
          by_cases hgt : (A.filter (u < ·)).Nonempty
          · rw [dite_eq_left hgt] at hbx
            have hxlt := hxu'.trans_lt (Finset.mem_filter.mp (Finset.min'_mem _ hgt)).2
            exact hxlt.not_gt (Fin.castSucc_lt_castSucc_iff.mp hbx)
          · rw [dite_eq_right hgt] at hbx
            exact (hx_lt_r₀.trans hbx).false
        · rw [ite_eq_right hur] at hbx
          have hval := Fin.lt_def.mp hbx
          simp only [Fin.val_succ, Fin.val_castSucc] at hval
          omega
      have hur : (u : ℕ) + 1 < r := by have : (u : ℕ) < (x : ℕ) := hux; omega
      have hφu : φ u = u.castSucc := by
        dsimp only [φ, φLow]
        rw [ite_eq_left hur, ite_eq_right hux.not_ge]
      have huA : u ∈ A := hE_low hu hur
      have heq_u : (⟨(φ u : ℕ), by
          have hbx_nat : (φ u : ℕ) < (x.castSucc : ℕ) := hbx
          simp only [Fin.val_castSucc] at hbx_nat
          omega⟩ : Fin m) = u := by
        ext
        simp [hφu]
      rw [heq_u]
      exact ⟨huA, hux⟩
    · intro b₁ _ b₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro u hu
      simp only [Finset.mem_filter] at hu
      have huE : u ∈ (rExcedancePlaces π) r := rLowExcedancePlaces_subset_rExcedancePlaces π r hu.1
      have hur : (u : ℕ) + 1 < r := ((mem_rLowExcedancePlaces_iff π r u).mp hu.1).1
      have hφu : φ u = u.castSucc := by
        dsimp only [φ, φLow]
        rw [ite_eq_left hur, ite_eq_right hu.2.not_ge]
      refine ⟨u.castSucc, ?_, rfl⟩
      simp only [S', Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨u, huE, hφu⟩, Fin.castSucc_lt_castSucc_iff.mpr hu.2, ?_⟩
      rw [← hφu, hφ_val huE, rAlphaAt_apply_castSucc_self]
      exact rMinExcl_lt_rShift_of_mem huE
  have hinv_right : (S'.filter fun b ↦ x.castSucc < b ∧ τ b < τ x.castSucc) = ∅ := by
    ext b
    simp only [S', Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨u, hu, rfl⟩ _ hlt
    rw [hφ_val hu, rAlphaAt_apply_castSucc_self] at hlt
    exact (rMinExcl_lt_rShift_of_mem hu).not_gt hlt
  rw [hE_eq, Finset.card_inversions_insert τ hx_not_S', hinv_S', hinv_left, hinv_right,
    Finset.card_empty, add_zero]

/-- Exact `rDenert` formula for `rAlphaAt`. -/
theorem rDenert_rAlphaAt (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) :
    (rDenert (rAlphaAt r hrm π x hx)) r =
      (rDenert π) r + (rExcedanceCount π) r + r +
        (((rLowExcedancePlaces π) r).filter (· < x)).card := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  set τ := rAlphaAt r hrm π x hx
  have hr1 : 1 ≤ r := by have := ((mem_rLowExcedancePlaces_iff π r x).mp hx).1; omega
  have hr₀_not : r₀ ∉ ((rExcedancePlaces π) r).map r₀.succAboveEmb := by
    simp only [Finset.mem_map, Fin.coe_succAboveEmb]
    rintro ⟨k, _, hk⟩
    exact Fin.succAbove_ne r₀ k hk
  have hsum : (∑ j ∈ (rExcedancePlaces τ) r, ((j : ℕ) + 1)) =
      r + (∑ k ∈ (rExcedancePlaces π) r, ((k : ℕ) + 1)) + (rExcedanceCount π) r := by
    rw [rExcedancePlaces_rAlphaAt, Finset.sum_insert hr₀_not, Finset.sum_map]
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
    have hr₀_val : (r₀ : ℕ) + 1 = r := by simp [r₀]; omega
    rw [hfilt, rExcedanceCount_def, hr₀_val]
    omega
  rw [rDenert_def, rDenert_def, hsum, card_inversions_exc_rAlphaAt, card_inversions_nexc_rAlphaAt]
  omega

/-- **Lemma `\ref{lemalpha}`, equation `\eqref{alphare2}`**:
$\mathrm{den}_r(\alpha_{r, m+1}(\pi, c)) = \mathrm{den}_r(\pi) + c$. -/
theorem rDenert_rAlphaMap {m r : ℕ} (hrm : r ≤ m) (π : Perm (Fin m)) (c : Fin (m + 1))
    (hc : (π, c) ∈ rAlphaDomain m r) :
    (rDenert (rAlphaMap hrm π c hc)) r = (rDenert π) r + (c : ℕ) := by
  obtain ⟨_, x, hx, hxc⟩ := (mem_rAlphaDomain_iff (π, c)).mp hc
  have hr1 : 1 ≤ r := by have := ((mem_rLowExcedancePlaces_iff π r x).mp hx).1; omega
  have hc_eq : (c : ℕ) = ((rDenLabel π) r x.castSucc : ℕ) :=
    congrArg Fin.val ((Equiv.symm_apply_eq ((rDenLabelEquiv π) r)).mp hxc)
  rw [rAlphaMap_eq_rAlphaAt hrm π c hc hx hxc, rDenert_rAlphaAt, hc_eq,
    rDenLabel_castSucc_of_mem_rLowExcedancePlaces π hr1 (by omega) hx]
  omega

/-- `rAlphaAt` maps into $\mathfrak{S}^*_{m+1, r}$. -/
theorem rAlphaAt_mem_rGrandeFixedComplStar (r : ℕ) (hrm : r ≤ m) (π : Perm (Fin m)) (x : Fin m)
    (hx : x ∈ (rLowExcedancePlaces π) r) :
    have hr1 : 1 ≤ r := by have := ((mem_rLowExcedancePlaces_iff π r x).mp hx).1; omega
    rAlphaAt r hrm π x hx ∈ rGrandeFixedComplStar (m + 1) r hr1 (by omega) := by
  intro hr1
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  set τ := rAlphaAt r hrm π x hx
  rw [mem_rGrandeFixedComplStar_iff, mem_rGrandeFixedCompl_iff]
  refine ⟨?_, rZero_mem_rExcedancePlaces_rAlphaAt r hrm π x hx⟩
  ext i
  simp only [mem_rGrandeFixedSet_iff, Finset.notMem_empty, iff_false]
  intro hgf
  rw [isRGrandeFixedAt_iff_not_mem_rExcedanceLetters] at hgf
  obtain ⟨hri, hcases⟩ := hgf
  have hr₀_le_i : r₀ ≤ i := Fin.le_iff_val_le_val.mpr (by simp [r₀]; omega)
  rcases eq_or_lt_of_le hr₀_le_i with rfl | hgt_r₀
  · have hr₀_exc := rZero_mem_rExcedancePlaces_rAlphaAt r hrm π x hx
    rw [mem_rExcedancePlaces_iff] at hr₀_exc
    rcases hcases with heq | ⟨_, hno⟩
    · exact hr₀_exc.1.ne heq.symm
    · have hmin_mem : (rMinExcl π) r ∈ (rExcedanceLetters τ) r := by
        rw [rExcedanceLetters_rAlphaAt]
        exact rMinExcl_mem_insert π r
      have hmin_ge : r₀ ≤ (rMinExcl π) r :=
        Fin.le_iff_val_le_val.mpr (by
          have hmin_add := le_rMinExcl_add_one (r := r) π (by omega)
          dsimp only [r₀]
          omega)
      have hmin_lt : (rMinExcl π) r < τ r₀ := by
        rw [rAlphaAt_apply_rZero]
        exact rMinExcl_lt_rShift_of_mem
          (rLowExcedancePlaces_subset_rExcedancePlaces π r (Finset.max'_mem _ ⟨x, hx⟩))
      exact hno ((rMinExcl π) r) hmin_mem ⟨hmin_ge, hmin_lt⟩
  · have hi_ne_zero : i ≠ 0 := by
      intro h0
      subst h0
      have hlt_nat : (r₀ : ℕ) < (0 : Fin (m + 1)) := hgt_r₀
      simp at hlt_nat
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi_ne_zero
    have hgt_nat : (r₀ : ℕ) < (k.succ : ℕ) := hgt_r₀
    dsimp only [r₀] at hgt_nat
    simp only [Fin.val_succ] at hgt_nat
    have hkr : r ≤ (k : ℕ) + 1 := by omega
    have hτk : τ k.succ = (rShift π) r k := rAlphaAt_apply_succ_of_le r hrm π x hx hkr
    rcases hcases with heq | ⟨hlt, hno⟩
    · rw [hτk] at heq
      by_cases hkE : k ∈ (rExcedancePlaces π) r
      · have hlt1 : (k : ℕ) < (π k : ℕ) := ((mem_rExcedancePlaces_iff π r k).mp hkE).1
        have hlt2 : ((π k).castSucc : ℕ) < ((rShift π) r k : ℕ) := castSucc_lt_rShift_of_mem hkE
        rw [heq] at hlt2
        simp only [Fin.val_succ, Fin.val_castSucc] at hlt2
        omega
      · rw [rShift_of_notMem hkE] at heq
        have hval_eq := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_succ] at hval_eq
        exact hkE ((mem_rExcedancePlaces_iff π r k).mpr ⟨Fin.lt_def.mpr (by omega), by omega⟩)
    · rw [hτk] at hlt hno
      have hkE : k ∈ (rExcedancePlaces π) r := (succ_lt_rShift_iff_mem_of_le π hkr).mp hlt
      have hπk_mem : (π k).castSucc ∈ (rExcedanceLetters τ) r := by
        rw [rExcedanceLetters_rAlphaAt]
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨π k, Finset.mem_image.mpr ⟨k, hkE, rfl⟩, rfl⟩)
      have hk_lt_πk : k.succ ≤ (π k).castSucc := by
        have hlt_k : (k : ℕ) < (π k : ℕ) := ((mem_rExcedancePlaces_iff π r k).mp hkE).1
        exact Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
      exact hno (π k).castSucc hπk_mem ⟨hk_lt_πk, castSucc_lt_rShift_of_mem hkE⟩

/-- **Lemma `\ref{lemalpha}`, codomain**: $\alpha_{r, m+1}(\pi, c) \in \mathfrak{S}^*_{m+1, r}$. -/
theorem rAlphaMap_mem_rGrandeFixedComplStar {m r : ℕ} (hrm : r ≤ m) (π : Perm (Fin m))
    (c : Fin (m + 1)) (hc : (π, c) ∈ rAlphaDomain m r) :
    have hr1 : 1 ≤ r := by
      obtain ⟨_, x, hx, _⟩ := (mem_rAlphaDomain_iff (π, c)).mp hc
      have := ((mem_rLowExcedancePlaces_iff π r x).mp hx).1; omega
    rAlphaMap hrm π c hc ∈ rGrandeFixedComplStar (m + 1) r hr1 (by omega) := by
  intro hr1
  obtain ⟨_, x, hx, hxc⟩ := (mem_rAlphaDomain_iff (π, c)).mp hc
  rw [rAlphaMap_eq_rAlphaAt hrm π c hc hx hxc]
  exact rAlphaAt_mem_rGrandeFixedComplStar r hrm π x hx

/-- Injectivity of `rAlphaAt` on `(π, x)`. -/
theorem rAlphaAt_injective {r : ℕ} (hrm : r ≤ m) {π₁ π₂ : Perm (Fin m)} {x₁ x₂ : Fin m}
    (hx₁ : x₁ ∈ (rLowExcedancePlaces π₁) r) (hx₂ : x₂ ∈ (rLowExcedancePlaces π₂) r)
    (h : rAlphaAt r hrm π₁ x₁ hx₁ = rAlphaAt r hrm π₂ x₂ hx₂) :
    π₁ = π₂ ∧ x₁ = x₂ := by
  set r₀ : Fin (m + 1) := ⟨r - 1, by omega⟩
  have hmin_eq : (rMinExcl π₁) r = (rMinExcl π₂) r := by
    have hExcl : (rExcedanceLetters (rAlphaAt r hrm π₁ x₁ hx₁)) r =
        (rExcedanceLetters (rAlphaAt r hrm π₂ x₂ hx₂)) r := by rw [h]
    rw [rExcedanceLetters_rAlphaAt, rExcedanceLetters_rAlphaAt] at hExcl
    refine le_antisymm ?_ ?_
    · have hmem : (rMinExcl π₂) r ∈
          insert (Fin.last m) (((rExcedanceLetters π₁) r).image Fin.castSuccEmb) := by
        rw [hExcl]; exact rMinExcl_mem_insert π₂ r
      rcases Finset.mem_insert.mp hmem with hlast | himg
      · rw [hlast]; exact Fin.le_last _
      · obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp himg
        rw [← hv_eq]; exact rMinExcl_le_of_mem hv
    · have hmem : (rMinExcl π₁) r ∈
          insert (Fin.last m) (((rExcedanceLetters π₂) r).image Fin.castSuccEmb) := by
        rw [← hExcl]; exact rMinExcl_mem_insert π₁ r
      rcases Finset.mem_insert.mp hmem with hlast | himg
      · rw [hlast]; exact Fin.le_last _
      · obtain ⟨v, hv, hv_eq⟩ := Finset.mem_image.mp himg
        rw [← hv_eq]; exact rMinExcl_le_of_mem hv
  have hx_eq : x₁ = x₂ := by
    have heval : rAlphaAt r hrm π₁ x₁ hx₁ x₁.castSucc = rAlphaAt r hrm π₁ x₁ hx₁ x₂.castSucc := by
      rw [rAlphaAt_apply_castSucc_self, h, rAlphaAt_apply_castSucc_self, hmin_eq]
    exact Fin.castSucc_inj.mp ((rAlphaAt r hrm π₁ x₁ hx₁).injective heval)
  subst hx_eq
  have hLowA : (rLowExcedancePlaces π₁) r = (rLowExcedancePlaces π₂) r := by
    have hExc : (rExcedancePlaces (rAlphaAt r hrm π₁ x₁ hx₁)) r =
        (rExcedancePlaces (rAlphaAt r hrm π₂ x₁ hx₂)) r := by rw [h]
    rw [rExcedancePlaces_rAlphaAt, rExcedancePlaces_rAlphaAt] at hExc
    ext k
    have hk_iff (π : Perm (Fin m)) :
        k ∈ (rLowExcedancePlaces π) r ↔
          (k : ℕ) + 1 < r ∧
            k.castSucc ∈ insert r₀ (((rExcedancePlaces π) r).map r₀.succAboveEmb) := by
      simp only [Finset.mem_insert, Finset.mem_map, Fin.coe_succAboveEmb,
        mem_rLowExcedancePlaces_iff, mem_rExcedancePlaces_iff]
      constructor
      · rintro ⟨hkr, hπk⟩
        have hk_lt : k.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
        exact ⟨hkr, Or.inr ⟨k, ⟨Fin.lt_def.mpr (by omega), hπk⟩,
          Fin.succAbove_of_castSucc_lt r₀ k hk_lt⟩⟩
      · rintro ⟨hkr, heq | ⟨j, ⟨_, hπj⟩, hj_eq⟩⟩
        · have hval := congrArg Fin.val heq
          simp [r₀] at hval; omega
        · have hk_lt : k.castSucc < r₀ := Fin.lt_def.mpr (by simp [r₀]; omega)
          rw [← Fin.succAbove_of_castSucc_lt r₀ k hk_lt] at hj_eq
          obtain rfl := Fin.succAbove_right_injective hj_eq
          exact ⟨hkr, hπj⟩
    rw [hk_iff π₁, hk_iff π₂, hExc]
  have hExcl : (rExcedanceLetters π₁) r = (rExcedanceLetters π₂) r := by
    have hExcl_at : (rExcedanceLetters (rAlphaAt r hrm π₁ x₁ hx₁)) r =
        (rExcedanceLetters (rAlphaAt r hrm π₂ x₁ hx₂)) r := by rw [h]
    rw [rExcedanceLetters_rAlphaAt, rExcedanceLetters_rAlphaAt] at hExcl_at
    ext v
    have hv (π : Perm (Fin m)) :
        v.castSucc ∈ insert (Fin.last m) (((rExcedanceLetters π) r).image Fin.castSuccEmb) ↔
          v ∈ (rExcedanceLetters π) r := by simp [Fin.castSucc_ne_last]
    rw [← hv π₁, ← hv π₂, hExcl_at]
  have hShift : ∀ k : Fin m, (rShift π₁) r k = (rShift π₂) r k := by
    intro k
    set A := (rLowExcedancePlaces π₂) r
    by_cases hkA : k ∈ A ∧ x₁ ≤ k
    · have hkA₁ : k ∈ (rLowExcedancePlaces π₁) r := hLowA.symm ▸ hkA.1
      by_cases hgt : (A.filter (k < ·)).Nonempty
      · let j := (A.filter (k < ·)).min' hgt
        have hj_mem := Finset.mem_filter.mp (Finset.min'_mem _ hgt)
        have hxj : x₁ < j := hkA.2.trans_lt hj_mem.2
        have hjA₁ : j ∈ (rLowExcedancePlaces π₁) r := hLowA.symm ▸ hj_mem.1
        have heval : rAlphaAt r hrm π₁ x₁ hx₁ (r₀.succAbove j) =
            rAlphaAt r hrm π₂ x₁ hx₂ (r₀.succAbove j) := by rw [h]
        rw [rAlphaAt_apply_succAbove, rAlphaAt_apply_succAbove,
          rAlphaPreShift_of_mem_of_lt r π₁ hx₁ hjA₁ hxj,
          rAlphaPreShift_of_mem_of_lt r π₂ hx₂ hj_mem.1 hxj] at heval
        have hmax₂ : (A.filter (· < j)).max' ⟨x₁, Finset.mem_filter.mpr ⟨hx₂, hxj⟩⟩ = k :=
          max'_filter_lt_min'_filter_gt hkA.1 hgt ⟨x₁, Finset.mem_filter.mpr ⟨hx₂, hxj⟩⟩
        have hmax₁ : (((rLowExcedancePlaces π₁) r).filter (· < j)).max'
            ⟨x₁, Finset.mem_filter.mpr ⟨hx₁, hxj⟩⟩ = k := by simp_rw [hLowA]; exact hmax₂
        rwa [hmax₁, hmax₂] at heval
      · have hk_max₂ : A.max' ⟨x₁, hx₂⟩ = k := by
          refine le_antisymm (Finset.max'_le A ⟨x₁, hx₂⟩ _ fun z hz ↦ ?_) (Finset.le_max' A k hkA.1)
          by_contra hnot
          exact hgt ⟨z, Finset.mem_filter.mpr ⟨hz, not_le.mp hnot⟩⟩
        have hk_max₁ : ((rLowExcedancePlaces π₁) r).max' ⟨x₁, hx₁⟩ = k := by
          simp_rw [hLowA]; exact hk_max₂
        have heval : rAlphaAt r hrm π₁ x₁ hx₁ r₀ = rAlphaAt r hrm π₂ x₁ hx₂ r₀ := by rw [h]
        rwa [rAlphaAt_apply_rZero, rAlphaAt_apply_rZero, hk_max₁, hk_max₂] at heval
    · have hk_ne : k ≠ x₁ := fun heq ↦ hkA ⟨heq ▸ hx₂, heq.symm.le⟩
      have hnot₂ : ¬ (k ∈ (rLowExcedancePlaces π₂) r ∧ x₁ < k) := fun h ↦ hkA ⟨h.1, h.2.le⟩
      have hnot₁ : ¬ (k ∈ (rLowExcedancePlaces π₁) r ∧ x₁ < k) := by rw [hLowA]; exact hnot₂
      have heval : rAlphaAt r hrm π₁ x₁ hx₁ (r₀.succAbove k) =
          rAlphaAt r hrm π₂ x₁ hx₂ (r₀.succAbove k) := by rw [h]
      rwa [rAlphaAt_apply_succAbove, rAlphaAt_apply_succAbove,
        rAlphaPreShift_of_not r π₁ hx₁ hk_ne hnot₁,
        rAlphaPreShift_of_not r π₂ hx₂ hk_ne hnot₂] at heval
  refine ⟨Equiv.ext fun k ↦ ?_, rfl⟩
  have hk := hShift k
  rw [rShift_def, rShift_def, hExcl] at hk
  exact rShiftVal_injective ((rExcedanceLetters π₂) r) hk

/-- **Lemma `\ref{lemalpha}`, injectivity**: $\alpha_{r, m+1}$ is injective on
$\mathcal{X}_{m+1, r}$. -/
theorem rAlphaMap_injective {m r : ℕ} (hrm : r ≤ m) {π₁ π₂ : Perm (Fin m)}
    {c₁ c₂ : Fin (m + 1)} (hc₁ : (π₁, c₁) ∈ rAlphaDomain m r)
    (hc₂ : (π₂, c₂) ∈ rAlphaDomain m r)
    (h : rAlphaMap hrm π₁ c₁ hc₁ = rAlphaMap hrm π₂ c₂ hc₂) :
    π₁ = π₂ ∧ c₁ = c₂ := by
  obtain ⟨_, x₁, hx₁, hxc₁⟩ := (mem_rAlphaDomain_iff (π₁, c₁)).mp hc₁
  obtain ⟨_, x₂, hx₂, hxc₂⟩ := (mem_rAlphaDomain_iff (π₂, c₂)).mp hc₂
  rw [rAlphaMap_eq_rAlphaAt hrm π₁ c₁ hc₁ hx₁ hxc₁,
    rAlphaMap_eq_rAlphaAt hrm π₂ c₂ hc₂ hx₂ hxc₂] at h
  obtain ⟨rfl, rfl⟩ := rAlphaAt_injective hrm hx₁ hx₂ h
  exact ⟨rfl, ((rDenLabelEquiv π₁) r).symm.injective (hxc₁.trans hxc₂.symm)⟩

end LemmaAlpha

section Witnesses

/-- Verification of the paper's running example $\pi = 836295417 \in \mathfrak{S}_9$, $r = 5$,
$c = 6$: $\mathcal{A}(\pi) = \{0, 2\}$ (1-indexed $\{1, 3\}$) and
$\alpha_{5,10}(\pi, 6) = 63928(10)5417$. -/
theorem fin9_alpha_running_example :
    let π : Perm (Fin 9) := (PatternPerm.ofList [8, 3, 6, 2, 9, 5, 4, 1, 7]
      (by decide) (by decide) (by decide)).perm
    let τ : Perm (Fin 10) := (PatternPerm.ofList [6, 3, 9, 2, 8, 10, 5, 4, 1, 7]
      (by decide) (by decide) (by decide)).perm
    (rLowExcedancePlaces π) 5 = {0, 2} ∧
      ∃ hc : (π, (6 : Fin 10)) ∈ rAlphaDomain 9 5,
        rAlphaMap (by omega) π 6 hc = τ := by
  intro π τ
  have hxc : ((rDenLabelEquiv π) 5).symm 6 = (0 : Fin 9).castSucc :=
    ((rDenLabelEquiv π) 5).symm_apply_eq.mpr (by decide)
  have hc : (π, (6 : Fin 10)) ∈ rAlphaDomain 9 5 :=
    (mem_rAlphaDomain_iff (π, 6)).mpr ⟨by decide, 0, by decide, hxc⟩
  refine ⟨by decide, hc, ?_⟩
  rw [rAlphaMap_eq_rAlphaAt (by omega) π 6 hc (by decide) hxc]
  ext i
  rw [rAlphaAt_apply]
  fin_cases i <;> decide

end Witnesses

end Papers.arxiv_2408_04185
