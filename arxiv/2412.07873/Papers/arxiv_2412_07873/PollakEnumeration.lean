module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Butler, Kimberly Hadaway,
   Victoria Lenius, Preston Martens, and Marshall Moats, "Lucky cars and lucky spots in parking
   functions", arXiv:2412.07873 (v1), https://arxiv.org/abs/2412.07873. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2412_07873.CircularParking

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Generalized Pollak Enumeration for Lucky and Unlucky Cars

Formalization of the generalized Pollak theorem for prescribed disjoint sets `L` of lucky cars
and `U` of unlucky cars from Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens,
and Marshall Moats, *Lucky cars and lucky spots in parking functions*
(`lucky.tex`, `arXiv:2412.07873v1`, Section 2).

## Main declarations

- `Papers.arxiv_2412_07873.pollakSubsetPF`: finset of parking functions with `L` lucky and `U`
  unlucky.
- `Papers.arxiv_2412_07873.pollakSubsetPF_def`,
  `Papers.arxiv_2412_07873.mem_pollakSubsetPF`,
  `Papers.arxiv_2412_07873.pollakSubsetPF_empty_empty`: definitional and membership API.
- `Papers.arxiv_2412_07873.mul_card_pollakSubsetPF`: multiplicative form of the generalized
  Pollak count.
- `Papers.arxiv_2412_07873.card_pollakSubsetPF_rat`,
  `Papers.arxiv_2412_07873.card_pollakSubsetPF_of_lt`: rational and natural-number closed forms.

## Source correspondence

Anchored to `lucky.tex` (`arXiv:2412.07873v1`, Section 2, lines 69–89):
- Theorem 2.1 (lines 72–89): `pollakSubsetPF`, `mul_card_pollakSubsetPF`,
  `card_pollakSubsetPF_rat`, `card_pollakSubsetPF_of_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07873

open Combinatorics

/-! ### Generalized Pollak enumeration -/

section Pollak

/-- The finset of parking functions of length `n` in which every car in `L` is lucky and every
car in `U` is unlucky. -/
@[nolint defsWithUnderscore]
def pollakSubsetPF (n : ℕ) (L U : Finset (Fin n)) : Finset (Fin n → Fin n) :=
  (parkingFunctions n).filter fun x ↦ (∀ i ∈ L, IsLuckyCar x i) ∧ (∀ i ∈ U, ¬ IsLuckyCar x i)

/-- Definitional unfolding of `Papers.arxiv_2412_07873.pollakSubsetPF`. -/
theorem pollakSubsetPF_def (n : ℕ) (L U : Finset (Fin n)) :
    pollakSubsetPF n L U =
      (parkingFunctions n).filter fun x ↦
        (∀ i ∈ L, IsLuckyCar x i) ∧ (∀ i ∈ U, ¬ IsLuckyCar x i) := by
  rw [pollakSubsetPF]

/-- Membership characterization for `Papers.arxiv_2412_07873.pollakSubsetPF`. -/
@[simp, grind =]
theorem mem_pollakSubsetPF {n : ℕ} {L U : Finset (Fin n)} {x : Fin n → Fin n} :
    x ∈ pollakSubsetPF n L U ↔
      x ∈ parkingFunctions n ∧ (∀ i ∈ L, IsLuckyCar x i) ∧ (∀ i ∈ U, ¬ IsLuckyCar x i) := by
  simp [pollakSubsetPF_def]

/-- When `L` and `U` are both empty, `pollakSubsetPF n ∅ ∅` equals `parkingFunctions n`. -/
@[simp]
theorem pollakSubsetPF_empty_empty (n : ℕ) :
    pollakSubsetPF n ∅ ∅ = parkingFunctions n := by
  ext x
  simp

private theorem circPrefixOccupied_congr {n : ℕ} {y₁ y₂ : Fin n → ZMod (n + 1)} (m : ℕ)
    (h : ∀ r : Fin n, r.1 < m → y₁ r = y₂ r) :
    ∀ k ≤ m, circPrefixOccupied y₁ k = circPrefixOccupied y₂ k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    by_cases hkn : k < n
    · have hy : y₁ ⟨k, hkn⟩ = y₂ ⟨k, hkn⟩ := h ⟨k, hkn⟩ hk
      rw [circPrefixOccupied_succ (le_rfl : n ≤ n) y₁ hkn,
        circPrefixOccupied_succ (le_rfl : n ≤ n) y₂ hkn, ih']
      congr 1
      have hc1 := circParkedSpot_eq_iff (le_rfl : n ≤ n) y₁ ⟨k, hkn⟩
        (circParkedSpot y₁ ⟨k, hkn⟩ - y₁ ⟨k, hkn⟩)
      have hc2 := circParkedSpot_eq_iff (le_rfl : n ≤ n) y₂ ⟨k, hkn⟩
        (circParkedSpot y₁ ⟨k, hkn⟩ - y₁ ⟨k, hkn⟩)
      have heq1 : y₁ ⟨k, hkn⟩ + (circParkedSpot y₁ ⟨k, hkn⟩ - y₁ ⟨k, hkn⟩) =
          circParkedSpot y₁ ⟨k, hkn⟩ := by ring
      have heq2 : y₂ ⟨k, hkn⟩ + (circParkedSpot y₁ ⟨k, hkn⟩ - y₁ ⟨k, hkn⟩) =
          circParkedSpot y₁ ⟨k, hkn⟩ := by rw [← hy]; ring
      have hspec := hc1.mp heq1.symm
      have hspec2 : circParkedSpot y₂ ⟨k, hkn⟩ = circParkedSpot y₁ ⟨k, hkn⟩ := by
        refine (hc2.mpr ?_).trans heq2
        refine ⟨?_, fun d' hd' ↦ ?_⟩
        · change y₂ ⟨k, hkn⟩ + (circParkedSpot y₁ ⟨k, hkn⟩ - y₁ ⟨k, hkn⟩) ∉
            circPrefixOccupied y₂ k
          rw [heq2, ← ih', ← heq1]
          exact hspec.1
        · change y₂ ⟨k, hkn⟩ + d' ∈ circPrefixOccupied y₂ k
          rw [← ih', ← hy]
          exact hspec.2 d' hd'
      exact hspec2.symm
    · have hc1 : circPrefixOccupied y₁ (k + 1) = circPrefixOccupied y₁ k := by
        ext z
        simp only [mem_circPrefixOccupied_iff (le_rfl : n ≤ n)]
        refine exists_congr fun r ↦ and_congr_left fun _ ↦ ?_
        have hr := r.isLt; omega
      have hc2 : circPrefixOccupied y₂ (k + 1) = circPrefixOccupied y₂ k := by
        ext z
        simp only [mem_circPrefixOccupied_iff (le_rfl : n ≤ n)]
        refine exists_congr fun r ↦ and_congr_left fun _ ↦ ?_
        have hr := r.isLt; omega
      rw [hc1, hc2, ih']

private theorem card_circPollak_prefix {n : ℕ} {L U : Finset (Fin n)} (hLU : Disjoint L U)
    (m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun y : Fin n → ZMod (n + 1) ↦
      (∀ i ∈ L, i.1 < m → IsCircLucky y i) ∧
      (∀ i ∈ U, i.1 < m → ¬ IsCircLucky y i) ∧
      (∀ i : Fin n, m ≤ i.1 → y i = 0)).card =
      ∏ k ∈ Finset.range m,
        if hk : k < n then
          if (⟨k, hk⟩ : Fin n) ∈ L then n + 1 - k
          else if (⟨k, hk⟩ : Fin n) ∈ U then k
          else n + 1
        else 1 := by
  classical
  induction m with
  | zero =>
    have hsing : (Finset.univ.filter fun y : Fin n → ZMod (n + 1) ↦
        (∀ i ∈ L, i.1 < 0 → IsCircLucky y i) ∧
        (∀ i ∈ U, i.1 < 0 → ¬ IsCircLucky y i) ∧
        (∀ i : Fin n, 0 ≤ i.1 → y i = 0)) = {0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, Nat.not_lt_zero, IsEmpty.forall_iff,
        implies_true, Nat.zero_le, forall_true_left, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ funext h, fun h i ↦ by rw [h]; rfl⟩
    rw [hsing, Finset.card_singleton, Finset.prod_range_zero]
  | succ m ih =>
    have hm_lt : m < n := hm
    have ih' := ih hm_lt.le
    let i₀ : Fin n := ⟨m, hm_lt⟩
    let Pm := Finset.univ.filter fun y : Fin n → ZMod (n + 1) ↦
      (∀ i ∈ L, i.1 < m → IsCircLucky y i) ∧
      (∀ i ∈ U, i.1 < m → ¬ IsCircLucky y i) ∧
      (∀ i : Fin n, m ≤ i.1 → y i = 0)
    let Psucc := Finset.univ.filter fun y : Fin n → ZMod (n + 1) ↦
      (∀ i ∈ L, i.1 < m + 1 → IsCircLucky y i) ∧
      (∀ i ∈ U, i.1 < m + 1 → ¬ IsCircLucky y i) ∧
      (∀ i : Fin n, m + 1 ≤ i.1 → y i = 0)
    let π : (Fin n → ZMod (n + 1)) → (Fin n → ZMod (n + 1)) := fun y ↦ Function.update y i₀ 0
    have hmaps : ∀ y ∈ Psucc, π y ∈ Pm := by
      intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hyL, hyU, hy0⟩
      have hcongr_k : ∀ r : Fin n, r.1 < m → (IsCircLucky (π y) r ↔ IsCircLucky y r) := by
        intro r hr
        have hpre := circPrefixOccupied_congr m (fun q hq ↦ by
          have hne : q ≠ i₀ := fun heq ↦ by subst heq; exact Nat.lt_irrefl m hq
          exact Function.update_of_ne hne 0 y) r.1 hr.le
        have hne : r ≠ i₀ := fun heq ↦ by subst heq; exact Nat.lt_irrefl m hr
        rw [isCircLucky_iff_notMem_circPrefixOccupied (le_rfl : n ≤ n),
          isCircLucky_iff_notMem_circPrefixOccupied (le_rfl : n ≤ n)]
        change Function.update y i₀ 0 r ∉ circPrefixOccupied (π y) r.1 ↔ _
        rw [hpre, Function.update_of_ne hne]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hrL hrm ↦ ?_,
        fun r hrU hrm ↦ ?_, fun r hmr ↦ ?_⟩
      · exact (hcongr_k r hrm).mpr (hyL r hrL (Nat.lt_succ_of_lt hrm))
      · exact (hcongr_k r hrm).not.mpr (hyU r hrU (Nat.lt_succ_of_lt hrm))
      · by_cases hr0 : r = i₀
        · subst hr0; simp [π]
        · simp only [π, Function.update_of_ne hr0]
          exact hy0 r (by
            have hne' : r.1 ≠ m := fun h ↦ hr0 (Fin.ext h)
            omega)
    let fac : ℕ :=
      if i₀ ∈ L then n + 1 - m else if i₀ ∈ U then m else n + 1
    have hfib_card : ∀ y₀ ∈ Pm, (Psucc.filter fun y ↦ π y = y₀).card = fac := by
      intro y₀ hy₀
      rcases (Finset.mem_filter.mp hy₀).2 with ⟨hy₀L, hy₀U, hy₀0⟩
      let C : Finset (ZMod (n + 1)) :=
        Finset.univ.filter fun c ↦
          (i₀ ∈ L → c ∉ circPrefixOccupied y₀ m) ∧ (i₀ ∈ U → c ∈ circPrefixOccupied y₀ m)
      have hCcard : C.card = fac := by
        by_cases hL : i₀ ∈ L
        · have hnotU : i₀ ∉ U := Finset.disjoint_left.mp hLU hL
          have hCeq : C = Finset.univ \ circPrefixOccupied y₀ m := by
            ext c
            simp [C, hL, hnotU]
          rw [hCeq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            ZMod.card, card_circPrefixOccupied (le_rfl : n ≤ n) y₀ i₀]
          simp [fac, hL, i₀]
        · by_cases hU : i₀ ∈ U
          · have hCeq : C = circPrefixOccupied y₀ m := by
              ext c
              simp [C, hL, hU]
            rw [hCeq, card_circPrefixOccupied (le_rfl : n ≤ n) y₀ i₀]
            simp [fac, hL, hU, i₀]
          · have hCeq : C = Finset.univ := by
              ext c
              simp [C, hL, hU]
            rw [hCeq, Finset.card_univ, ZMod.card]
            simp [fac, hL, hU]
      rw [← hCcard]
      refine (Finset.card_bij (fun c _ ↦ Function.update y₀ i₀ c)
        (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_) (fun y hy ↦ ?_)).symm
      · have hc' := (Finset.mem_filter.mp hc).2
        have hcongr_k : ∀ r : Fin n, r.1 < m →
            (IsCircLucky (Function.update y₀ i₀ c) r ↔ IsCircLucky y₀ r) := by
          intro r hr
          have hpre := circPrefixOccupied_congr m (fun q hq ↦ by
            have hne : q ≠ i₀ := fun heq ↦ by subst heq; exact Nat.lt_irrefl m hq
            exact Function.update_of_ne hne c y₀) r.1 hr.le
          have hne : r ≠ i₀ := fun heq ↦ by subst heq; exact Nat.lt_irrefl m hr
          rw [isCircLucky_iff_notMem_circPrefixOccupied (le_rfl : n ≤ n),
            isCircLucky_iff_notMem_circPrefixOccupied (le_rfl : n ≤ n), hpre,
            Function.update_of_ne hne]
        have hprem : circPrefixOccupied (Function.update y₀ i₀ c) m =
            circPrefixOccupied y₀ m :=
          circPrefixOccupied_congr m (fun r hr ↦ by
            have hne : r ≠ i₀ := fun heq ↦ by subst heq; exact Nat.lt_irrefl m hr
            exact Function.update_of_ne hne c y₀) m le_rfl
        have hpi : π (Function.update y₀ i₀ c) = y₀ := by
          funext r
          by_cases hr : r = i₀
          · subst hr; simp [π, hy₀0 i₀ le_rfl]
          · simp [π, Function.update_of_ne hr]
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, hpi⟩
        · intro r hrL hrm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hrm with hlt | heq
          · exact (hcongr_k r hlt).mpr (hy₀L r hrL hlt)
          · have hreq : r = i₀ := Fin.ext heq
            subst hreq
            rw [isCircLucky_iff_notMem_circPrefixOccupied (le_rfl : n ≤ n)]
            change Function.update y₀ i₀ c i₀ ∉ circPrefixOccupied (Function.update y₀ i₀ c) m
            rw [Function.update_self, hprem]
            exact hc'.1 hrL
        · intro r hrU hrm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hrm with hlt | heq
          · exact (hcongr_k r hlt).not.mpr (hy₀U r hrU hlt)
          · have hreq : r = i₀ := Fin.ext heq
            subst hreq
            rw [isCircLucky_iff_notMem_circPrefixOccupied (le_rfl : n ≤ n)]
            change ¬ Function.update y₀ i₀ c i₀ ∉ circPrefixOccupied (Function.update y₀ i₀ c) m
            rw [Function.update_self, hprem, not_not]
            exact hc'.2 hrU
        · intro r hmr
          have hne : r ≠ i₀ := fun h ↦ by subst h; change m + 1 ≤ m at hmr; omega
          rw [Function.update_of_ne hne]
          exact hy₀0 r (by omega)
      · have h' := congrFun h i₀
        simpa using h'
      · obtain ⟨hyP, hpi⟩ := Finset.mem_filter.mp hy
        rcases (Finset.mem_filter.mp hyP).2 with ⟨hyL, hyU, _⟩
        have hy_eq : Function.update y₀ i₀ (y i₀) = y := by
          funext r
          by_cases hr : r = i₀
          · subst hr; simp
          · have h' := congrFun hpi r
            simp only [π, Function.update_of_ne hr] at h'
            rw [Function.update_of_ne hr, h']
        have hprem : circPrefixOccupied y₀ m = circPrefixOccupied y m :=
          circPrefixOccupied_congr m (fun r hr ↦ by
            have hne : r ≠ i₀ := fun h ↦ by subst h; exact Nat.lt_irrefl m hr
            have h' := congrFun hpi r
            simpa [π, Function.update_of_ne hne] using h'.symm) m le_rfl
        refine ⟨y i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hy_eq⟩
        · intro hi₀L
          have hl := hyL i₀ hi₀L (Nat.lt_succ_self m)
          rw [isCircLucky_iff_notMem_circPrefixOccupied (le_rfl : n ≤ n)] at hl
          simpa [hprem] using hl
        · intro hi₀U
          have hu := hyU i₀ hi₀U (Nat.lt_succ_self m)
          rw [isCircLucky_iff_notMem_circPrefixOccupied (le_rfl : n ≤ n)] at hu
          simpa [hprem] using hu
    have hsum := Finset.card_eq_sum_card_fiberwise (f := π) (s := Psucc) (t := Pm) hmaps
    have hcard_eq : Psucc.card = Pm.card * fac := by
      rw [hsum, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul]
    rw [show (Finset.univ.filter fun y : Fin n → ZMod (n + 1) ↦ _) = Psucc from rfl,
      hcard_eq, ih', Finset.prod_range_succ, mul_comm _ fac]
    have hfac : fac =
        (if hk : m < n then
          if (⟨m, hk⟩ : Fin n) ∈ L then n + 1 - m
          else if (⟨m, hk⟩ : Fin n) ∈ U then m
          else n + 1
        else 1) := by
      simp [fac, hm_lt, i₀]
    rw [hfac, mul_comm]

private theorem card_circPollakSet {n : ℕ} {L U : Finset (Fin n)} (hLU : Disjoint L U) :
    (Finset.univ.filter fun y : Fin n → ZMod (n + 1) ↦
      (∀ i ∈ L, IsCircLucky y i) ∧ (∀ i ∈ U, ¬ IsCircLucky y i)).card =
      (∏ i ∈ L, (n + 1 - i.1)) * (∏ i ∈ U, i.1) * (n + 1) ^ (n - L.card - U.card) := by
  have hpre := card_circPollak_prefix hLU n le_rfl
  have hset : (Finset.univ.filter fun y : Fin n → ZMod (n + 1) ↦
      (∀ i ∈ L, i.1 < n → IsCircLucky y i) ∧
      (∀ i ∈ U, i.1 < n → ¬ IsCircLucky y i) ∧
      (∀ i : Fin n, n ≤ i.1 → y i = 0)) =
      Finset.univ.filter fun y : Fin n → ZMod (n + 1) ↦
        (∀ i ∈ L, IsCircLucky y i) ∧ (∀ i ∈ U, ¬ IsCircLucky y i) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hL, hU, _⟩
      exact ⟨fun i hi ↦ hL i hi i.isLt, fun i hi ↦ hU i hi i.isLt⟩
    · rintro ⟨hL, hU⟩
      exact ⟨fun i hi _ ↦ hL i hi, fun i hi _ ↦ hU i hi, fun i hi ↦ absurd i.isLt (not_lt_of_ge hi)⟩
  rw [hset] at hpre
  rw [hpre]
  have hprod_fin :
      (∏ k ∈ Finset.range n,
        if hk : k < n then
          if (⟨k, hk⟩ : Fin n) ∈ L then n + 1 - k
          else if (⟨k, hk⟩ : Fin n) ∈ U then k
          else n + 1
        else 1) =
      ∏ i : Fin n, if i ∈ L then n + 1 - i.1 else if i ∈ U then i.1 else n + 1 := by
    refine (Finset.prod_bij (fun (i : Fin n) _ ↦ i.1)
      (fun i _ ↦ Finset.mem_range.mpr i.isLt)
      (fun i₁ _ i₂ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by simp [i.isLt])).symm
  rw [hprod_fin]
  have hpart : (Finset.univ : Finset (Fin n)) = L ∪ (U ∪ (Finset.univ \ (L ∪ U))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_iff]
    tauto
  have hdisj1 : Disjoint L (U ∪ (Finset.univ \ (L ∪ U))) :=
    Finset.disjoint_union_right.mpr ⟨hLU, Finset.disjoint_left.mpr fun i hiL hiR ↦
      (Finset.mem_sdiff.mp hiR).2 (Finset.mem_union_left U hiL)⟩
  have hdisj2 : Disjoint U (Finset.univ \ (L ∪ U)) :=
    Finset.disjoint_left.mpr fun i hiU hiR ↦
      (Finset.mem_sdiff.mp hiR).2 (Finset.mem_union_right L hiU)
  conv_lhs => rw [hpart]
  rw [Finset.prod_union hdisj1, Finset.prod_union hdisj2]
  have hL : ∏ i ∈ L, (if i ∈ L then n + 1 - i.1 else if i ∈ U then i.1 else n + 1) =
      ∏ i ∈ L, (n + 1 - i.1) := Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  have hU : ∏ i ∈ U, (if i ∈ L then n + 1 - i.1 else if i ∈ U then i.1 else n + 1) =
      ∏ i ∈ U, i.1 := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hnotL : i ∉ L := Finset.disjoint_right.mp hLU hi
    simp [hnotL, hi]
  have hR :
      ∏ i ∈ Finset.univ \ (L ∪ U),
        (if i ∈ L then n + 1 - i.1 else if i ∈ U then i.1 else n + 1) =
      (n + 1) ^ (n - L.card - U.card) := by
    have hconst : ∀ i ∈ Finset.univ \ (L ∪ U),
        (if i ∈ L then n + 1 - i.1 else if i ∈ U then i.1 else n + 1) = n + 1 := by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, not_or, true_and] at hi
      simp [hi.1, hi.2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hLU, Nat.sub_sub]
  rw [hL, hU, hR, mul_assoc]

/-- Multiplicative form of the generalized Pollak enumeration for disjoint `L, U : Finset (Fin n)`:
`(n + 1) * (pollakSubsetPF n L U).card` equals
`(∏ i ∈ L, (n + 1 - i.1)) * (∏ i ∈ U, i.1) * (n + 1) ^ (n - L.card - U.card)`. -/
theorem mul_card_pollakSubsetPF {n : ℕ} {L U : Finset (Fin n)} (hLU : Disjoint L U) :
    (n + 1) * (pollakSubsetPF n L U).card =
      (∏ i ∈ L, (n + 1 - i.1)) * (∏ i ∈ U, i.1) * (n + 1) ^ (n - L.card - U.card) := by
  rw [← card_circPollakSet hLU]
  have hprod : ((pollakSubsetPF n L U) ×ˢ (Finset.univ : Finset (ZMod (n + 1)))).card =
      (n + 1) * (pollakSubsetPF n L U).card := by
    rw [Finset.card_product, Finset.card_univ, ZMod.card, mul_comm]
  rw [← hprod]
  refine Finset.card_bij
    (fun (xc : (Fin n → Fin n) × ZMod (n + 1)) _ i ↦ embedZModPartial xc.1 i + xc.2)
    (fun xc hxc ↦ ?_) (fun xc₁ hxc₁ xc₂ hxc₂ h ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨hx, _⟩ := Finset.mem_product.mp hxc
    obtain ⟨hxpf, hxL, hxU⟩ := mem_pollakSubsetPF.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [isCircLucky_add_const, isCircLucky_embedZModPartial_iff hxpf i]
      exact hxL i hi
    · rw [isCircLucky_add_const, isCircLucky_embedZModPartial_iff hxpf i]
      exact hxU i hi
  · have hx₁ : xc₁.1 ∈ parkingFunctions n :=
      (mem_pollakSubsetPF.mp (Finset.mem_product.mp hxc₁).1).1
    have hx₂ : xc₂.1 ∈ parkingFunctions n :=
      (mem_pollakSubsetPF.mp (Finset.mem_product.mp hxc₂).1).1
    have hp₁ : xc₁.1 ∈ partialParkingFunctions n n := (partialParkingFunctions_self n).symm ▸ hx₁
    have hp₂ : xc₂.1 ∈ partialParkingFunctions n n := (partialParkingFunctions_self n).symm ▸ hx₂
    let y : Fin n → ZMod (n + 1) := fun i ↦ embedZModPartial xc₁.1 i + xc₁.2
    have hshift₁ : (n : ZMod (n + 1)) ∉ circOccupied (fun i ↦ y i + (-xc₁.2)) := by
      have hrew : (fun i ↦ y i + (-xc₁.2)) = embedZModPartial xc₁.1 := by funext i; simp [y]
      rw [hrew]
      exact (exists_mem_partialParkingFunctions_iff_notMem_circOccupied (le_rfl : n ≤ n)
        (embedZModPartial xc₁.1)).mp ⟨xc₁.1, hp₁, rfl⟩
    have hshift₂ : (n : ZMod (n + 1)) ∉ circOccupied (fun i ↦ y i + (-xc₂.2)) := by
      have hrew : (fun i ↦ y i + (-xc₂.2)) = embedZModPartial xc₂.1 := by
        funext i; dsimp only [y]; rw [congrFun h i]; ring
      rw [hrew]
      exact (exists_mem_partialParkingFunctions_iff_notMem_circOccupied (le_rfl : n ≤ n)
        (embedZModPartial xc₂.1)).mp ⟨xc₂.1, hp₂, rfl⟩
    obtain ⟨c₀, _, hc₀_uniq⟩ := existsUnique_shift_notMem_circOccupied y
    have hc : xc₁.2 = xc₂.2 :=
      neg_injective ((hc₀_uniq (-xc₁.2) hshift₁).trans (hc₀_uniq (-xc₂.2) hshift₂).symm)
    have hxx : xc₁.1 = xc₂.1 := embedZModPartial_injective (funext fun i ↦ by
      have hi := congrFun h i
      rw [hc] at hi
      exact add_right_cancel hi)
    exact Prod.ext hxx hc
  · obtain ⟨_, hyL, hyU⟩ := Finset.mem_filter.mp hy
    obtain ⟨d, hd, _⟩ := existsUnique_shift_notMem_circOccupied y
    obtain ⟨x, hxpart, hxy⟩ :=
      (exists_mem_partialParkingFunctions_iff_notMem_circOccupied (le_rfl : n ≤ n)
        (fun i ↦ y i + d)).mpr hd
    have hxpf : x ∈ parkingFunctions n := (partialParkingFunctions_self n) ▸ hxpart
    refine ⟨(x, -d), Finset.mem_product.mpr ⟨mem_pollakSubsetPF.mpr ⟨hxpf, ?_, ?_⟩,
      Finset.mem_univ _⟩, funext fun i ↦ ?_⟩
    · intro i hi
      rw [← isCircLucky_embedZModPartial_iff hxpf i, hxy, isCircLucky_add_const]
      exact hyL i hi
    · intro i hi
      rw [← isCircLucky_embedZModPartial_iff hxpf i, hxy, isCircLucky_add_const]
      exact hyU i hi
    · have hi := congrFun hxy i
      dsimp only at hi ⊢
      rw [hi]
      ring

/-- Rational-valued generalized Pollak formula for any disjoint `L, U : Finset (Fin n)`, giving
`(∏ i ∈ L, ((n : ℚ) + 1 - i.1)) * (∏ i ∈ U, (i.1 : ℚ))` times
`(n + 1 : ℚ) ^ ((n : ℤ) - L.card - U.card - 1)`. -/
theorem card_pollakSubsetPF_rat {n : ℕ} {L U : Finset (Fin n)} (hLU : Disjoint L U) :
    ((pollakSubsetPF n L U).card : ℚ) =
      (∏ i ∈ L, ((n : ℚ) + 1 - (i.1 : ℚ))) * (∏ i ∈ U, (i.1 : ℚ)) *
        (n + 1 : ℚ) ^ ((n : ℤ) - L.card - U.card - 1) := by
  have hle : L.card + U.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hLU]
    simpa using Finset.card_le_univ (L ∪ U)
  have hmul := congrArg (Nat.cast (R := ℚ)) (mul_card_pollakSubsetPF hLU)
  push_cast at hmul
  have hcastL :
      (∏ i ∈ L, ((n + 1 - i.1 : ℕ) : ℚ)) = ∏ i ∈ L, ((n : ℚ) + 1 - (i.1 : ℚ)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : i.1 ≤ n + 1 := Nat.le_trans i.isLt.le (Nat.le_succ n)
    rw [Nat.cast_sub hi]
    push_cast
    ring
  have hcastPow :
      ((n + 1 : ℚ) ^ (n - L.card - U.card)) =
        (n + 1 : ℚ) * (n + 1 : ℚ) ^ ((n : ℤ) - L.card - U.card - 1) := by
    have hne : (n + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hsub : ((n - L.card - U.card : ℕ) : ℤ) = (n : ℤ) - L.card - U.card := by
      omega
    rw [← zpow_natCast, hsub]
    conv_lhs => rw [show (n : ℤ) - L.card - U.card = 1 + ((n : ℤ) - L.card - U.card - 1) by ring]
    rw [zpow_add₀ hne, zpow_one]
  rw [hcastL, hcastPow] at hmul
  have hne : (n + 1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine mul_left_cancel₀ hne ?_
  rw [hmul]
  ring

/-- Natural-number generalized Pollak formula when `L.card + U.card < n`. -/
theorem card_pollakSubsetPF_of_lt {n : ℕ} {L U : Finset (Fin n)} (hLU : Disjoint L U)
    (hlt : L.card + U.card < n) :
    (pollakSubsetPF n L U).card =
      (∏ i ∈ L, (n + 1 - i.1)) * (∏ i ∈ U, i.1) * (n + 1) ^ (n - L.card - U.card - 1) := by
  have hmul := mul_card_pollakSubsetPF hLU
  have hpow : (n + 1) ^ (n - L.card - U.card) =
      (n + 1) * (n + 1) ^ (n - L.card - U.card - 1) := by
    conv_lhs => rw [show n - L.card - U.card = (n - L.card - U.card - 1) + 1 by omega]
    rw [pow_succ']
  rw [hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) (hmul.trans (mul_left_comm _ _ _))

end Pollak

end Papers.arxiv_2412_07873
