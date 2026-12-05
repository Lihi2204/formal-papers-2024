module

/- Source paper attribution (adapted work):
   Adapted and modified as an AI-generated Lean 4 formalization from:
   Bruce Fang, Pamela E. Harris, Brian M. Kamau, and David Wang,
   "Vacillating parking functions", arXiv:2402.02538 (v1),
   https://arxiv.org/abs/2402.02538v1.
   Copyright © 2024 Bruce Fang, Pamela E. Harris, Brian M. Kamau, David Wang.
   Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties; see Section 5 (Disclaimer of Warranties and
   Limitation of Liability) of CC BY 4.0. No endorsement by the original authors
   or licensor is implied. -/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2402_02538.Basic

import Mathlib.Topology.Algebra.Polynomial

/-!
# Non-Increasing Vacillating Parking Functions: Bounds, Recurrence, and Closed Formula

This module formalizes the structural entry bounds, third-order linear recurrence, and partial-
fraction closed formula for non-increasing vacillating parking functions `\mathrm{VPF}_n^\downarrow`
(`nonIncreasingVacillating n`).

In `1`-indexed coordinates, every preference tuple `x ∈ \mathrm{VPF}_n^\downarrow` satisfies
`n - i ≤ b_i ≤ n + 2 - i` for `1 ≤ i ≤ n`. Decomposing `\mathrm{VPF}_n^\downarrow` for `n ≥ 4`
according to the occurrences of spot `1` (`0` in `0`-indexed coordinates) and tracking the
exceptional subset `\mathrm{VPF}_{n - 1}^\downarrow(1, \{1, 1\})`
(`nonIncreasingVacillatingEndOneOne`) yields the recurrence
`|\mathrm{VPF}_n^\downarrow| = 2 |\mathrm{VPF}_{n - 1}^\downarrow| +
|\mathrm{VPF}_{n - 3}^\downarrow|`. Expanding the rational generating function
`-((x^2 + x) / (x^3 + 2x - 1))` over the real and complex conjugate roots of `x^3 + 2x - 1`
produces the exact closed formula over `ℂ`.

## Main declarations

* `Papers.arxiv_2402_02538.mem_nonIncreasingVacillating_bounds`:
  `1`-indexed preference bounds `n - (i.1 + 1) ≤ (x i).1 + 1 ≤ n + 2 - (i.1 + 1)` for every
  `x ∈ nonIncreasingVacillating n` and `i : Fin n`.
* `Papers.arxiv_2402_02538.nonIncreasingVacillatingEndOneOne`,
  `Papers.arxiv_2402_02538.card_nonIncreasingVacillating_recurrence`,
  `Papers.arxiv_2402_02538.card_nonIncreasingVacillating_four`,
  `Papers.arxiv_2402_02538.card_nonIncreasingVacillating_five`:
  the subset `\mathrm{VPF}_m^\downarrow(1, \{1, 1\})`, the recurrence for `4 ≤ n`, and evaluations
  at `n = 4, 5`.
* `Papers.arxiv_2402_02538.nonIncreasingDelta1`, `Papers.arxiv_2402_02538.nonIncreasingDelta2`,
  `Papers.arxiv_2402_02538.nonIncreasingDelta3`:
  partial-fraction coefficient functions `\Delta_1, \Delta_2, \Delta_3`.
* `Papers.arxiv_2402_02538.existsUnique_cubic_real_root`,
  `Papers.arxiv_2402_02538.nonIncreasingCubicRealRoot`,
  `Papers.arxiv_2402_02538.nonIncreasingCubicRe`, `Papers.arxiv_2402_02538.nonIncreasingCubicIm`,
  `Papers.arxiv_2402_02538.cubic_poly_eq_mul_factors`, `Papers.arxiv_2402_02538.roots_cubic_poly`,
  `Papers.arxiv_2402_02538.roots_cubic_poly_eq_iff`:
  canonical real and complex conjugate roots of `x^3 + 2x - 1`, denominator nonvanishing lemmas,
  polynomial factorization, and root-multiset characterization.
* `Papers.arxiv_2402_02538.card_nonIncreasingVacillating_eq_of_cubic_roots`,
  `Papers.arxiv_2402_02538.card_nonIncreasingVacillating_eq_closed`:
  root-parameterized and canonical closed-form formulas for `(nonIncreasingVacillating n).card`
  for `1 ≤ n`.

## Source correspondence

* `arXiv:2402.02538v1`, Section 3.2 (`\label{mmp1}`): Lemma `\label{structure2}`,
  Theorem `\label{non-increasing}`, and Corollary `\label{delta}`.
-/

public section

namespace Papers.arxiv_2402_02538

/-! ### Structural preference bounds -/

/-- Every preference `x i` of a non-increasing vacillating parking function `x` of length `n`
satisfies `n - (i.1 + 1) ≤ (x i).1 + 1 ≤ n + 2 - (i.1 + 1)` in `1`-indexed coordinates. -/
theorem mem_nonIncreasingVacillating_bounds {n : ℕ} {x : Fin n → Fin n}
    (hx : x ∈ nonIncreasingVacillating n) (i : Fin n) :
    n - (i.1 + 1) ≤ (x i).1 + 1 ∧ (x i).1 + 1 ≤ n + 2 - (i.1 + 1) := by
  obtain ⟨hpark, hanti⟩ := mem_nonIncreasingVacillating.mp hx
  obtain ⟨f, hf⟩ := isVacillatingParkingFunction_iff.mp hpark
  have hbij := bijective_of_vacillatingOutcome_eq_some hf
  have hb : ∀ c : Fin n, (x c).1 ≤ (f c).1 + 1 ∧ (f c).1 ≤ (x c).1 + 1 := fun c ↦
    bounds_of_mem_vacillatingCandidates_one
      (apply_mem_vacillatingCandidates_of_vacillatingOutcome hf c)
  refine ⟨?_, ?_⟩
  · by_contra hlt
    let U : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ n - (i.1 + 1) ≤ s.1
    let V : Finset (Fin n) := Finset.univ.filter fun c : Fin n ↦ c.1 < i.1
    have hsub : U ⊆ V.image f := fun s hs ↦ by
      obtain ⟨c, rfl⟩ := hbij.2 s
      refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      by_contra hc
      have hxc : (x c).1 ≤ (x i).1 := hanti (Fin.le_def.mpr (by omega))
      have hfc := (hb c).2; have hs' := (Finset.mem_filter.mp hs).2; omega
    have hUc : Uᶜ.card ≤ n - (i.1 + 1) := by
      rw [← Finset.card_range (n - (i.1 + 1))]
      refine Finset.card_le_card_of_injOn Fin.val (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      have : ¬ n - (i.1 + 1) ≤ s.1 := by simpa [U] using hs
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    have hV : V.card ≤ i.1 := by
      rw [← Finset.card_range i.1]
      exact Finset.card_le_card_of_injOn Fin.val
        (fun _ hc ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hc).2))
        (fun _ _ _ _ h ↦ Fin.ext h)
    have hsum := Finset.card_add_card_compl U; rw [Fintype.card_fin] at hsum
    have hUV : U.card ≤ V.card := (Finset.card_le_card hsub).trans Finset.card_image_le; omega
  · by_contra hgt
    let S : Finset (Fin n) := Finset.univ.filter fun c : Fin n ↦ c.1 ≤ i.1
    let T : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ n - i.1 ≤ s.1
    have hsub : S.image f ⊆ T := fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨c, hc, rfl⟩
      have := hanti (Fin.le_def.mpr (Finset.mem_filter.mp hc).2); have := (hb c).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hSc : Sᶜ.card ≤ n - (i.1 + 1) := by
      rw [← Finset.card_range (n - (i.1 + 1))]
      refine Finset.card_le_card_of_injOn (fun c ↦ c.1 - (i.1 + 1)) (fun c hc ↦ ?_)
        (fun c₁ hc₁ c₂ hc₂ heq ↦ ?_)
      · have : ¬ c.1 ≤ i.1 := by simpa [S] using hc
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp; omega))
      · have : ¬ c₁.1 ≤ i.1 := by simpa [S] using hc₁
        have : ¬ c₂.1 ≤ i.1 := by simpa [S] using hc₂
        exact Fin.ext (by dsimp at heq; omega)
    have hT : T.card ≤ i.1 := by
      rw [← Finset.card_range i.1]
      refine Finset.card_le_card_of_injOn (fun s ↦ s.1 - (n - i.1))
        (fun s hs ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
          (by have := (Finset.mem_filter.mp hs).2; dsimp; omega)))
        (fun s₁ hs₁ s₂ hs₂ heq ↦ by
          have := (Finset.mem_filter.mp hs₁).2; have := (Finset.mem_filter.mp hs₂).2
          exact Fin.ext (by dsimp at heq; omega))
    have hsum := Finset.card_add_card_compl S; rw [Fintype.card_fin] at hsum
    have hST : S.card ≤ T.card := by
      rw [← Finset.card_image_of_injective S hbij.1]; exact Finset.card_le_card hsub
    omega

/-! ### Exceptional subset `\mathrm{VPF}_m^\downarrow(1, \{1, 1\})` and `Fin.succ` lifting -/

/-- The subset `\mathrm{VPF}_m^\downarrow(1, \{1, 1\})` of non-increasing vacillating parking
functions of length `m ≥ 2` whose last two preferences equal spot `1` (`0` in `0`-indexed
coordinates), and `∅` when `m < 2`. -/
def nonIncreasingVacillatingEndOneOne (m : ℕ) : Finset (Fin m → Fin m) :=
  if h : 2 ≤ m then
    (nonIncreasingVacillating m).filter fun g ↦
      (g ⟨m - 2, by omega⟩).1 = 0 ∧ (g ⟨m - 1, by omega⟩).1 = 0
  else ∅

theorem nonIncreasingVacillatingEndOneOne_def (m : ℕ) :
    nonIncreasingVacillatingEndOneOne m =
      if h : 2 ≤ m then
        (nonIncreasingVacillating m).filter fun g ↦
          (g ⟨m - 2, by omega⟩).1 = 0 ∧ (g ⟨m - 1, by omega⟩).1 = 0
      else ∅ := by rfl

@[simp, grind =]
theorem mem_nonIncreasingVacillatingEndOneOne {m : ℕ} {g : Fin m → Fin m} :
    g ∈ nonIncreasingVacillatingEndOneOne m ↔
      g ∈ nonIncreasingVacillating m ∧
        ∃ h : 2 ≤ m, (g ⟨m - 2, by omega⟩).1 = 0 ∧ (g ⟨m - 1, by omega⟩).1 = 0 := by
  rw [nonIncreasingVacillatingEndOneOne_def]; split_ifs with h
  · simp only [Finset.mem_filter, h, exists_true_left]
  · exact ⟨fun hx ↦ absurd hx (Finset.notMem_empty _), fun ⟨_, h2, _⟩ ↦ absurd h2 h⟩

/-- Every element of `nonIncreasingVacillatingEndOneOne m` is a non-increasing vacillating parking
function of length `m`. -/
theorem nonIncreasingVacillatingEndOneOne_subset (m : ℕ) :
    nonIncreasingVacillatingEndOneOne m ⊆ nonIncreasingVacillating m := fun _ hg ↦
  (mem_nonIncreasingVacillatingEndOneOne.mp hg).1

private lemma mem_nonIncreasingVacillatingEndOneOne_add_two {m : ℕ}
    {g : Fin (m + 2) → Fin (m + 2)} :
    g ∈ nonIncreasingVacillatingEndOneOne (m + 2) ↔
      g ∈ nonIncreasingVacillating (m + 2) ∧
        g (Fin.last m).castSucc = 0 ∧ g (Fin.last (m + 1)) = 0 := by
  rw [mem_nonIncreasingVacillatingEndOneOne]
  have hpen : (⟨m + 2 - 2, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc := by ext; simp
  have hlast : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by ext; simp
  rw [exists_prop_of_true (by omega : 2 ≤ m + 2), hpen, hlast]
  simp only [Fin.ext_iff, Fin.val_zero]

private lemma antitone_snoc {α : Type*} [Preorder α] {k : ℕ} {f : Fin k → α} {v : α}
    (hf : Antitone f) (hv : ∀ c : Fin k, v ≤ f c) : Antitone (Fin.snoc f v) := fun a b ↦ by
  refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;> intro hab
  · exact le_rfl
  · exact absurd (hab.trans_lt b'.castSucc_lt_last) (lt_irrefl _)
  · simpa using hv a'
  · simpa using hf (Fin.castSucc_le_castSucc_iff.mp hab)

private lemma eq_snoc_init {α : Type*} {k : ℕ} (f : Fin (k + 1) → α) :
    f = Fin.snoc (fun c : Fin k ↦ f c.castSucc) (f (Fin.last k)) := by
  funext c; exact Fin.lastCases (by simp) (fun _ ↦ by simp) c

private lemma ofFn_snoc {α : Type*} {m : ℕ} (g : Fin m → α) (a : α) :
    List.ofFn (Fin.snoc g a) = List.ofFn g ++ [a] := by rw [List.ofFn_succ']; simp

private lemma ofFn_snoc2_eq {α : Type*} {m : ℕ} (f : Fin (m + 2) → α) {a b : α}
    (ha : f (Fin.last m).castSucc = a) (hb : f (Fin.last (m + 1)) = b) :
    List.ofFn f = List.ofFn (fun c : Fin m ↦ f c.castSucc.castSucc) ++ [a, b] := by
  have h1 : f = Fin.snoc (Fin.snoc (fun c : Fin m ↦ f c.castSucc.castSucc) a) b := by
    funext c; refine Fin.lastCases (by simp [hb]) (fun c₁ ↦ ?_) c
    refine Fin.lastCases (by simp [ha]) (fun _ ↦ by simp) c₁
  conv_lhs => rw [h1, ofFn_snoc, ofFn_snoc, List.append_assoc]; simp

private lemma ofFn_comp_succ {k : ℕ} (g : Fin k → Fin k) :
    List.ofFn (Fin.succ ∘ g) = (List.ofFn g).map Fin.succ := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]

private lemma list_toFinset_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) (f : α → β) : (l.map f).toFinset = l.toFinset.image f := by ext; simp

private lemma vacillatingCandidates_succ_of_one_le {m : ℕ} {p : Fin m} (hp : 1 ≤ p.1) :
    vacillatingCandidates 1 p.succ = (vacillatingCandidates 1 p).map Fin.succ := by
  by_cases hadd : p.1 + 1 < m
  · rw [vacillatingCandidates_of_le_of_lt (p := p.succ) (by simp) (by simp [hadd]),
      vacillatingCandidates_of_le_of_lt hp hadd]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Fin.ext_iff, Fin.val_succ,
      true_and, and_true]; dsimp; omega
  · rw [vacillatingCandidates_of_le_of_ge (p := p.succ) (by simp) (by simp; omega),
      vacillatingCandidates_of_le_of_ge hp (by omega)]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Fin.ext_iff, Fin.val_succ,
      true_and, and_true]; dsimp; omega

private lemma vacillatingRun_succ_of_one_le {m : ℕ} {occ : Finset (Fin m)}
    {occ' : Finset (Fin (m + 1))} (hocc : (Finset.univ.filter fun u : Fin m ↦ u.succ ∈ occ') = occ)
    {ps : List (Fin m)} (hps : ∀ p ∈ ps, 1 ≤ p.1) :
    vacillatingRun 1 occ' (ps.map Fin.succ) =
      (vacillatingRun 1 occ ps).map (List.map Fin.succ) := by
  induction ps generalizing occ occ' with
  | nil => simp
  | cons p ps ih =>
    have hstep : vacillatingStep 1 occ' p.succ = (vacillatingStep 1 occ p).map Fin.succ := by
      have hpred : ((fun x ↦ decide (x ∉ occ')) ∘ Fin.succ) = fun u : Fin m ↦ decide (u ∉ occ) := by
        funext u; have hu : u.succ ∈ occ' ↔ u ∈ occ := by simpa using Finset.ext_iff.mp hocc u
        simp [hu]
      rw [vacillatingStep_def, vacillatingCandidates_succ_of_one_le (hps p List.mem_cons_self),
        List.find?_map, hpred, ← vacillatingStep_def]
    simp only [List.map_cons, vacillatingRun_cons, hstep]
    cases vacillatingStep 1 occ p with
    | none => rfl
    | some s =>
      dsimp only [Option.map_some]
      have hins : (Finset.univ.filter fun u : Fin m ↦ u.succ ∈ insert s.succ occ') =
          insert s occ := by
        ext u; have hu : u.succ ∈ occ' ↔ u ∈ occ := by simpa using Finset.ext_iff.mp hocc u
        simp [hu]
      rw [ih hins (fun q hq ↦ hps q (List.mem_cons_of_mem p hq))]
      simp [Option.map_map, Function.comp_def]

private lemma filter_succ_empty (m : ℕ) :
    (Finset.univ.filter fun u : Fin m ↦ u.succ ∈ (∅ : Finset (Fin (m + 1)))) = ∅ := by simp

private lemma zero_mem_imp_one_mem_of_one_le {k : ℕ} {occ : Finset (Fin (k + 2))}
    {ps ss : List (Fin (k + 2))} (hps : ∀ p ∈ ps, 1 ≤ p.1)
    (hrun : vacillatingRun 1 occ ps = some ss) (h0 : (0 : Fin (k + 2)) ∈ ss) :
    (1 : Fin (k + 2)) ∈ occ ∪ ss.toFinset := by
  induction ps generalizing occ ss with
  | nil => simp only [vacillatingRun_nil, Option.some.injEq] at hrun; subst hrun; cases h0
  | cons p ps ih =>
    rcases vacillatingRun_cons_eq_some_iff.mp hrun with ⟨s, ss', hstep, htail, rfl⟩
    have hunion : insert s occ ∪ ss'.toFinset = occ ∪ (s :: ss').toFinset := by ext; simp
    rcases List.mem_cons.mp h0 with rfl | hmem
    · have hp1 : p = 1 := by
        have hb := bounds_of_vacillatingStep_one_eq_some hstep; have hp' := hps p List.mem_cons_self
        have h0v : (0 : Fin (k + 2)).1 = 0 := rfl; rw [h0v] at hb
        ext; simpa using (by omega : p.1 = 1)
      subst hp1; by_cases h1 : (1 : Fin (k + 2)) ∈ occ
      · exact Finset.mem_union_left _ h1
      · rw [vacillatingStep_of_notMem 1 h1] at hstep
        have h01 := congrArg Fin.val (Option.some.inj hstep); simp at h01
    · rw [← hunion]; exact ih (fun q hq ↦ hps q (List.mem_cons_of_mem p hq)) htail hmem

private lemma two_le_of_zero_notMem_of_one_notMem {k : ℕ} {occ : Finset (Fin (k + 2))}
    {ps ss : List (Fin (k + 2))} (hrun : vacillatingRun 1 occ ps = some ss)
    (h0 : (0 : Fin (k + 2)) ∉ occ ∪ ss.toFinset) (h1 : (1 : Fin (k + 2)) ∉ occ ∪ ss.toFinset) :
    ∀ p ∈ ps, 2 ≤ p.1 := by
  induction ps generalizing occ ss with
  | nil => intro _ hp; cases hp
  | cons p ps ih =>
    rcases vacillatingRun_cons_eq_some_iff.mp hrun with ⟨s, ss', hstep, htail, rfl⟩
    have hunion : insert s occ ∪ ss'.toFinset = occ ∪ (s :: ss').toFinset := by ext; simp
    have hs0 : s ≠ 0 := fun h ↦ h0 (Finset.mem_union_right _ (by simp [h]))
    have hs1 : s ≠ 1 := fun h ↦ h1 (Finset.mem_union_right _ (by simp [h]))
    have hs0' : s.1 ≠ 0 := fun h ↦ hs0 (Fin.ext h)
    have hs1' : s.1 ≠ 1 := fun h ↦ hs1 (Fin.ext (by simpa using h))
    have hb := bounds_of_vacillatingStep_one_eq_some hstep
    have hp2 : 2 ≤ p.1 := by
      by_contra hlt; have heq : p = 1 := by ext; simpa using (by omega : p.1 = 1)
      subst heq
      rw [vacillatingStep_of_notMem 1 (fun hm ↦ h1 (Finset.mem_union_left _ hm))] at hstep
      exact hs1 (Option.some.inj hstep).symm
    intro q hq; rcases List.mem_cons.mp hq with rfl | hmem
    · exact hp2
    · exact ih htail (by rwa [hunion]) (by rwa [hunion]) q hmem

private lemma vacillatingStep_zero_eq_none_of_mem {k : ℕ} {occ : Finset (Fin (k + 2))}
    (h0 : (0 : Fin (k + 2)) ∈ occ) (h1 : (1 : Fin (k + 2)) ∈ occ) :
    vacillatingStep 1 occ 0 = none := by
  rw [vacillatingStep_eq_none_iff]; intro s hs
  have hb := bounds_of_mem_vacillatingCandidates_one hs
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hb.2 : s.1 ≤ 1) with hz | ho
  · convert h0; ext; exact hz
  · convert h1; ext; simpa using ho

private lemma vacillatingStep_zero_isSome_of_not_and {k : ℕ} {occ : Finset (Fin (k + 2))}
    (h : ¬ ((0 : Fin (k + 2)) ∈ occ ∧ (1 : Fin (k + 2)) ∈ occ)) :
    ∃ s, vacillatingStep 1 occ 0 = some s := by
  refine Option.ne_none_iff_exists'.mp fun hnone ↦ h ?_; rw [vacillatingStep_eq_none_iff] at hnone
  exact ⟨hnone 0 (by simp), hnone 1 (mem_vacillatingCandidates.mpr (Or.inr (Or.inr (by simp))))⟩

private lemma vacillatingRun_two_zeros_iff {k : ℕ} {occ : Finset (Fin (k + 2))}
    {ss : List (Fin (k + 2))} :
    vacillatingRun 1 occ [0, 0] = some ss ↔
      (0 : Fin (k + 2)) ∉ occ ∧ (1 : Fin (k + 2)) ∉ occ ∧ ss = [0, 1] := by
  have h01 : (0 : Fin (k + 2)).1 + 1 < k + 2 := by simp
  have h1_eq : (⟨(0 : Fin (k + 2)).1 + 1, h01⟩ : Fin (k + 2)) = 1 := by ext; simp
  refine ⟨fun hrun ↦ ?_, fun ⟨h0, h1, hss⟩ ↦ ?_⟩
  · rcases vacillatingRun_cons_eq_some_iff.mp hrun with ⟨s₁, ss₁, hstep₁, hrun₂, rfl⟩
    rcases vacillatingRun_cons_eq_some_iff.mp hrun₂ with ⟨s₂, ss₂, hstep₂, hrun₃, rfl⟩
    simp only [vacillatingRun_nil, Option.some.injEq] at hrun₃; subst hrun₃
    have h0 : (0 : Fin (k + 2)) ∉ occ := fun h0m ↦ by
      by_cases h1m : (1 : Fin (k + 2)) ∈ occ
      · rw [vacillatingStep_zero_eq_none_of_mem h0m h1m] at hstep₁; cases hstep₁
      · have hstep' := vacillatingStep_of_mem_of_lt_of_add_notMem 1 h0m (by simp) h01
          (by rwa [h1_eq])
        rw [h1_eq] at hstep'; obtain ⟨rfl⟩ := Option.some.inj (hstep₁.symm.trans hstep')
        rw [vacillatingStep_zero_eq_none_of_mem (Finset.mem_insert_of_mem h0m)
          (Finset.mem_insert_self 1 occ)] at hstep₂; cases hstep₂
    rw [vacillatingStep_of_notMem 1 h0] at hstep₁; obtain ⟨rfl⟩ := Option.some.inj hstep₁.symm
    have h1 : (1 : Fin (k + 2)) ∉ occ := fun h1m ↦ by
      rw [vacillatingStep_zero_eq_none_of_mem (Finset.mem_insert_self 0 occ)
        (Finset.mem_insert_of_mem h1m)] at hstep₂; cases hstep₂
    have hstep' := vacillatingStep_of_mem_of_lt_of_add_notMem 1 (Finset.mem_insert_self 0 occ)
      (by simp) h01 (by rw [h1_eq]; simp [h1])
    rw [h1_eq] at hstep'; obtain ⟨rfl⟩ := Option.some.inj (hstep₂.symm.trans hstep')
    exact ⟨h0, h1, rfl⟩
  · subst hss; rw [vacillatingRun_cons_cons_eq_some_iff, vacillatingRun_cons_cons_eq_some_iff]
    refine ⟨vacillatingStep_of_notMem 1 h0, ?_, vacillatingRun_nil 1 _⟩
    have hstep' := vacillatingStep_of_mem_of_lt_of_add_notMem 1 (Finset.mem_insert_self 0 occ)
      (by simp) h01 (by rw [h1_eq]; simp [h1]); rwa [h1_eq] at hstep'

private lemma toFinset_subset_zero_one_two_of_le_one {m : ℕ} {occ : Finset (Fin (m + 3))}
    {ps ss : List (Fin (m + 3))} (hps : ∀ p ∈ ps, p.1 ≤ 1)
    (hrun : vacillatingRun 1 occ ps = some ss) : ss.toFinset ⊆ {0, 1, ⟨2, by omega⟩} := by
  intro s hs; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hs)
  have hi' : i < ps.length := (vacillatingRun_length hrun) ▸ hi
  have hb := bounds_of_mem_vacillatingCandidates_one
    (getElem_mem_vacillatingCandidates_of_vacillatingRun hrun i hi')
  have hp_le := hps ps[i] (List.getElem_mem hi'); have hle2 : ss[i].1 ≤ 2 := by have := hb.2; omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases (by omega : ss[i].1 = 0 ∨ ss[i].1 = 1 ∨ ss[i].1 = 2) with h0 | h1 | h2
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr (Or.inl (Fin.ext (by simpa using h1)))
  · exact Or.inr (Or.inr (Fin.ext h2))

private lemma vacillatingRun_one_one_zero_eq_none {m : ℕ} (occ : Finset (Fin (m + 3))) :
    vacillatingRun 1 occ [1, 1, 0] = none := by
  by_contra hsome; obtain ⟨ss, hrun⟩ := Option.ne_none_iff_exists'.mp hsome
  rcases vacillatingRun_cons_eq_some_iff.mp hrun with ⟨s₁, _, hstep₁, hrun₁, rfl⟩
  rcases vacillatingRun_cons_eq_some_iff.mp hrun₁ with ⟨s₂, _, hstep₂, hrun₂, rfl⟩
  rcases vacillatingRun_cons_eq_some_iff.mp hrun₂ with ⟨s₃, _, hstep₃, _, _⟩
  have h1_mem : (1 : Fin (m + 3)) ∈ insert s₁ occ := by
    by_cases h1 : (1 : Fin (m + 3)) ∈ occ
    · exact Finset.mem_insert_of_mem h1
    · rw [vacillatingStep_of_notMem 1 h1] at hstep₁
      obtain ⟨rfl⟩ := Option.some.inj hstep₁.symm; exact Finset.mem_insert_self 1 occ
  have h0_mem : (0 : Fin (m + 3)) ∈ insert s₂ (insert s₁ occ) := by
    by_cases h0 : (0 : Fin (m + 3)) ∈ insert s₁ occ
    · exact Finset.mem_insert_of_mem h0
    · have hsub0 : (⟨(1 : Fin (m + 3)).1 - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (1 : Fin (m + 3)).2⟩ : Fin (m + 3)) = 0 := by
        ext; simp
      have hstep' := vacillatingStep_of_mem_of_sub_notMem 1 h1_mem (by simp) (by rwa [hsub0])
      rw [hsub0] at hstep'; obtain ⟨rfl⟩ := Option.some.inj (hstep₂.symm.trans hstep')
      exact Finset.mem_insert_self _ _
  rw [vacillatingStep_zero_eq_none_of_mem h0_mem (Finset.mem_insert_of_mem h1_mem)] at hstep₃
  cases hstep₃

/-! ### Four-piece recurrence decomposition -/

private lemma toFinset_eq_sdiff_of_card {α : Type*} [Fintype α] [DecidableEq α]
    {S T : Finset α} (hdisj : Disjoint S T) (hcard : S.card + T.card = Fintype.card α) :
    S = Finset.univ \ T := by
  refine Finset.eq_of_subset_of_card_le (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisj⟩) ?_
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega

private lemma run_succ_of_notMem_endOneOne {m : ℕ} {g : Fin (m + 2) → Fin (m + 2)}
    (hg : g ∈ nonIncreasingVacillating (m + 2))
    (hnot : g ∉ nonIncreasingVacillatingEndOneOne (m + 2)) :
    ∃ ss : List (Fin (m + 3)), vacillatingRun 1 ∅ ((List.ofFn g).map Fin.succ) = some ss ∧
      ss.toFinset = Finset.univ \ {0} := by
  obtain ⟨hpark, hanti⟩ := mem_nonIncreasingVacillating.mp hg
  obtain ⟨ss_g, hrun_g⟩ := isVacillatingParkingFunction_iff_exists_vacillatingRun.mp hpark
  by_cases hlast : g (Fin.last (m + 1)) = 0
  · have hpen : g (Fin.last m).castSucc ≠ 0 := fun hp ↦
      hnot (mem_nonIncreasingVacillatingEndOneOne_add_two.mpr ⟨hg, hp, hlast⟩)
    let init_g : Fin (m + 1) → Fin (m + 2) := fun c ↦ g c.castSucc
    have hsplit : List.ofFn g = List.ofFn init_g ++ [0] := by
      conv_lhs => rw [eq_snoc_init g, hlast, ofFn_snoc]
    have h1 : ∀ p ∈ List.ofFn init_g, 1 ≤ p.1 := fun p hp ↦ by
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hp
      have hle : (g (Fin.last m).castSucc).1 ≤ (g c.castSucc).1 :=
        hanti (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last c))
      have hne : (g (Fin.last m).castSucc).1 ≠ 0 := fun h ↦ hpen (Fin.ext h)
      change 1 ≤ (g c.castSucc).1; omega
    rw [hsplit] at hrun_g ⊢
    rcases vacillatingRun_append_eq_some_iff.mp hrun_g with ⟨ss₁, ss₂, hrun₁, hrun₂, rfl⟩
    simp only [Finset.empty_union] at hrun₂
    rcases vacillatingRun_cons_eq_some_iff.mp hrun₂ with ⟨s_last, _, hstep_last, hnil, rfl⟩
    simp only [vacillatingRun_nil, Option.some.injEq] at hnil; subst hnil
    have h0_notMem : (0 : Fin (m + 2)) ∉ ss₁.toFinset := fun h0m ↦ by
      have h1m := zero_mem_imp_one_mem_of_one_le h1 hrun₁ (List.mem_toFinset.mp h0m)
      rw [Finset.empty_union] at h1m
      rw [vacillatingStep_zero_eq_none_of_mem h0m h1m] at hstep_last; cases hstep_last
    have hss₁_set : ss₁.toFinset = Finset.univ \ {0} := by
      refine toFinset_eq_sdiff_of_card (Finset.disjoint_singleton_right.mpr h0_notMem) ?_
      rw [List.toFinset_card_of_nodup (vacillatingRun_nodup hrun₁), vacillatingRun_length hrun₁]
      simp
    have hlift := vacillatingRun_succ_of_one_le (filter_succ_empty (m + 2)) h1
    rw [hrun₁, Option.map_some] at hlift
    have h1_notMem' : (1 : Fin (m + 3)) ∉ (ss₁.map Fin.succ).toFinset := by
      rw [list_toFinset_map, Finset.mem_image]; rintro ⟨u, hu, heq⟩
      have hu0 : u = 0 := by ext; have := congrArg Fin.val heq; simpa using this
      subst hu0; exact h0_notMem hu
    refine ⟨ss₁.map Fin.succ ++ [1], ?_, ?_⟩
    · rw [List.map_append, List.map_singleton, show (0 : Fin (m + 2)).succ = 1 from rfl,
        vacillatingRun_append_eq_some_iff]
      refine ⟨ss₁.map Fin.succ, [1], hlift, ?_, rfl⟩
      rw [Finset.empty_union, vacillatingRun_cons_cons_eq_some_iff]
      exact ⟨vacillatingStep_of_notMem 1 h1_notMem', vacillatingRun_nil 1 _⟩
    · ext w; rw [List.toFinset_append, list_toFinset_map, hss₁_set]
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty, Finset.mem_union,
        Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
      refine ⟨?_, fun hw0 ↦ ?_⟩
      · rintro (⟨u, _, rfl⟩ | rfl)
        · exact Fin.succ_ne_zero u
        · intro h10; have := congrArg Fin.val h10; simp at this
      · obtain ⟨u, rfl⟩ := Fin.eq_succ_of_ne_zero hw0
        exact if hu0 : u = 0 then Or.inr (by subst hu0; rfl) else Or.inl ⟨u, hu0, rfl⟩
  · have h1 : ∀ p ∈ List.ofFn g, 1 ≤ p.1 := fun p hp ↦ by
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hp
      have hle : (g (Fin.last (m + 1))).1 ≤ (g c).1 := hanti (Fin.le_last c)
      have hne : (g (Fin.last (m + 1))).1 ≠ 0 := fun h ↦ hlast (Fin.ext h); omega
    have hlift := vacillatingRun_succ_of_one_le (filter_succ_empty (m + 2)) h1
    rw [hrun_g, Option.map_some] at hlift
    have hss_g : ss_g.toFinset = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [List.toFinset_card_of_nodup (vacillatingRun_nodup hrun_g), vacillatingRun_length hrun_g]
      simp
    refine ⟨ss_g.map Fin.succ, hlift, ?_⟩
    ext w; rw [list_toFinset_map, hss_g]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ Fin.succ_ne_zero u,
      fun hw ↦ let ⟨u, hu⟩ := Fin.eq_succ_of_ne_zero hw; ⟨u, hu.symm⟩⟩

private lemma run_init_of_mem_endOneOne {m : ℕ} {g : Fin (m + 2) → Fin (m + 2)}
    (hg : g ∈ nonIncreasingVacillatingEndOneOne (m + 2)) :
    let init2 : Fin m → Fin (m + 2) := fun c ↦ g c.castSucc.castSucc
    (∀ c : Fin m, 2 ≤ (init2 c).1) ∧ ∃ ss : List (Fin (m + 3)),
      vacillatingRun 1 ∅ ((List.ofFn init2).map Fin.succ) = some ss ∧
        ss.toFinset = Finset.univ \ {0, 1, ⟨2, by omega⟩} := by
  obtain ⟨hg_ni, hpen, hlast⟩ := mem_nonIncreasingVacillatingEndOneOne_add_two.mp hg
  obtain ⟨hpark, _⟩ := mem_nonIncreasingVacillating.mp hg_ni
  obtain ⟨ss_g, hrun_g⟩ := isVacillatingParkingFunction_iff_exists_vacillatingRun.mp hpark
  intro init2; rw [ofFn_snoc2_eq g hpen hlast] at hrun_g
  rcases vacillatingRun_append_eq_some_iff.mp hrun_g with ⟨ss₀, ss₂, hrun₀, hrun₂, rfl⟩
  rw [Finset.empty_union] at hrun₂
  obtain ⟨h0_not, h1_not, -⟩ := vacillatingRun_two_zeros_iff.mp hrun₂
  have h2le : ∀ p ∈ List.ofFn init2, 2 ≤ p.1 :=
    two_le_of_zero_notMem_of_one_notMem hrun₀ (by simpa using h0_not) (by simpa using h1_not)
  have hss₀_set : ss₀.toFinset = Finset.univ \ {0, 1} := by
    refine toFinset_eq_sdiff_of_card ?_ ?_
    · rw [Finset.disjoint_iff_ne]; rintro u hu v hv rfl
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact h0_not hu
      · rw [Finset.mem_singleton] at hv'; subst hv'; exact h1_not hu
    · rw [List.toFinset_card_of_nodup (vacillatingRun_nodup hrun₀), vacillatingRun_length hrun₀,
        Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this)]; simp
  have hlift := vacillatingRun_succ_of_one_le (filter_succ_empty (m + 2))
    (fun p hp ↦ Nat.le_of_succ_le (h2le p hp))
  rw [hrun₀, Option.map_some] at hlift
  refine ⟨fun c ↦ h2le (init2 c) (List.mem_ofFn.mpr ⟨c, rfl⟩), ss₀.map Fin.succ, hlift, ?_⟩
  ext w; rw [list_toFinset_map, hss₀_set]
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
    Finset.mem_singleton, true_and]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨u, hu, rfl⟩ (h | h | h)
    · exact Fin.succ_ne_zero u h
    · apply hu; left; ext; have := congrArg Fin.val h; simpa using this
    · apply hu; right; ext; have := congrArg Fin.val h; simpa using this
  · push Not at hw; obtain ⟨u, rfl⟩ := Fin.eq_succ_of_ne_zero hw.1
    refine ⟨u, ?_, rfl⟩; rintro (rfl | rfl)
    · exact hw.2.1 rfl
    · exact hw.2.2 (by ext; simp)

private lemma pullback_succ_snoc {m : ℕ} {g : Fin (m + 2) → Fin (m + 2)} (hanti_g : Antitone g)
    {a : Fin (m + 3)} (ha : a = 0 ∨ a = 1)
    (hinit2_ge1 : g (Fin.last m).castSucc = 0 → g (Fin.last (m + 1)) = 0 →
      ∀ c : Fin m, 1 ≤ (g c.castSucc.castSucc).1)
    {ss_x : List (Fin (m + 3))}
    (hrun_x : vacillatingRun 1 ∅ ((List.ofFn g).map Fin.succ ++ [a]) = some ss_x) :
    g ∈ nonIncreasingVacillating (m + 2) := by
  refine mem_nonIncreasingVacillating.mpr
    ⟨isVacillatingParkingFunction_iff_exists_vacillatingRun.mpr ?_, hanti_g⟩
  have ha_le : a.1 ≤ 1 := by rcases ha with rfl | rfl <;> simp
  by_cases hg_last : g (Fin.last (m + 1)) = 0
  · by_cases hg_pen : g (Fin.last m).castSucc = 0
    · let init2 : Fin m → Fin (m + 2) := fun c ↦ g c.castSucc.castSucc
      have hg_eq := ofFn_snoc2_eq g hg_pen hg_last
      rcases ha with rfl | rfl
      · rw [hg_eq, List.map_append, List.append_assoc] at hrun_x
        rcases vacillatingRun_append_eq_some_iff.mp hrun_x with ⟨_, ss₃, _, hrun₃, _⟩
        rw [show ([0, 0].map Fin.succ ++ [0] : List (Fin (m + 3))) = [1, 1, 0] from rfl,
          vacillatingRun_one_one_zero_eq_none] at hrun₃; cases hrun₃
      · have hinit2_one : ∀ p ∈ List.ofFn init2, 1 ≤ p.1 := fun p hp ↦ by
          obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hp; exact hinit2_ge1 hg_pen hg_last c
        rw [hg_eq, List.map_append, List.append_assoc] at hrun_x
        rcases vacillatingRun_append_eq_some_iff.mp hrun_x with ⟨ss₁, ss₃, hrun₁, hrun₃, _⟩
        rw [Finset.empty_union] at hrun₃
        have hcard3 : ss₃.toFinset.card = 3 := by
          rw [List.toFinset_card_of_nodup (vacillatingRun_nodup hrun₃),
            vacillatingRun_length hrun₃]; rfl
        have heq3 : ss₃.toFinset = {0, 1, ⟨2, by omega⟩} :=
          Finset.eq_of_subset_of_card_le (toFinset_subset_zero_one_two_of_le_one (by simp) hrun₃)
            (by grw [Finset.card_insert_le, Finset.card_insert_le]; simp [hcard3])
        have hdisj := vacillatingRun_disjoint_occ hrun₃; rw [heq3] at hdisj
        rw [vacillatingRun_succ_of_one_le (filter_succ_empty (m + 2)) hinit2_one] at hrun₁
        rcases Option.map_eq_some_iff.mp hrun₁ with ⟨ss₀, hss₀, rfl⟩
        have h0_not : (0 : Fin (m + 2)) ∉ ss₀.toFinset := fun h0 ↦
          Finset.disjoint_left.mp hdisj (by simp : (1 : Fin (m + 3)) ∈ _)
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨0, List.mem_toFinset.mp h0, rfl⟩))
        have h1_not : (1 : Fin (m + 2)) ∉ ss₀.toFinset := fun h1 ↦
          Finset.disjoint_left.mp hdisj (by simp : (⟨2, by omega⟩ : Fin (m + 3)) ∈ _)
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨1, List.mem_toFinset.mp h1, by ext; simp⟩))
        rw [hg_eq]; refine ⟨ss₀ ++ [0, 1],
          vacillatingRun_append_eq_some_iff.mpr ⟨ss₀, [0, 1], hss₀, ?_, rfl⟩⟩
        rw [Finset.empty_union]; exact vacillatingRun_two_zeros_iff.mpr ⟨h0_not, h1_not, rfl⟩
    · let init_g : Fin (m + 1) → Fin (m + 2) := fun c ↦ g c.castSucc
      have hg_eq : List.ofFn g = List.ofFn init_g ++ [0] := by
        conv_lhs => rw [eq_snoc_init g, hg_last, ofFn_snoc]
      have hinit_one : ∀ p ∈ List.ofFn init_g, 1 ≤ p.1 := fun p hp ↦ by
        obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hp
        have hle := hanti_g (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last c))
        have hne : (g (Fin.last m).castSucc).1 ≠ 0 := fun h ↦ hg_pen (Fin.ext h)
        change 1 ≤ (g c.castSucc).1; omega
      rw [hg_eq, List.map_append, List.append_assoc] at hrun_x
      rcases vacillatingRun_append_eq_some_iff.mp hrun_x with ⟨ss₁, ss₂, hrun₁, hrun₂, _⟩
      rw [Finset.empty_union] at hrun₂
      rw [vacillatingRun_succ_of_one_le (filter_succ_empty (m + 2)) hinit_one] at hrun₁
      rcases Option.map_eq_some_iff.mp hrun₁ with ⟨ss₀, hss₀, rfl⟩
      have hnot_both : ¬ ((0 : Fin (m + 2)) ∈ ss₀.toFinset ∧ (1 : Fin (m + 2)) ∈ ss₀.toFinset) := by
        rintro ⟨h0, h1⟩
        have hsub2 : ss₂.toFinset ⊆ {0} := fun s hs ↦ by
          have hs012 := toFinset_subset_zero_one_two_of_le_one (by simp [ha_le]) hrun₂ hs
          have hdisj := Finset.disjoint_left.mp (vacillatingRun_disjoint_occ hrun₂) hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs012 ⊢
          rcases hs012 with rfl | rfl | rfl
          · rfl
          · exact absurd (List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨0, List.mem_toFinset.mp h0, rfl⟩)) hdisj
          · exact absurd (List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨1, List.mem_toFinset.mp h1, by ext; simp⟩)) hdisj
        have hcard2 : ss₂.toFinset.card = 2 := by
          rw [List.toFinset_card_of_nodup (vacillatingRun_nodup hrun₂),
            vacillatingRun_length hrun₂]; rfl
        have hle1 := Finset.card_le_card hsub2; simp [hcard2] at hle1
      obtain ⟨s_last, hstep_last⟩ := vacillatingStep_zero_isSome_of_not_and hnot_both
      rw [hg_eq]; refine ⟨ss₀ ++ [s_last],
        vacillatingRun_append_eq_some_iff.mpr ⟨ss₀, [s_last], hss₀, ?_, rfl⟩⟩
      rw [Finset.empty_union, vacillatingRun_cons_cons_eq_some_iff]
      exact ⟨hstep_last, vacillatingRun_nil 1 _⟩
  · have hg_ge1 : ∀ p ∈ List.ofFn g, 1 ≤ p.1 := fun p hp ↦ by
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hp
      have hle : (g (Fin.last (m + 1))).1 ≤ (g c).1 := hanti_g (Fin.le_last c)
      have hne : (g (Fin.last (m + 1))).1 ≠ 0 := fun h ↦ hg_last (Fin.ext h); omega
    rcases vacillatingRun_append_eq_some_iff.mp hrun_x with ⟨ss₁, _, hrun₁, _, _⟩
    rw [vacillatingRun_succ_of_one_le (filter_succ_empty (m + 2)) hg_ge1] at hrun₁
    rcases Option.map_eq_some_iff.mp hrun₁ with ⟨ss_g, hss_g, _⟩; exact ⟨ss_g, hss_g⟩

private lemma run_piece1_endOneOne {m : ℕ} {g : Fin (m + 2) → Fin (m + 2)}
    (hg : g ∈ nonIncreasingVacillatingEndOneOne (m + 2)) :
    (Fin.snoc (Fin.succ ∘ g) (1 : Fin (m + 3))) ∈ nonIncreasingVacillating (m + 3) := by
  obtain ⟨_, ss₀, hrun₀, hset₀⟩ := run_init_of_mem_endOneOne hg
  obtain ⟨hg_ni, hpen, hlast⟩ := mem_nonIncreasingVacillatingEndOneOne_add_two.mp hg
  have hanti_g := (mem_nonIncreasingVacillating.mp hg_ni).2
  have hanti_y : Antitone (Fin.snoc (Fin.succ ∘ g) (1 : Fin (m + 3))) :=
    antitone_snoc (fun _ _ h ↦ Fin.succ_le_succ_iff.mpr (hanti_g h))
      (fun _ ↦ Fin.le_def.mpr (by simp))
  refine mem_nonIncreasingVacillating.mpr
    ⟨isVacillatingParkingFunction_iff_exists_vacillatingRun.mpr ?_, hanti_y⟩
  rw [ofFn_snoc, ofFn_comp_succ, ofFn_snoc2_eq g hpen hlast, List.map_append, List.append_assoc]
  let two3 : Fin (m + 3) := ⟨2, by omega⟩
  refine ⟨ss₀ ++ [1, 0, two3],
    vacillatingRun_append_eq_some_iff.mpr ⟨ss₀, [1, 0, two3], hrun₀, ?_, rfl⟩⟩
  rw [Finset.empty_union, hset₀,
    show ([0, 0].map Fin.succ ++ [1] : List (Fin (m + 3))) = [1, 1, 1] from rfl]
  let occ₃ : Finset (Fin (m + 3)) := Finset.univ \ {0, 1, two3}
  have hsub1 : (⟨(1 : Fin (m + 3)).1 - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (1 : Fin (m + 3)).2⟩ : Fin (m + 3)) = 0 := by ext; simp
  have hadd2 : (1 : Fin (m + 3)).1 + 1 < m + 3 := by simp
  have h2_eq : (⟨(1 : Fin (m + 3)).1 + 1, hadd2⟩ : Fin (m + 3)) = two3 := by ext; simp [two3]
  rw [vacillatingRun_cons_cons_eq_some_iff, vacillatingRun_cons_cons_eq_some_iff,
    vacillatingRun_cons_cons_eq_some_iff]
  refine ⟨vacillatingStep_of_notMem 1 (by simp), ?_, ?_, vacillatingRun_nil 1 _⟩
  · have hstep' := vacillatingStep_of_mem_of_sub_notMem 1 (Finset.mem_insert_self 1 occ₃) (by simp)
      (by rw [hsub1]; simp [occ₃]); rwa [hsub1] at hstep'
  · have hstep' := vacillatingStep_of_mem_of_sub_mem_of_add_notMem 1
      (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 occ₃)) (by simp)
      (by rw [hsub1]; exact Finset.mem_insert_self 0 _) hadd2
      (by rw [h2_eq]; simp [occ₃, two3, Fin.ext_iff]); rwa [h2_eq] at hstep'

private lemma run_succ_snoc_of_notMem_endOneOne {m : ℕ} {g : Fin (m + 2) → Fin (m + 2)}
    (hg : g ∈ nonIncreasingVacillating (m + 2))
    (hnot : g ∉ nonIncreasingVacillatingEndOneOne (m + 2)) {a : Fin (m + 3)} (ha : a = 0 ∨ a = 1) :
    Fin.snoc (Fin.succ ∘ g) a ∈ nonIncreasingVacillating (m + 3) := by
  have hanti_g := (mem_nonIncreasingVacillating.mp hg).2
  have hanti_y : Antitone (Fin.snoc (Fin.succ ∘ g) a) :=
    antitone_snoc (fun _ _ h ↦ Fin.succ_le_succ_iff.mpr (hanti_g h)) fun c ↦ by
      rcases ha with rfl | rfl
      · exact Fin.zero_le _
      · exact Fin.le_def.mpr (by simp)
  obtain ⟨ss₁, hrun₁, hset₁⟩ := run_succ_of_notMem_endOneOne hg hnot
  refine mem_nonIncreasingVacillating.mpr
    ⟨isVacillatingParkingFunction_iff_exists_vacillatingRun.mpr ?_, hanti_y⟩
  rw [ofFn_snoc, ofFn_comp_succ]
  refine ⟨ss₁ ++ [0], vacillatingRun_append_eq_some_iff.mpr ⟨ss₁, [0], hrun₁, ?_, rfl⟩⟩
  rw [Finset.empty_union, hset₁, vacillatingRun_cons_cons_eq_some_iff]
  rcases ha with rfl | rfl
  · exact ⟨vacillatingStep_of_notMem 1 (by simp), vacillatingRun_nil 1 _⟩
  · have hsub1 : (⟨(1 : Fin (m + 3)).1 - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (1 : Fin (m + 3)).2⟩ : Fin (m + 3)) = 0 := by
      ext; simp
    have h1_mem : (1 : Fin (m + 3)) ∈ Finset.univ \ {0} := by
      simp [show (1 : Fin (m + 3)) ≠ 0 by intro h; have := congrArg Fin.val h; simp at this]
    have hstep' := vacillatingStep_of_mem_of_sub_notMem 1 h1_mem (by simp) (by rw [hsub1]; simp)
    rw [hsub1] at hstep'; exact ⟨hstep', vacillatingRun_nil 1 _⟩

private lemma card_filter_last_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    ((nonIncreasingVacillating (k + 1)).filter fun y ↦ y (Fin.last k) ≠ 0).card =
      (nonIncreasingVacillating k).card := by
  match k with
  | 0 => exact absurd hk (by decide)
  | 1 =>
    rw [card_nonIncreasingVacillating_one]
    have heq : ((nonIncreasingVacillating 2).filter fun y ↦ y (Fin.last 1) ≠ 0) = {fun _ ↦ 1} := by
      ext y; simp only [Finset.mem_filter, mem_nonIncreasingVacillating, Finset.mem_singleton]
      refine ⟨fun ⟨⟨_, hanti⟩, hne⟩ ↦ ?_, fun hy ↦ ?_⟩
      · funext c; have hy1 : y 1 = 1 := by
          have := (y 1).2; have : (y 1).1 ≠ 0 := fun h ↦ hne (Fin.ext h)
          ext; change (y 1).1 = 1; omega
        fin_cases c
        · have hle := hanti (by decide : (0 : Fin 2) ≤ 1); rw [hy1] at hle
          have := (y 0).2; ext; change (y 0).1 = 1; omega
        · exact hy1
      · subst hy; refine ⟨⟨isVacillatingParkingFunction_iff_exists_vacillatingRun.mpr ⟨[1, 0], ?_⟩,
          fun _ _ _ ↦ le_rfl⟩, by decide⟩
        change vacillatingRun 1 ∅ [1, 1] = some [1, 0]
        rw [vacillatingRun_cons_cons_eq_some_iff, vacillatingRun_cons_cons_eq_some_iff]
        exact ⟨vacillatingStep_of_notMem 1 (by simp),
          vacillatingStep_of_mem_of_sub_notMem 1 (by simp) (by decide) (by decide),
          vacillatingRun_nil 1 _⟩
    rw [heq, Finset.card_singleton]
  | m + 2 =>
    symm
    refine Finset.card_bij (fun (g : Fin (m + 2) → Fin (m + 2)) _ ↦ Fin.snoc (Fin.succ ∘ g) 1)
      (fun g hg ↦ Finset.mem_filter.mpr ⟨by
        by_cases hend : g ∈ nonIncreasingVacillatingEndOneOne (m + 2)
        · exact run_piece1_endOneOne hend
        · exact run_succ_snoc_of_notMem_endOneOne hg hend (Or.inr rfl), by
        simp [show (1 : Fin (m + 3)) ≠ 0 by intro h; have := congrArg Fin.val h; simp at this]⟩)
      (fun g₁ _ g₂ _ heq ↦ funext fun c ↦
        Fin.succ_injective _ (by simpa using congrFun heq c.castSucc))
      (fun x hx ↦ by
        obtain ⟨hx_ni, hx_ne⟩ := Finset.mem_filter.mp hx
        obtain ⟨hpark_x, hanti_x⟩ := mem_nonIncreasingVacillating.mp hx_ni
        have hlast_b := (mem_nonIncreasingVacillating_bounds hx_ni (Fin.last (m + 2))).2
        have hx_last : x (Fin.last (m + 2)) = 1 := by
          ext; change (x (Fin.last (m + 2))).1 = 1
          have : (x (Fin.last (m + 2))).1 ≠ 0 := fun h ↦ hx_ne (Fin.ext h)
          simp only [Fin.val_last] at hlast_b; omega
        have hx_ge1 : ∀ c : Fin (m + 3), 1 ≤ (x c).1 := fun c ↦ by
          have hle := hanti_x (Fin.le_last c); rw [hx_last] at hle; exact hle
        let g : Fin (m + 2) → Fin (m + 2) := fun c ↦
          ⟨(x c.castSucc).1 - 1, by have := (x c.castSucc).2; have := hx_ge1 c.castSucc; omega⟩
        have hxg : Fin.snoc (Fin.succ ∘ g) 1 = x := by
          funext c; refine Fin.lastCases (by simp [hx_last]) (fun c' ↦ ?_) c
          ext; simp only [Fin.snoc_castSucc, Function.comp_apply, Fin.val_succ, g]
          have := hx_ge1 c'.castSucc; omega
        have hanti_g : Antitone g := fun a b hab ↦ by
          simp only [Fin.le_def, g]; have := hanti_x (Fin.castSucc_le_castSucc_iff.mpr hab); omega
        obtain ⟨ss_x, hrun_x⟩ := isVacillatingParkingFunction_iff_exists_vacillatingRun.mp hpark_x
        rw [← hxg, ofFn_snoc, ofFn_comp_succ] at hrun_x
        refine ⟨g, pullback_succ_snoc hanti_g (Or.inr rfl) (fun _ _ c ↦ ?_) hrun_x, hxg⟩
        have hb := (mem_nonIncreasingVacillating_bounds hx_ni c.castSucc.castSucc.castSucc).1
        simp only [Fin.val_castSucc] at hb
        change 1 ≤ (x c.castSucc.castSucc.castSucc).1 - 1; omega)

private lemma card_piece2 (m : ℕ) :
    ((nonIncreasingVacillating (m + 3)).filter fun x ↦
      x (Fin.last (m + 1)).castSucc ≠ 0 ∧ x (Fin.last (m + 2)) = 0).card =
      (nonIncreasingVacillating (m + 2) \ nonIncreasingVacillatingEndOneOne (m + 2)).card := by
  symm
  refine Finset.card_bij (fun (g : Fin (m + 2) → Fin (m + 2)) _ ↦ Fin.snoc (Fin.succ ∘ g) 0)
    (fun g hg ↦ by
      obtain ⟨hg_ni, hg_not⟩ := Finset.mem_sdiff.mp hg
      exact Finset.mem_filter.mpr
        ⟨run_succ_snoc_of_notMem_endOneOne hg_ni hg_not (Or.inl rfl), by simp [Fin.succ_ne_zero]⟩)
    (fun g₁ _ g₂ _ heq ↦ funext fun c ↦
      Fin.succ_injective _ (by simpa using congrFun heq c.castSucc))
    (fun x hx ↦ by
      obtain ⟨hx_ni, hx_pen, hx_last⟩ := Finset.mem_filter.mp hx
      obtain ⟨hpark_x, hanti_x⟩ := mem_nonIncreasingVacillating.mp hx_ni
      have hx_ge1 : ∀ c : Fin (m + 2), 1 ≤ (x c.castSucc).1 := fun c ↦ by
        have hle := hanti_x (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last c))
        have : (x (Fin.last (m + 1)).castSucc).1 ≠ 0 := fun h ↦ hx_pen (Fin.ext h); omega
      let g : Fin (m + 2) → Fin (m + 2) := fun c ↦
        ⟨(x c.castSucc).1 - 1, by have := (x c.castSucc).2; have := hx_ge1 c; omega⟩
      have hxg : Fin.snoc (Fin.succ ∘ g) 0 = x := by
        funext c; refine Fin.lastCases (by simp [hx_last]) (fun c' ↦ ?_) c
        ext; simp only [Fin.snoc_castSucc, Function.comp_apply, Fin.val_succ, g]
        have := hx_ge1 c'; omega
      have hanti_g : Antitone g := fun a b hab ↦ by
        simp only [Fin.le_def, g]; have := hanti_x (Fin.castSucc_le_castSucc_iff.mpr hab); omega
      obtain ⟨ss_x, hrun_x⟩ := isVacillatingParkingFunction_iff_exists_vacillatingRun.mp hpark_x
      rw [← hxg, ofFn_snoc, ofFn_comp_succ] at hrun_x
      have hnot_both_zero : ¬ (g (Fin.last m).castSucc = 0 ∧ g (Fin.last (m + 1)) = 0) := by
        rintro ⟨hp, hl⟩
        rw [ofFn_snoc2_eq g hp hl, List.map_append, List.append_assoc] at hrun_x
        rcases vacillatingRun_append_eq_some_iff.mp hrun_x with ⟨_, ss₃, _, hrun₃, _⟩
        rw [show ([0, 0].map Fin.succ ++ [0] : List (Fin (m + 3))) = [1, 1, 0] from rfl,
          vacillatingRun_one_one_zero_eq_none] at hrun₃; cases hrun₃
      have hg_ni := pullback_succ_snoc hanti_g (Or.inl rfl)
        (fun hp hl ↦ absurd ⟨hp, hl⟩ hnot_both_zero) hrun_x
      refine ⟨g, Finset.mem_sdiff.mpr ⟨hg_ni, fun hend ↦ hnot_both_zero ?_⟩, hxg⟩
      exact (mem_nonIncreasingVacillatingEndOneOne_add_two.mp hend).2)

private lemma card_piece3 (m : ℕ) :
    ((nonIncreasingVacillating (m + 3)).filter fun x ↦
      x (Fin.last (m + 1)).castSucc = 0 ∧ x (Fin.last (m + 2)) = 0 ∧
        (x ⟨m, by omega⟩).1 = 2).card =
      (nonIncreasingVacillatingEndOneOne (m + 2)).card := by
  symm; let two3 : Fin (m + 3) := ⟨2, by omega⟩
  let phi : (Fin (m + 2) → Fin (m + 2)) → (Fin (m + 3) → Fin (m + 3)) := fun g ↦
    Fin.snoc (Fin.snoc (Fin.snoc (fun c : Fin m ↦ (g c.castSucc.castSucc).succ) two3) 0) 0
  have hm_idx : (⟨m, by omega⟩ : Fin (m + 3)) = (Fin.last m).castSucc.castSucc := by ext; simp
  refine Finset.card_bij (fun g _ ↦ phi g) (fun g hg ↦ ?_) (fun g₁ hg₁ g₂ hg₂ heq ↦ ?_)
    (fun x hx ↦ ?_)
  · obtain ⟨h2le, ss₀, hrun₀, hset₀⟩ := run_init_of_mem_endOneOne hg
    obtain ⟨hg_ni, _, _⟩ := mem_nonIncreasingVacillatingEndOneOne_add_two.mp hg
    have hanti_g := (mem_nonIncreasingVacillating.mp hg_ni).2
    have hanti_phi : Antitone (phi g) := antitone_snoc (antitone_snoc (antitone_snoc
      (fun _ _ h ↦ Fin.succ_le_succ_iff.mpr
        (hanti_g (Fin.castSucc_le_castSucc_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr h))))
      (fun c ↦ Fin.le_def.mpr (by
        have h2c : 2 ≤ (g c.castSucc.castSucc).1 := h2le c
        have h2v : (two3 : Fin (m + 3)).1 = 2 := by simp [two3]
        change (two3 : Fin (m + 3)).1 ≤ (g c.castSucc.castSucc).1 + 1; omega)))
      (fun _ ↦ Fin.zero_le _)) (fun _ ↦ Fin.zero_le _)
    refine Finset.mem_filter.mpr ⟨mem_nonIncreasingVacillating.mpr ⟨?_, hanti_phi⟩,
      by rw [hm_idx]; simp [phi, two3]⟩
    rw [isVacillatingParkingFunction_iff_exists_vacillatingRun]
    have hofFn : List.ofFn (phi g) =
        (List.ofFn fun c : Fin m ↦ g c.castSucc.castSucc).map Fin.succ ++ [two3, 0, 0] := by
      dsimp only [phi]; rw [ofFn_snoc, ofFn_snoc, ofFn_snoc, List.append_assoc,
        List.append_assoc, List.singleton_append, List.singleton_append]
      congr 1; rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]; rfl
    rw [hofFn]; refine ⟨ss₀ ++ [two3, 0, 1],
      vacillatingRun_append_eq_some_iff.mpr ⟨ss₀, [two3, 0, 1], hrun₀, ?_, rfl⟩⟩
    rw [Finset.empty_union, hset₀, vacillatingRun_cons_cons_eq_some_iff]
    exact ⟨vacillatingStep_of_notMem 1 (by simp [two3]), vacillatingRun_two_zeros_iff.mpr
      ⟨by simp [two3, Fin.ext_iff], by simp [two3, Fin.ext_iff], rfl⟩⟩
  · obtain ⟨_, hp₁, hl₁⟩ := mem_nonIncreasingVacillatingEndOneOne_add_two.mp hg₁
    obtain ⟨_, hp₂, hl₂⟩ := mem_nonIncreasingVacillatingEndOneOne_add_two.mp hg₂
    funext c; refine Fin.lastCases (by simp [hl₁, hl₂]) (fun c₁ ↦ ?_) c
    refine Fin.lastCases (by simp [hp₁, hp₂]) (fun c₂ ↦ ?_) c₁
    exact Fin.succ_injective _ (by simpa [phi] using congrFun heq c₂.castSucc.castSucc.castSucc)
  · obtain ⟨hx_ni, hx_pen, hx_last, hx_m⟩ := Finset.mem_filter.mp hx
    obtain ⟨hpark_x, hanti_x⟩ := mem_nonIncreasingVacillating.mp hx_ni
    have hx_m_eq : x (Fin.last m).castSucc.castSucc = two3 := by ext; rw [← hm_idx]; exact hx_m
    have hx_ge2 : ∀ c : Fin m, 2 ≤ (x c.castSucc.castSucc.castSucc).1 := fun c ↦ by
      have hle := hanti_x (Fin.castSucc_le_castSucc_iff.mpr
        (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last c.castSucc)))
      rw [hx_m_eq] at hle; exact hle
    let g_init : Fin m → Fin (m + 2) := fun c ↦
      ⟨(x c.castSucc.castSucc.castSucc).1 - 1, by
        have := (x c.castSucc.castSucc.castSucc).2; have := hx_ge2 c; omega⟩
    let g : Fin (m + 2) → Fin (m + 2) := Fin.snoc (Fin.snoc g_init 0) 0
    have hphi_g : phi g = x := by
      funext c; refine Fin.lastCases (by simp [phi, hx_last]) (fun c₁ ↦ ?_) c
      refine Fin.lastCases (by simp [phi, hx_pen]) (fun c₂ ↦ ?_) c₁
      refine Fin.lastCases (by simp [phi, hx_m_eq]) (fun c₃ ↦ ?_) c₂
      ext; simp only [phi, g, Fin.snoc_castSucc, Fin.val_succ, g_init]
      have := hx_ge2 c₃
      change (x c₃.castSucc.castSucc.castSucc).1 - 1 + 1 = (x c₃.castSucc.castSucc.castSucc).1
      omega
    have hanti_g : Antitone g := antitone_snoc (antitone_snoc (fun a b hab ↦ by
      simp only [Fin.le_def, g_init]
      have := hanti_x (Fin.castSucc_le_castSucc_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr
        (Fin.castSucc_le_castSucc_iff.mpr hab))); omega)
      (fun _ ↦ Fin.zero_le _)) (fun _ ↦ Fin.zero_le _)
    refine ⟨g, mem_nonIncreasingVacillatingEndOneOne_add_two.mpr
      ⟨mem_nonIncreasingVacillating.mpr ⟨?_, hanti_g⟩, by simp [g], by simp [g]⟩, hphi_g⟩
    obtain ⟨ss_x, hrun_x⟩ := isVacillatingParkingFunction_iff_exists_vacillatingRun.mp hpark_x
    have hx_ofFn : List.ofFn x = (List.ofFn g_init).map Fin.succ ++ [two3, 0, 0] := by
      rw [← hphi_g]; dsimp only [phi]
      rw [ofFn_snoc, ofFn_snoc, ofFn_snoc, List.append_assoc, List.append_assoc,
        List.singleton_append, List.singleton_append]
      congr 1; rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]; congr 1; funext c; simp [g]
    rw [hx_ofFn] at hrun_x
    rcases vacillatingRun_append_eq_some_iff.mp hrun_x with ⟨ss₁, ss₃, hrun₁, hrun₃, _⟩
    rw [Finset.empty_union] at hrun₃
    rcases vacillatingRun_cons_eq_some_iff.mp hrun₃ with ⟨s_m, _, hstep_m, hrun_z, _⟩
    obtain ⟨_, h1_ins, -⟩ := vacillatingRun_two_zeros_iff.mp hrun_z
    have hg_one : ∀ p ∈ List.ofFn g_init, 1 ≤ p.1 := fun p hp ↦ by
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hp; have := hx_ge2 c; simp only [g_init]; omega
    rw [vacillatingRun_succ_of_one_le (filter_succ_empty (m + 2)) hg_one] at hrun₁
    rcases Option.map_eq_some_iff.mp hrun₁ with ⟨ss₀, hss₀, rfl⟩
    have h0_not : (0 : Fin (m + 2)) ∉ ss₀.toFinset := fun h0 ↦
      h1_ins (Finset.mem_insert_of_mem
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨0, List.mem_toFinset.mp h0, rfl⟩)))
    have h2_not_ss₁ : two3 ∉ (ss₀.map Fin.succ).toFinset := fun h2m ↦ by
      have hsub_cand : (⟨two3.1 - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) two3.2⟩ : Fin (m + 3)) = 1 := by ext; simp [two3]
      have hstep' := vacillatingStep_of_mem_of_sub_notMem 1 h2m
        (show 1 ≤ two3.1 by change 1 ≤ 2; omega)
        (by rw [hsub_cand]; exact fun hm1 ↦ h1_ins (Finset.mem_insert_of_mem hm1))
      rw [hsub_cand] at hstep'; obtain ⟨rfl⟩ := Option.some.inj (hstep_m.symm.trans hstep')
      exact h1_ins (Finset.mem_insert_self 1 _)
    have h1_not : (1 : Fin (m + 2)) ∉ ss₀.toFinset := fun h1 ↦
      h2_not_ss₁ (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨1, List.mem_toFinset.mp h1, by ext; simp [two3]⟩))
    rw [isVacillatingParkingFunction_iff_exists_vacillatingRun]
    have hg_ofFn : List.ofFn g = List.ofFn g_init ++ [0, 0] := by
      dsimp only [g]; rw [ofFn_snoc, ofFn_snoc, List.append_assoc]; rfl
    rw [hg_ofFn]; refine ⟨ss₀ ++ [0, 1],
      vacillatingRun_append_eq_some_iff.mpr ⟨ss₀, [0, 1], hss₀, ?_, rfl⟩⟩
    rw [Finset.empty_union]; exact vacillatingRun_two_zeros_iff.mpr ⟨h0_not, h1_not, rfl⟩

private lemma card_piece4 {m : ℕ} (hm : 1 ≤ m) :
    ((nonIncreasingVacillating (m + 3)).filter fun x ↦
      x (Fin.last (m + 1)).castSucc = 0 ∧ x (Fin.last (m + 2)) = 0 ∧
        (x ⟨m, by omega⟩).1 ≠ 2).card =
      (nonIncreasingVacillating m).card := by
  rw [← card_filter_last_ne_zero hm]; symm
  let psi : (Fin (m + 1) → Fin (m + 1)) → (Fin (m + 3) → Fin (m + 3)) := fun y ↦
    Fin.snoc (Fin.snoc (fun c : Fin (m + 1) ↦ (y c).succ.succ) 0) 0
  have hm_idx : (⟨m, by omega⟩ : Fin (m + 3)) = (Fin.last m).castSucc.castSucc := by ext; simp
  refine Finset.card_bij (fun y _ ↦ psi y) (fun y hy ↦ ?_) (fun y₁ _ y₂ _ heq ↦ funext fun c ↦
    Fin.succ_injective _ (Fin.succ_injective _ (by
      have hc := congrFun heq c.castSucc.castSucc; simpa [psi] using hc))) (fun x hx ↦ ?_)
  · obtain ⟨hy_ni, hy_ne⟩ := Finset.mem_filter.mp hy
    obtain ⟨hpark_y, hanti_y⟩ := mem_nonIncreasingVacillating.mp hy_ni
    have hy_last_b := (mem_nonIncreasingVacillating_bounds hy_ni (Fin.last m)).2
    have hy_last_val : (y (Fin.last m)).1 = 1 := by
      have : (y (Fin.last m)).1 ≠ 0 := fun h ↦ hy_ne (Fin.ext h)
      simp only [Fin.val_last] at hy_last_b; omega
    have hy_ge1 : ∀ p ∈ List.ofFn y, 1 ≤ p.1 := fun p hp ↦ by
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hp
      have hle : (y (Fin.last m)).1 ≤ (y c).1 := hanti_y (Fin.le_last c)
      change 1 ≤ (y c).1; omega
    have hanti_psi : Antitone (psi y) := antitone_snoc (antitone_snoc
      (fun _ _ h ↦ Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr (hanti_y h)))
      (fun _ ↦ Fin.zero_le _)) (fun _ ↦ Fin.zero_le _)
    obtain ⟨ss_y, hrun_y⟩ := isVacillatingParkingFunction_iff_exists_vacillatingRun.mp hpark_y
    have hlift₁ := vacillatingRun_succ_of_one_le (filter_succ_empty (m + 1)) hy_ge1
    rw [hrun_y, Option.map_some] at hlift₁
    have hge1_succ : ∀ p ∈ (List.ofFn y).map Fin.succ, 1 ≤ p.1 := by
      intro p hp; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; simp
    have hlift₂ := vacillatingRun_succ_of_one_le (filter_succ_empty (m + 2)) hge1_succ
    rw [hlift₁, Option.map_some, List.map_map, List.map_map] at hlift₂
    refine Finset.mem_filter.mpr ⟨mem_nonIncreasingVacillating.mpr ⟨?_, hanti_psi⟩,
      by rw [hm_idx]; simp [psi, hy_last_val]⟩
    rw [isVacillatingParkingFunction_iff_exists_vacillatingRun]
    have hofFn : List.ofFn (psi y) = (List.ofFn y).map (Fin.succ ∘ Fin.succ) ++ [0, 0] := by
      dsimp only [psi]; rw [ofFn_snoc, ofFn_snoc, List.append_assoc, List.singleton_append]
      congr 1; rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]; rfl
    rw [hofFn]; refine ⟨ss_y.map (Fin.succ ∘ Fin.succ) ++ [0, 1],
      vacillatingRun_append_eq_some_iff.mpr ⟨_, [0, 1], hlift₂, ?_, rfl⟩⟩
    rw [Finset.empty_union]
    refine vacillatingRun_two_zeros_iff.mpr ⟨by simp [Function.comp_def], ?_, rfl⟩
    rw [list_toFinset_map, Finset.mem_image]
    rintro ⟨u, _, heq⟩; have := congrArg Fin.val heq; simp at this
  · obtain ⟨hx_ni, hx_pen, hx_last, hx_m_ne2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hpark_x, hanti_x⟩ := mem_nonIncreasingVacillating.mp hx_ni
    obtain ⟨ss_x, hrun_x⟩ := isVacillatingParkingFunction_iff_exists_vacillatingRun.mp hpark_x
    have hm_b := mem_nonIncreasingVacillating_bounds hx_ni ⟨m, by omega⟩
    let init4 : Fin (m + 1) → Fin (m + 3) := fun c ↦ x c.castSucc.castSucc
    have hx_split : List.ofFn x = List.ofFn init4 ++ [0, 0] := ofFn_snoc2_eq x hx_pen hx_last
    have hx_m_ne1 : (x ⟨m, by omega⟩).1 ≠ 1 := fun hm1 ↦ by
      have h4_eq : List.ofFn init4 =
          List.ofFn (fun c : Fin m ↦ x c.castSucc.castSucc.castSucc) ++ [1] := by
        conv_lhs => rw [eq_snoc_init init4]
        rw [show init4 (Fin.last m) = 1 by
          change x (Fin.last m).castSucc.castSucc = 1; rw [← hm_idx]; ext; simpa using hm1,
          ofFn_snoc]
      rw [hx_split, h4_eq, List.append_assoc] at hrun_x
      rcases vacillatingRun_append_eq_some_iff.mp hrun_x with ⟨ss₀, ss₃, _, hrun₃, _⟩
      rw [Finset.empty_union,
        show ([1] ++ [0, 0] : List (Fin (m + 3))) = [1, 0, 0] from rfl] at hrun₃
      rcases vacillatingRun_cons_eq_some_iff.mp hrun₃ with ⟨s_m, _, hstep_m, hrun_z, _⟩
      obtain ⟨_, h1_ins, -⟩ := vacillatingRun_two_zeros_iff.mp hrun_z
      rw [vacillatingStep_of_notMem 1 (fun hm' ↦ h1_ins (Finset.mem_insert_of_mem hm'))] at hstep_m
      obtain ⟨rfl⟩ := Option.some.inj hstep_m.symm; exact h1_ins (Finset.mem_insert_self 1 _)
    have hx_m_eq3 : (x ⟨m, by omega⟩).1 = 3 := by
      have hb1 : (m + 3) - (m + 1) ≤ (x ⟨m, by omega⟩).1 + 1 := hm_b.1
      have hb2 : (x ⟨m, by omega⟩).1 + 1 ≤ (m + 3) + 2 - (m + 1) := hm_b.2; omega
    have hx_ge3 : ∀ c : Fin (m + 1), 3 ≤ (init4 c).1 := fun c ↦ by
      have hle := hanti_x (Fin.castSucc_le_castSucc_iff.mpr
        (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last c)))
      change (x (Fin.last m).castSucc.castSucc).1 ≤ (init4 c).1 at hle
      rwa [← hm_idx, hx_m_eq3] at hle
    let y : Fin (m + 1) → Fin (m + 1) := fun c ↦
      ⟨(init4 c).1 - 2, by have := (init4 c).2; have := hx_ge3 c; omega⟩
    have hpsi_y : psi y = x := by
      funext c; refine Fin.lastCases (by simp [psi, hx_last]) (fun c₁ ↦ ?_) c
      refine Fin.lastCases (by simp [psi, hx_pen]) (fun c₂ ↦ ?_) c₁
      ext; simp only [psi, Fin.snoc_castSucc, Fin.val_succ, y]
      have h3c : 3 ≤ (x c₂.castSucc.castSucc).1 := hx_ge3 c₂
      change (x c₂.castSucc.castSucc).1 - 2 + 1 + 1 = (x c₂.castSucc.castSucc).1; omega
    have hanti_y : Antitone y := fun a b hab ↦ by
      simp only [Fin.le_def, y, init4]
      have := hanti_x (Fin.castSucc_le_castSucc_iff.mpr (Fin.castSucc_le_castSucc_iff.mpr hab))
      omega
    have hy_last_ne : y (Fin.last m) ≠ 0 := fun h0 ↦ by
      have hval : (init4 (Fin.last m)).1 - 2 = 0 := congrArg Fin.val h0
      have h3 : (init4 (Fin.last m)).1 = 3 := by
        change (x (Fin.last m).castSucc.castSucc).1 = 3; rw [← hm_idx, hx_m_eq3]
      omega
    refine ⟨y, Finset.mem_filter.mpr ⟨mem_nonIncreasingVacillating.mpr ⟨?_, hanti_y⟩, hy_last_ne⟩,
      hpsi_y⟩
    have h4_map : List.ofFn init4 = ((List.ofFn y).map Fin.succ).map Fin.succ := by
      rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map, List.map_map]
      congr 1; funext c; ext; simp only [Function.comp_apply, Fin.val_succ, y]
      have := hx_ge3 c; omega
    rw [hx_split, h4_map] at hrun_x
    rcases vacillatingRun_append_eq_some_iff.mp hrun_x with ⟨ss₂, _, hrun₂, _, _⟩
    have hy_ge1 : ∀ p ∈ List.ofFn y, 1 ≤ p.1 := fun p hp ↦ by
      obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hp; have := hx_ge3 c; simp only [y]; omega
    have hge1_succ : ∀ p ∈ (List.ofFn y).map Fin.succ, 1 ≤ p.1 := by
      intro p hp; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; simp
    rw [vacillatingRun_succ_of_one_le (filter_succ_empty (m + 2)) hge1_succ] at hrun₂
    rcases Option.map_eq_some_iff.mp hrun₂ with ⟨ss₁, hrun₁, _⟩
    rw [vacillatingRun_succ_of_one_le (filter_succ_empty (m + 1)) hy_ge1] at hrun₁
    rcases Option.map_eq_some_iff.mp hrun₁ with ⟨ss₀, hrun₀, _⟩
    exact isVacillatingParkingFunction_iff_exists_vacillatingRun.mpr ⟨ss₀, hrun₀⟩

/-- For `n ≥ 4`, the number of non-increasing vacillating parking functions of length `n`
satisfies `|\mathrm{VPF}_n^\downarrow| = 2 |\mathrm{VPF}_{n - 1}^\downarrow| +
|\mathrm{VPF}_{n - 3}^\downarrow|`. -/
theorem card_nonIncreasingVacillating_recurrence {n : ℕ} (hn : 4 ≤ n) :
    (nonIncreasingVacillating n).card =
      2 * (nonIncreasingVacillating (n - 1)).card +
        (nonIncreasingVacillating (n - 3)).card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hm : 1 ≤ m := by omega
  let S := nonIncreasingVacillating (m + 3)
  have h1 := S.card_filter_add_card_filter_not fun x ↦ x (Fin.last (m + 2)) = 0
  let S₀ := S.filter fun x ↦ x (Fin.last (m + 2)) = 0
  have h2 := S₀.card_filter_add_card_filter_not fun x ↦ x (Fin.last (m + 1)).castSucc = 0
  let S₀₀ := S₀.filter fun x ↦ x (Fin.last (m + 1)).castSucc = 0
  have h3 := S₀₀.card_filter_add_card_filter_not fun x ↦ (x ⟨m, by omega⟩).1 = 2
  have hP₁ : (S.filter fun x ↦ ¬ x (Fin.last (m + 2)) = 0).card =
      (nonIncreasingVacillating (m + 2)).card := card_filter_last_ne_zero (by omega : 1 ≤ m + 2)
  have hP₂ : (S₀.filter fun x ↦ ¬ x (Fin.last (m + 1)).castSucc = 0).card =
      (nonIncreasingVacillating (m + 2) \ nonIncreasingVacillatingEndOneOne (m + 2)).card := by
    rw [← card_piece2 m]; congr 1; ext x; simp only [S₀, Finset.mem_filter]; tauto
  have hP₃ : (S₀₀.filter fun x ↦ (x ⟨m, by omega⟩).1 = 2).card =
      (nonIncreasingVacillatingEndOneOne (m + 2)).card := by
    rw [← card_piece3 m]; congr 1; ext x; simp only [S₀₀, S₀, Finset.mem_filter]; tauto
  have hP₄ : (S₀₀.filter fun x ↦ ¬ (x ⟨m, by omega⟩).1 = 2).card =
      (nonIncreasingVacillating m).card := by
    rw [← card_piece4 hm]; congr 1; ext x; simp only [S₀₀, S₀, Finset.mem_filter]; tauto
  have hsdiff := Finset.card_sdiff_add_card_eq_card
    (nonIncreasingVacillatingEndOneOne_subset (m + 2))
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 3 = m by omega]; change S.card = _
  rw [← h1, ← h2, ← h3, hP₁, hP₂, hP₃, hP₄]; omega

/-- Evaluation `|\mathrm{VPF}_4^\downarrow| = 13`. -/
theorem card_nonIncreasingVacillating_four : (nonIncreasingVacillating 4).card = 13 := by
  rw [card_nonIncreasingVacillating_recurrence (by decide),
    card_nonIncreasingVacillating_three, card_nonIncreasingVacillating_one]

/-- Evaluation `|\mathrm{VPF}_5^\downarrow| = 29`. -/
theorem card_nonIncreasingVacillating_five : (nonIncreasingVacillating 5).card = 29 := by
  rw [card_nonIncreasingVacillating_recurrence (by decide),
    card_nonIncreasingVacillating_four, card_nonIncreasingVacillating_two]

/-! ### Cubic roots, partial-fraction coefficients, and closed formula -/

/-- Partial-fraction coefficient `\Delta_1 = (r^3 + r^2) / (2 r^3 + 1)` associated with the real
root `r` of `x^3 + 2x - 1`. -/
noncomputable def nonIncreasingDelta1 (r : ℝ) : ℝ := (r ^ 3 + r ^ 2) / (2 * r ^ 3 + 1)

theorem nonIncreasingDelta1_def (r : ℝ) :
    nonIncreasingDelta1 r = (r ^ 3 + r ^ 2) / (2 * r ^ 3 + 1) := by rfl

/-- Partial-fraction coefficient `\Delta_2` associated with the complex root `\alpha + \beta i`
of `x^3 + 2x - 1`. -/
noncomputable def nonIncreasingDelta2 (r α β : ℝ) : ℂ :=
  (((α ^ 2 - β ^ 2 + α : ℝ) : ℂ) + ((β * (2 * α + 1) : ℝ) : ℂ) * Complex.I) /
    (((-2 * β ^ 2 : ℝ) : ℂ) + ((2 * (α - r) * β : ℝ) : ℂ) * Complex.I)

theorem nonIncreasingDelta2_def (r α β : ℝ) : nonIncreasingDelta2 r α β =
    (((α ^ 2 - β ^ 2 + α : ℝ) : ℂ) + ((β * (2 * α + 1) : ℝ) : ℂ) * Complex.I) /
      (((-2 * β ^ 2 : ℝ) : ℂ) + ((2 * (α - r) * β : ℝ) : ℂ) * Complex.I) := by rfl

/-- Partial-fraction coefficient `\Delta_3` associated with the conjugate complex root
`\alpha - \beta i` of `x^3 + 2x - 1`. -/
noncomputable def nonIncreasingDelta3 (r α β : ℝ) : ℂ :=
  (((α ^ 2 - β ^ 2 + α : ℝ) : ℂ) - ((β * (2 * α + 1) : ℝ) : ℂ) * Complex.I) /
    (((-2 * β ^ 2 : ℝ) : ℂ) - ((2 * (α - r) * β : ℝ) : ℂ) * Complex.I)

theorem nonIncreasingDelta3_def (r α β : ℝ) :
    nonIncreasingDelta3 r α β =
      (((α ^ 2 - β ^ 2 + α : ℝ) : ℂ) - ((β * (2 * α + 1) : ℝ) : ℂ) * Complex.I) /
        (((-2 * β ^ 2 : ℝ) : ℂ) - ((2 * (α - r) * β : ℝ) : ℂ) * Complex.I) := by rfl

private lemma strictMono_cubic : StrictMono fun r : ℝ ↦ r ^ 3 + 2 * r - 1 := fun a b hab ↦ by
  have h1 : 0 ≤ (a + b / 2) ^ 2 := sq_nonneg _; have h2 : 0 ≤ b ^ 2 := sq_nonneg _; nlinarith

/-- The cubic polynomial `x^3 + 2x - 1` has a unique real root. -/
theorem existsUnique_cubic_real_root : ∃! r : ℝ, r ^ 3 + 2 * r - 1 = 0 := by
  have hcont : Continuous fun r : ℝ ↦ r ^ 3 + 2 * r - 1 := by fun_prop
  have hivt : (0 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ 3 + 2 * 0 - 1) ((1 : ℝ) ^ 3 + 2 * 1 - 1) := by norm_num
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hivt
  exact ⟨r, hr, fun _ hy ↦ strictMono_cubic.injective (hy.trans hr.symm)⟩

/-- The unique real root `r ∈ (0, 1)` of `x^3 + 2x - 1 = 0`. -/
noncomputable def nonIncreasingCubicRealRoot : ℝ := existsUnique_cubic_real_root.choose

/-- Defining equation `r^3 + 2r - 1 = 0` for
`Papers.arxiv_2402_02538.nonIncreasingCubicRealRoot`. -/
theorem nonIncreasingCubicRealRoot_spec :
    nonIncreasingCubicRealRoot ^ 3 + 2 * nonIncreasingCubicRealRoot - 1 = 0 :=
  existsUnique_cubic_real_root.choose_spec.1

/-- Any real root of `x^3 + 2x - 1 = 0` equals
`Papers.arxiv_2402_02538.nonIncreasingCubicRealRoot`. -/
theorem nonIncreasingCubicRealRoot_unique {r : ℝ} (hr : r ^ 3 + 2 * r - 1 = 0) :
    r = nonIncreasingCubicRealRoot := existsUnique_cubic_real_root.choose_spec.2 r hr

/-- Positivity `0 < r` of `Papers.arxiv_2402_02538.nonIncreasingCubicRealRoot`. -/
theorem nonIncreasingCubicRealRoot_pos : 0 < nonIncreasingCubicRealRoot := by
  by_contra hle; have h := strictMono_cubic.monotone (not_lt.mp hle)
  linarith [nonIncreasingCubicRealRoot_spec]

/-- Upper bound `r < 1` on `Papers.arxiv_2402_02538.nonIncreasingCubicRealRoot`. -/
theorem nonIncreasingCubicRealRoot_lt_one : nonIncreasingCubicRealRoot < 1 := by
  by_contra hge; have h := strictMono_cubic.monotone (not_lt.mp hge)
  linarith [nonIncreasingCubicRealRoot_spec]

/-- Nonvanishing of `Papers.arxiv_2402_02538.nonIncreasingCubicRealRoot`. -/
theorem nonIncreasingCubicRealRoot_ne_zero : nonIncreasingCubicRealRoot ≠ 0 :=
  nonIncreasingCubicRealRoot_pos.ne'

/-- Nonvanishing of the denominator `2 r^3 + 1` of `\Delta_1` at `nonIncreasingCubicRealRoot`. -/
theorem two_mul_nonIncreasingCubicRealRoot_pow_three_add_one_ne_zero :
    2 * nonIncreasingCubicRealRoot ^ 3 + 1 ≠ 0 := by
  have h := nonIncreasingCubicRealRoot_pos; positivity

/-- Real part `\alpha = -r / 2` of the complex conjugate roots `\alpha \pm \beta i` of
`x^3 + 2x - 1`. -/
noncomputable def nonIncreasingCubicRe : ℝ := -nonIncreasingCubicRealRoot / 2

theorem nonIncreasingCubicRe_def :
    nonIncreasingCubicRe = -nonIncreasingCubicRealRoot / 2 := by rfl

/-- Positive imaginary part `\beta = \sqrt{\frac{3}{4} r^2 + 2}` of the complex conjugate root
`\alpha + \beta i` of `x^3 + 2x - 1`. -/
noncomputable def nonIncreasingCubicIm : ℝ :=
  Real.sqrt (3 / 4 * nonIncreasingCubicRealRoot ^ 2 + 2)

theorem nonIncreasingCubicIm_def :
    nonIncreasingCubicIm = Real.sqrt (3 / 4 * nonIncreasingCubicRealRoot ^ 2 + 2) := by rfl

/-- Positivity `0 < \beta` of `Papers.arxiv_2402_02538.nonIncreasingCubicIm`. -/
theorem nonIncreasingCubicIm_pos : 0 < nonIncreasingCubicIm := by
  rw [nonIncreasingCubicIm_def]
  exact Real.sqrt_pos.mpr (by have := sq_nonneg nonIncreasingCubicRealRoot; linarith)

/-- Nonvanishing of `Papers.arxiv_2402_02538.nonIncreasingCubicIm`. -/
theorem nonIncreasingCubicIm_ne_zero : nonIncreasingCubicIm ≠ 0 := nonIncreasingCubicIm_pos.ne'

private lemma nonIncreasingCubicIm_sq_raw :
    nonIncreasingCubicIm ^ 2 = 3 / 4 * nonIncreasingCubicRealRoot ^ 2 + 2 := by
  rw [nonIncreasingCubicIm_def]
  exact Real.sq_sqrt (by have := sq_nonneg nonIncreasingCubicRealRoot; linarith)

/-- Vieta identity `\beta^2 = 1 / r - \alpha^2` relating the real and complex conjugate roots of
`x^3 + 2x - 1`. -/
theorem nonIncreasingCubicIm_sq :
    nonIncreasingCubicIm ^ 2 = 1 / nonIncreasingCubicRealRoot - nonIncreasingCubicRe ^ 2 := by
  have hr := nonIncreasingCubicRealRoot_ne_zero
  rw [nonIncreasingCubicIm_sq_raw, nonIncreasingCubicRe_def]; field_simp
  have hspec := nonIncreasingCubicRealRoot_spec
  calc nonIncreasingCubicRealRoot * 2 ^ 2 * (3 * nonIncreasingCubicRealRoot ^ 2 + 4 * 2)
      = 4 * (3 * nonIncreasingCubicRealRoot ^ 3 + 8 * nonIncreasingCubicRealRoot) := by ring
    _ = 4 * (2 ^ 2 - nonIncreasingCubicRealRoot ^ 3) := by linarith

/-- Nonvanishing of the complex root `\alpha + \beta i` of `x^3 + 2x - 1`. -/
theorem nonIncreasingCubicComplexRoot_add_ne_zero :
    (nonIncreasingCubicRe : ℂ) + (nonIncreasingCubicIm : ℂ) * Complex.I ≠ 0 := fun h ↦
  nonIncreasingCubicIm_ne_zero (by have := congrArg Complex.im h; simpa using this)

/-- Nonvanishing of the conjugate complex root `\alpha - \beta i` of `x^3 + 2x - 1`. -/
theorem nonIncreasingCubicComplexRoot_sub_ne_zero :
    (nonIncreasingCubicRe : ℂ) - (nonIncreasingCubicIm : ℂ) * Complex.I ≠ 0 := fun h ↦
  nonIncreasingCubicIm_ne_zero (by have := congrArg Complex.im h; simpa using this)

/-- Nonvanishing of the denominator of `\Delta_2` at the canonical roots of `x^3 + 2x - 1`. -/
theorem nonIncreasingDelta2_denom_ne_zero :
    (((-2 * nonIncreasingCubicIm ^ 2 : ℝ) : ℂ) +
      ((2 * (nonIncreasingCubicRe - nonIncreasingCubicRealRoot) * nonIncreasingCubicIm : ℝ) : ℂ) *
        Complex.I) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, Complex.zero_re] at hre
  have hb := nonIncreasingCubicIm_pos; nlinarith

/-- Nonvanishing of the denominator of `\Delta_3` at the canonical roots of `x^3 + 2x - 1`. -/
theorem nonIncreasingDelta3_denom_ne_zero :
    (((-2 * nonIncreasingCubicIm ^ 2 : ℝ) : ℂ) -
      ((2 * (nonIncreasingCubicRe - nonIncreasingCubicRealRoot) * nonIncreasingCubicIm : ℝ) : ℂ) *
        Complex.I) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, Complex.zero_re] at hre
  have hb := nonIncreasingCubicIm_pos; nlinarith

private lemma nonIncreasingCubicComplexRoot_add_spec :
    ((nonIncreasingCubicRe : ℂ) + (nonIncreasingCubicIm : ℂ) * Complex.I) ^ 3 +
      2 * ((nonIncreasingCubicRe : ℂ) + (nonIncreasingCubicIm : ℂ) * Complex.I) - 1 = 0 := by
  have hr : (nonIncreasingCubicRealRoot : ℂ) ^ 3 + 2 * (nonIncreasingCubicRealRoot : ℂ) - 1 = 0 :=
    by exact_mod_cast nonIncreasingCubicRealRoot_spec
  have hre : (nonIncreasingCubicRe : ℂ) = -(nonIncreasingCubicRealRoot : ℂ) / 2 := by
    rw [nonIncreasingCubicRe_def]; push_cast; ring
  have him : (nonIncreasingCubicIm : ℂ) ^ 2 =
      3 / 4 * (nonIncreasingCubicRealRoot : ℂ) ^ 2 + 2 := by
    rw [← Complex.ofReal_pow, nonIncreasingCubicIm_sq_raw]; push_cast; ring
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  rw [hre]; calc (-↑nonIncreasingCubicRealRoot / 2 + ↑nonIncreasingCubicIm * Complex.I) ^ 3 +
        2 * (-↑nonIncreasingCubicRealRoot / 2 + ↑nonIncreasingCubicIm * Complex.I) - 1
      = -(↑nonIncreasingCubicRealRoot : ℂ) ^ 3 / 8 + 3 * (↑nonIncreasingCubicRealRoot : ℂ) ^ 2 *
          ↑nonIncreasingCubicIm * Complex.I / 4 - 3 * ↑nonIncreasingCubicRealRoot *
          (↑nonIncreasingCubicIm : ℂ) ^ 2 * Complex.I ^ 2 / 2 + ↑nonIncreasingCubicIm *
          (↑nonIncreasingCubicIm : ℂ) ^ 2 * Complex.I ^ 3 - ↑nonIncreasingCubicRealRoot +
          2 * ↑nonIncreasingCubicIm * Complex.I - 1 := by ring
    _ = (↑nonIncreasingCubicRealRoot : ℂ) ^ 3 + 2 * ↑nonIncreasingCubicRealRoot - 1 := by
          rw [hI2, hI3, him]; ring
    _ = 0 := hr

/-- Linear factorization of `X^3 + 2X - 1` over `ℂ[X]` into its real and complex conjugate roots. -/
theorem cubic_poly_eq_mul_factors :
    (Polynomial.X ^ 3 + 2 * Polynomial.X - 1 : Polynomial ℂ) =
      (Polynomial.X - Polynomial.C (nonIncreasingCubicRealRoot : ℂ)) *
        (Polynomial.X -
          Polynomial.C ((nonIncreasingCubicRe : ℂ) + (nonIncreasingCubicIm : ℂ) * Complex.I)) *
        (Polynomial.X -
          Polynomial.C ((nonIncreasingCubicRe : ℂ) - (nonIncreasingCubicIm : ℂ) * Complex.I)) := by
  set z₁ : ℂ := (nonIncreasingCubicRealRoot : ℂ)
  set z₂ : ℂ := (nonIncreasingCubicRe : ℂ) + (nonIncreasingCubicIm : ℂ) * Complex.I
  set z₃ : ℂ := (nonIncreasingCubicRe : ℂ) - (nonIncreasingCubicIm : ℂ) * Complex.I
  have hr : z₁ ^ 3 + 2 * z₁ - 1 = 0 := by
    have h0 := congrArg ((↑) : ℝ → ℂ) nonIncreasingCubicRealRoot_spec; simpa [z₁] using h0
  have hre : (nonIncreasingCubicRe : ℂ) = -z₁ / 2 := by
    rw [nonIncreasingCubicRe_def]; push_cast; ring
  have him : (nonIncreasingCubicIm : ℂ) ^ 2 = 3 / 4 * z₁ ^ 2 + 2 := by
    have h0 := congrArg ((↑) : ℝ → ℂ) nonIncreasingCubicIm_sq_raw; simpa [z₁] using h0
  have hs1 : z₁ + z₂ + z₃ = 0 := by simp only [z₂, z₃, hre]; ring
  have hs2 : z₁ * z₂ + z₂ * z₃ + z₃ * z₁ = 2 := by
    simp only [z₂, z₃, hre]
    calc z₁ * (-z₁ / 2 + ↑nonIncreasingCubicIm * Complex.I) + (-z₁ / 2 + ↑nonIncreasingCubicIm *
          Complex.I) * (-z₁ / 2 - ↑nonIncreasingCubicIm * Complex.I) + (-z₁ / 2 -
          ↑nonIncreasingCubicIm * Complex.I) * z₁
        = -3 / 4 * z₁ ^ 2 - (↑nonIncreasingCubicIm : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = 2 := by rw [Complex.I_sq, him]; ring
  have hs3 : z₁ * z₂ * z₃ = 1 := by
    simp only [z₂, z₃, hre]
    calc z₁ * (-z₁ / 2 + ↑nonIncreasingCubicIm * Complex.I) *
          (-z₁ / 2 - ↑nonIncreasingCubicIm * Complex.I)
        = z₁ ^ 3 / 4 - z₁ * (↑nonIncreasingCubicIm : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (z₁ ^ 3 + 2 * z₁ - 1) + 1 := by rw [Complex.I_sq, him]; ring
      _ = 1 := by rw [hr, zero_add]
  have hexp : (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) *
      (Polynomial.X - Polynomial.C z₃) = Polynomial.X ^ 3 -
      Polynomial.C (z₁ + z₂ + z₃) * Polynomial.X ^ 2 +
      Polynomial.C (z₁ * z₂ + z₂ * z₃ + z₃ * z₁) * Polynomial.X - Polynomial.C (z₁ * z₂ * z₃) := by
    simp only [map_add, map_mul]; ring
  rw [hexp, hs1, hs2, hs3, map_zero, zero_mul, sub_zero, map_ofNat, map_one]

/-- The root multiset of `X^3 + 2X - 1` over `ℂ` consists of `r`, `\alpha + \beta i`, and
`\alpha - \beta i`. -/
theorem roots_cubic_poly :
    (Polynomial.X ^ 3 + 2 * Polynomial.X - 1 : Polynomial ℂ).roots =
      {(nonIncreasingCubicRealRoot : ℂ),
        (nonIncreasingCubicRe : ℂ) + (nonIncreasingCubicIm : ℂ) * Complex.I,
        (nonIncreasingCubicRe : ℂ) - (nonIncreasingCubicIm : ℂ) * Complex.I} := by
  rw [cubic_poly_eq_mul_factors]
  have h1 := Polynomial.X_sub_C_ne_zero (nonIncreasingCubicRealRoot : ℂ)
  have h2 := Polynomial.X_sub_C_ne_zero
    ((nonIncreasingCubicRe : ℂ) + (nonIncreasingCubicIm : ℂ) * Complex.I)
  have h3 := Polynomial.X_sub_C_ne_zero
    ((nonIncreasingCubicRe : ℂ) - (nonIncreasingCubicIm : ℂ) * Complex.I)
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

private lemma cubic_params_of_roots {r α β : ℝ} (hr : r ^ 3 + 2 * r - 1 = 0)
    (hz : ((α : ℂ) + (β : ℂ) * Complex.I) ^ 3 + 2 * ((α : ℂ) + (β : ℂ) * Complex.I) - 1 = 0)
    (hβ : β ≠ 0) : r = nonIncreasingCubicRealRoot ∧ α = -r / 2 ∧ β ^ 2 = 3 / 4 * r ^ 2 + 2 := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hexp : ((α : ℂ) + (β : ℂ) * Complex.I) ^ 3 + 2 * ((α : ℂ) + (β : ℂ) * Complex.I) - 1 =
      ((α ^ 3 - 3 * α * β ^ 2 + 2 * α - 1 : ℝ) : ℂ) +
        ((β * (3 * α ^ 2 - β ^ 2 + 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; calc (↑α + ↑β * Complex.I) ^ 3 + 2 * (↑α + ↑β * Complex.I) - 1
        = ↑α ^ 3 + 3 * ↑α ^ 2 * ↑β * Complex.I + 3 * ↑α * ↑β ^ 2 * Complex.I ^ 2 +
            ↑β * ↑β ^ 2 * Complex.I ^ 3 + 2 * ↑α + 2 * ↑β * Complex.I - 1 := by ring
      _ = (↑α ^ 3 - 3 * ↑α * ↑β ^ 2 + 2 * ↑α - 1) +
            (↑β * (3 * ↑α ^ 2 - ↑β ^ 2 + 2)) * Complex.I := by rw [hI2, hI3]; ring
  rw [hexp] at hz
  have hre_eq : α ^ 3 - 3 * α * β ^ 2 + 2 * α - 1 = 0 := by
    have := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, Complex.zero_re] at this; linarith
  have him_eq : β * (3 * α ^ 2 - β ^ 2 + 2) = 0 := by
    have := congrArg Complex.im hz
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Complex.zero_im] at this; exact this
  have hβ_sq : β ^ 2 = 3 * α ^ 2 + 2 := by
    rcases mul_eq_zero.mp him_eq with h0 | hsq
    · exact absurd h0 hβ
    · linarith
  have hneg2α : (-2 * α) ^ 3 + 2 * (-2 * α) - 1 = 0 := by
    calc (-2 * α) ^ 3 + 2 * (-2 * α) - 1 = α ^ 3 - 3 * α * (3 * α ^ 2 + 2) + 2 * α - 1 := by ring
      _ = α ^ 3 - 3 * α * β ^ 2 + 2 * α - 1 := by rw [hβ_sq]
      _ = 0 := hre_eq
  have hr_eq := nonIncreasingCubicRealRoot_unique hr
  have h2α_eq : -2 * α = r := (nonIncreasingCubicRealRoot_unique hneg2α).trans hr_eq.symm
  have hα : α = -r / 2 := by linarith
  exact ⟨hr_eq, hα, by rw [hβ_sq, hα]; ring⟩

/-- Characterization of triples `(r, \alpha, \beta)` parameterizing the root multiset of
`X^3 + 2X - 1` over `ℂ`. -/
theorem roots_cubic_poly_eq_iff {r α β : ℝ} :
    (Polynomial.X ^ 3 + 2 * Polynomial.X - 1 : Polynomial ℂ).roots =
      {(r : ℂ), (α : ℂ) + (β : ℂ) * Complex.I, (α : ℂ) - (β : ℂ) * Complex.I} ↔
      r ^ 3 + 2 * r - 1 = 0 ∧
        ((α : ℂ) + (β : ℂ) * Complex.I) ^ 3 +
          2 * ((α : ℂ) + (β : ℂ) * Complex.I) - 1 = 0 ∧
        β ≠ 0 := by
  let p : Polynomial ℂ := Polynomial.X ^ 3 + 2 * Polynomial.X - 1
  have hp_ne : p ≠ 0 := fun h0 ↦ by
    have := congrArg (fun q : Polynomial ℂ ↦ q.eval 0) h0; simp [p] at this
  refine ⟨fun hroots ↦ ?_, fun ⟨hr, hz, hβ⟩ ↦ ?_⟩
  · have hmem_r : (r : ℂ) ∈ p.roots := by rw [hroots]; simp
    have hmem_z : (α : ℂ) + (β : ℂ) * Complex.I ∈ p.roots := by rw [hroots]; simp
    have hr_c : (r : ℂ) ^ 3 + 2 * (r : ℂ) - 1 = 0 := by
      simpa [p, Polynomial.IsRoot] using (Polynomial.mem_roots hp_ne).mp hmem_r
    have hz_c : ((α : ℂ) + (β : ℂ) * Complex.I) ^ 3 +
        2 * ((α : ℂ) + (β : ℂ) * Complex.I) - 1 = 0 := by
      simpa [p, Polynomial.IsRoot] using (Polynomial.mem_roots hp_ne).mp hmem_z
    refine ⟨by exact_mod_cast hr_c, hz_c, fun hβ0 ↦ ?_⟩
    subst hβ0
    have hm : (nonIncreasingCubicRe : ℂ) + (nonIncreasingCubicIm : ℂ) * Complex.I ∈ p.roots := by
      rw [roots_cubic_poly]; simp
    have hroots' : p.roots = {(r : ℂ), (α : ℂ), (α : ℂ)} := by rw [hroots]; norm_num
    rw [hroots'] at hm
    rcases Multiset.mem_cons.mp hm with h | hm'
    · exact nonIncreasingCubicIm_ne_zero (by have := congrArg Complex.im h; simpa using this)
    · rcases Multiset.mem_cons.mp hm' with h | hm''
      · exact nonIncreasingCubicIm_ne_zero (by have := congrArg Complex.im h; simpa using this)
      · rw [Multiset.mem_singleton] at hm''
        exact nonIncreasingCubicIm_ne_zero (by have := congrArg Complex.im hm''; simpa using this)
  · obtain ⟨rfl, hα, hβ_sq⟩ := cubic_params_of_roots hr hz hβ
    have hα_eq : α = nonIncreasingCubicRe := hα.trans nonIncreasingCubicRe_def.symm
    subst hα_eq; rw [roots_cubic_poly]
    have hsq : β ^ 2 = nonIncreasingCubicIm ^ 2 := hβ_sq.trans nonIncreasingCubicIm_sq_raw.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
    · rfl
    · simp only [Complex.ofReal_neg, neg_mul, sub_neg_eq_add]; rw [← sub_eq_add_neg]
      exact congrArg ((nonIncreasingCubicRealRoot : ℂ) ::ₘ ·) (Multiset.pair_comm _ _)

private lemma lagrange_coeff_inv {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (habc : a * b * c = 1) (hab : a ≠ b) (hac : a ≠ c) :
    (a ^ 2 + a) / ((a - b) * (a - c)) * (1 / a) =
      (1 / a + 1) / ((1 / a - 1 / b) * (1 / a - 1 / c)) := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab; have h2 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have h3 : 1 / a - 1 / b ≠ 0 := fun h ↦ hab (by
    have := congrArg (fun x : ℂ ↦ x⁻¹) (sub_eq_zero.mp h); simpa using this)
  have h4 : 1 / a - 1 / c ≠ 0 := fun h ↦ hac (by
    have := congrArg (fun x : ℂ ↦ x⁻¹) (sub_eq_zero.mp h); simpa using this)
  field_simp
  calc (a + 1) * (b - a) * (c - a) = (a * b * c) * (a - b) * (a - c) * (1 + a) := by
          rw [habc]; ring
    _ = a * b * (a - b) * c * (a - c) * (1 + a) := by ring

private lemma lagrange_base_id {u₁ u₂ u₃ : ℂ} (h12 : u₁ - u₂ ≠ 0) (h13 : u₁ - u₃ ≠ 0)
    (h23 : u₂ - u₃ ≠ 0) (hs : u₁ + u₂ + u₃ = 2) :
    ((u₁ + 1) / ((u₁ - u₂) * (u₁ - u₃)) * u₁ ^ 0 + (u₂ + 1) / ((u₂ - u₁) * (u₂ - u₃)) * u₂ ^ 0 +
        (u₃ + 1) / ((u₃ - u₁) * (u₃ - u₂)) * u₃ ^ 0 = 0) ∧
      ((u₁ + 1) / ((u₁ - u₂) * (u₁ - u₃)) * u₁ ^ 1 +
        (u₂ + 1) / ((u₂ - u₁) * (u₂ - u₃)) * u₂ ^ 1 +
        (u₃ + 1) / ((u₃ - u₁) * (u₃ - u₂)) * u₃ ^ 1 = 1) ∧
      ((u₁ + 1) / ((u₁ - u₂) * (u₁ - u₃)) * u₁ ^ 2 +
        (u₂ + 1) / ((u₂ - u₁) * (u₂ - u₃)) * u₂ ^ 2 +
        (u₃ + 1) / ((u₃ - u₁) * (u₃ - u₂)) * u₃ ^ 2 = 3) := by
  have h21 : u₂ - u₁ ≠ 0 := fun h ↦ h12 (by rw [← neg_sub u₂ u₁, h, neg_zero])
  have h31 : u₃ - u₁ ≠ 0 := fun h ↦ h13 (by rw [← neg_sub u₃ u₁, h, neg_zero])
  have h32 : u₃ - u₂ ≠ 0 := fun h ↦ h23 (by rw [← neg_sub u₃ u₂, h, neg_zero])
  refine ⟨by field_simp; ring, by field_simp; ring,
    by rw [show (3 : ℂ) = (u₁ + u₂ + u₃) + 1 by rw [hs]; norm_num]; field_simp; ring⟩

private lemma cubic_delta_eq_lagrange {r α β : ℝ} (hr : r ^ 3 + 2 * r - 1 = 0)
    (hz : ((α : ℂ) + (β : ℂ) * Complex.I) ^ 3 + 2 * ((α : ℂ) + (β : ℂ) * Complex.I) - 1 = 0)
    (hβ : β ≠ 0) :
    let z₁ : ℂ := r; let z₂ : ℂ := (α : ℂ) + (β : ℂ) * Complex.I
    let z₃ : ℂ := (α : ℂ) - (β : ℂ) * Complex.I
    let u₁ : ℂ := 1 / z₁; let u₂ : ℂ := 1 / z₂; let u₃ : ℂ := 1 / z₃
    u₁ + u₂ + u₃ = 2 ∧
      (u₁ ^ 3 = 2 * u₁ ^ 2 + 1 ∧ u₂ ^ 3 = 2 * u₂ ^ 2 + 1 ∧ u₃ ^ 3 = 2 * u₃ ^ 2 + 1) ∧
      ((nonIncreasingDelta1 r : ℂ) * u₁ = (u₁ + 1) / ((u₁ - u₂) * (u₁ - u₃)) ∧
        nonIncreasingDelta2 r α β * u₂ = (u₂ + 1) / ((u₂ - u₁) * (u₂ - u₃)) ∧
        nonIncreasingDelta3 r α β * u₃ = (u₃ + 1) / ((u₃ - u₁) * (u₃ - u₂))) ∧
      (u₁ - u₂ ≠ 0 ∧ u₁ - u₃ ≠ 0 ∧ u₂ - u₃ ≠ 0) := by
  obtain ⟨hr_canon, hα, hβ_sq⟩ := cubic_params_of_roots hr hz hβ
  have hr_pos : 0 < r := hr_canon ▸ nonIncreasingCubicRealRoot_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  set z₁ : ℂ := (r : ℂ); set z₂ : ℂ := (α : ℂ) + (β : ℂ) * Complex.I
  set z₃ : ℂ := (α : ℂ) - (β : ℂ) * Complex.I
  have hr_c : z₁ ^ 3 + 2 * z₁ - 1 = 0 := by
    have h0 := congrArg ((↑) : ℝ → ℂ) hr; simpa [z₁] using h0
  have hα_c : (α : ℂ) = -z₁ / 2 := by rw [hα]; push_cast; ring
  have hβ_c : (β : ℂ) ^ 2 = 3 / 4 * z₁ ^ 2 + 2 := by
    have h0 := congrArg ((↑) : ℝ → ℂ) hβ_sq; simpa [z₁] using h0
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hz₃ : z₃ ^ 3 + 2 * z₃ - 1 = 0 := by
    simp only [z₃, hα_c]; calc (-z₁ / 2 - ↑β * Complex.I) ^ 3 + 2 * (-z₁ / 2 - ↑β * Complex.I) - 1
        = -z₁ ^ 3 / 8 - 3 * z₁ ^ 2 * ↑β * Complex.I / 4 - 3 * z₁ * (↑β : ℂ) ^ 2 * Complex.I ^ 2 /
            2 - ↑β * (↑β : ℂ) ^ 2 * Complex.I ^ 3 - z₁ - 2 * ↑β * Complex.I - 1 := by ring
      _ = z₁ ^ 3 + 2 * z₁ - 1 := by rw [hI2, hI3, hβ_c]; ring
      _ = 0 := hr_c
  have hz₂_ne : z₂ ≠ 0 := fun h ↦ hβ (by simpa [z₂] using congrArg Complex.im h)
  have hz₃_ne : z₃ ≠ 0 := fun h ↦ hβ (by simpa [z₃] using congrArg Complex.im h)
  have hz₁₂ : z₁ ≠ z₂ := fun h ↦ hβ (by simpa [z₁, z₂] using (congrArg Complex.im h).symm)
  have hz₁₃ : z₁ ≠ z₃ := fun h ↦ hβ (by simpa [z₁, z₃] using (congrArg Complex.im h).symm)
  have hz₂₃ : z₂ ≠ z₃ := fun h ↦ hβ (by
    have him := congrArg Complex.im h
    simp only [z₂, z₃, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add,
      zero_sub] at him; linarith)
  have hz_prod : z₁ * z₂ * z₃ = 1 := by
    simp only [z₂, z₃, hα_c]; calc z₁ * (-z₁ / 2 + ↑β * Complex.I) * (-z₁ / 2 - ↑β * Complex.I)
        = z₁ ^ 3 / 4 - z₁ * (↑β : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (z₁ ^ 3 + 2 * z₁ - 1) + 1 := by rw [hI2, hβ_c]; ring
      _ = 1 := by rw [hr_c, zero_add]
  have hz_sym2 : z₁ * z₂ + z₂ * z₃ + z₃ * z₁ = 2 := by
    simp only [z₂, z₃, hα_c]
    calc z₁ * (-z₁ / 2 + ↑β * Complex.I) + (-z₁ / 2 + ↑β * Complex.I) *
          (-z₁ / 2 - ↑β * Complex.I) + (-z₁ / 2 - ↑β * Complex.I) * z₁
        = -3 / 4 * z₁ ^ 2 - (↑β : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = 2 := by rw [hI2, hβ_c]; ring
  set u₁ : ℂ := 1 / z₁; set u₂ : ℂ := 1 / z₂; set u₃ : ℂ := 1 / z₃
  have hu_sum : u₁ + u₂ + u₃ = 2 := by
    dsimp only [u₁, u₂, u₃]; field_simp
    calc (z₂ + z₁) * z₃ + z₁ * z₂ = z₁ * z₂ + z₂ * z₃ + z₃ * z₁ := by ring
      _ = 2 := hz_sym2
      _ = z₁ * z₂ * z₃ * 2 := by rw [hz_prod, one_mul]
  have hu_pow3 : ∀ {z : ℂ}, z ≠ 0 → z ^ 3 + 2 * z - 1 = 0 → (1 / z) ^ 3 = 2 * (1 / z) ^ 2 + 1 :=
    fun {z} hz0 hzr ↦ by
      field_simp [hz0]; calc (1 : ℂ) = (z ^ 3 + 2 * z - 1) + 1 := by rw [hzr, zero_add]
        _ = z * (2 + z ^ 2) := by ring
  have hΔ₁_z : (nonIncreasingDelta1 r : ℂ) = (z₁ ^ 2 + z₁) / ((z₁ - z₂) * (z₁ - z₃)) := by
    have hd1 : (2 * z₁ ^ 3 + 1 : ℂ) ≠ 0 := by
      have hpos : 2 * r ^ 3 + 1 ≠ 0 := by positivity
      have h0 := Complex.ofReal_ne_zero.mpr hpos; simpa [z₁] using h0
    have hd2 : (z₁ - z₂) * (z₁ - z₃) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hz₁₂) (sub_ne_zero.mpr hz₁₃)
    rw [nonIncreasingDelta1_def]; push_cast
    change (z₁ ^ 3 + z₁ ^ 2) / (2 * z₁ ^ 3 + 1) = _
    rw [div_eq_div_iff hd1 hd2]; simp only [z₂, z₃, hα_c]
    calc (z₁ ^ 3 + z₁ ^ 2) *
          ((z₁ - (-z₁ / 2 + ↑β * Complex.I)) * (z₁ - (-z₁ / 2 - ↑β * Complex.I)))
        = (z₁ ^ 3 + z₁ ^ 2) * (9 / 4 * z₁ ^ 2 - (↑β : ℂ) ^ 2 * Complex.I ^ 2) := by ring
      _ = (z₁ ^ 3 + z₁ ^ 2) * (3 * z₁ ^ 2 + 2) := by rw [hI2, hβ_c]; ring
      _ = (z₁ ^ 2 + z₁) * (2 * z₁ ^ 3 + ((z₁ ^ 3 + 2 * z₁ - 1) + 1)) := by ring
      _ = (z₁ ^ 2 + z₁) * (2 * z₁ ^ 3 + 1) := by rw [hr_c, zero_add]
  have hΔ₂_z : nonIncreasingDelta2 r α β = (z₂ ^ 2 + z₂) / ((z₂ - z₁) * (z₂ - z₃)) := by
    rw [nonIncreasingDelta2_def]; push_cast; congr 1
    · calc ↑α ^ 2 - ↑β ^ 2 + ↑α + ↑β * (2 * ↑α + 1) * Complex.I
          = ↑α ^ 2 + ↑β ^ 2 * Complex.I ^ 2 + ↑α + ↑β * (2 * ↑α + 1) * Complex.I := by
              rw [hI2]; ring
        _ = z₂ ^ 2 + z₂ := by simp only [z₂]; ring
    · calc -2 * ↑β ^ 2 + 2 * (↑α - ↑r) * ↑β * Complex.I
          = 2 * ↑β ^ 2 * Complex.I ^ 2 + 2 * (↑α - z₁) * ↑β * Complex.I := by
              simp only [z₁]; rw [hI2]; ring
        _ = (z₂ - z₁) * (z₂ - z₃) := by simp only [z₂, z₃]; ring
  have hΔ₃_z : nonIncreasingDelta3 r α β = (z₃ ^ 2 + z₃) / ((z₃ - z₁) * (z₃ - z₂)) := by
    rw [nonIncreasingDelta3_def]; push_cast; congr 1
    · calc ↑α ^ 2 - ↑β ^ 2 + ↑α - ↑β * (2 * ↑α + 1) * Complex.I
          = ↑α ^ 2 + ↑β ^ 2 * Complex.I ^ 2 + ↑α - ↑β * (2 * ↑α + 1) * Complex.I := by
              rw [hI2]; ring
        _ = z₃ ^ 2 + z₃ := by simp only [z₃]; ring
    · calc -2 * ↑β ^ 2 - 2 * (↑α - ↑r) * ↑β * Complex.I
          = 2 * ↑β ^ 2 * Complex.I ^ 2 - 2 * (↑α - z₁) * ↑β * Complex.I := by
              simp only [z₁]; rw [hI2]; ring
        _ = (z₃ - z₁) * (z₃ - z₂) := by simp only [z₂, z₃]; ring
  have hu_ne : ∀ {x y : ℂ}, x ≠ y → 1 / x - 1 / y ≠ 0 := fun hxy h ↦
    hxy (by have := congrArg (fun t : ℂ ↦ t⁻¹) (sub_eq_zero.mp h); simpa using this)
  exact ⟨hu_sum, ⟨hu_pow3 hr_ne hr_c, hu_pow3 hz₂_ne hz, hu_pow3 hz₃_ne hz₃⟩,
    ⟨by rw [hΔ₁_z]; exact lagrange_coeff_inv hr_ne hz₂_ne hz₃_ne hz_prod hz₁₂ hz₁₃,
     by rw [hΔ₂_z]; exact lagrange_coeff_inv hz₂_ne hr_ne hz₃_ne
          (by rw [mul_comm z₂ z₁]; exact hz_prod) hz₁₂.symm hz₂₃,
     by rw [hΔ₃_z]; exact lagrange_coeff_inv hz₃_ne hr_ne hz₂_ne
          (by calc z₃ * z₁ * z₂ = z₁ * z₂ * z₃ := by ring
            _ = 1 := hz_prod) hz₁₃.symm hz₂₃.symm⟩,
    ⟨hu_ne hz₁₂, hu_ne hz₁₃, hu_ne hz₂₃⟩⟩

/-- Closed-form enumeration of non-increasing vacillating parking functions of length `n ≥ 1`
in terms of any real root `r` and non-real root `\alpha + \beta i` (`\beta \ne 0`) of
`x^3 + 2x - 1 = 0`. -/
theorem card_nonIncreasingVacillating_eq_of_cubic_roots {r α β : ℝ}
    (hr : r ^ 3 + 2 * r - 1 = 0)
    (hz : ((α : ℂ) + (β : ℂ) * Complex.I) ^ 3 +
      2 * ((α : ℂ) + (β : ℂ) * Complex.I) - 1 = 0)
    (hβ : β ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ((nonIncreasingVacillating n).card : ℂ) =
      (nonIncreasingDelta1 r : ℂ) * (1 / (r : ℂ)) ^ (n + 1) +
        nonIncreasingDelta2 r α β * (1 / ((α : ℂ) + (β : ℂ) * Complex.I)) ^ (n + 1) +
        nonIncreasingDelta3 r α β * (1 / ((α : ℂ) - (β : ℂ) * Complex.I)) ^ (n + 1) := by
  obtain ⟨hu_sum, ⟨hu₁_3, hu₂_3, hu₃_3⟩, ⟨hΔ₁_u, hΔ₂_u, hΔ₃_u⟩, ⟨hu₁₂, hu₁₃, hu₂₃⟩⟩ :=
    cubic_delta_eq_lagrange hr hz hβ
  set u₁ : ℂ := 1 / (r : ℂ); set u₂ : ℂ := 1 / ((α : ℂ) + (β : ℂ) * Complex.I)
  set u₃ : ℂ := 1 / ((α : ℂ) - (β : ℂ) * Complex.I)
  let seq : ℕ → ℂ := fun k ↦
    (nonIncreasingDelta1 r : ℂ) * u₁ ^ (k + 1) +
      nonIncreasingDelta2 r α β * u₂ ^ (k + 1) + nonIncreasingDelta3 r α β * u₃ ^ (k + 1)
  have hseq_form : ∀ k : ℕ, seq k =
      (u₁ + 1) / ((u₁ - u₂) * (u₁ - u₃)) * u₁ ^ k +
        (u₂ + 1) / ((u₂ - u₁) * (u₂ - u₃)) * u₂ ^ k +
        (u₃ + 1) / ((u₃ - u₁) * (u₃ - u₂)) * u₃ ^ k := fun k ↦ by
    simp only [seq, pow_succ', ← mul_assoc, hΔ₁_u, hΔ₂_u, hΔ₃_u]
  obtain ⟨h0, h1, h2⟩ := lagrange_base_id hu₁₂ hu₁₃ hu₂₃ hu_sum
  have hseq0 : seq 0 = 0 := by rw [hseq_form 0]; exact h0
  have hseq1 : seq 1 = 1 := by rw [hseq_form 1]; exact h1
  have hseq2 : seq 2 = 3 := by rw [hseq_form 2]; exact h2
  have hseq_rec : ∀ k : ℕ, seq (k + 3) = 2 * seq (k + 2) + seq k := fun k ↦ by
    simp only [seq]
    have e1 : u₁ ^ (k + 3 + 1) = u₁ ^ (k + 1) * u₁ ^ 3 := by ring
    have e2 : u₂ ^ (k + 3 + 1) = u₂ ^ (k + 1) * u₂ ^ 3 := by ring
    have e3 : u₃ ^ (k + 3 + 1) = u₃ ^ (k + 1) * u₃ ^ 3 := by ring
    have d1 : u₁ ^ (k + 2 + 1) = u₁ ^ (k + 1) * u₁ ^ 2 := by ring
    have d2 : u₂ ^ (k + 2 + 1) = u₂ ^ (k + 1) * u₂ ^ 2 := by ring
    have d3 : u₃ ^ (k + 2 + 1) = u₃ ^ (k + 1) * u₃ ^ 2 := by ring
    rw [e1, e2, e3, d1, d2, d3, hu₁_3, hu₂_3, hu₃_3]; ring
  change ((nonIncreasingVacillating n).card : ℂ) = seq n
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact absurd hn (by omega)
    | 1 => rw [card_nonIncreasingVacillating_one, Nat.cast_one, hseq1]
    | 2 => rw [card_nonIncreasingVacillating_two, hseq2]; norm_num
    | 3 =>
      rw [card_nonIncreasingVacillating_three, show (3 : ℕ) = 0 + 3 from rfl, hseq_rec 0,
        hseq2, hseq0]; norm_num
    | m + 4 =>
      rw [card_nonIncreasingVacillating_recurrence (by omega), Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, show m + 4 - 1 = m + 3 by omega, show m + 4 - 3 = m + 1 by omega,
        ih (m + 3) (by omega) (by omega), ih (m + 1) (by omega) (by omega),
        show m + 4 = (m + 1) + 3 by omega, hseq_rec (m + 1)]

/-- Closed-form enumeration of non-increasing vacillating parking functions of length `n ≥ 1`
at the canonical real and complex conjugate roots of `x^3 + 2x - 1 = 0`. -/
theorem card_nonIncreasingVacillating_eq_closed {n : ℕ} (hn : 1 ≤ n) :
    ((nonIncreasingVacillating n).card : ℂ) =
      (nonIncreasingDelta1 nonIncreasingCubicRealRoot : ℂ) *
          (1 / (nonIncreasingCubicRealRoot : ℂ)) ^ (n + 1) +
        nonIncreasingDelta2 nonIncreasingCubicRealRoot
            nonIncreasingCubicRe nonIncreasingCubicIm *
          (1 / ((nonIncreasingCubicRe : ℂ) + (nonIncreasingCubicIm : ℂ) * Complex.I)) ^ (n + 1) +
        nonIncreasingDelta3 nonIncreasingCubicRealRoot
            nonIncreasingCubicRe nonIncreasingCubicIm *
          (1 / ((nonIncreasingCubicRe : ℂ) - (nonIncreasingCubicIm : ℂ) * Complex.I)) ^ (n + 1) :=
  card_nonIncreasingVacillating_eq_of_cubic_roots nonIncreasingCubicRealRoot_spec
    nonIncreasingCubicComplexRoot_add_spec nonIncreasingCubicIm_ne_zero hn

end Papers.arxiv_2402_02538
