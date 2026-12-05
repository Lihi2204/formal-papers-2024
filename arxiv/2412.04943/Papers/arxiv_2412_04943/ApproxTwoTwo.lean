module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthijs Ebbens, Nicole Funk, Jan
   Höckendorff, Christian Sohler, Vera Weil, "A Subquadratic Time Approximation Algorithm for
   Individually Fair k-Center", arXiv:2412.04943, https://arxiv.org/abs/2412.04943. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2412_04943.Defs

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4: Deterministic `(2, 2)`-Approximation Algorithm

This module formalizes Section 4 of Ebbens, Funk, Höckendorff, Sohler, and Weil
(`arXiv:2412.04943`, `main.tex:181-301`):

* Algorithm 1 `FairCenter` (`main.tex:201-217`), both as a pure mathematical function
  (`fairCenterList`, `fairCenter`) and as a `FreeM (MetricOp n)` query program with early exit
  (`fairCenterProg`) achieving `O(nk)` operations.
* Lemma `bound number centers` (`main.tex:220-243`): `card_fairCenter_le`.
* Lemma `bicriteria approximation` (`main.tex:246-253`): `fairCenter_bicriteria_approx` (and its
  general approximate-radius version `fairCenter_approx_of_radius_bounds` reused in Section 5).
* Algorithm 2 `(2, 2)-ApproxFairCenter` (`main.tex:257-276`): `approxFairCenter22Prog`.
* Theorem `thm: result discrete` (`main.tex:279-294`): `approxFairCenter22_correct`,
  `countQueries_approxFairCenter22Prog_le`, `countQueries_approxFairCenter22Prog_real_le`, and
  `theorem_result_discrete`, plus the infeasibility remark (`main.tex:296-300`).
-/

public section

namespace Papers.arxiv_2412_04943

open Cslib (FreeM)

section FairCenterPure

variable {P : Type*} [MetricSpace P]

/-- Helper loop for Algorithm 1 `FairCenter` (`main.tex:201-217`): scans `ps` in order, appending
`p` to `acc` whenever `d(p, acc) > 2 \min\{\alpha r(p), \Delta\}`. -/
noncomputable def fairCenterAux (α Δ : ℝ) (r : P → ℝ) : List P → List P → List P
  | [], acc => acc
  | p :: ps, acc => by
      classical
      exact if ((2 * min (α * r p) Δ : ℝ) : WithTop ℝ) < centerDist acc.toFinset p then
        fairCenterAux α Δ r ps (acc ++ [p])
      else
        fairCenterAux α Δ r ps acc

/-- List of centers chosen by Algorithm 1 `FairCenter` in insertion order (`main.tex:201-217`). -/
noncomputable def fairCenterList (α Δ : ℝ) (r : P → ℝ) (order : List P) : List P :=
  fairCenterAux α Δ r order []

/-- Center set `C \subseteq P` returned by Algorithm 1 `FairCenter` (`main.tex:201-217`). -/
noncomputable def fairCenter (α Δ : ℝ) (r : P → ℝ) (order : List P) : Finset P := by
  classical
  exact (fairCenterList α Δ r order).toFinset

/-- Base case of `fairCenterAux` on the empty list. -/
theorem fairCenterAux_nil (α Δ : ℝ) (r : P → ℝ) (acc : List P) :
    fairCenterAux α Δ r [] acc = acc := by
  rfl

/-- Step of `fairCenterAux` when `p` is not covered by any center in `acc`. -/
theorem fairCenterAux_cons_of_gt (α Δ : ℝ) (r : P → ℝ) (p : P) (ps acc : List P)
    (h : ∀ c ∈ acc, 2 * min (α * r p) Δ < dist p c) :
    fairCenterAux α Δ r (p :: ps) acc = fairCenterAux α Δ r ps (acc ++ [p]) := by
  classical
  have hlt : ((2 * min (α * r p) Δ : ℝ) : WithTop ℝ) < centerDist acc.toFinset p := by
    rw [coe_lt_centerDist_iff]
    intro c hc
    exact h c (List.mem_toFinset.1 hc)
  simp only [fairCenterAux, hlt, ↓reduceIte]

/-- Step of `fairCenterAux` when `p` is already covered by some center in `acc`. -/
theorem fairCenterAux_cons_of_le (α Δ : ℝ) (r : P → ℝ) (p : P) (ps acc : List P)
    (h : ∃ c ∈ acc, dist p c ≤ 2 * min (α * r p) Δ) :
    fairCenterAux α Δ r (p :: ps) acc = fairCenterAux α Δ r ps acc := by
  classical
  obtain ⟨c, hc, hle⟩ := h
  have hnot : ¬ ((2 * min (α * r p) Δ : ℝ) : WithTop ℝ) < centerDist acc.toFinset p := by
    rw [not_lt]
    have hinf : centerDist acc.toFinset p ≤ (dist p c : WithTop ℝ) :=
      Finset.inf_le (f := fun x : P => (dist p x : WithTop ℝ)) (List.mem_toFinset.2 hc)
    exact hinf.trans (WithTop.coe_le_coe.2 hle)
  simp only [fairCenterAux, hnot, ↓reduceIte]

/-- `fairCenterList` starts `fairCenterAux` from the empty accumulator. -/
theorem fairCenterList_eq_aux (α Δ : ℝ) (r : P → ℝ) (order : List P) :
    fairCenterList α Δ r order = fairCenterAux α Δ r order [] := by
  rfl

/-- Membership in `fairCenter` coincides with membership in `fairCenterList`. -/
theorem mem_fairCenter_iff (α Δ : ℝ) (r : P → ℝ) (order : List P) (c : P) :
    c ∈ fairCenter α Δ r order ↔ c ∈ fairCenterList α Δ r order := by
  classical
  simp [fairCenter]

/-- `fairCenter` has cardinality at most the length of `fairCenterList`. -/
theorem card_fairCenter_le_length (α Δ : ℝ) (r : P → ℝ) (order : List P) :
    (fairCenter α Δ r order).card ≤ (fairCenterList α Δ r order).length := by
  classical
  exact List.toFinset_card_le _

/-- Equivalence between `fairCenter` and `(fairCenterList ...).toFinset`. -/
theorem fairCenter_eq_toFinset [DecidableEq P] (α Δ : ℝ) (r : P → ℝ) (order : List P) :
    fairCenter α Δ r order = (fairCenterList α Δ r order).toFinset := by
  ext c
  simp [mem_fairCenter_iff]

/-- Every center already in `acc` remains in `fairCenterAux α Δ r ps acc`. -/
theorem mem_fairCenterAux_of_mem_acc (α Δ : ℝ) (r : P → ℝ) (ps acc : List P) {c : P}
    (hc : c ∈ acc) : c ∈ fairCenterAux α Δ r ps acc := by
  classical
  induction ps generalizing acc with
  | nil => exact hc
  | cons p ps ih =>
    simp only [fairCenterAux]
    split_ifs
    · exact ih _ (List.mem_append_left _ hc)
    · exact ih _ hc

/-- Every element of `fairCenterAux α Δ r ps acc` comes from `acc` or `ps`. -/
theorem mem_fairCenterAux_subset (α Δ : ℝ) (r : P → ℝ) (ps acc : List P) {c : P}
    (hc : c ∈ fairCenterAux α Δ r ps acc) : c ∈ acc ∨ c ∈ ps := by
  classical
  induction ps generalizing acc with
  | nil => exact Or.inl hc
  | cons p ps ih =>
    simp only [fairCenterAux] at hc
    split_ifs at hc
    · rcases ih _ hc with h1 | h2
      · rcases List.mem_append.1 h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons.2 (Or.inl (List.mem_singleton.1 h1)))
      · exact Or.inr (List.mem_cons_of_mem p h2)
    · rcases ih _ hc with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem p h2)

/-- Every point of `ps` is covered within `2 \min\{\alpha r(p), \Delta\}` by the output of
`fairCenterAux`, provided `0 \le \Delta` and `0 \le \alpha * r(p)`. -/
theorem centerDist_fairCenterAux_le (α Δ : ℝ) (r : P → ℝ) (hΔ : 0 ≤ Δ)
    (ps acc : List P) (hr : ∀ p ∈ ps, 0 ≤ α * r p) :
    ∀ p ∈ ps,
      centerDist (by classical exact (fairCenterAux α Δ r ps acc).toFinset) p ≤
        ((2 * min (α * r p) Δ : ℝ) : WithTop ℝ) := by
  classical
  induction ps generalizing acc with
  | nil => intro p hp; simp at hp
  | cons p ps ih =>
    intro q hq
    have hp0 : 0 ≤ α * r p := hr p List.mem_cons_self
    have hps0 : ∀ x ∈ ps, 0 ≤ α * r x := fun x hx => hr x (List.mem_cons_of_mem p hx)
    simp only [fairCenterAux]
    split_ifs with hgt
    · rcases List.mem_cons.1 hq with hqp | hq'
      · subst hqp
        have hmem : q ∈ (fairCenterAux α Δ r ps (acc ++ [q])).toFinset :=
          List.mem_toFinset.2 (mem_fairCenterAux_of_mem_acc α Δ r ps (acc ++ [q])
            (List.mem_append_right _ List.mem_cons_self))
        have hle := Cslib.Algorithms.Lean.KCenter.centerDist_le_of_mem (d := dist) (v := q) hmem
        rw [dist_self] at hle
        exact hle.trans (WithTop.coe_le_coe.2 (by
          have : 0 ≤ min (α * r q) Δ := le_min hp0 hΔ
          linarith))
      · exact ih (acc ++ [p]) hps0 q hq'
    · rcases List.mem_cons.1 hq with hqp | hq'
      · subst hqp
        have hsub : acc.toFinset ⊆ (fairCenterAux α Δ r ps acc).toFinset := fun x hx =>
          List.mem_toFinset.2 (mem_fairCenterAux_of_mem_acc α Δ r ps acc (List.mem_toFinset.1 hx))
        exact (Cslib.Algorithms.Lean.KCenter.centerDist_anti hsub q).trans (not_lt.1 hgt)
      · exact ih acc hps0 q hq'

/-- Pairwise separation of centers chosen by `fairCenterAux`: if `acc` is pairwise separated by
`r'(c₁) + r'(c₂) < d(c₁, c₂)` and every `c ∈ acc` satisfies `r(c) ≤ r(p)` for all `p ∈ ps`,
and `ps` is sorted non-decreasingly by `r`, then the returned center list is pairwise separated. -/
private theorem pairwise_fairCenterAux {α Δ : ℝ} (hα : 0 < α) (r : P → ℝ)
    (ps acc : List P)
    (hacc : acc.Pairwise fun c₁ c₂ =>
      min (α * r c₁) Δ + min (α * r c₂) Δ < dist c₁ c₂)
    (hcross : ∀ c ∈ acc, ∀ p ∈ ps, r c ≤ r p)
    (hps : ps.Pairwise fun p q => r p ≤ r q) :
    (fairCenterAux α Δ r ps acc).Pairwise fun c₁ c₂ =>
      min (α * r c₁) Δ + min (α * r c₂) Δ < dist c₁ c₂ := by
  classical
  induction ps generalizing acc with
  | nil => exact hacc
  | cons p ps ih =>
    rw [List.pairwise_cons] at hps
    simp only [fairCenterAux]
    split_ifs with hgt
    · refine ih (acc ++ [p]) ?_ ?_ hps.2
      · refine List.pairwise_append.2 ⟨hacc, List.pairwise_singleton _ _, ?_⟩
        intro c hc b hb
        rw [List.mem_singleton.1 hb]
        have hrc : r c ≤ r p := hcross c hc p List.mem_cons_self
        have hmin : min (α * r c) Δ ≤ min (α * r p) Δ :=
          min_le_min_right Δ (mul_le_mul_of_nonneg_left hrc hα.le)
        have hdist : 2 * min (α * r p) Δ < dist p c :=
          Cslib.Algorithms.Lean.KCenter.coe_lt_centerDist_iff.1 hgt c (List.mem_toFinset.2 hc)
        rw [dist_comm] at hdist
        linarith
      · intro c hc q hq
        rcases List.mem_append.1 hc with hc | hc
        · exact hcross c hc q (List.mem_cons_of_mem p hq)
        · rw [List.mem_singleton.1 hc]
          exact hps.1 q hq
    · exact ih acc hacc (fun c hc q hq => hcross c hc q (List.mem_cons_of_mem p hq)) hps.2

/-- Heterogeneous ball-packing bound: if every `c ∈ M` has some covering point `c* ∈ C*` within
radius `ρ c`, and the balls `B(c₁, ρ c₁)` and `B(c₂, ρ c₂)` are pairwise disjoint (because
`ρ c₁ + ρ c₂ < dist c₁ c₂`), then `M.length ≤ C*.card` (`main.tex:228-242`). -/
theorem length_le_card_of_pairwise_add_lt {M : List P} {Cstar : Finset P} {ρ : P → ℝ}
    (hcov : ∀ c ∈ M, ∃ cstar ∈ Cstar, dist c cstar ≤ ρ c)
    (hsep : M.Pairwise fun c₁ c₂ => ρ c₁ + ρ c₂ < dist c₁ c₂) :
    M.length ≤ Cstar.card := by
  classical
  induction M generalizing Cstar with
  | nil => exact Nat.zero_le _
  | cons a M ih =>
    rw [List.pairwise_cons] at hsep
    obtain ⟨cstar, hcstar, hac⟩ := hcov a List.mem_cons_self
    have hlen := ih (Cstar := Cstar.erase cstar) (fun v hv => by
      obtain ⟨c', hc', hvc'⟩ := hcov v (List.mem_cons_of_mem a hv)
      refine ⟨c', Finset.mem_erase.2 ⟨?_, hc'⟩, hvc'⟩
      rintro rfl
      have htri : dist a v ≤ dist a c' + dist c' v := dist_triangle a c' v
      rw [dist_comm c' v] at htri
      linarith [hsep.1 v hv]) hsep.2
    have hpos := Finset.card_pos.2 ⟨cstar, hcstar⟩
    rw [Finset.card_erase_of_mem hcstar] at hlen
    simp only [List.length_cons]
    omega

/-- **Lemma `bound number centers`** (`main.tex:220-243`): let `α > 0`, `Δ ≥ 0`, and
`r : P → ℝ` with `r(p) ≥ r_k(p)` for all `p ∈ order`, where `order` is sorted non-decreasingly
by `r`. If there exists a feasible solution for `α`-fair `k`-center with cost at most `Δ`, then
`FairCenter(k, α, Δ, r)` returns a list of length at most `k` (hence a set of size at most `k`). -/
theorem length_fairCenterList_le [Fintype P] [Nonempty P] {k : ℕ} {α Δ : ℝ} {r : P → ℝ}
    {order : List P} (hα : 0 < α)
    (hsorted : order.Pairwise fun p q => r p ≤ r q)
    (hr : ∀ p ∈ order, fairRadius k p ≤ r p)
    (hfeas : ∃ Cstar : Finset P, IsFeasible k α Cstar ∧ clusteringCost Cstar ≤ (Δ : WithTop ℝ)) :
    (fairCenterList α Δ r order).length ≤ k := by
  obtain ⟨Cstar, hCstar_feas, hcost⟩ := hfeas
  obtain ⟨hcard, hfair⟩ := isFeasible_iff.1 hCstar_feas
  rw [isIndividuallyFair_iff] at hfair
  have hsep := pairwise_fairCenterAux (Δ := Δ) hα r order [] List.Pairwise.nil
    (fun _ hc => by simp at hc) hsorted
  have hcov : ∀ c ∈ fairCenterList α Δ r order,
      ∃ cstar ∈ Cstar, dist c cstar ≤ min (α * r c) Δ := by
    intro c hc
    have hc_ord : c ∈ order :=
      (mem_fairCenterAux_subset α Δ r order [] hc).resolve_left (by simp)
    have h1 : centerDist Cstar c ≤ ((α * r c : ℝ) : WithTop ℝ) :=
      (hfair c).trans (WithTop.coe_le_coe.2 (mul_le_mul_of_nonneg_left (hr c hc_ord) hα.le))
    have h2 : centerDist Cstar c ≤ (Δ : WithTop ℝ) :=
      (Cslib.Algorithms.Lean.KCenter.centerDist_le_radius c).trans hcost
    have hmin : centerDist Cstar c ≤ ((min (α * r c) Δ : ℝ) : WithTop ℝ) := by
      rcases le_total (α * r c) Δ with hle | hle
      · simpa [min_eq_left hle] using h1
      · simpa [min_eq_right hle] using h2
    exact Cslib.Algorithms.Lean.KCenter.centerDist_le_coe_iff.1 hmin
  exact (length_le_card_of_pairwise_add_lt hcov hsep).trans hcard

/-- Set-cardinality form of **Lemma `bound number centers`** (`main.tex:220-243`). -/
theorem card_fairCenter_le [Fintype P] [Nonempty P] {k : ℕ} {α Δ : ℝ} {r : P → ℝ}
    {order : List P} (hα : 0 < α)
    (hsorted : order.Pairwise fun p q => r p ≤ r q)
    (hr : ∀ p ∈ order, fairRadius k p ≤ r p)
    (hfeas : ∃ Cstar : Finset P, IsFeasible k α Cstar ∧ clusteringCost Cstar ≤ (Δ : WithTop ℝ)) :
    (fairCenter α Δ r order).card ≤ k := by
  classical
  exact (List.toFinset_card_le _).trans (length_fairCenterList_le hα hsorted hr hfeas)

/-- Unconditional coverage guarantee of `FairCenter` (`main.tex:252, 299-300, 574-578`): for any
`α > 0`, `Δ ≥ 0`, and `r ≥ 0` with `∀ p, p ∈ order`, the output `C = fairCenter α Δ r order`
satisfies `d(p, C) ≤ 2 \min\{\alpha r(p), \Delta\}` for every `p ∈ P`. -/
theorem centerDist_fairCenter_le {α Δ : ℝ} {r : P → ℝ} {order : List P}
    (hα : 0 < α) (hΔ : 0 ≤ Δ) (hr0 : ∀ p : P, 0 ≤ r p) (hcover : ∀ p : P, p ∈ order) (p : P) :
    centerDist (fairCenter α Δ r order) p ≤ ((2 * min (α * r p) Δ : ℝ) : WithTop ℝ) := by
  classical
  exact centerDist_fairCenterAux_le α Δ r hΔ order []
    (fun q _ => mul_nonneg hα.le (hr0 q)) p (hcover p)

/-- General bicriteria approximation guarantee of `FairCenter` for approximate radii
`r_k(p) ≤ r(p) ≤ c * r_k(p)` (reused by both Lemma 2 with `c = 1` and Theorem 2 with `c = 5`). -/
theorem fairCenter_approx_of_radius_bounds [Fintype P] [Nonempty P] {k : ℕ} {α Δ c : ℝ}
    {r : P → ℝ} {order : List P} (hα : 0 < α) (hΔ : 0 ≤ Δ)
    (hcover : ∀ p : P, p ∈ order)
    (hsorted : order.Pairwise fun p q => r p ≤ r q)
    (hr_lo : ∀ p : P, fairRadius k p ≤ r p)
    (hr_hi : ∀ p : P, r p ≤ c * fairRadius k p)
    (hfeas : ∃ Cstar : Finset P, IsFeasible k α Cstar ∧ clusteringCost Cstar ≤ (Δ : WithTop ℝ)) :
    (fairCenter α Δ r order).card ≤ k ∧
    clusteringCost (fairCenter α Δ r order) ≤ ((2 * Δ : ℝ) : WithTop ℝ) ∧
    IsIndividuallyFair (2 * c * α) k (fairCenter α Δ r order) := by
  have hr0 : ∀ p : P, 0 ≤ r p := fun p => (fairRadius_nonneg k p).trans (hr_lo p)
  refine ⟨card_fairCenter_le hα hsorted (fun p _ => hr_lo p) hfeas, ?_,
    isIndividuallyFair_iff.2 fun p => ?_⟩
  · rw [Cslib.Algorithms.Lean.KCenter.radius_le_iff]
    intro p
    exact (centerDist_fairCenter_le hα hΔ hr0 hcover p).trans
      (WithTop.coe_le_coe.2 (by linarith [min_le_right (α * r p) Δ]))
  · exact (centerDist_fairCenter_le hα hΔ hr0 hcover p).trans
      (WithTop.coe_le_coe.2 (by
        have h1 : min (α * r p) Δ ≤ α * r p := min_le_left _ _
        have h2 : α * r p ≤ α * (c * fairRadius k p) :=
          mul_le_mul_of_nonneg_left (hr_hi p) hα.le
        linarith))

/-- **Lemma `bicriteria approximation`** (`main.tex:246-253`): let `α > 0` and `Δ ≥ 0`. If there
exists a feasible solution for `α`-fair `k`-center with cost at most `Δ`, then
`FairCenter(k, α, Δ, r_k)` returns a `(2 α, k)`-fair set of at most `k` points with cost at most
`2 Δ`. -/
theorem fairCenter_bicriteria_approx [Fintype P] [Nonempty P] {k : ℕ} {α Δ : ℝ}
    {order : List P} (hα : 0 < α) (hΔ : 0 ≤ Δ)
    (hcover : ∀ p : P, p ∈ order)
    (hsorted : order.Pairwise fun p q => fairRadius k p ≤ fairRadius k q)
    (hfeas : ∃ Cstar : Finset P, IsFeasible k α Cstar ∧ clusteringCost Cstar ≤ (Δ : WithTop ℝ)) :
    (fairCenter α Δ (fairRadius k) order).card ≤ k ∧
    clusteringCost (fairCenter α Δ (fairRadius k) order) ≤ ((2 * Δ : ℝ) : WithTop ℝ) ∧
    IsIndividuallyFair (2 * α) k (fairCenter α Δ (fairRadius k) order) := by
  have h := fairCenter_approx_of_radius_bounds (c := 1) hα hΔ hcover hsorted
    (fun _ => le_rfl) (fun p => by simp) hfeas
  simpa only [mul_one] using h

end FairCenterPure

/-! ### Query-Monad Implementation of Algorithm 1 (`FairCenter`) and Algorithm 2 -/

section QueryAlgorithms

/-- Test whether some center `c ∈ acc` lies within distance `thresh` of `p`, querying at most
`2 * acc.length` operations (`dist` + `le`). -/
@[expose] def hasCloseCenterProg {n : ℕ} (p : Fin n) (thresh : ℝ) :
    List (Fin n) → FreeM (MetricOp n) Bool
  | [] => pure false
  | c :: cs => do
    let d ← askDist p c
    let close ← askLe d thresh
    if close then pure true else hasCloseCenterProg p thresh cs

/-- Evaluation of `hasCloseCenterProg`. -/
theorem eval_hasCloseCenterProg {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (p : Fin n) (thresh : ℝ) (acc : List (Fin n)) :
    (hasCloseCenterProg p thresh acc).eval (metricOracle pts) =
      by classical exact decide (∃ c ∈ acc, dist (pts p) (pts c) ≤ thresh) := by
  classical
  induction acc with
  | nil => simp [hasCloseCenterProg]
  | cons c cs ih =>
    simp only [hasCloseCenterProg, FreeM.eval_bind, eval_askDist, eval_askLe]
    by_cases h : dist (pts p) (pts c) ≤ thresh
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
      congr 1
      simp [h]

/-- Query count of `hasCloseCenterProg`: at most `2 * acc.length`. -/
theorem countQueries_hasCloseCenterProg_le {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (p : Fin n) (thresh : ℝ) (acc : List (Fin n)) :
    (hasCloseCenterProg p thresh acc).countQueries (metricOracle pts) ≤ 2 * acc.length := by
  induction acc with
  | nil => simp [hasCloseCenterProg]
  | cons c cs ih =>
    simp only [hasCloseCenterProg, FreeM.countQueries_bind, FreeM.countQueries_ite,
      FreeM.countQueries_pure, countQueries_askDist, countQueries_askLe, List.length_cons]
    split_ifs <;> omega

/-- Query-monad implementation of Algorithm 1 `FairCenter` with early exit as soon as `|C| > k`
(`main.tex:201-217, 293`), guaranteeing `O(n k)` operations per call. -/
@[expose] def fairCenterLoopProg {n : ℕ} (k : ℕ) (α Δ : ℝ) (r : Fin n → ℝ) :
    List (Fin n) → List (Fin n) → FreeM (MetricOp n) (Option (List (Fin n)))
  | [], acc => pure (some acc)
  | p :: ps, acc => do
    let _ ← tickStep
    let useR ← askLe (α * r p) Δ
    let thresh := 2 * cond useR (α * r p) Δ
    let covered ← hasCloseCenterProg p thresh acc
    match covered with
    | true => fairCenterLoopProg k α Δ r ps acc
    | false =>
      if acc.length < k then
        fairCenterLoopProg k α Δ r ps (acc ++ [p])
      else
        pure none

/-- Top-level query-monad Algorithm 1 `FairCenter` (`main.tex:201-217`). -/
@[expose] def fairCenterProg {n : ℕ} (k : ℕ) (α Δ : ℝ) (r : Fin n → ℝ) (order : List (Fin n)) :
    FreeM (MetricOp n) (Option (List (Fin n))) :=
  fairCenterLoopProg k α Δ r order []

/-- `fairCenterLoopProg` agrees with pure `fairCenterAux` whenever `|fairCenterAux| ≤ k`, and
returns `none` otherwise. -/
theorem eval_fairCenterLoopProg {P : Type*} [MetricSpace P] {n : ℕ} (e : Fin n ≃ P)
    (k : ℕ) (α Δ : ℝ) (r : Fin n → ℝ) (ps acc : List (Fin n)) (hacc : acc.length ≤ k) :
    let full := fairCenterAux α Δ (fun p => r (e.symm p)) (ps.map e) (acc.map e)
    (full.length ≤ k →
      ∃ L, (fairCenterLoopProg k α Δ r ps acc).eval (metricOracle e) = some L ∧
        L.map e = full) ∧
    (k < full.length →
      (fairCenterLoopProg k α Δ r ps acc).eval (metricOracle e) = none) := by
  classical
  induction ps generalizing acc with
  | nil =>
    simp only [List.map_nil, fairCenterAux, fairCenterLoopProg, FreeM.eval_pure, List.length_map]
    exact ⟨fun _ => ⟨acc, rfl, rfl⟩, fun h => absurd h (not_lt.2 hacc)⟩
  | cons p ps ih =>
    have hthresh : cond (decide (α * r p ≤ Δ)) (α * r p) Δ = min (α * r p) Δ := by
      by_cases h : α * r p ≤ Δ
      · simp [h]
      · simp [h, min_eq_right (le_of_not_ge h)]
    have hcov_iff : (∃ c ∈ acc, dist (e p) (e c) ≤ 2 * min (α * r p) Δ) ↔
        ¬ (((2 * min (α * r p) Δ : ℝ) : WithTop ℝ) <
          centerDist (acc.map e).toFinset (e p)) := by
      rw [not_lt, Cslib.Algorithms.Lean.KCenter.centerDist_le_coe_iff]
      constructor
      · rintro ⟨c, hc, hle⟩
        exact ⟨e c, List.mem_toFinset.2 (List.mem_map.2 ⟨c, hc, rfl⟩), hle⟩
      · rintro ⟨q, hq, hle⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hq)
        exact ⟨c, hc, hle⟩
    have hstep_eval : (fairCenterLoopProg k α Δ r (p :: ps) acc).eval (metricOracle e) =
        if (∃ c ∈ acc, dist (e p) (e c) ≤ 2 * min (α * r p) Δ) then
          (fairCenterLoopProg k α Δ r ps acc).eval (metricOracle e)
        else if acc.length < k then
          (fairCenterLoopProg k α Δ r ps (acc ++ [p])).eval (metricOracle e)
        else
          none := by
      simp only [fairCenterLoopProg, FreeM.eval_bind, eval_askLe]
      rw [hthresh, eval_hasCloseCenterProg]
      by_cases hc : ∃ c ∈ acc, dist (e p) (e c) ≤ 2 * min (α * r p) Δ
      · simp [hc]
      · simp [hc]
        split_ifs <;> rfl
    have hfull_eq : fairCenterAux α Δ (fun q => r (e.symm q)) ((p :: ps).map e) (acc.map e) =
        if (∃ c ∈ acc, dist (e p) (e c) ≤ 2 * min (α * r p) Δ) then
          fairCenterAux α Δ (fun q => r (e.symm q)) (ps.map e) (acc.map e)
        else
          fairCenterAux α Δ (fun q => r (e.symm q)) (ps.map e) ((acc ++ [p]).map e) := by
      rw [List.map_cons, fairCenterAux, Equiv.symm_apply_apply]
      by_cases hc : ∃ c ∈ acc, dist (e p) (e c) ≤ 2 * min (α * r p) Δ
      · rw [ite_eq_left hc, ite_eq_right (hcov_iff.1 hc)]
      · have hgt : ((2 * min (α * r p) Δ : ℝ) : WithTop ℝ) <
            centerDist (acc.map e).toFinset (e p) := by
          by_contra hnot
          exact hc (hcov_iff.2 hnot)
        rw [ite_eq_right hc, ite_eq_left hgt, List.map_append, List.map_singleton]
    dsimp only
    rw [hstep_eval, hfull_eq]
    by_cases hc : ∃ c ∈ acc, dist (e p) (e c) ≤ 2 * min (α * r p) Δ
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact ih acc hacc
    · rw [ite_eq_right hc, ite_eq_right hc]
      by_cases hlt : acc.length < k
      · rw [ite_eq_left hlt]
        exact ih (acc ++ [p]) (by simp; omega)
      · rw [ite_eq_right hlt]
        have hlen_ge : k + 1 ≤
            (fairCenterAux α Δ (fun q => r (e.symm q)) (ps.map e) ((acc ++ [p]).map e)).length := by
          have haux : ∀ (l₁ l₂ : List P),
              l₂.length ≤ (fairCenterAux α Δ (fun q => r (e.symm q)) l₁ l₂).length := by
            intro l₁
            induction l₁ with
            | nil => intro l₂; exact le_rfl
            | cons x xs ih₁ =>
              intro l₂
              simp only [fairCenterAux]
              split_ifs
              · exact (by simp : l₂.length ≤ (l₂ ++ [x]).length).trans (ih₁ _)
              · exact ih₁ _
          have h1 := haux (ps.map e) ((acc ++ [p]).map e)
          simp only [List.length_map, List.length_append, List.length_singleton] at h1
          omega
        exact ⟨fun h => absurd h (by omega), fun _ => rfl⟩

/-- Exact query-count bound for `fairCenterLoopProg`: at most `ps.length * (2 * k + 2)` operations
whenever `acc.length ≤ k`. -/
theorem countQueries_fairCenterLoopProg_le {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (k : ℕ) (α Δ : ℝ) (r : Fin n → ℝ) (ps acc : List (Fin n)) (hacc : acc.length ≤ k) :
    (fairCenterLoopProg k α Δ r ps acc).countQueries (metricOracle pts) ≤
      ps.length * (2 * k + 2) := by
  induction ps generalizing acc with
  | nil => simp [fairCenterLoopProg]
  | cons p ps ih =>
    simp only [fairCenterLoopProg, FreeM.countQueries_bind, countQueries_tickStep,
      countQueries_askLe, List.length_cons]
    have hcov := countQueries_hasCloseCenterProg_le pts p
      (2 * cond ((askLe (n := n) (α * r p) Δ).eval (metricOracle pts)) (α * r p) Δ) acc
    have hmul : (ps.length + 1) * (2 * k + 2) = ps.length * (2 * k + 2) + (2 * k + 2) := by ring
    cases (hasCloseCenterProg p
      (2 * cond ((askLe (n := n) (α * r p) Δ).eval (metricOracle pts)) (α * r p) Δ)
      acc).eval (metricOracle pts) with
    | true =>
      dsimp only
      have hrec := ih acc hacc
      omega
    | false =>
      dsimp only
      simp only [FreeM.countQueries_ite, FreeM.countQueries_pure]
      split_ifs with hlt
      · have hrec := ih (acc ++ [p]) (by simp; omega)
        omega
      · omega

/-- Query-count bound for `fairCenterProg`: at most `order.length * (2 * k + 2)` (`O(n k)`). -/
theorem countQueries_fairCenterProg_le {P : Type*} [MetricSpace P] {n : ℕ} (pts : Fin n → P)
    (k : ℕ) (α Δ : ℝ) (r : Fin n → ℝ) (order : List (Fin n)) :
    (fairCenterProg k α Δ r order).countQueries (metricOracle pts) ≤
      order.length * (2 * k + 2) :=
  countQueries_fairCenterLoopProg_le pts k α Δ r order [] (Nat.zero_le k)

/-- Top-level evaluation specification of `fairCenterProg` connecting it directly to
`fairCenterList` and `fairCenter`. -/
theorem eval_fairCenterProg {P : Type*} [MetricSpace P] {n : ℕ} (e : Fin n ≃ P)
    (k : ℕ) (α Δ : ℝ) (r : Fin n → ℝ) (order : List (Fin n)) :
    ((fairCenterList α Δ (fun p => r (e.symm p)) (order.map e)).length ≤ k →
      ∃ L, (fairCenterProg k α Δ r order).eval (metricOracle e) = some L ∧
        L.toFinset.map e.toEmbedding =
          fairCenter α Δ (fun p => r (e.symm p)) (order.map e)) ∧
    (k < (fairCenterList α Δ (fun p => r (e.symm p)) (order.map e)).length →
      (fairCenterProg k α Δ r order).eval (metricOracle e) = none) := by
  classical
  have h := eval_fairCenterLoopProg e k α Δ r order [] (Nat.zero_le k)
  simp only [List.map_nil] at h
  refine ⟨fun hle => ?_, fun hgt => h.2 hgt⟩
  obtain ⟨L, hL, hLeq⟩ := h.1 hle
  refine ⟨L, hL, ?_⟩
  ext p
  simp only [Finset.mem_map, List.mem_toFinset, Equiv.coe_toEmbedding, mem_fairCenter_iff,
    fairCenterList_eq_aux, ← hLeq, List.mem_map]

/-- Compute all pairwise distances `D` together with the `k`-fairness radii `r_k` for a list of
indices `is` in one pass (`n` distance queries + `selectProg` per point). -/
@[expose] noncomputable def allDistsAndRadiiProg {n : ℕ} (k : ℕ) :
    List (Fin n) → FreeM (MetricOp n) (List ℝ × (Fin n → ℝ))
  | [] => pure ([], fun _ => 0)
  | i :: is => do
    let row ← mapDistProg i (List.finRange n)
    let ri? ← selectProg (fairRank n k - 1) row
    let (restD, restR) ← allDistsAndRadiiProg k is
    pure (row ++ restD, fun j => if j = i then ri?.getD 0 else restR j)

/-- Evaluation of `allDistsAndRadiiProg`: the returned distance list contains every
`dist (e i) (e j)` for `i ∈ is`, and the returned radius function equals `fairRadius k (e i)`
on every `i ∈ is`. -/
theorem eval_allDistsAndRadiiProg {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} (hk : 0 < k) (e : Fin (Fintype.card P) ≃ P) (is : List (Fin (Fintype.card P))) :
    let res := (allDistsAndRadiiProg k is).eval (metricOracle e)
    res.1.length = is.length * Fintype.card P ∧
    (∀ i ∈ is, ∀ j : Fin (Fintype.card P), dist (e i) (e j) ∈ res.1) ∧
    (∀ d ∈ res.1, 0 ≤ d) ∧
    (∀ i ∈ is, res.2 i = fairRadius k (e i)) := by
  have hb := fairRank_bounds (Fintype.card_pos (α := P)) hk
  induction is with
  | nil => simp [allDistsAndRadiiProg]
  | cons i is ih =>
    simp only [allDistsAndRadiiProg, FreeM.eval_bind, FreeM.eval_pure, eval_mapDistProg,
      eval_selectProg, List.length_append, List.length_map, List.length_finRange, List.length_cons]
    rw [mergeSort_map_finRange_eq_orderStatistic (fun j => dist (e i) (e j))
      (fairRank (Fintype.card P) k - 1) (by omega), Option.getD_some]
    have hri : TauCeti.orderStatistic ⟨fairRank (Fintype.card P) k - 1, by omega⟩
        (fun j => dist (e i) (e j)) = fairRadius k (e i) :=
      (fairRadius_eq_orderStatistic hk e (e i)).symm
    obtain ⟨hlen, hmem, hnn, hrad⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hlen]; ring
    · intro x hx j
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
      · exact List.mem_append_right _ (hmem x hx' j)
    · intro d hd
      rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hd
        exact dist_nonneg
      · exact hnn d hd
    · intro x hx
      by_cases hxi : x = i
      · subst hxi; simp [hri]
      · simp only [hxi, ↓reduceIte]
        exact hrad x ((List.mem_cons.1 hx).resolve_left hxi)

/-- Query count of `allDistsAndRadiiProg`: at most `38 * is.length * n` operations. -/
theorem countQueries_allDistsAndRadiiProg_le {P : Type*} [MetricSpace P] {n : ℕ}
    (pts : Fin n → P) (k : ℕ) (is : List (Fin n)) :
    (allDistsAndRadiiProg k is).countQueries (metricOracle pts) ≤ 38 * is.length * n := by
  induction is with
  | nil => simp [allDistsAndRadiiProg]
  | cons i is ih =>
    simp only [allDistsAndRadiiProg, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
      countQueries_mapDistProg, List.length_finRange, eval_mapDistProg, List.length_cons]
    have hsel := countQueries_selectProg_le pts (fairRank n k - 1)
      ((List.finRange n).map fun j => dist (pts i) (pts j))
    simp only [List.length_map, List.length_finRange] at hsel
    have hmul : 38 * (is.length + 1) * n = 38 * is.length * n + 38 * n := by ring
    omega

/-- **Algorithm 2 `(2, 2)-ApproxFairCenter`** (`main.tex:257-276`):
1. Compute all `n^2` pairwise distances `D` and exact `k`-fairness radii `r_k` (`O(n^2)`).
2. Sort `P` non-decreasingly by `r_k` (`O(n \log n)`).
3. Run median-partition binary search over `D` without sorting `D` (`main.tex:290-293`) using
   `FairCenter` with early exit (`O(n^2 + k n \log n)`).
4. Return `FairCenter(k, α, Δ, r_k)` for the found `Δ`, or `none` if none exists. -/
@[expose] noncomputable def approxFairCenter22Prog {n : ℕ} (k : ℕ) (α : ℝ) :
    FreeM (MetricOp n) (Option (List (Fin n))) := do
  let (D, rk) ← allDistsAndRadiiProg k (List.finRange n)
  let sorted ← sortByKeyProg rk (List.finRange n)
  let Δ? ← medianSearchProg
    (fun Δ => Option.isSome <$> fairCenterProg k α Δ rk sorted) D none
  match Δ? with
  | none => pure none
  | some Δ => fairCenterProg k α Δ rk sorted

/-- Helper: mapping a list of indices `L : List (Fin n)` via `e : Fin n ≃ P` gives the same
`Finset P` as `L.toFinset.map e.toEmbedding`. -/
theorem map_toFinset_eq_toFinset_map {P : Type*} [DecidableEq P] {n : ℕ} (e : Fin n ≃ P)
    (L : List (Fin n)) : (L.map e).toFinset = L.toFinset.map e.toEmbedding := by
  ext p
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_map, Equiv.coe_toEmbedding]

/-- **Theorem `thm: result discrete` (Correctness)** (`main.tex:279-294`): let `0 < k` and `α > 0`.
If there exists a feasible solution for `α`-fair `k`-center, then Algorithm 2
`(2, 2)-ApproxFairCenter` returns `some L` whose center set `C = L.toFinset.map e.toEmbedding` is
a `(2, 2)`-approximation for `α`-fair `k`-center (`|C| ≤ k`, `cost(P, C) ≤ 2 Δ*`, and
`(2 α, k)`-fair). -/
theorem approxFairCenter22_correct {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 0 < α) (e : Fin (Fintype.card P) ≃ P)
    (hfeas : ∃ C : Finset P, IsFeasible k α C) :
    ∃ L, (approxFairCenter22Prog (n := Fintype.card P) k α).eval (metricOracle e) = some L ∧
      IsBicriteriaApprox k α 2 2 (L.toFinset.map e.toEmbedding) := by
  classical
  obtain ⟨Δstar, hΔstar0, hopt, p₀, q₀, hpq⟩ := exists_real_eq_fairOptCost hfeas
  obtain ⟨Cstar, hCstar_feas, hCstar_cost⟩ := exists_feasible_eq_fairOptCost hfeas
  have hall := eval_allDistsAndRadiiProg hk e (List.finRange (Fintype.card P))
  set res := (allDistsAndRadiiProg k (List.finRange (Fintype.card P))).eval (metricOracle e)
  set D := res.1
  set rk := res.2
  have hD_mem : Δstar ∈ D := by
    rw [← hpq]
    have h1 := hall.2.1 (e.symm p₀) (List.mem_finRange _) (e.symm q₀)
    simpa only [Equiv.apply_symm_apply] using h1
  have hrk_eq : ∀ i, rk i = fairRadius k (e i) := fun i => hall.2.2.2 i (List.mem_finRange i)
  have hrk_fn : (fun p : P => rk (e.symm p)) = fairRadius k := by
    funext p; rw [hrk_eq, Equiv.apply_symm_apply]
  set sorted := (sortByKeyProg rk (List.finRange (Fintype.card P))).eval (metricOracle e)
  have hperm : sorted.Perm (List.finRange (Fintype.card P)) :=
    perm_eval_sortByKeyProg e rk (List.finRange (Fintype.card P))
  have hcover : ∀ p : P, p ∈ sorted.map e := fun p =>
    List.mem_map.2 ⟨e.symm p, hperm.mem_iff.2 (List.mem_finRange _), e.apply_symm_apply p⟩
  have hsorted : (sorted.map e).Pairwise fun p q => fairRadius k p ≤ fairRadius k q := by
    have hp := pairwise_eval_sortByKeyProg e rk (List.finRange (Fintype.card P))
    rw [List.pairwise_map]
    exact hp.imp fun {i j} h => by rwa [hrk_eq i, hrk_eq j] at h
  have hsuffix : ∀ y : ℝ, Δstar ≤ y →
      (Option.isSome <$> fairCenterProg k α y rk sorted).eval (metricOracle e) = true := by
    intro y hy
    simp only [FreeM.eval_map]
    have hlen : (fairCenterList α y (fairRadius k) (sorted.map e)).length ≤ k := by
      refine length_fairCenterList_le hα hsorted (fun _ _ => le_rfl) ⟨Cstar, hCstar_feas, ?_⟩
      rw [hCstar_cost, hopt]
      exact WithTop.coe_le_coe.2 hy
    have hev := (eval_fairCenterLoopProg e k α y rk sorted [] (Nat.zero_le k)).1
    simp only [hrk_fn, List.map_nil] at hev
    obtain ⟨L, hL, _⟩ := hev hlen
    simp [fairCenterProg, hL]
  obtain ⟨Δ, hΔ_eq, hΔ_mem, hΔ_le, hΔ_ok⟩ :=
    eval_medianSearchProg_spec e
      (fun y => Option.isSome <$> fairCenterProg k α y rk sorted) hD_mem hsuffix
  have hΔ0 : 0 ≤ Δ := hall.2.2.1 Δ hΔ_mem
  simp only [FreeM.eval_map] at hΔ_ok
  cases hfc : (fairCenterProg k α Δ rk sorted).eval (metricOracle e) with
  | none => simp [hfc] at hΔ_ok
  | some L =>
    have hfull_le : (fairCenterList α Δ (fairRadius k) (sorted.map e)).length ≤ k := by
      by_contra hgt
      push Not at hgt
      have hnone := (eval_fairCenterLoopProg e k α Δ rk sorted [] (Nat.zero_le k)).2
      simp only [hrk_fn, List.map_nil] at hnone
      rw [fairCenterProg, hnone hgt] at hfc
      cases hfc
    have hev := (eval_fairCenterLoopProg e k α Δ rk sorted [] (Nat.zero_le k)).1
    simp only [hrk_fn, List.map_nil] at hev
    obtain ⟨L', hL', hL'_eq⟩ := hev hfull_le
    rw [fairCenterProg, hL'] at hfc
    cases hfc
    have hset_eq : L.toFinset.map e.toEmbedding =
        fairCenter α Δ (fairRadius k) (sorted.map e) := by
      rw [← map_toFinset_eq_toFinset_map]
      simp [fairCenter, fairCenterList, hL'_eq]
    refine ⟨L, ?_, ?_⟩
    · simp only [approxFairCenter22Prog, FreeM.eval_bind]
      change (match (medianSearchProg
          (fun y => Option.isSome <$> fairCenterProg k α y rk sorted) D none).eval
            (metricOracle e) with
        | none => (pure none : FreeM (MetricOp (Fintype.card P))
            (Option (List (Fin (Fintype.card P)))))
        | some d => fairCenterProg k α d rk sorted).eval (metricOracle e) = some L
      rw [hΔ_eq]
      dsimp only
      rw [fairCenterProg, hL']
    · rw [hset_eq, isBicriteriaApprox_iff]
      refine ⟨(List.toFinset_card_le _).trans hfull_le, ?_, isIndividuallyFair_iff.2 fun p => ?_⟩
      · intro Δ' hΔ'
        rw [hopt, WithTop.coe_le_coe] at hΔ'
        rw [Cslib.Algorithms.Lean.KCenter.radius_le_iff]
        intro p
        have hc := centerDist_fairCenter_le (r := fairRadius k) hα hΔ0 (fairRadius_nonneg k)
          hcover p
        exact hc.trans (WithTop.coe_le_coe.2 (by
          have : min (α * fairRadius k p) Δ ≤ Δ := min_le_right _ _
          linarith))
      · have hc := centerDist_fairCenter_le (r := fairRadius k) hα hΔ0 (fairRadius_nonneg k)
          hcover p
        exact hc.trans (WithTop.coe_le_coe.2 (by
          have : min (α * fairRadius k p) Δ ≤ α * fairRadius k p := min_le_left _ _
          linarith))

/-- **Post-Theorem 1 Remark** (`main.tex:296-300`):
(1) If Algorithm 2 returns `none`, then no feasible solution for `α`-fair `k`-center exists.
(2) Whenever Algorithm 2 returns `some L` (even without assuming feasibility of `α`-fair
`k`-center), the returned set `C = L.toFinset.map e.toEmbedding` has size at most `k` and is
`(2 α, k)`-fair. -/
theorem approxFairCenter22_infeasible_remark {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 0 < α) (e : Fin (Fintype.card P) ≃ P) :
    ((approxFairCenter22Prog (n := Fintype.card P) k α).eval (metricOracle e) = none →
      ¬ ∃ C : Finset P, IsFeasible k α C) ∧
    (∀ L, (approxFairCenter22Prog (n := Fintype.card P) k α).eval (metricOracle e) = some L →
      IsFeasible k (2 * α) (L.toFinset.map e.toEmbedding)) := by
  classical
  refine ⟨fun hnone hfeas => ?_, fun L hL => ?_⟩
  · obtain ⟨L, hsome, _⟩ := approxFairCenter22_correct hk hα e hfeas
    rw [hnone] at hsome
    cases hsome
  · have hall := eval_allDistsAndRadiiProg hk e (List.finRange (Fintype.card P))
    set res := (allDistsAndRadiiProg k (List.finRange (Fintype.card P))).eval (metricOracle e)
    set D := res.1
    set rk := res.2
    have hrk_eq : ∀ i, rk i = fairRadius k (e i) := fun i => hall.2.2.2 i (List.mem_finRange i)
    have hrk_fn : (fun p : P => rk (e.symm p)) = fairRadius k := by
      funext p; rw [hrk_eq, Equiv.apply_symm_apply]
    set sorted := (sortByKeyProg rk (List.finRange (Fintype.card P))).eval (metricOracle e)
    have hperm : sorted.Perm (List.finRange (Fintype.card P)) :=
      perm_eval_sortByKeyProg e rk (List.finRange (Fintype.card P))
    have hcover : ∀ p : P, p ∈ sorted.map e := fun p =>
      List.mem_map.2 ⟨e.symm p, hperm.mem_iff.2 (List.mem_finRange _), e.apply_symm_apply p⟩
    simp only [approxFairCenter22Prog, FreeM.eval_bind] at hL
    have hL' : (match (medianSearchProg
        (fun y => Option.isSome <$> fairCenterProg k α y rk sorted) D none).eval
          (metricOracle e) with
      | none => (pure none : FreeM (MetricOp (Fintype.card P))
          (Option (List (Fin (Fintype.card P)))))
      | some d => fairCenterProg k α d rk sorted).eval (metricOracle e) = some L := hL
    cases hmed : (medianSearchProg
        (fun y => Option.isSome <$> fairCenterProg k α y rk sorted) D none).eval
          (metricOracle e) with
    | none =>
      rw [hmed] at hL'
      simp at hL'
    | some Δ =>
      rw [hmed] at hL'
      dsimp only at hL'
      have hsound := eval_medianSearchProg_sound e
        (fun y => Option.isSome <$> fairCenterProg k α y rk sorted) D none
        (fun _ hb => by cases hb) Δ hmed
      have hΔ0 : 0 ≤ Δ := hall.2.2.1 Δ (hsound.2.resolve_right (by simp))
      have hfull_le : (fairCenterList α Δ (fairRadius k) (sorted.map e)).length ≤ k := by
        by_contra hgt
        push Not at hgt
        have hnone := (eval_fairCenterLoopProg e k α Δ rk sorted [] (Nat.zero_le k)).2
        simp only [hrk_fn, List.map_nil] at hnone
        rw [fairCenterProg, hnone hgt] at hL'
        cases hL'
      have hev := (eval_fairCenterLoopProg e k α Δ rk sorted [] (Nat.zero_le k)).1
      simp only [hrk_fn, List.map_nil] at hev
      obtain ⟨L', hL'', hL'_eq⟩ := hev hfull_le
      rw [fairCenterProg, hL''] at hL'
      cases hL'
      have hset_eq : L.toFinset.map e.toEmbedding =
          fairCenter α Δ (fairRadius k) (sorted.map e) := by
        rw [← map_toFinset_eq_toFinset_map]
        simp [fairCenter, fairCenterList, hL'_eq]
      rw [hset_eq, isFeasible_iff]
      refine ⟨(List.toFinset_card_le _).trans hfull_le, isIndividuallyFair_iff.2 fun p => ?_⟩
      have hc := centerDist_fairCenter_le (r := fairRadius k) hα hΔ0 (fairRadius_nonneg k)
        hcover p
      exact hc.trans (WithTop.coe_le_coe.2 (by
        have : min (α * fairRadius k p) Δ ≤ α * fairRadius k p := min_le_left _ _
        linarith))

/-- Helper: `Nat.log 2 (n * n) ≤ 2 * Nat.log 2 n + 1`. -/
theorem nat_log_two_sq_le (n : ℕ) : Nat.log 2 (n * n) ≤ 2 * Nat.log 2 n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have h2 : n * n < 2 ^ (2 * Nat.log 2 n + 2) := by
      calc n * n < 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) := Nat.mul_lt_mul'' h1 h1
        _ = 2 ^ ((Nat.log 2 n + 1) + (Nat.log 2 n + 1)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (2 * Nat.log 2 n + 2) := by ring_nf
    exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (Nat.mul_ne_zero hn.ne' hn.ne') h2)

/-- **Theorem `thm: result discrete` (Running Time)** (`main.tex:279-294`): Algorithm 2
`(2, 2)-ApproxFairCenter` uses at most `116 n^2 + n \lceil \log_2 n \rceil +
(2 \lfloor \log_2 n \rfloor + 3)(2 k + 2) n = O(n^2 + k n \log n)` operations unconditionally. -/
theorem countQueries_approxFairCenter22Prog_le {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} (hk : 0 < k) (α : ℝ) (e : Fin (Fintype.card P) ≃ P) :
    (approxFairCenter22Prog (n := Fintype.card P) k α).countQueries (metricOracle e) ≤
      116 * (Fintype.card P) ^ 2 + Fintype.card P * Nat.clog 2 (Fintype.card P) +
        (2 * Nat.log 2 (Fintype.card P) + 3) * (2 * k + 2) * Fintype.card P := by
  have hall := eval_allDistsAndRadiiProg hk e (List.finRange (Fintype.card P))
  set res := (allDistsAndRadiiProg k (List.finRange (Fintype.card P))).eval (metricOracle e)
  set D := res.1
  set rk := res.2
  have hD_len : D.length = Fintype.card P * Fintype.card P := by
    simpa [List.length_finRange] using hall.1
  set sorted := (sortByKeyProg rk (List.finRange (Fintype.card P))).eval (metricOracle e)
  have hsorted_len : sorted.length = Fintype.card P := by
    have hp := perm_eval_sortByKeyProg e rk (List.finRange (Fintype.card P))
    simpa [List.length_finRange] using hp.length_eq
  have hc1 := countQueries_allDistsAndRadiiProg_le e k (List.finRange (Fintype.card P))
  simp only [List.length_finRange] at hc1
  have hc2 := countQueries_sortByKeyProg_le e rk (List.finRange (Fintype.card P))
  simp only [List.length_finRange] at hc2
  have htest_le : ∀ Δ : ℝ,
      (Option.isSome <$> fairCenterProg k α Δ rk sorted).countQueries (metricOracle e) ≤
        Fintype.card P * (2 * k + 2) := by
    intro Δ
    rw [FreeM.countQueries_map]
    exact (countQueries_fairCenterProg_le e k α Δ rk sorted).trans (by rw [hsorted_len])
  have hc3 := countQueries_medianSearchProg_le e
    (fun Δ => Option.isSome <$> fairCenterProg k α Δ rk sorted) htest_le D none
  have hc4 : ∀ Δ? : Option ℝ,
      (match Δ? with
        | none => (pure none : FreeM (MetricOp (Fintype.card P))
            (Option (List (Fin (Fintype.card P)))))
        | some Δ => fairCenterProg k α Δ rk sorted).countQueries (metricOracle e) ≤
        Fintype.card P * (2 * k + 2) := by
    intro Δ?
    cases Δ? with
    | none => simp
    | some Δ =>
      exact (countQueries_fairCenterProg_le e k α Δ rk sorted).trans (by rw [hsorted_len])
  have hfinal := hc4 ((medianSearchProg
    (fun Δ => Option.isSome <$> fairCenterProg k α Δ rk sorted) D none).eval (metricOracle e))
  have hlog_sq := nat_log_two_sq_le (Fintype.card P)
  have hD_step :
      (if D.length = 0 then 0
        else (Nat.log 2 D.length + 1) * (Fintype.card P * (2 * k + 2))) ≤
      (2 * Nat.log 2 (Fintype.card P) + 2) * (Fintype.card P * (2 * k + 2)) := by
    split_ifs
    · exact Nat.zero_le _
    · rw [hD_len]
      exact Nat.mul_le_mul_right _ (by omega)
  have hbind : (approxFairCenter22Prog (n := Fintype.card P) k α).countQueries (metricOracle e) =
      (allDistsAndRadiiProg k (List.finRange (Fintype.card P))).countQueries (metricOracle e) +
      (sortByKeyProg rk (List.finRange (Fintype.card P))).countQueries (metricOracle e) +
      (medianSearchProg (fun Δ => Option.isSome <$> fairCenterProg k α Δ rk sorted)
        D none).countQueries (metricOracle e) +
      (match (medianSearchProg (fun Δ => Option.isSome <$> fairCenterProg k α Δ rk sorted)
        D none).eval (metricOracle e) with
      | none => (pure none : FreeM (MetricOp (Fintype.card P))
          (Option (List (Fin (Fintype.card P)))))
      | some Δ => fairCenterProg k α Δ rk sorted).countQueries (metricOracle e) := by
    simp only [approxFairCenter22Prog, FreeM.countQueries_bind, add_assoc]
    rfl
  rw [hbind]
  have hmul1 : (2 * Nat.log 2 (Fintype.card P) + 2) * (Fintype.card P * (2 * k + 2)) +
      Fintype.card P * (2 * k + 2) =
      (2 * Nat.log 2 (Fintype.card P) + 3) * (2 * k + 2) * Fintype.card P := by ring
  have hmul2 : 38 * Fintype.card P * Fintype.card P + 78 * D.length =
      116 * (Fintype.card P) ^ 2 := by rw [hD_len]; ring
  omega

/-- Elementary bound `1 / 2 ≤ Real.log 2`. -/
theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-((1 : ℝ) / 2)) := by
    have := Real.add_one_le_exp (-((1 : ℝ) / 2))
    linarith
  have h2 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at h3

/-- Real-valued asymptotic running-time bound for **Theorem `thm: result discrete`**
(`main.tex:279-294`): for `n ≥ 2` and `k ≥ 1`, Algorithm 2 uses at most
`116 n^2 + 44 k n \ln n` (`O(n^2 + k n \log n)`) operations. -/
theorem countQueries_approxFairCenter22Prog_real_le {P : Type*} [MetricSpace P] [Fintype P]
    [Nonempty P] {k : ℕ} (hk : 0 < k) (hn : 2 ≤ Fintype.card P) (α : ℝ)
    (e : Fin (Fintype.card P) ≃ P) :
    ((approxFairCenter22Prog (n := Fintype.card P) k α).countQueries (metricOracle e) : ℝ) ≤
      116 * (Fintype.card P : ℝ) ^ 2 +
        44 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log (Fintype.card P : ℝ) := by
  have hnat := countQueries_approxFairCenter22Prog_le hk α e
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := half_le_log_two
  have hlogn_ge : Real.log 2 ≤ Real.log (Fintype.card P : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hnatlog : (Nat.log 2 (Fintype.card P) : ℝ) ≤ Real.log (Fintype.card P : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have hpow : ((2 ^ Nat.log 2 (Fintype.card P) : ℕ) : ℝ) ≤ (Fintype.card P : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hln := Real.log_le_log (by positivity) hpow
    simpa [Real.log_pow] using hln
  have hnatlog_le : (Nat.log 2 (Fintype.card P) : ℝ) ≤ 2 * Real.log (Fintype.card P : ℝ) := by
    have h1 : Real.log (Fintype.card P : ℝ) / Real.log 2 ≤
        Real.log (Fintype.card P : ℝ) / ((1 : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog2_ge
    linarith
  have hclog_le : (Nat.clog 2 (Fintype.card P) : ℝ) ≤ (Nat.log 2 (Fintype.card P) : ℝ) + 1 := by
    have : Nat.clog 2 (Fintype.card P) ≤ Nat.log 2 (Fintype.card P) + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) (Fintype.card P)).le
    exact_mod_cast this
  have h1_le_2log : (1 : ℝ) ≤ 2 * Real.log (Fintype.card P : ℝ) := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ (Fintype.card P : ℝ) := Nat.cast_nonneg _
  have hcast : ((approxFairCenter22Prog (n := Fintype.card P) k α).countQueries
      (metricOracle e) : ℝ) ≤
      116 * (Fintype.card P : ℝ) ^ 2 + (Fintype.card P : ℝ) * (Nat.clog 2 (Fintype.card P) : ℝ) +
        (2 * (Nat.log 2 (Fintype.card P) : ℝ) + 3) * (2 * (k : ℝ) + 2) * (Fintype.card P : ℝ) := by
    exact_mod_cast hnat
  have ht1 : (Fintype.card P : ℝ) * (Nat.clog 2 (Fintype.card P) : ℝ) ≤
      4 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log (Fintype.card P : ℝ) := by
    have hcl : (Nat.clog 2 (Fintype.card P) : ℝ) ≤ 4 * Real.log (Fintype.card P : ℝ) := by linarith
    calc (Fintype.card P : ℝ) * (Nat.clog 2 (Fintype.card P) : ℝ)
        ≤ (Fintype.card P : ℝ) * (4 * Real.log (Fintype.card P : ℝ)) :=
          mul_le_mul_of_nonneg_left hcl hn0
      _ = 1 * (4 * (Fintype.card P : ℝ) * Real.log (Fintype.card P : ℝ)) := by ring
      _ ≤ (k : ℝ) * (4 * (Fintype.card P : ℝ) * Real.log (Fintype.card P : ℝ)) :=
          mul_le_mul_of_nonneg_right hk1 (by positivity)
      _ = 4 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log (Fintype.card P : ℝ) := by ring
  have ht2 : (2 * (Nat.log 2 (Fintype.card P) : ℝ) + 3) * (2 * (k : ℝ) + 2) *
      (Fintype.card P : ℝ) ≤
      40 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log (Fintype.card P : ℝ) := by
    have ha : 2 * (Nat.log 2 (Fintype.card P) : ℝ) + 3 ≤
        10 * Real.log (Fintype.card P : ℝ) := by linarith
    have hb : 2 * (k : ℝ) + 2 ≤ 4 * (k : ℝ) := by linarith
    have hprod : (2 * (Nat.log 2 (Fintype.card P) : ℝ) + 3) * (2 * (k : ℝ) + 2) ≤
        (10 * Real.log (Fintype.card P : ℝ)) * (4 * (k : ℝ)) :=
      mul_le_mul ha hb (by positivity) (by positivity)
    calc (2 * (Nat.log 2 (Fintype.card P) : ℝ) + 3) * (2 * (k : ℝ) + 2) * (Fintype.card P : ℝ)
        ≤ (10 * Real.log (Fintype.card P : ℝ)) * (4 * (k : ℝ)) * (Fintype.card P : ℝ) :=
          mul_le_mul_of_nonneg_right hprod hn0
      _ = 40 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log (Fintype.card P : ℝ) := by ring
  linarith

/-- **Theorem `thm: result discrete`** (`main.tex:279-294`, combined correctness and running time;
also covers Result 1 at `main.tex:86-90`): for `0 < k`, `2 ≤ |P|`, and `α > 0`, if there exists a
feasible solution for `α`-fair `k`-center, then Algorithm 2 `(2, 2)-ApproxFairCenter` computes a
`(2, 2)`-approximation for `α`-fair `k`-center in at most `116 n^2 + 44 k n \ln n`
(`O(n^2 + k n \log n)`) operations. -/
theorem theorem_result_discrete {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} {α : ℝ} (hk : 0 < k) (hn : 2 ≤ Fintype.card P) (hα : 0 < α)
    (e : Fin (Fintype.card P) ≃ P)
    (hfeas : ∃ C : Finset P, IsFeasible k α C) :
    (∃ L, (approxFairCenter22Prog (n := Fintype.card P) k α).eval (metricOracle e) = some L ∧
      IsBicriteriaApprox k α 2 2 (L.toFinset.map e.toEmbedding)) ∧
    ((approxFairCenter22Prog (n := Fintype.card P) k α).countQueries (metricOracle e) : ℝ) ≤
      116 * (Fintype.card P : ℝ) ^ 2 +
        44 * (k : ℝ) * (Fintype.card P : ℝ) * Real.log (Fintype.card P : ℝ) :=
  ⟨approxFairCenter22_correct hk hα e hfeas,
   countQueries_approxFairCenter22Prog_real_le hk hn α e⟩

end QueryAlgorithms

end Papers.arxiv_2412_04943
