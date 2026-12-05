module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2407_14445.Defs

import Mathlib.Computability.Reduce
import TauCeti.Computability.RE

/-!
# Index Characterizations, Monotonizability, and Equivalence of Limit Theorem Forms

This module formalizes the Section 1 propositions relating Solovay reducibility, monotone
translation functions, and the index vs. rational formulations of the Barmpalias–Lewis-Pye Limit
Theorem from `arXiv:2407.14445`:

- Index characterizations (`Solovay-reducibility:index`, `Solovay-reducibility:index:exist`):
  `solovayRedWithConst_iff_index`, `solovayRedWithConst_iff_exists_approx`.
- Monotonizability with preserved Solovay constant (`monotonizable`):
  `solovayRedWithConst_iff_monotone`, `solovayRed_iff_monotoneSolovayRed`.
- Equivalence between index and monotone-translation rational forms of the Limit Theorem
  (`rational-index-equivalence`): `limitTheorem_index_iff_rational`.

## Main declarations

- `exists_index_of_solovayRedWithConst`, `solovayRedWithConst_iff_index`,
  `solovayRedWithConst_iff_exists_approx`, `solovayRedWithConst_iff_monotone`,
  `solovayRed_iff_monotoneSolovayRed`, `limitTheorem_index_iff_rational`.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`):
  - `\label{Solovay-reducibility:index}`: `solovayRedWithConst_iff_index`.
  - `\label{Solovay-reducibility:index:exist}`: `solovayRedWithConst_iff_exists_approx`.
  - `\label{monotonizable}`: `solovayRedWithConst_iff_monotone`,
    `solovayRed_iff_monotoneSolovayRed`.
  - `\label{rational-index-equivalence}`: `limitTheorem_index_iff_rational`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14445

open scoped Topology
open Computability

section SearchApprox

private def searchApproxFn (P : ℚ → ℕ → Bool) (a : ℕ → ℚ) (shift : ℕ) (q : ℚ) : Part ℚ :=
  (searchIndex P q).map fun m ↦ a (m - shift)

private lemma isMonotoneTranslationFn_searchApproxFn {P : ℚ → ℕ → Bool} {a b : ℕ → ℚ}
    {shift : ℕ} {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (ha : IsStrictUnitLeftCEApprox a α) (hb : IsStrictUnitLeftCEApprox b β)
    (hP_comp : Computable₂ P)
    (hP_ex : ∀ q : ℚ, (q : ℝ) < β → ∃ m : ℕ, P q m = true)
    (hP_true : ∀ {q : ℚ} {m : ℕ}, P q m = true → q ≤ b m)
    (hP_mono : ∀ {p q : ℚ} {m : ℕ}, p ≤ q → P q m = true → P p m = true) :
    IsMonotoneTranslationFn (searchApproxFn P a shift) β α := by
  obtain ⟨ha_comp, ha_mono, ha_bnds, ha_tend⟩ := isStrictUnitLeftCEApprox_iff.mp ha
  obtain ⟨_, hb_mono, hb_bnds, _⟩ := isStrictUnitLeftCEApprox_iff.mp hb
  have hpartrec : Partrec (searchApproxFn P a shift) :=
    (partrec_searchIndex hP_comp).map
      (ha_comp.comp (Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const shift))).to₂
  refine isMonotoneTranslationFn_iff.mpr ⟨isTranslationFn_iff.mpr ⟨hβ.1, hpartrec, ?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨hq0, hq1, _, _⟩ := searchIndex_spec hq
    have ham := ha_bnds ((searchIndex P q).get hq - shift)
    exact ⟨hq0, hq1, ham.1, Rat.cast_lt.mp (ham.2.trans (by simpa using hα.2 : α < ((1 : ℚ) : ℝ)))⟩
  · intro q hq0 hqβ
    have hdom : (searchApproxFn P a shift q).Dom :=
      searchIndex_dom_iff.mpr
        ⟨hq0, Rat.cast_lt.mp (hqβ.trans (by simpa using hβ.2 : β < ((1 : ℚ) : ℝ))), hP_ex q hqβ⟩
    exact ⟨hdom, (ha_bnds _).2⟩
  · rw [tendsto_ratLeftFilter_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_tend ε hε
    refine ⟨(b (N + shift) : ℝ), (hb_bnds (N + shift)).2, fun q hqN hqβ ↦ ?_⟩
    have hq0 : 0 ≤ q := (hb_bnds (N + shift)).1.trans (Rat.cast_lt.mp hqN).le
    have hdom : (searchApproxFn P a shift q).Dom :=
      searchIndex_dom_iff.mpr
        ⟨hq0, Rat.cast_lt.mp (hqβ.trans (by simpa using hβ.2 : β < ((1 : ℚ) : ℝ))), hP_ex q hqβ⟩
    set k := (searchIndex P q).get hdom
    have hqk : q ≤ b k := hP_true (searchIndex_spec hdom).2.2.1
    have hNk : N + shift ≤ k := by
      by_contra hlt
      exact not_lt.mpr (hqk.trans (hb_mono (not_le.mp hlt).le)) (Rat.cast_lt.mp hqN)
    have haNk : (a N : ℝ) ≤ (a (k - shift) : ℝ) := Rat.cast_le.mpr (ha_mono (by omega))
    have haklt : (a (k - shift) : ℝ) < α := (ha_bnds (k - shift)).2
    have hdistN := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hdistN
    rw [partRatVal_eq_get hdom, show (searchApproxFn P a shift q).get hdom = a (k - shift) by rfl,
      abs_lt]
    exact ⟨by linarith, by linarith⟩
  · intro p q hp hq hpq
    apply ha_mono
    apply Nat.sub_le_sub_right
    by_contra hlt
    have hm := (searchIndex_spec hp).2.2.2 ((searchIndex P q).get hq) (not_le.mp hlt)
    have htrue : P p ((searchIndex P q).get hq) = true :=
      hP_mono hpq (searchIndex_spec hq).2.2.1
    rw [htrue] at hm
    exact Bool.noConfusion hm

private def upperApproxFn (a b : ℕ → ℚ) (q : ℚ) : Part ℚ :=
  searchApproxFn (fun q m ↦ decide (q < b m)) a 0 q

private def lowerApproxFn (a b : ℕ → ℚ) (q : ℚ) : Part ℚ :=
  searchApproxFn (fun q m ↦ decide (q ≤ b m)) a 1 q

private lemma isMonotoneTranslationFn_upperApproxFn {a b : ℕ → ℚ} {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (ha : IsStrictUnitLeftCEApprox a α) (hb : IsStrictUnitLeftCEApprox b β) :
    IsMonotoneTranslationFn (upperApproxFn a b) β α := by
  have hb' := isStrictUnitLeftCEApprox_iff.mp hb
  exact isMonotoneTranslationFn_searchApproxFn hα hβ ha hb
    (Computable₂.mk <| computable_decide_rat_lt Computable.fst (hb'.1.comp Computable.snd))
    (fun _ hqβ ↦ let ⟨m, hm⟩ := (hb'.2.2.2.eventually (lt_mem_nhds hqβ)).exists
      ⟨m, decide_eq_true (Rat.cast_lt.mp hm)⟩)
    (fun h ↦ (of_decide_eq_true h).le)
    (fun hpq h ↦ decide_eq_true (hpq.trans_lt (of_decide_eq_true h)))

private lemma isMonotoneTranslationFn_lowerApproxFn {a b : ℕ → ℚ} {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (ha : IsStrictUnitLeftCEApprox a α) (hb : IsStrictUnitLeftCEApprox b β) :
    IsMonotoneTranslationFn (lowerApproxFn a b) β α := by
  have hb' := isStrictUnitLeftCEApprox_iff.mp hb
  exact isMonotoneTranslationFn_searchApproxFn hα hβ ha hb
    (Computable₂.mk <| computable_decide_rat_le Computable.fst (hb'.1.comp Computable.snd))
    (fun _ hqβ ↦ let ⟨m, hm⟩ := (hb'.2.2.2.eventually (lt_mem_nhds hqβ)).exists
      ⟨m, decide_eq_true (Rat.cast_lt.mp hm).le⟩)
    (fun h ↦ of_decide_eq_true h)
    (fun hpq h ↦ decide_eq_true (hpq.trans (of_decide_eq_true h)))

private lemma lowerApproxFn_le_self_le_upperApproxFn {a b : ℕ → ℚ} {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (ha_mono : Monotone a) (hb : IsStrictUnitLeftCEApprox b β) (n : ℕ) :
    partRatVal (lowerApproxFn a b) (b n) ≤ a n ∧
      a n ≤ partRatVal (upperApproxFn a b) (b n) := by
  obtain ⟨_, hb_mono, hb_bnds, hb_tend⟩ := isStrictUnitLeftCEApprox_iff.mp hb
  have hbn1 : b n < 1 :=
    Rat.cast_lt.mp ((hb_bnds n).2.trans (by simpa using hβ.2 : β < ((1 : ℚ) : ℝ)))
  have hdom_lo : (lowerApproxFn a b (b n)).Dom :=
    searchIndex_dom_iff.mpr ⟨(hb_bnds n).1, hbn1, n, decide_eq_true le_rfl⟩
  have hlo_le : (searchIndex (fun q m ↦ decide (q ≤ b m)) (b n)).get hdom_lo ≤ n := by
    by_contra hlt
    have hm := (searchIndex_spec hdom_lo).2.2.2 n (not_le.mp hlt)
    simp at hm
  obtain ⟨m, hm⟩ := (hb_tend.eventually (lt_mem_nhds (hb_bnds n).2)).exists
  have hdom_hi : (upperApproxFn a b (b n)).Dom :=
    searchIndex_dom_iff.mpr ⟨(hb_bnds n).1, hbn1, m, decide_eq_true (Rat.cast_lt.mp hm)⟩
  have hhi_ge : n ≤ (searchIndex (fun q m ↦ decide (q < b m)) (b n)).get hdom_hi := by
    by_contra hlt
    have hlt' := of_decide_eq_true (searchIndex_spec hdom_hi).2.2.1
    exact not_lt.mpr (hb_mono (not_le.mp hlt).le) hlt'
  refine ⟨?_, ?_⟩
  · rw [partRatVal_eq_get hdom_lo]
    exact ha_mono ((Nat.sub_le _ 1).trans hlo_le)
  · rw [partRatVal_eq_get hdom_hi]
    exact ha_mono hhi_ge

end SearchApprox

/-! ### Index characterizations and monotonizability of Solovay reducibility -/

section IndexAndMonotone

/-- Forward index-function construction from `SolovayRedWithConst`: given any strict unit-interval
left-c.e. approximations `a ↗ α` and `b ↗ β`, there is a computable `f : ℕ → ℕ` with
`α - a (f n) < c * (β - b n)`. -/
theorem exists_index_of_solovayRedWithConst {α β c : ℝ}
    (hsol : SolovayRedWithConst α β c)
    {a b : ℕ → ℚ} (ha : IsStrictUnitLeftCEApprox a α) (hb : IsStrictUnitLeftCEApprox b β) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n : ℕ, α - (a (f n) : ℝ) < c * (β - (b n : ℝ)) := by
  obtain ⟨g, hg_via⟩ := solovayRedWithConst_iff.mp hsol
  obtain ⟨hg_tr, hg_sol⟩ := solovayRedVia_iff.mp hg_via
  obtain ⟨_, hg_partrec, _, _, _⟩ := isTranslationFn_iff.mp hg_tr
  obtain ⟨ha_comp, _, _, ha_tend⟩ := isStrictUnitLeftCEApprox_iff.mp ha
  obtain ⟨hb_comp, _, hb_bnds, _⟩ := isStrictUnitLeftCEApprox_iff.mp hb
  have hdom : ∀ n : ℕ, (g (b n)).Dom := fun n ↦ (hg_sol (b n) (hb_bnds n).1 (hb_bnds n).2).1
  let p : ℕ → ℚ := fun n ↦ partRatVal g (b n)
  have hp_comp : Computable p := computable_partRatVal_comp hg_partrec hb_comp hdom
  have hp_spec : ∀ n : ℕ, 0 < α - (p n : ℝ) ∧ α - (p n : ℝ) < c * (β - (b n : ℝ)) := fun n ↦ by
    obtain ⟨h, hpos, hlt⟩ := hg_sol (b n) (hb_bnds n).1 (hb_bnds n).2
    simpa [p, partRatVal_eq_get h] using And.intro hpos hlt
  have hpred : ComputablePred fun nk : ℕ × ℕ ↦ p nk.1 ≤ a nk.2 :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (hp_comp.comp Computable.fst).pair (ha_comp.comp Computable.snd), fun _ ↦ Iff.rfl⟩
      computablePred_rat_le
  have hex : ∀ n : ℕ, ∃ k : ℕ, p n ≤ a k := fun n ↦ by
    have hlt : (p n : ℝ) < α := by linarith [(hp_spec n).1]
    obtain ⟨k, hk⟩ := (ha_tend.eventually (lt_mem_nhds hlt)).exists
    exact ⟨k, (Rat.cast_lt.mp hk).le⟩
  refine ⟨fun n ↦ Nat.find (hex n), Computable.find hpred hex, fun n ↦ ?_⟩
  have hle : (p n : ℝ) ≤ (a (Nat.find (hex n)) : ℝ) := Rat.cast_le.mpr (Nat.find_spec (hex n))
  linarith [(hp_spec n).2]

private lemma exists_approx_of_forall_index {α β c : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hα_lce : IsLeftComputableReal α) (hβ_lce : IsLeftComputableReal β)
    (hidx : ∀ a b : ℕ → ℚ, IsStrictUnitLeftCEApprox a α → IsStrictUnitLeftCEApprox b β →
      ∃ f : ℕ → ℕ, Computable f ∧ ∀ n : ℕ, α - (a (f n) : ℝ) < c * (β - (b n : ℝ))) :
    ∃ a b : ℕ → ℚ, IsStrictUnitLeftCEApprox a α ∧ IsStrictUnitLeftCEApprox b β ∧
      ∀ n : ℕ, α - (a n : ℝ) < c * (β - (b n : ℝ)) := by
  obtain ⟨a₀, ha₀⟩ := exists_isStrictUnitLeftCEApprox_of_isLeftComputableReal hα hα_lce
  obtain ⟨a₀_comp, a₀_mono, a₀_bnds, a₀_tend⟩ := isStrictUnitLeftCEApprox_iff.mp ha₀
  obtain ⟨b, hb⟩ := exists_isStrictUnitLeftCEApprox_of_isLeftComputableReal hβ hβ_lce
  obtain ⟨f, hf_comp, hf_bound⟩ := hidx a₀ b ha₀ hb
  let F := runningIndexMax f
  refine ⟨fun n ↦ a₀ (F n), b, isStrictUnitLeftCEApprox_iff.mpr
    ⟨a₀_comp.comp (computable_runningIndexMax hf_comp),
      a₀_mono.comp (monotone_runningIndexMax f), fun n ↦ a₀_bnds (F n),
      a₀_tend.comp (Filter.tendsto_atTop_mono (self_le_runningIndexMax f) Filter.tendsto_id)⟩,
    hb, fun n ↦ ?_⟩
  have hle : (a₀ (f n) : ℝ) ≤ (a₀ (F n) : ℝ) :=
    Rat.cast_le.mpr (a₀_mono (le_runningIndexMax_apply f n))
  linarith [hf_bound n]

private lemma monotoneSolovayRedWithConst_of_exists_approx {α β c : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {a b : ℕ → ℚ} (ha : IsStrictUnitLeftCEApprox a α) (hb : IsStrictUnitLeftCEApprox b β)
    (hbound : ∀ n : ℕ, α - (a n : ℝ) < c * (β - (b n : ℝ))) :
    MonotoneSolovayRedWithConst α β c := by
  have ha_bnds := (isStrictUnitLeftCEApprox_iff.mp ha).2.2.1
  have hb_bnds := (isStrictUnitLeftCEApprox_iff.mp hb).2.2.1
  have hc_pos : 0 < c := by
    have h0 := hbound 0
    have ha0 : 0 < α - (a 0 : ℝ) := sub_pos.mpr (ha_bnds 0).2
    have hb0 : 0 < β - (b 0 : ℝ) := sub_pos.mpr (hb_bnds 0).2
    nlinarith
  have hmono_tr := isMonotoneTranslationFn_upperApproxFn hα hβ ha hb
  have htr := (isMonotoneTranslationFn_iff.mp hmono_tr).1
  refine monotoneSolovayRedWithConst_iff.mpr
    ⟨upperApproxFn a b, hmono_tr, solovayRedVia_iff.mpr ⟨htr, fun q hq0 hqβ ↦ ?_⟩⟩
  obtain ⟨hdom, _⟩ := (isTranslationFn_iff.mp htr).2.2.2.1 q hq0 hqβ
  set m := (searchIndex (fun q m ↦ decide (q < b m)) q).get hdom
  have hqm : (q : ℝ) < (b m : ℝ) :=
    Rat.cast_lt.mpr (of_decide_eq_true (searchIndex_spec hdom).2.2.1)
  have hget : ((upperApproxFn a b q).get hdom : ℝ) = (a m : ℝ) := rfl
  refine ⟨hdom, by linarith [(ha_bnds m).2], ?_⟩
  rw [hget]
  have hbm := hbound m
  nlinarith

/-- Index-function characterization of Solovay reducibility with a fixed constant on left-c.e.
reals in $(0, 1)$: $\alpha \le_S \beta$ with constant $c$ if and only if for every pair of strict
unit-interval left-c.e. approximations $a \nearrow \alpha$ and $b \nearrow \beta$, there exists a
computable index function $f : \mathbb{N} \to \mathbb{N}$ such that
$\alpha - a_{f(n)} < c(\beta - b_n)$ for all $n$. -/
theorem solovayRedWithConst_iff_index {α β c : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hα_lce : IsLeftComputableReal α) (hβ_lce : IsLeftComputableReal β) :
    SolovayRedWithConst α β c ↔
      ∀ a b : ℕ → ℚ, IsStrictUnitLeftCEApprox a α → IsStrictUnitLeftCEApprox b β →
        ∃ f : ℕ → ℕ, Computable f ∧ ∀ n : ℕ, α - (a (f n) : ℝ) < c * (β - (b n : ℝ)) := by
  refine ⟨fun h a b ha hb ↦ exists_index_of_solovayRedWithConst h ha hb, fun hidx ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hbound⟩ := exists_approx_of_forall_index hα hβ hα_lce hβ_lce hidx
  obtain ⟨g, _, hsol⟩ := monotoneSolovayRedWithConst_iff.mp
    (monotoneSolovayRedWithConst_of_exists_approx hα hβ ha hb hbound)
  exact solovayRedWithConst_iff.mpr ⟨g, hsol⟩

/-- Existential approximation characterization of Solovay reducibility with a fixed constant on
left-c.e. reals in $(0, 1)$: $\alpha \le_S \beta$ with constant $c$ if and only if there exist
strict unit-interval left-c.e. approximations $a \nearrow \alpha$ and $b \nearrow \beta$ such that
$\alpha - a_n < c(\beta - b_n)$ for all $n$. -/
theorem solovayRedWithConst_iff_exists_approx {α β c : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hα_lce : IsLeftComputableReal α) (hβ_lce : IsLeftComputableReal β) :
    SolovayRedWithConst α β c ↔
      ∃ a b : ℕ → ℚ, IsStrictUnitLeftCEApprox a α ∧ IsStrictUnitLeftCEApprox b β ∧
        ∀ n : ℕ, α - (a n : ℝ) < c * (β - (b n : ℝ)) := by
  refine ⟨fun h ↦ exists_approx_of_forall_index hα hβ hα_lce hβ_lce
      ((solovayRedWithConst_iff_index hα hβ hα_lce hβ_lce).mp h), ?_⟩
  rintro ⟨a, b, ha, hb, hbound⟩
  obtain ⟨g, _, hsol⟩ := monotoneSolovayRedWithConst_iff.mp
    (monotoneSolovayRedWithConst_of_exists_approx hα hβ ha hb hbound)
  exact solovayRedWithConst_iff.mpr ⟨g, hsol⟩

/-- Monotonizability of Solovay reducibility on left-c.e. reals in $[0, 1)$: $\alpha \le_S \beta$
with Solovay constant $c$ if and only if the same constant $c$ is witnessed by a monotone
translation function. -/
theorem solovayRedWithConst_iff_monotone {α β c : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_lce : IsLeftComputableReal α) (hβ_lce : IsLeftComputableReal β) :
    SolovayRedWithConst α β c ↔ MonotoneSolovayRedWithConst α β c := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    obtain ⟨g, _, hsol⟩ := monotoneSolovayRedWithConst_iff.mp h
    exact solovayRedWithConst_iff.mpr ⟨g, hsol⟩⟩
  obtain ⟨g, hg_via⟩ := solovayRedWithConst_iff.mp h
  have hβ_pos : 0 < β := (solovayRedVia_iff.mp hg_via).1.pos_left
  have hα_pos : 0 < α := (solovayRedVia_iff.mp hg_via).1.pos_right
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα.2⟩
  have hβ_Ioo : β ∈ Set.Ioo (0 : ℝ) 1 := ⟨hβ_pos, hβ.2⟩
  obtain ⟨a, b, ha, hb, hbound⟩ :=
    (solovayRedWithConst_iff_exists_approx hα_Ioo hβ_Ioo hα_lce hβ_lce).mp h
  exact monotoneSolovayRedWithConst_of_exists_approx hα_Ioo hβ_Ioo ha hb hbound

/-- On left-c.e. reals in $[0, 1)$, Solovay reducibility and monotone Solovay reducibility
coincide. -/
theorem solovayRed_iff_monotoneSolovayRed {α β : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hα_lce : IsLeftComputableReal α) (hβ_lce : IsLeftComputableReal β) :
    SolovayRed α β ↔ MonotoneSolovayRed α β := by
  rw [solovayRed_def, monotoneSolovayRed_def]
  exact exists_congr fun _ ↦ solovayRedWithConst_iff_monotone hα hβ hα_lce hβ_lce

end IndexAndMonotone

/-! ### Equivalence of the index and rational forms of the Limit Theorem -/

section LimitTheoremEquivalence

/-- Equivalence between the index form and the monotone-translation rational form of the
Barmpalias–Lewis-Pye Limit Theorem on left-c.e. reals in $(0, 1)$, preserving the limit value
$d \in \mathbb{R}$. -/
theorem limitTheorem_index_iff_rational {α β d : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hβ_lce : IsLeftComputableReal β) :
    (∀ a b : ℕ → ℚ, IsStrictUnitLeftCEApprox a α → IsStrictUnitLeftCEApprox b β →
      Filter.Tendsto (fun n ↦ (α - (a n : ℝ)) / (β - (b n : ℝ))) Filter.atTop (nhds d)) ↔
    (∀ g : ℚ →. ℚ, IsMonotoneTranslationFn g β α →
      Filter.Tendsto (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)))
        (ratLeftFilter β) (nhds d)) := by
  constructor
  · intro hindex g hg
    obtain ⟨hg_tr, hg_mono⟩ := isMonotoneTranslationFn_iff.mp hg
    obtain ⟨_, hg_partrec, hg_unit, hg_lt, hg_tend⟩ := isTranslationFn_iff.mp hg_tr
    obtain ⟨b, _, hb⟩ := exists_strictMono_isStrictUnitLeftCEApprox hβ hβ_lce
    obtain ⟨hb_comp, hb_mono, hb_bnds, hb_tend⟩ := isStrictUnitLeftCEApprox_iff.mp hb
    have hdom_b : ∀ n : ℕ, (g (b n)).Dom := fun n ↦ (hg_lt (b n) (hb_bnds n).1 (hb_bnds n).2).1
    let a : ℕ → ℚ := fun n ↦ partRatVal g (b n)
    have ha : IsStrictUnitLeftCEApprox a α := by
      refine isStrictUnitLeftCEApprox_iff.mpr
        ⟨computable_partRatVal_comp hg_partrec hb_comp hdom_b, fun m n hmn ↦ ?_,
        fun n ↦ ?_, hg_tend.comp (tendsto_ratLeftFilter_of_strictApprox
          (fun n ↦ (hb_bnds n).2) hb_tend)⟩
      · simp only [a, partRatVal_eq_get (hdom_b m), partRatVal_eq_get (hdom_b n)]
        exact hg_mono (hdom_b m) (hdom_b n) (hb_mono hmn)
      · obtain ⟨h, hlt⟩ := hg_lt (b n) (hb_bnds n).1 (hb_bnds n).2
        simp only [a, partRatVal_eq_get h]
        exact ⟨(hg_unit (b n) h).2.2.1, hlt⟩
    obtain ⟨ha_comp, ha_mono, ha_bnds, ha_tend⟩ := isStrictUnitLeftCEApprox_iff.mp ha
    have ha_shift : IsStrictUnitLeftCEApprox (fun n ↦ a (n + 1)) α :=
      isStrictUnitLeftCEApprox_iff.mpr ⟨ha_comp.comp Computable.succ,
        fun _ _ hmn ↦ ha_mono (Nat.add_le_add_right hmn 1),
        fun n ↦ ha_bnds (n + 1), ha_tend.comp (Filter.tendsto_add_atTop_nat 1)⟩
    have hb_shift : IsStrictUnitLeftCEApprox (fun n ↦ b (n + 1)) β :=
      isStrictUnitLeftCEApprox_iff.mpr ⟨hb_comp.comp Computable.succ,
        fun _ _ hmn ↦ hb_mono (Nat.add_le_add_right hmn 1),
        fun n ↦ hb_bnds (n + 1), hb_tend.comp (Filter.tendsto_add_atTop_nat 1)⟩
    have hρ₁ := hindex (fun n ↦ a (n + 1)) b ha_shift hb
    have hρ₂ := hindex a (fun n ↦ b (n + 1)) ha hb_shift
    rw [tendsto_ratLeftFilter_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hρ₁ ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hρ₂ ε hε
    let N := Max.max N₁ N₂
    refine ⟨(b N : ℝ), (hb_bnds N).2, fun q hqN hqβ ↦ ?_⟩
    classical
    have hex : ∃ m : ℕ, q < b m := by
      obtain ⟨m, hm⟩ := (hb_tend.eventually (lt_mem_nhds hqβ)).exists
      exact ⟨m, Rat.cast_lt.mp hm⟩
    set k := Nat.find hex
    have hk_spec : q < b k := Nat.find_spec hex
    have hNk : N < k := by
      by_contra hle
      exact not_lt.mpr (hb_mono (not_lt.mp hle)) ((Rat.cast_lt.mp hqN).trans hk_spec)
    obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hNn : N ≤ n := by omega
    have hqb_lt_q : q < b (n + 1) := by
      have hk_eq : k = n + 1 := hn_eq
      exact hk_eq ▸ hk_spec
    have hbnq : b n ≤ q := not_lt.mp (Nat.find_min hex (by omega : n < k))
    have hq0 : 0 ≤ q := (hb_bnds n).1.trans hbnq
    obtain ⟨hq_dom, _⟩ := hg_lt q hq0 hqβ
    have ha_lo : (a n : ℝ) ≤ (partRatVal g q : ℝ) := by
      rw [partRatVal_eq_get hq_dom]
      exact Rat.cast_le.mpr (by
        simpa [a, partRatVal_eq_get (hdom_b n)] using hg_mono (hdom_b n) hq_dom hbnq)
    have ha_hi : (partRatVal g q : ℝ) ≤ (a (n + 1) : ℝ) := by
      rw [partRatVal_eq_get hq_dom]
      exact Rat.cast_le.mpr (by
        simpa [a, partRatVal_eq_get (hdom_b (n + 1))] using
          hg_mono hq_dom (hdom_b (n + 1)) hqb_lt_q.le)
    have hnum_pos : 0 < α - (a (n + 1) : ℝ) := sub_pos.mpr (ha_bnds (n + 1)).2
    have hden_pos : 0 < β - (b (n + 1) : ℝ) := sub_pos.mpr (hb_bnds (n + 1)).2
    have hbq_le : (b n : ℝ) ≤ (q : ℝ) := Rat.cast_le.mpr hbnq
    have hqb_lt : (q : ℝ) < (b (n + 1) : ℝ) := Rat.cast_lt.mpr hqb_lt_q
    have hlo_div : (α - (a (n + 1) : ℝ)) / (β - (b n : ℝ)) ≤
        (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    have hhi_div : (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)) ≤
        (α - (a n : ℝ)) / (β - (b (n + 1) : ℝ)) :=
      div_le_div₀ (by linarith) (by linarith) hden_pos (by linarith)
    have h1 := hN₁ n ((le_max_left N₁ N₂).trans hNn)
    have h2 := hN₂ n ((le_max_right N₁ N₂).trans hNn)
    rw [Real.dist_eq, abs_lt] at h1 h2
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  · intro hrat a b ha hb
    have ha_mono := (isStrictUnitLeftCEApprox_iff.mp ha).2.1
    obtain ⟨_, _, hb_bnds, hb_tend⟩ := isStrictUnitLeftCEApprox_iff.mp hb
    have hf := hrat (lowerApproxFn a b) (isMonotoneTranslationFn_lowerApproxFn hα hβ ha hb)
    have hh := hrat (upperApproxFn a b) (isMonotoneTranslationFn_upperApproxFn hα hβ ha hb)
    have hb_filt := tendsto_ratLeftFilter_of_strictApprox (fun n ↦ (hb_bnds n).2) hb_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hh.comp hb_filt) (hf.comp hb_filt)
      (fun n ↦ ?_) (fun n ↦ ?_)
    · obtain ⟨_, hhi⟩ := lowerApproxFn_le_self_le_upperApproxFn hβ ha_mono hb n
      exact div_le_div_of_nonneg_right
        (sub_le_sub_left (Rat.cast_le.mpr hhi) α) (sub_pos.mpr (hb_bnds n).2).le
    · obtain ⟨hlo, _⟩ := lowerApproxFn_le_self_le_upperApproxFn hβ ha_mono hb n
      exact div_le_div_of_nonneg_right
        (sub_le_sub_left (Rat.cast_le.mpr hlo) α) (sub_pos.mpr (hb_bnds n).2).le

end LimitTheoremEquivalence

end Papers.arxiv_2407_14445
