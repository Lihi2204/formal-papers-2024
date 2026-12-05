module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zhang, Yun Hui Lin, Gerardo
   Berbeglia, "Approximate Resolution of Stochastic Choice-based Discrete Planning",
   arXiv:2409.12436, https://arxiv.org/abs/2409.12436. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12436.Applications
public import Papers.arxiv_2409_12436.BendersFractional

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancy Counterexamples on Genuine CAOP Instances

Compiling counterexamples on genuine 3-option constrained assortment optimization (`[CAOP]`)
instances (`Option (Fin 2)` with `τ = 2`, strictly distinct utilities, strictly distinct rewards,
and nontrivial decision space `|Ω| ≥ 2`) documenting the four statement discrepancies in
Section 3.2.2 and Appendix A.1.3–A.1.4 of Jiajie Zhang, Yun Hui Lin, and Gerardo Berbeglia,
*Approximate Resolution of Stochastic Choice-based Discrete Planning* (`arXiv:2409.12436`):

1. **Proposition 3, critical-item equality condition**: demanding exact
   prefix-sum equality `∑_{t ≤ k*} β_{π t} = 1` can have no solution on feasible fractional points
   `xbar ∈ caopRelaxSpace 2` even when `[nSP_i]` is feasible and all utilities and rewards are
   strictly distinct; replacing `=` by `≤` (`IsCriticalIndex`) restores unique existence and dual
   optimality (`prop3_equality_condition_counterexample`).
2. **Proposition 4, Eq. `(33)` / `(A.17)` index transposition**: leaving
   `δ_{jk} μ'_{jk}` un-transposed as the coefficient of `x_j` instead of `δ_{kj} μ'_{kj}` yields an
   invalid cut that cuts off the unique optimal integer assortment `x* ∈ caopDecisionSpace 2` and
   mismatches `[nSP_i]` at `xbar`, even with zero ties and exact prefix-sum equality `= 1`
   (`prop4_index_swap_invalid_cut_counterexample`).
3. **Proposition 4, Eqs. `(31)`–`(32)` & `(A.14)` tie double-counting**:
   defining `ν'_j` and `μ'_{jk}` without mutual exclusion at ties
   `β_j = xbar_j = 1 - δ_{jk*} xbar_{k*}` double-counts `η_j β_j` at `xbar` even after fixing the
   index transposition, breaking tightness and falsifying `(A.13) = (A.14) = (A.16)`
   (`prop4_tie_double_counting_counterexample`).
4. **Proposition 4, relaxation versus equivalence**: even after repairing
   both the index transposition and tie double-counting, Cut `(30)` (`betaBendersCut`) and the
   linearized Cut `(33)` (`fractionalBendersCut`) are not equivalent over `caopDecisionSpace 2`;
   Cut `(30)` strictly implies Cut `(33)` with equality at `xbar`, while Cut `(33)` admits
   `(x, θ)` violating Cut `(30)` (`prop4_non_equivalence_counterexample`).

## Main declarations

- `caopThreeOptionEquiv`
- `prop3_equality_condition_counterexample`
- `prop4_index_swap_invalid_cut_counterexample`
- `prop4_tie_double_counting_counterexample`
- `prop4_non_equivalence_counterexample`

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2409.12436`):
- Section 3.2.2, Proposition 3 (`\label{prop:frac1}`, Eqs. `(28)`–`(29)`, lines 508–516) and
  Appendix A.1.3.
- Section 3.2.2, Cut `(30)`, Proposition 4 (`\label{prop:frac2}`,
  Eqs. `(31)`–`(33)`, lines 522–546), and Appendix A.1.4
  (Eqs. `(A.13)`–`(A.17)`).

## Formalization Notes

See `README.md#formalization-notes` for detailed statements, counterexamples, and repairs.
-/

public section

namespace Papers.arxiv_2409_12436

section Counterexamples

/-- Canonical descending-reward ordering `0 ↦ some 0`, `1 ↦ some 1`, `2 ↦ none` on the 3-option
CAOP universe `Option (Fin 2)`. -/
def caopThreeOptionEquiv : Fin 3 ≃ Option (Fin 2) where
  toFun := ![some 0, some 1, none]
  invFun := fun j ↦ Option.elim j 2 ![0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv j := by cases j with | none => rfl | some a => fin_cases a <;> rfl

lemma caopThreeOptionEquiv_def :
    caopThreeOptionEquiv =
      { toFun := ![some 0, some 1, none]
        invFun := fun j ↦ Option.elim j 2 ![0, 1]
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun j ↦ by cases j with | none => rfl | some a => fin_cases a <;> rfl } := by
  simp only [caopThreeOptionEquiv]

@[simp, grind =]
lemma caopThreeOptionEquiv_apply (i : Fin 3) :
    caopThreeOptionEquiv i = (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) i := by
  rfl

private lemma optionFin2_sum (f : Option (Fin 2) → ℝ) :
    ∑ j : Option (Fin 2), f j = f none + f (some 0) + f (some 1) := by
  rw [Fintype.sum_option, Fin.sum_univ_two]; ring

private lemma caopDecisionSpace_fin2_two_nontrivial :
    (caopDecisionSpace (𝒜 := Fin 2) 2).Nontrivial :=
  ⟨caopIndicatorVec ∅, caopIndicatorVec_mem_iff.mpr (by decide),
    caopIndicatorVec {0}, caopIndicatorVec_mem_iff.mpr (by decide), fun heq ↦ by
      have h0 := caopIndicatorVec_injective heq
      exact Finset.notMem_empty (0 : Fin 2) (h0 ▸ Finset.mem_singleton_self 0)⟩

private lemma optionFin2_forall {P : Option (Fin 2) → Prop}
    (hnone : P none) (h0 : P (some 0)) (h1 : P (some 1)) : ∀ j : Option (Fin 2), P j := by
  rintro (_ | a)
  · exact hnone
  · fin_cases a
    · exact h0
    · exact h1

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ k : Fin 3, P k := by
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

private lemma sum_fin3_triple (f : Fin 3 → ℝ) :
    ∑ t ∈ ({0, 1, 2} : Finset (Fin 3)), f t = f 0 + f 1 + f 2 := by
  simp [Finset.sum_insert, add_assoc]

private lemma rankParam_eq_ite_lt (u : Option (Fin 2) → ℝ) (j k : Option (Fin 2)) :
    rankParam u j k = if u j < u k then 1 else 0 := by
  rw [rankParam_apply]

private lemma optionFin2_unit_and_caopRelaxSpace {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    let xbar : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 1 ![a, b]
    Optimization.IsUnitIntervalVec xbar ∧ xbar ∈ caopRelaxSpace (𝒜 := Fin 2) 2 := by
  intro xbar
  have hunit : Optimization.IsUnitIntervalVec xbar :=
    optionFin2_forall (by norm_num [xbar]) ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
  refine ⟨hunit, mem_caopRelaxSpace_iff.mpr ⟨hunit, rfl, ?_⟩⟩
  rw [optionFin2_sum]
  dsimp [xbar]
  linarith

private lemma optionFin2_u012_inj :
    Function.Injective (fun j : Option (Fin 2) ↦ Option.elim j (0 : ℝ) ![1, 2]) := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => fin_cases b <;> norm_num at hab
  | some a =>
    cases b with
    | none => fin_cases a <;> norm_num at hab
    | some b => fin_cases a <;> fin_cases b <;> first | rfl | norm_num at hab

private lemma optionFin2_u012_argmin_some0 {a b : ℝ} (hb : 0 < b) :
    let u : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 0 ![1, 2]
    let xbar : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 1 ![a, b]
    nspBetaArgmin u xbar (some 0) = some 1 := by
  intro u xbar
  have hspec := nspBetaArgmin_spec u xbar (some 0)
  have hle : 1 - rankParam u (some 0) (nspBetaArgmin u xbar (some 0)) *
      xbar (nspBetaArgmin u xbar (some 0)) ≤
      1 - rankParam u (some 0) (some 1) * xbar (some 1) := by
    rw [hspec]; exact Finset.inf'_le _ (Finset.mem_univ (some 1))
  generalize nspBetaArgmin u xbar (some 0) = k at hle ⊢
  rw [rankParam_eq_ite_lt, rankParam_eq_ite_lt] at hle
  rcases k with _ | c
  · norm_num [u, xbar] at hle; linarith
  · fin_cases c
    · norm_num [u, xbar] at hle; linarith
    · rfl

private lemma optionFin2_r10_1_strictAnti :
    let r : Option (Fin 2) → ℝ := fun j ↦ caopReward ![10, 1] j ()
    StrictAnti (r ∘ caopThreeOptionEquiv) := by
  intro r a b hab
  fin_cases a <;> fin_cases b <;> dsimp at hab ⊢ <;>
    first | omega | norm_num [caopThreeOptionEquiv_apply, r, caopReward_none, caopReward_some]

private lemma optionFin2_r10_1_prop3_eval :
    let r : Option (Fin 2) → ℝ := fun j ↦ caopReward ![10, 1] j ()
    prop3Lam r (some 1) = 1 ∧
      prop3Eta r (some 1) none = 0 ∧
      prop3Eta r (some 1) (some 0) = 9 ∧
      prop3Eta r (some 1) (some 1) = 0 := by
  intro r
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [prop3Lam_apply, prop3Eta_apply, r, caopReward_none, caopReward_some] <;> norm_num

private lemma optionFin2_u012_xbar45_35_beta_some0 :
    let u : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 0 ![1, 2]
    let xbar : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 1 ![4 / 5, 3 / 5]
    nspBeta u xbar (some 0) = 2 / 5 := by
  intro u xbar
  refine le_antisymm ?_
    ((le_nspBeta_iff u xbar (some 0) (2 / 5)).mpr ⟨by norm_num [xbar],
      optionFin2_forall (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])
        (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])
        (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])⟩)
  have h := nspBeta_le_one_sub_rankParam_mul u xbar (some 0) (some 1)
  rw [rankParam_eq_ite_lt] at h; norm_num [u, xbar] at h ⊢; exact h

private lemma optionFin2_u012_xbar45_35_fracCut_eval (x : Option (Fin 2) → ℝ) :
    let u : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 0 ![1, 2]
    let r : Option (Fin 2) → ℝ := fun j ↦ caopReward ![10, 1] j ()
    let xbar : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 1 ![4 / 5, 3 / 5]
    fractionalBendersCut u xbar (prop3Lam r (some 1)) (prop3Eta r (some 1)) x =
      10 - 9 * x (some 1) := by
  intro u r xbar
  obtain ⟨hlam, heta_none, heta_s0, heta_s1⟩ := optionFin2_r10_1_prop3_eval
  have hbeta_s0 : nspBeta u xbar (some 0) = 2 / 5 := optionFin2_u012_xbar45_35_beta_some0
  have hne_s0 : nspBeta u xbar (some 0) ≠ xbar (some 0) := by rw [hbeta_s0]; norm_num [xbar]
  have hargmin_s0 : nspBetaArgmin u xbar (some 0) = some 1 :=
    optionFin2_u012_argmin_some0 (a := 4 / 5) (b := 3 / 5) (by norm_num)
  have hrep_nu : ∀ j : Option (Fin 2), prop4NuPrime u xbar (prop3Eta r (some 1)) j = 0 :=
    optionFin2_forall
      (by rw [prop4NuPrime_apply, heta_none]; split_ifs <;> rfl)
      (by rw [prop4NuPrime_apply, ite_eq_right hne_s0])
      (by rw [prop4NuPrime_apply, heta_s1]; split_ifs <;> rfl)
  have hrep_mu_zero : ∀ j k : Option (Fin 2),
      (j ≠ some 0 ∨ k ≠ some 1) → prop4MuPrime u xbar (prop3Eta r (some 1)) j k = 0 :=
    optionFin2_forall
      (fun k _ ↦ by rw [prop4MuPrime_apply, heta_none]; split_ifs <;> rfl)
      (fun k hne ↦ by
        have hk : k ≠ some 1 := hne.resolve_left (not_not.mpr rfl)
        rw [prop4MuPrime_apply, ite_eq_right (fun hc ↦ hk (hc.2.trans hargmin_s0))])
      (fun k _ ↦ by rw [prop4MuPrime_apply, heta_s1]; split_ifs <;> rfl)
  have hrep_mu_01 : prop4MuPrime u xbar (prop3Eta r (some 1)) (some 0) (some 1) = 9 := by
    rw [prop4MuPrime_apply, ite_eq_left ⟨hne_s0, hargmin_s0.symm⟩, heta_s0]
  rw [fractionalBendersCut_eq_expanded, hlam, optionFin2_sum, optionFin2_sum]
  simp only [optionFin2_sum, hrep_nu, hrep_mu_01,
    hrep_mu_zero none none (Or.inl (by decide)),
    hrep_mu_zero none (some 0) (Or.inl (by decide)),
    hrep_mu_zero none (some 1) (Or.inl (by decide)),
    hrep_mu_zero (some 0) none (Or.inr (by decide)),
    hrep_mu_zero (some 0) (some 0) (Or.inr (by decide)),
    hrep_mu_zero (some 1) none (Or.inl (by decide)),
    hrep_mu_zero (some 1) (some 0) (Or.inl (by decide)),
    hrep_mu_zero (some 1) (some 1) (Or.inl (by decide)), rankParam_eq_ite_lt]
  norm_num [u]; ring

/-- Counterexample to the literal critical-item equality condition in Proposition 3: on a
genuine 3-option CAOP instance (`Option (Fin 2)`, `τ = 2`, strictly
distinct utilities and strictly distinct rewards) at fractional `xbar ∈ caopRelaxSpace 2`, the
reformulated subproblem `[nSP_i]` is feasible (`∑ β = 5 / 4 ≥ 1`), yet NO index `k : Fin 3`
satisfies exact prefix-sum equality `∑_{t ≤ k} β_{π t} = 1` (nor 1-based partial-sum equality
`∑_{1 ≤ t ≤ k} β_{π t} = 1`). Under the repaired condition `IsCriticalIndex`, `k* = 2` is the
unique critical index and yields the exact optimal value `15 / 2`. -/
theorem prop3_equality_condition_counterexample :
    let u : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 0 ![2, 1]
    let r : Option (Fin 2) → ℝ := fun j ↦ caopReward ![10, 6] j ()
    let xbar : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 1 ![3 / 5, 1 / 4]
    let π : Fin 3 ≃ Option (Fin 2) := caopThreeOptionEquiv
    (caopDecisionSpace (𝒜 := Fin 2) 2).Nontrivial ∧
      Function.Injective u ∧
      StrictAnti (r ∘ π) ∧
      xbar ∈ caopRelaxSpace (𝒜 := Fin 2) 2 ∧
      (∃ y : Option (Fin 2) → ℝ, IsNSPFeasible u xbar y) ∧
      (∀ k : Fin 3,
        ∑ t ∈ Finset.univ.filter (fun t : Fin 3 ↦ t ≤ k), nspBeta u xbar (π t) ≠ 1) ∧
      (∀ k : Fin 3,
        ∑ t ∈ Finset.univ.filter (fun t : Fin 3 ↦ 1 ≤ t.val ∧ t ≤ k),
          nspBeta u xbar (π t) ≠ 1) ∧
      IsCriticalIndex π (nspBeta u xbar) 2 ∧
      ndspOptVal r (nspBeta u xbar) = 15 / 2 ∧
      nspOptVal u r xbar = 15 / 2 := by
  intro u r xbar π
  have hu_inj : Function.Injective u := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => fin_cases b <;> norm_num [u] at hab
    | some a =>
      cases b with
      | none => fin_cases a <;> norm_num [u] at hab
      | some b => fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [u] at hab)
  have hr_anti : StrictAnti (r ∘ π) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp at hab ⊢ <;>
      first | omega | norm_num [π, caopThreeOptionEquiv_apply, r, caopReward_none, caopReward_some]
  obtain ⟨hxbar_unit, hxbar_mem⟩ :=
    optionFin2_unit_and_caopRelaxSpace (a := 3 / 5) (b := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbeta_s0 : nspBeta u xbar (some 0) = 3 / 5 := by
    refine le_antisymm (by have h := nspBeta_le_x u xbar (some 0); norm_num [xbar] at h ⊢)
      ((le_nspBeta_iff u xbar (some 0) (3 / 5)).mpr ⟨by norm_num [xbar],
        optionFin2_forall (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])
          (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])
          (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])⟩)
  have hbeta_s1 : nspBeta u xbar (some 1) = 1 / 4 := by
    refine le_antisymm (by have h := nspBeta_le_x u xbar (some 1); norm_num [xbar] at h ⊢)
      ((le_nspBeta_iff u xbar (some 1) (1 / 4)).mpr ⟨by norm_num [xbar],
        optionFin2_forall (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])
          (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])
          (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])⟩)
  have hbeta_none : nspBeta u xbar none = 2 / 5 := by
    refine le_antisymm ?_
      ((le_nspBeta_iff u xbar none (2 / 5)).mpr ⟨by norm_num [xbar],
        optionFin2_forall (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])
          (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])
          (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])⟩)
    have h := nspBeta_le_one_sub_rankParam_mul u xbar none (some 0)
    rw [rankParam_eq_ite_lt] at h; norm_num [u, xbar] at h ⊢; exact h
  have hsum_beta : 1 ≤ ∑ j : Option (Fin 2), nspBeta u xbar j := by
    rw [optionFin2_sum, hbeta_none, hbeta_s0, hbeta_s1]; norm_num
  have hNSP_feas : ∃ y : Option (Fin 2) → ℝ, IsNSPFeasible u xbar y :=
    (exists_isNSPFeasible_iff hxbar_unit).mpr hsum_beta
  have hle0 : Finset.univ.filter (fun t : Fin 3 ↦ t ≤ 0) = {0} := by decide
  have hle1 : Finset.univ.filter (fun t : Fin 3 ↦ t ≤ 1) = {0, 1} := by decide
  have hle2 : Finset.univ.filter (fun t : Fin 3 ↦ t ≤ 2) = {0, 1, 2} := by decide
  have hlt2 : Finset.univ.filter (fun t : Fin 3 ↦ t < 2) = {0, 1} := by decide
  have h1_0 : Finset.univ.filter (fun t : Fin 3 ↦ 1 ≤ t.val ∧ t ≤ 0) = ∅ := by decide
  have h1_1 : Finset.univ.filter (fun t : Fin 3 ↦ 1 ≤ t.val ∧ t ≤ 1) = {1} := by decide
  have h1_2 : Finset.univ.filter (fun t : Fin 3 ↦ 1 ≤ t.val ∧ t ≤ 2) = {1, 2} := by decide
  have hno_eq0 : ∀ k : Fin 3,
      ∑ t ∈ Finset.univ.filter (fun t : Fin 3 ↦ t ≤ k), nspBeta u xbar (π t) ≠ 1 :=
    fin3_forall
      (by
        rw [hle0, Finset.sum_singleton]
        change nspBeta u xbar (some 0) ≠ 1; rw [hbeta_s0]; norm_num)
      (by
        rw [hle1, Finset.sum_pair (by decide)]
        change nspBeta u xbar (some 0) + nspBeta u xbar (some 1) ≠ 1
        rw [hbeta_s0, hbeta_s1]; norm_num)
      (by
        rw [hle2, sum_fin3_triple]
        change nspBeta u xbar (some 0) + nspBeta u xbar (some 1) + nspBeta u xbar none ≠ 1
        rw [hbeta_s0, hbeta_s1, hbeta_none]; norm_num)
  have hno_eq1 : ∀ k : Fin 3,
      ∑ t ∈ Finset.univ.filter (fun t : Fin 3 ↦ 1 ≤ t.val ∧ t ≤ k),
        nspBeta u xbar (π t) ≠ 1 :=
    fin3_forall
      (by rw [h1_0, Finset.sum_empty]; norm_num)
      (by
        rw [h1_1, Finset.sum_singleton]
        change nspBeta u xbar (some 1) ≠ 1; rw [hbeta_s1]; norm_num)
      (by
        rw [h1_2, Finset.sum_pair (by decide)]
        change nspBeta u xbar (some 1) + nspBeta u xbar none ≠ 1
        rw [hbeta_s1, hbeta_none]; norm_num)
  have hcrit : IsCriticalIndex π (nspBeta u xbar) 2 := by
    rw [isCriticalIndex_iff, hlt2, hle2, Finset.sum_pair (by decide), sum_fin3_triple]
    change nspBeta u xbar (some 0) + nspBeta u xbar (some 1) < 1 ∧
      1 ≤ nspBeta u xbar (some 0) + nspBeta u xbar (some 1) + nspBeta u xbar none
    rw [hbeta_s0, hbeta_s1, hbeta_none]; constructor <;> norm_num
  have hopt := prop3_ndsp_optimal π hr_anti.antitone (nspBeta_nonneg hxbar_unit) hcrit
  have hndsp_val : ndspOptVal r (nspBeta u xbar) = 15 / 2 := by
    rw [hopt.2.2.2.1, ndspObj_apply, optionFin2_sum, prop3Lam_apply, prop3Eta_apply,
      prop3Eta_apply, prop3Eta_apply, hbeta_none, hbeta_s0, hbeta_s1]
    have hpi2 : π 2 = none := rfl
    rw [hpi2]
    simp only [r, caopReward_none, caopReward_some]
    norm_num
  have hnsp_val : nspOptVal u r xbar = 15 / 2 := by
    rw [← prop3_strong_duality r hxbar_unit hsum_beta, hndsp_val]
  exact ⟨caopDecisionSpace_fin2_two_nontrivial, hu_inj, hr_anti, hxbar_mem, hNSP_feas, hno_eq0,
    hno_eq1, hcrit, hndsp_val, hnsp_val⟩

/-- Counterexample to the literal Eq. `(33)` / `(A.17)` cut in Proposition 4:
on a genuine 3-option CAOP instance (`Option (Fin 2)`, `τ = 2`, strictly distinct utilities and
strictly distinct rewards, with zero ties in `nspBeta` or `nspBetaArgmin` and even exact prefix-sum
equality `= 1`), the literal un-transposed cut `prop4LiteralCut` cuts off the unique optimal
integer assortment `x* = caopIndicatorVec {0} ∈ caopDecisionSpace 2` (`1 < 10 = spOptVal u r x*`)
and fails tightness at `xbar` (`14 / 5 ≠ 23 / 5 = nspOptVal u r xbar`), whereas the repaired
`fractionalBendersCut` is valid and tight at both `xbar` and `x*`. -/
theorem prop4_index_swap_invalid_cut_counterexample :
    let u : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 0 ![1, 2]
    let r : Option (Fin 2) → ℝ := fun j ↦ caopReward ![10, 1] j ()
    let xbar : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 1 ![4 / 5, 3 / 5]
    let xStar : Option (Fin 2) → ℝ := caopIndicatorVec {0}
    let π : Fin 3 ≃ Option (Fin 2) := caopThreeOptionEquiv
    let lam' : ℝ := prop3Lam r (some 1)
    let eta : Option (Fin 2) → ℝ := prop3Eta r (some 1)
    (caopDecisionSpace (𝒜 := Fin 2) 2).Nontrivial ∧
      Function.Injective u ∧
      StrictAnti (r ∘ π) ∧
      xbar ∈ caopRelaxSpace (𝒜 := Fin 2) 2 ∧
      xStar ∈ caopDecisionSpace (𝒜 := Fin 2) 2 ∧
      (∑ t ∈ Finset.univ.filter (fun t : Fin 3 ↦ t ≤ 1), nspBeta u xbar (π t) = 1) ∧
      IsCriticalIndex π (nspBeta u xbar) 1 ∧
      nspBeta u xbar (some 0) ≠ xbar (some 0) ∧
      spOptVal u r xStar = 10 ∧
      prop4LiteralCut u xbar lam' eta xStar = 1 ∧
      prop4LiteralCut u xbar lam' eta xStar < spOptVal u r xStar ∧
      prop4LiteralCut u xbar lam' eta xbar = 14 / 5 ∧
      nspOptVal u r xbar = 23 / 5 ∧
      fractionalBendersCut u xbar lam' eta xbar = 23 / 5 ∧
      fractionalBendersCut u xbar lam' eta xStar = 10 := by
  intro u r xbar xStar π lam' eta
  obtain ⟨hxbar_unit, hxbar_mem⟩ :=
    optionFin2_unit_and_caopRelaxSpace (a := 4 / 5) (b := 3 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hxStar_mem : xStar ∈ caopDecisionSpace (𝒜 := Fin 2) 2 :=
    caopIndicatorVec_mem_iff.mpr (by decide)
  have hbeta_s0 : nspBeta u xbar (some 0) = 2 / 5 := optionFin2_u012_xbar45_35_beta_some0
  have hbeta_s1 : nspBeta u xbar (some 1) = 3 / 5 := by
    refine le_antisymm (by have h := nspBeta_le_x u xbar (some 1); norm_num [xbar] at h ⊢)
      ((le_nspBeta_iff u xbar (some 1) (3 / 5)).mpr ⟨by norm_num [xbar],
        optionFin2_forall (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])
          (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])
          (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])⟩)
  have hlt1 : Finset.univ.filter (fun t : Fin 3 ↦ t < 1) = {0} := by decide
  have hle1 : Finset.univ.filter (fun t : Fin 3 ↦ t ≤ 1) = {0, 1} := by decide
  have hpref1 : ∑ t ∈ Finset.univ.filter (fun t : Fin 3 ↦ t ≤ 1), nspBeta u xbar (π t) = 1 := by
    rw [hle1, Finset.sum_pair (by decide)]
    change nspBeta u xbar (some 0) + nspBeta u xbar (some 1) = 1
    rw [hbeta_s0, hbeta_s1]; norm_num
  have hcrit : IsCriticalIndex π (nspBeta u xbar) 1 := by
    rw [isCriticalIndex_iff, hlt1, Finset.sum_singleton, hpref1]
    change nspBeta u xbar (some 0) < 1 ∧ 1 ≤ 1
    rw [hbeta_s0]; constructor <;> norm_num
  have hne_s0 : nspBeta u xbar (some 0) ≠ xbar (some 0) := by
    rw [hbeta_s0]; norm_num [xbar]
  have hargmin_s0 : nspBetaArgmin u xbar (some 0) = some 1 :=
    optionFin2_u012_argmin_some0 (a := 4 / 5) (b := 3 / 5) (by norm_num)
  obtain ⟨hlam, heta_none, heta_s0, heta_s1⟩ :
      lam' = 1 ∧ eta none = 0 ∧ eta (some 0) = 9 ∧ eta (some 1) = 0 :=
    optionFin2_r10_1_prop3_eval
  have hlit_nu : ∀ j : Option (Fin 2), prop4LiteralNuPrime u xbar eta j = 0 :=
    optionFin2_forall
      (by rw [prop4LiteralNuPrime_apply, heta_none]; split_ifs <;> rfl)
      (by rw [prop4LiteralNuPrime_apply, ite_eq_right hne_s0])
      (by rw [prop4LiteralNuPrime_apply, heta_s1]; split_ifs <;> rfl)
  have hlit_mu_zero : ∀ j k : Option (Fin 2),
      (j ≠ some 0 ∨ k ≠ some 1) → prop4LiteralMuPrime u xbar eta j k = 0 :=
    optionFin2_forall
      (fun k _ ↦ by rw [prop4LiteralMuPrime_apply, heta_none]; split_ifs <;> rfl)
      (fun k hne ↦ by
        have hk : k ≠ some 1 := hne.resolve_left (not_not.mpr rfl)
        rw [prop4LiteralMuPrime_apply, ite_eq_right (fun hc ↦ hk (hc.2.trans hargmin_s0))])
      (fun k _ ↦ by rw [prop4LiteralMuPrime_apply, heta_s1]; split_ifs <;> rfl)
  have hlit_mu_01 : prop4LiteralMuPrime u xbar eta (some 0) (some 1) = 9 := by
    rw [prop4LiteralMuPrime_apply,
      ite_eq_left ⟨by rw [hbeta_s0, rankParam_eq_ite_lt]; norm_num [u, xbar], hargmin_s0.symm⟩,
      heta_s0]
  have hxStar_s0 : xStar (some 0) = 1 := by simp [xStar, caopIndicatorVec_some]
  have hxStar_s1 : xStar (some 1) = 0 := by simp [xStar, caopIndicatorVec_some]
  have hsp_xStar : spOptVal u r xStar = 10 := by
    have huniq : IsUniqueUtilityMaximizer u (offerSet xStar) (some 0) :=
      isUniqueUtilityMaximizer_iff.mpr ⟨by simp [xStar],
        optionFin2_forall (fun _ _ ↦ by norm_num [u]) (fun _ hne ↦ absurd rfl hne)
          (fun hk _ ↦ by simp [xStar] at hk)⟩
    rw [(spOptVal_eq_of_unique r (isBinaryVec_caopIndicatorVec {0}) huniq).2.2]
    simp [r, caopReward_some]
  have hlit_eval : ∀ x : Option (Fin 2) → ℝ,
      prop4LiteralCut u xbar lam' eta x = 1 + 9 - 9 * x (some 0) := fun x ↦ by
    rw [prop4LiteralCut_apply, hlam, optionFin2_sum, optionFin2_sum]
    simp only [optionFin2_sum, hlit_nu, hlit_mu_01,
      hlit_mu_zero none none (Or.inl (by decide)),
      hlit_mu_zero none (some 0) (Or.inl (by decide)),
      hlit_mu_zero none (some 1) (Or.inl (by decide)),
      hlit_mu_zero (some 0) none (Or.inr (by decide)),
      hlit_mu_zero (some 0) (some 0) (Or.inr (by decide)),
      hlit_mu_zero (some 1) none (Or.inl (by decide)),
      hlit_mu_zero (some 1) (some 0) (Or.inl (by decide)),
      hlit_mu_zero (some 1) (some 1) (Or.inl (by decide)), rankParam_eq_ite_lt]
    norm_num [u]; ring
  have hlit_xStar : prop4LiteralCut u xbar lam' eta xStar = 1 := by
    rw [hlit_eval, hxStar_s0]; norm_num
  have hlit_xbar : prop4LiteralCut u xbar lam' eta xbar = 14 / 5 := by
    rw [hlit_eval]; norm_num [xbar]
  have hvalid :=
    prop4_fractionalBendersCut_valid_and_tight π optionFin2_r10_1_strictAnti.antitone
      hxbar_unit hcrit
  have hcut_xbar : fractionalBendersCut u xbar lam' eta xbar = 23 / 5 := by
    rw [optionFin2_u012_xbar45_35_fracCut_eval]; norm_num [xbar]
  have hnsp_xbar : nspOptVal u r xbar = 23 / 5 := by
    have hpi1 : π 1 = some 1 := rfl
    rw [hpi1] at hvalid
    exact hvalid.2.2.2.2.symm.trans hcut_xbar
  have hcut_xStar : fractionalBendersCut u xbar lam' eta xStar = 10 := by
    rw [optionFin2_u012_xbar45_35_fracCut_eval, hxStar_s1]; norm_num
  exact ⟨caopDecisionSpace_fin2_two_nontrivial, optionFin2_u012_inj, optionFin2_r10_1_strictAnti,
    hxbar_mem, hxStar_mem, hpref1, hcrit, hne_s0, hsp_xStar, hlit_xStar, by linarith, hlit_xbar,
    hnsp_xbar, hcut_xbar, hcut_xStar⟩

/-- Counterexample to non-mutually-exclusive branch selection in Proposition 4
(`\label{prop:frac2}`, Eqs. `(31)`–`(32)` and `(A.14)`): on a genuine 3-option CAOP instance
(`Option (Fin 2)`, `τ = 2`) at fractional `xbar = (1, 1 / 2, 1 / 2) ∈ caopRelaxSpace 2`, both
branches tie at option `some 0`
(`nspBeta u xbar (some 0) = xbar (some 0) = 1 - xbar (some 1) = 1 / 2`) with unique argmin
`some 1` and exact prefix-sum equality `= 1`. Consequently both `prop4LiteralNuPrime` and
`prop4LiteralMuPrime` equal `9`, so even the index-corrected Eq. `(A.16)` expression double-counts
`9 * (1 / 2)` and evaluates to `10 ≠ 11 / 2 = nspOptVal u r xbar`, whereas the repaired
mutually-exclusive `fractionalBendersCut` evaluates exactly to `11 / 2`. -/
theorem prop4_tie_double_counting_counterexample :
    let u : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 0 ![1, 2]
    let r : Option (Fin 2) → ℝ := fun j ↦ caopReward ![10, 1] j ()
    let xbar : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 1 ![1 / 2, 1 / 2]
    let π : Fin 3 ≃ Option (Fin 2) := caopThreeOptionEquiv
    let lam' : ℝ := prop3Lam r (some 1)
    let eta : Option (Fin 2) → ℝ := prop3Eta r (some 1)
    let eqA16Literal : ℝ :=
      lam' + ∑ j : Option (Fin 2), prop4LiteralNuPrime u xbar eta j * xbar j +
        ∑ j : Option (Fin 2), ∑ k : Option (Fin 2),
          prop4LiteralMuPrime u xbar eta j k * (1 - rankParam u j k * xbar k)
    (caopDecisionSpace (𝒜 := Fin 2) 2).Nontrivial ∧
      xbar ∈ caopRelaxSpace (𝒜 := Fin 2) 2 ∧
      (∑ t ∈ Finset.univ.filter (fun t : Fin 3 ↦ t ≤ 1), nspBeta u xbar (π t) = 1) ∧
      IsCriticalIndex π (nspBeta u xbar) 1 ∧
      prop4LiteralNuPrime u xbar eta (some 0) = 9 ∧
      prop4LiteralMuPrime u xbar eta (some 0) (some 1) = 9 ∧
      eqA16Literal = 10 ∧
      nspOptVal u r xbar = 11 / 2 ∧
      eqA16Literal ≠ nspOptVal u r xbar ∧
      fractionalBendersCut u xbar lam' eta xbar = 11 / 2 := by
  intro u r xbar π lam' eta eqA16Literal
  obtain ⟨hxbar_unit, hxbar_mem⟩ :=
    optionFin2_unit_and_caopRelaxSpace (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbeta_s0 : nspBeta u xbar (some 0) = 1 / 2 := by
    refine le_antisymm (by have h := nspBeta_le_x u xbar (some 0); norm_num [xbar] at h ⊢)
      ((le_nspBeta_iff u xbar (some 0) (1 / 2)).mpr ⟨by norm_num [xbar],
        optionFin2_forall (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])
          (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])
          (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])⟩)
  have hbeta_s1 : nspBeta u xbar (some 1) = 1 / 2 := by
    refine le_antisymm (by have h := nspBeta_le_x u xbar (some 1); norm_num [xbar] at h ⊢)
      ((le_nspBeta_iff u xbar (some 1) (1 / 2)).mpr ⟨by norm_num [xbar],
        optionFin2_forall (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])
          (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])
          (by rw [rankParam_eq_ite_lt]; norm_num [u, xbar])⟩)
  have hlt1 : Finset.univ.filter (fun t : Fin 3 ↦ t < 1) = {0} := by decide
  have hle1 : Finset.univ.filter (fun t : Fin 3 ↦ t ≤ 1) = {0, 1} := by decide
  have hpref1 : ∑ t ∈ Finset.univ.filter (fun t : Fin 3 ↦ t ≤ 1), nspBeta u xbar (π t) = 1 := by
    rw [hle1, Finset.sum_pair (by decide)]
    change nspBeta u xbar (some 0) + nspBeta u xbar (some 1) = 1
    rw [hbeta_s0, hbeta_s1]; norm_num
  have hcrit : IsCriticalIndex π (nspBeta u xbar) 1 := by
    rw [isCriticalIndex_iff, hlt1, Finset.sum_singleton, hpref1]
    change nspBeta u xbar (some 0) < 1 ∧ 1 ≤ 1
    rw [hbeta_s0]; constructor <;> norm_num
  have hargmin_s0 : nspBetaArgmin u xbar (some 0) = some 1 :=
    optionFin2_u012_argmin_some0 (a := 1 / 2) (b := 1 / 2) (by norm_num)
  obtain ⟨hlam, heta_none, heta_s0, heta_s1⟩ :
      lam' = 1 ∧ eta none = 0 ∧ eta (some 0) = 9 ∧ eta (some 1) = 0 :=
    optionFin2_r10_1_prop3_eval
  have hnu_none : prop4LiteralNuPrime u xbar eta none = 0 := by
    rw [prop4LiteralNuPrime_apply, heta_none]; split_ifs <;> rfl
  have hnu_s0 : prop4LiteralNuPrime u xbar eta (some 0) = 9 := by
    rw [prop4LiteralNuPrime_apply, ite_eq_left (by rw [hbeta_s0]; norm_num [xbar]), heta_s0]
  have hnu_s1 : prop4LiteralNuPrime u xbar eta (some 1) = 0 := by
    rw [prop4LiteralNuPrime_apply, heta_s1]; split_ifs <;> rfl
  have hmu_zero : ∀ j k : Option (Fin 2),
      (j ≠ some 0 ∨ k ≠ some 1) → prop4LiteralMuPrime u xbar eta j k = 0 :=
    optionFin2_forall
      (fun k _ ↦ by rw [prop4LiteralMuPrime_apply, heta_none]; split_ifs <;> rfl)
      (fun k hne ↦ by
        have hk : k ≠ some 1 := hne.resolve_left (not_not.mpr rfl)
        rw [prop4LiteralMuPrime_apply, ite_eq_right (fun hc ↦ hk (hc.2.trans hargmin_s0))])
      (fun k _ ↦ by rw [prop4LiteralMuPrime_apply, heta_s1]; split_ifs <;> rfl)
  have hmu_01 : prop4LiteralMuPrime u xbar eta (some 0) (some 1) = 9 := by
    rw [prop4LiteralMuPrime_apply,
      ite_eq_left ⟨by rw [hbeta_s0, rankParam_eq_ite_lt]; norm_num [u, xbar], hargmin_s0.symm⟩,
      heta_s0]
  have hA16 : eqA16Literal = 10 := by
    dsimp only [eqA16Literal]
    rw [hlam, optionFin2_sum, optionFin2_sum]
    simp only [optionFin2_sum, hnu_none, hnu_s0, hnu_s1, hmu_01,
      hmu_zero none none (Or.inl (by decide)),
      hmu_zero none (some 0) (Or.inl (by decide)),
      hmu_zero none (some 1) (Or.inl (by decide)),
      hmu_zero (some 0) none (Or.inr (by decide)),
      hmu_zero (some 0) (some 0) (Or.inr (by decide)),
      hmu_zero (some 1) none (Or.inl (by decide)),
      hmu_zero (some 1) (some 0) (Or.inl (by decide)),
      hmu_zero (some 1) (some 1) (Or.inl (by decide)), rankParam_eq_ite_lt]
    norm_num [u, xbar]
  have hvalid :=
    prop4_fractionalBendersCut_valid_and_tight π optionFin2_r10_1_strictAnti.antitone
      hxbar_unit hcrit
  have hcut_xbar : fractionalBendersCut u xbar lam' eta xbar = 11 / 2 := by
    rw [fractionalBendersCut_eq_ndspObj_at_xbar, ndspObj_apply, hlam, optionFin2_sum,
      heta_none, heta_s0, heta_s1, hbeta_s0]; norm_num
  have hnsp_xbar : nspOptVal u r xbar = 11 / 2 := by
    have hpi1 : π 1 = some 1 := rfl
    rw [hpi1] at hvalid
    exact hvalid.2.2.2.2.symm.trans hcut_xbar
  exact ⟨caopDecisionSpace_fin2_two_nontrivial, hxbar_mem, hpref1, hcrit, hnu_s0, hmu_01, hA16,
    hnsp_xbar, by linarith, hcut_xbar⟩

/-- Counterexample to equivalence between Cut `(30)` (`betaBendersCut`) and the repaired linear
Cut `(33)` (`fractionalBendersCut`) in Proposition 4: on the same
tie-free 3-option CAOP instance (`Option (Fin 2)`, `τ = 2`) separated at
`xbar = (1, 4 / 5, 3 / 5) ∈ caopRelaxSpace 2`, the feasible empty-assortment decision
`xEmpty = caopIndicatorVec ∅ ∈ caopDecisionSpace 2` paired with `θ = 5` satisfies the repaired
linear Cut `(33)` (`5 ≤ 10`) while violating Cut `(30)` (`5 > 1`). Hence Cut `(30)` strictly
implies Cut `(33)` rather than being equivalent to it. -/
theorem prop4_non_equivalence_counterexample :
    let u : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 0 ![1, 2]
    let r : Option (Fin 2) → ℝ := fun j ↦ caopReward ![10, 1] j ()
    let xbar : Option (Fin 2) → ℝ := fun j ↦ Option.elim j 1 ![4 / 5, 3 / 5]
    let xEmpty : Option (Fin 2) → ℝ := caopIndicatorVec ∅
    let lam' : ℝ := prop3Lam r (some 1)
    let eta : Option (Fin 2) → ℝ := prop3Eta r (some 1)
    let θ : ℝ := 5
    xbar ∈ caopRelaxSpace (𝒜 := Fin 2) 2 ∧
      xEmpty ∈ caopDecisionSpace (𝒜 := Fin 2) 2 ∧
      (∀ x : Option (Fin 2) → ℝ,
        betaBendersCut u r (some 1) x ≤ fractionalBendersCut u xbar lam' eta x) ∧
      betaBendersCut u r (some 1) xEmpty = 1 ∧
      fractionalBendersCut u xbar lam' eta xEmpty = 10 ∧
      θ ≤ fractionalBendersCut u xbar lam' eta xEmpty ∧
      ¬ (θ ≤ betaBendersCut u r (some 1) xEmpty) := by
  intro u r xbar xEmpty lam' eta θ
  obtain ⟨_, hxbar_mem⟩ :=
    optionFin2_unit_and_caopRelaxSpace (a := 4 / 5) (b := 3 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hxEmpty_mem : xEmpty ∈ caopDecisionSpace (𝒜 := Fin 2) 2 :=
    caopIndicatorVec_mem_iff.mpr (by decide)
  obtain ⟨hlam, heta_none, heta_s0, heta_s1⟩ :
      lam' = 1 ∧ eta none = 0 ∧ eta (some 0) = 9 ∧ eta (some 1) = 0 :=
    optionFin2_r10_1_prop3_eval
  have hbeta_empty_s0 : nspBeta u xEmpty (some 0) = 0 := by
    have hx0 : xEmpty (some 0) = 0 := by simp [xEmpty, caopIndicatorVec_some]
    refine le_antisymm ((nspBeta_le_x u xEmpty (some 0)).trans_eq hx0)
      (nspBeta_nonneg (isBinaryVec_caopIndicatorVec ∅).isUnitIntervalVec (some 0))
  have hbeta_cut_empty : betaBendersCut u r (some 1) xEmpty = 1 := by
    rw [betaBendersCut_apply, ndspObj_apply, optionFin2_sum]
    change lam' + (eta none * nspBeta u xEmpty none + eta (some 0) * nspBeta u xEmpty (some 0) +
      eta (some 1) * nspBeta u xEmpty (some 1)) = 1
    rw [hlam, heta_none, heta_s0, heta_s1, hbeta_empty_s0]; norm_num
  have hxEmpty_s1 : xEmpty (some 1) = 0 := by simp [xEmpty, caopIndicatorVec_some]
  have hfrac_cut_empty : fractionalBendersCut u xbar lam' eta xEmpty = 10 := by
    rw [optionFin2_u012_xbar45_35_fracCut_eval, hxEmpty_s1]; norm_num
  refine ⟨hxbar_mem, hxEmpty_mem, fun x ↦ ?_, hbeta_cut_empty, hfrac_cut_empty,
    by rw [hfrac_cut_empty]; norm_num [θ], by rw [hbeta_cut_empty]; norm_num [θ]⟩
  rw [betaBendersCut_apply]
  exact ndspObj_nspBeta_le_fractionalBendersCut u xbar lam' (fun j ↦ prop3Eta_nonneg r (some 1) j) x

end Counterexamples

end Papers.arxiv_2409_12436
