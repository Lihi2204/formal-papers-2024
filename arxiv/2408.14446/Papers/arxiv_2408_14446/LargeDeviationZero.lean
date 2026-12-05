module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Papers.arxiv_2408_14446.Contingency

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Mallows Scaling, Literal Counterexamples, and the `r = 0` Large Deviation Principle

This module formalizes in Lean with standard axioms Section 3.1 (`qr`), explicit counterexamples to
the literal unshifted/unweighted formulas in `Theorem_LDP`, and the uniform (`r = 0`) large
deviation principle (`theorem_ldp_upper_zero`, `theorem_ldp_lower_zero`) for restricted permutations
in Gorin–Kenyon (`arXiv:2408.14446`):

1. **Asymptotic Mallows parameter (`qr`) and exact weight-energy bridge**:
   `mallowsParam r N = exp(-r / N)` satisfies
   `mallowsWeight (mallowsParam r N) σ = exp(r / 4) * exp(N * r * (heightQuadTerm h_σ - 1 / 2))`.
2. **Counterexamples to literal `eq_Probability_upper_bound` and `eq_Probability_lower_bound`**:
   because `eq_energy` omits `-r / 2` and `eq_Probability_lower_bound` omits `q^{inv(σ)}`, literal
   `eq_Probability_upper_bound` fails for every `r < 0` on `A = Set.univ`
   (`counterexample_literal_ldp_upper_neg_r`) and literal `eq_Probability_lower_bound` fails for
   every `r > 0` (`counterexample_literal_ldp_lower_pos_r`).
3. **`r = 0` large deviation upper and lower bounds**: `theorem_ldp_upper_zero` and
   `theorem_ldp_lower_zero` via contingency-table double-coset counting, Stirling bounds, Jensen
   cell discretization, and Birkhoff–von Neumann matrix rounding.

## Main declarations

* `Papers.arxiv_2408_14446.mallowsParam`, `Papers.arxiv_2408_14446.mallowsWeight_mallowsParam`,
  `Papers.arxiv_2408_14446.ldpLogAvg`: asymptotic `q = exp(-r / N)` scaling and normalized
  log-average functional.
* `Papers.arxiv_2408_14446.counterexample_literal_ldp_upper_neg_r`,
  `Papers.arxiv_2408_14446.counterexample_literal_ldp_lower_pos_r`: explicit refutations of the
  unshifted/unweighted literal formulas in `Theorem_LDP`.
* `Papers.arxiv_2408_14446.theorem_ldp_upper_zero`,
  `Papers.arxiv_2408_14446.theorem_ldp_lower_zero`: closed-set upper bound and relatively-open-set
  lower bound of `Theorem_LDP` at `r = 0`.

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v1`):
* `\label{qr}`: `mallowsParam`, `mallowsWeight_mallowsParam`.
* `\label{Theorem_LDP}`,
  `\label{eq_Probability_lower_bound}` (`r = 0` step): `ldpLogAvg`, `theorem_ldp_upper_zero`,
  `theorem_ldp_lower_zero`.

## Formalization Notes

In `Theorem_LDP` (`6v_perm4.tex:443-451`), because `heightQuadTerm (permHeightFun σ) =
1 / 2 - inv(σ) / N² - 1 / (4 N)`, the asymptotic exponent of `q^{inv(σ)}` with `q = exp(-r / N)` is
`N * r * (heightQuadTerm h_σ - 1 / 2) + r / 4`, differing from `N * r * heightQuadTerm h_σ` by the
global shift `-r / 2`; moreover `eq_Probability_lower_bound` (`6v_perm4.tex:449`) omits `q^{inv(σ)}`
inside the sum and `ln 0` requires `ENNReal.log` (`⊥` at `0`).
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14446

/-! ### 1. Asymptotic Mallows Scaling (`qr`) and Literal Formula Counterexamples -/

/-- Asymptotic Mallows parameter `q = exp(-r / N)` (`\label{qr}`, `6v_perm4.tex:382-384`). -/
def mallowsParam (r : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-r / (N : ℝ))

/-- Definitional unfolding of `mallowsParam`. -/
theorem mallowsParam_def (r : ℝ) (N : ℕ) :
    mallowsParam r N = Real.exp (-r / (N : ℝ)) := rfl

/-- `mallowsParam r N` is strictly positive for all `r : ℝ` and `N : ℕ`. -/
theorem mallowsParam_pos (r : ℝ) (N : ℕ) : 0 < mallowsParam r N :=
  Real.exp_pos _

/-- At `r = 0`, `mallowsParam 0 N = 1`. -/
@[simp]
theorem mallowsParam_zero (N : ℕ) : mallowsParam 0 N = 1 := by
  simp [mallowsParam]

/-- Exact identity rewriting `mallowsWeight (mallowsParam r N) σ` in terms of
`heightQuadTerm (permHeightFun σ)` (`6v_perm4.tex:455`):
`q^{inv(σ)} = exp(r / 4) * exp(N * r * (heightQuadTerm h_σ - 1 / 2))`. -/
theorem mallowsWeight_mallowsParam {N : ℕ} [NeZero N] (r : ℝ) (σ : Equiv.Perm (Fin N)) :
    mallowsWeight (mallowsParam r N) σ =
      Real.exp (r / 4) * Real.exp ((N : ℝ) * r * (heightQuadTerm (permHeightFun σ) - 1 / 2)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [mallowsWeight_def, mallowsParam_def, ← Real.exp_nat_mul, ← Real.exp_add,
    heightQuadTerm_permHeightFun σ]
  congr 1
  field_simp [hN_ne]
  ring

/-- Normalized log-average `(1 / N) * log((1 / N!) * ∑_{σ : h_σ ∈ A} q^{inv(σ)})` valued in `EReal`
(taking value `⊥` when `{σ | permHeightFun σ ∈ A}` is empty, via `ENNReal.log`). -/
def ldpLogAvg (r : ℝ) (N : ℕ) [NeZero N] (A : Set HeightFun) : EReal :=
  ((1 / (N : ℝ) : ℝ) : EReal) *
    ENNReal.log (ENNReal.ofReal ((1 / (N.factorial : ℝ)) *
      ∑ σ ∈ @Finset.filter (Equiv.Perm (Fin N)) (fun σ ↦ permHeightFun σ ∈ A)
        (Classical.decPred _) Finset.univ,
        mallowsWeight (mallowsParam r N) σ))

/-- Definitional unfolding of `ldpLogAvg` when `DecidablePred (· ∈ A)` is given. -/
theorem ldpLogAvg_eq_of_decidable (r : ℝ) (N : ℕ) [NeZero N] (A : Set HeightFun)
    [DecidablePred (· ∈ A)] :
    ldpLogAvg r N A =
      ((1 / (N : ℝ) : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal ((1 / (N.factorial : ℝ)) *
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ A),
            mallowsWeight (mallowsParam r N) σ)) := by
  rw [ldpLogAvg, Subsingleton.elim
    (Classical.decPred fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ A) _]

/-- Real evaluation of `ldpLogAvg` when `{σ | permHeightFun σ ∈ A}` is nonempty. -/
theorem ldpLogAvg_eq_coe_of_nonempty (r : ℝ) (N : ℕ) [NeZero N] (A : Set HeightFun)
    [DecidablePred (· ∈ A)]
    (hne : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ A)).Nonempty) :
    ldpLogAvg r N A =
      (((1 / (N : ℝ)) * Real.log ((1 / (N.factorial : ℝ)) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ A),
          mallowsWeight (mallowsParam r N) σ) : ℝ) : EReal) := by
  rw [ldpLogAvg_eq_of_decidable]
  have hsum_pos : 0 < ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ A),
      mallowsWeight (mallowsParam r N) σ :=
    Finset.sum_pos (fun σ _ ↦ mallowsWeight_pos (mallowsParam_pos r N) σ) hne
  have hpos : 0 < (1 / (N.factorial : ℝ)) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ A),
        mallowsWeight (mallowsParam r N) σ :=
    mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N))) hsum_pos
  rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_mul]

/-- Monotonicity of `ldpLogAvg r N` in the set `A ⊆ HeightFun`. -/
theorem ldpLogAvg_mono (r : ℝ) (N : ℕ) [NeZero N] {A B : Set HeightFun} (hAB : A ⊆ B) :
    ldpLogAvg r N A ≤ ldpLogAvg r N B := by
  let _ : DecidablePred (· ∈ A) := Classical.decPred (· ∈ A)
  let _ : DecidablePred (· ∈ B) := Classical.decPred (· ∈ B)
  rw [ldpLogAvg_eq_of_decidable, ldpLogAvg_eq_of_decidable]
  have hN : (0 : ℝ) ≤ 1 / (N : ℝ) := one_div_nonneg.mpr (Nat.cast_nonneg N)
  have hsub : Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ A) ⊆
      Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ B) :=
    fun _ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB (Finset.mem_filter.mp hσ).2⟩
  have hle_sum : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ A),
      mallowsWeight (mallowsParam r N) σ) ≤
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ B),
        mallowsWeight (mallowsParam r N) σ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun σ _ _ ↦ (mallowsWeight_pos (mallowsParam_pos r N) σ).le
  have hle_enn : ENNReal.ofReal ((1 / (N.factorial : ℝ)) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ A),
        mallowsWeight (mallowsParam r N) σ) ≤
      ENNReal.ofReal ((1 / (N.factorial : ℝ)) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ B),
          mallowsWeight (mallowsParam r N) σ) :=
    ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hle_sum (one_div_nonneg.mpr (Nat.cast_nonneg _)))
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hle_enn) (EReal.coe_nonneg.mpr hN)

private lemma permInversions_add_revPerm_mul {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permInversions σ + permInversions (Fin.revPerm * σ) = N.choose 2 := by
  rw [permInversions_def, permInversions_def, Finset.inversions_univ, Finset.inversions_univ]
  set U := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
  set S₁ := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ σ p.2 < σ p.1
  set S₂ := Finset.univ.filter fun p : Fin N × Fin N ↦
    p.1 < p.2 ∧ ((Fin.revPerm : Equiv.Perm (Fin N)) * σ) p.2 <
      ((Fin.revPerm : Equiv.Perm (Fin N)) * σ) p.1
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by
    have h2' : (σ p.2).rev < (σ p.1).rev := by simpa using h2.2
    have hlt : σ p.1 < σ p.2 := Fin.rev_lt_rev.mp h2'
    exact lt_asymm h1.2 hlt
  have hunion : S₁ ∪ S₂ = U := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂, U,
      Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ ?_⟩
    rcases lt_or_gt_of_ne (fun heq ↦ hp.ne (σ.injective heq)) with hlt | hgt
    · exact Or.inr ⟨hp, hlt⟩
    · exact Or.inl ⟨hp, hgt⟩
  have hcard : U.card = N.choose 2 := by
    dsimp [U]; rw [Fintype.card_product_filter_lt, Fintype.card_fin]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]

/-- **Counterexample to literal `eq_Probability_upper_bound` (`6v_perm4.tex:445`)**: for every
`r < 0`, on `A = Set.univ`, `⨆ h ∈ Set.univ, permutonEnergy r h ≤ 0`, whereas
`limsup_{n → ∞} ldpLogAvg r (n + 1) Set.univ ≥ ((-r / 4 : ℝ) : EReal) > 0`. -/
theorem counterexample_literal_ldp_upper_neg_r {r : ℝ} (hr : r < 0) :
    (⨆ h ∈ (Set.univ : Set HeightFun), permutonEnergy r h) ≤ 0 ∧
      0 < ((-r / 4 : ℝ) : EReal) ∧
      ((-r / 4 : ℝ) : EReal) ≤
        limsup (fun n : ℕ ↦ @ldpLogAvg r (n + 1) ⟨Nat.succ_ne_zero n⟩ Set.univ) atTop := by
  have hsup_le : (⨆ h ∈ (Set.univ : Set HeightFun), permutonEnergy r h) ≤ 0 := by
    refine iSup₂_le fun h _ ↦ ?_
    rw [permutonEnergy_def]
    have hkl : -(klDiv h.toPermuton.toMeasure Permuton.indep.toMeasure : EReal) ≤ 0 := by
      rw [← neg_zero]; exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_nonneg _)
    have hq : ((r * heightQuadTerm h : ℝ) : EReal) ≤ 0 :=
      EReal.coe_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg hr.le (heightQuadTerm_mem_Icc h).1)
    exact (add_le_add hkl hq).trans_eq (zero_add 0)
  have hpos : (0 : EReal) < ((-r / 4 : ℝ) : EReal) := EReal.coe_pos.mpr (by linarith)
  refine ⟨hsup_le, hpos, ?_⟩
  have hlb_n : ∀ n : ℕ, (((-r * (n : ℝ)) / (4 * (n + 1 : ℝ)) : ℝ) : EReal) ≤
      @ldpLogAvg r (n + 1) ⟨Nat.succ_ne_zero n⟩ Set.univ := fun n ↦ by
    let N := n + 1
    have : NeZero N := ⟨Nat.succ_ne_zero n⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hpair : ∀ σ : Equiv.Perm (Fin N),
        2 * Real.exp ((-r / (N : ℝ)) * ((N.choose 2 : ℝ) / 2)) ≤
          mallowsWeight (mallowsParam r N) σ +
            mallowsWeight (mallowsParam r N) (Fin.revPerm * σ) := fun σ ↦ by
      rw [mallowsWeight_def, mallowsWeight_def, mallowsParam_def, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul]
      set a := Real.exp (((permInversions σ : ℝ) / 2) * (-r / (N : ℝ)))
      set b := Real.exp (((permInversions (Fin.revPerm * σ) : ℝ) / 2) * (-r / (N : ℝ)))
      have ha2 : a * a = Real.exp ((permInversions σ : ℝ) * (-r / (N : ℝ))) := by
        dsimp [a]; rw [← Real.exp_add]; congr 1; ring
      have hb2 : b * b = Real.exp ((permInversions (Fin.revPerm * σ) : ℝ) * (-r / (N : ℝ))) := by
        dsimp [b]; rw [← Real.exp_add]; congr 1; ring
      have hab : a * b = Real.exp ((-r / (N : ℝ)) * ((N.choose 2 : ℝ) / 2)) := by
        dsimp [a, b]; rw [← Real.exp_add]
        have hsum : (permInversions σ : ℝ) + (permInversions (Fin.revPerm * σ) : ℝ) =
            (N.choose 2 : ℝ) := by exact_mod_cast permInversions_add_revPerm_mul σ
        congr 1; linear_combination (-r / (2 * (N : ℝ))) * hsum
      have hamgm : 2 * (a * b) ≤ a * a + b * b := by nlinarith [sq_nonneg (a - b)]
      rw [← hab, ← ha2, ← hb2]; exact hamgm
    have hsum_rev : (∑ σ : Equiv.Perm (Fin N), mallowsWeight (mallowsParam r N) (Fin.revPerm * σ)) =
        ∑ σ : Equiv.Perm (Fin N), mallowsWeight (mallowsParam r N) σ :=
      Equiv.sum_comp (Equiv.mulLeft Fin.revPerm) _
    have h2sum : 2 * ((N.factorial : ℝ) * Real.exp ((-r / (N : ℝ)) * ((N.choose 2 : ℝ) / 2))) ≤
        2 * ∑ σ : Equiv.Perm (Fin N), mallowsWeight (mallowsParam r N) σ := by
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun σ _ ↦ hpair σ
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_add_distrib, hsum_rev] at h1
      linarith
    have havg : Real.exp ((-r / (N : ℝ)) * ((N.choose 2 : ℝ) / 2)) ≤
        (1 / (N.factorial : ℝ)) * ∑ σ : Equiv.Perm (Fin N), mallowsWeight (mallowsParam r N) σ := by
      have hfac_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hfac_pos, mul_comm]
      linarith
    have hne_univ : (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ (Set.univ : Set HeightFun))).Nonempty :=
      ⟨1, by simp⟩
    have hlog := ldpLogAvg_eq_coe_of_nonempty r N Set.univ hne_univ
    have hfilt : (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ (Set.univ : Set HeightFun))) =
        Finset.univ := by ext; simp
    rw [hlog, hfilt, EReal.coe_le_coe_iff]
    have hlog_le := Real.log_le_log (Real.exp_pos _) havg
    rw [Real.log_exp] at hlog_le
    have hchoose : (N.choose 2 : ℝ) = (N : ℝ) * (n : ℝ) / 2 := by
      have hc : 2 * N.choose 2 = N * n := by
        dsimp [N]; rw [Nat.choose_two_right, Nat.add_sub_cancel]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd
      have hc_r : (2 : ℝ) * (N.choose 2 : ℝ) = (N : ℝ) * (n : ℝ) := by exact_mod_cast hc
      linarith
    have hval : (1 / (N : ℝ)) * ((-r / (N : ℝ)) * ((N.choose 2 : ℝ) / 2)) =
        (-r * (n : ℝ)) / (4 * (n + 1 : ℝ)) := by
      rw [hchoose]; dsimp [N]; push_cast; field_simp [hN_pos.ne']; ring
    rw [← hval]
    exact mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr hN_pos.le)
  have htend : Tendsto (fun n : ℕ ↦ (((-r * (n : ℝ)) / (4 * (n + 1 : ℝ)) : ℝ) : EReal))
      atTop (𝓝 ((-r / 4 : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    have hdiv : (fun n : ℕ ↦ (-r * (n : ℝ)) / (4 * (n + 1 : ℝ))) =
        fun n : ℕ ↦ (-r / 4) * (1 - 1 / ((n : ℝ) + 1)) := funext fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hpos.ne']; ring
    rw [hdiv]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (-r / 4)
  calc ((-r / 4 : ℝ) : EReal)
      = liminf (fun n : ℕ ↦ (((-r * (n : ℝ)) / (4 * (n + 1 : ℝ)) : ℝ) : EReal)) atTop :=
        htend.liminf_eq.symm
    _ ≤ liminf (fun n : ℕ ↦ @ldpLogAvg r (n + 1) ⟨Nat.succ_ne_zero n⟩ Set.univ) atTop :=
        liminf_le_liminf (Eventually.of_forall hlb_n)
    _ ≤ limsup (fun n : ℕ ↦ @ldpLogAvg r (n + 1) ⟨Nat.succ_ne_zero n⟩ Set.univ) atTop :=
        liminf_le_limsup

/-- **Counterexample to literal `eq_Probability_lower_bound` (`6v_perm4.tex:449`)**: for every
`r > 0`, on `A = Set.univ`, BOTH the unweighted literal LHS (`ldpLogAvg 0 N Set.univ = 0`) and the
Mallows-weighted LHS (`ldpLogAvg r N Set.univ ≤ 0`) are nonpositive for every `N ≥ 1`, whereas
`permutonEnergy r (HeightFun.equivPermuton.symm Permuton.indep) = ((r / 4 : ℝ) : EReal) > 0`. -/
theorem counterexample_literal_ldp_lower_pos_r {r : ℝ} (hr : 0 < r) :
    (∀ N : ℕ, [NeZero N] → ldpLogAvg 0 N Set.univ = 0 ∧ ldpLogAvg r N Set.univ ≤ 0) ∧
      0 < ((r / 4 : ℝ) : EReal) ∧
      ((r / 4 : ℝ) : EReal) ≤ ⨆ h ∈ (Set.univ : Set HeightFun), permutonEnergy r h := by
  refine ⟨fun N _ ↦ ⟨?_, ?_⟩, EReal.coe_pos.mpr (by linarith), ?_⟩
  · have hne_univ : (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ (Set.univ : Set HeightFun))).Nonempty :=
      ⟨1, by simp⟩
    rw [ldpLogAvg_eq_coe_of_nonempty 0 N Set.univ hne_univ]
    have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    simp [mallowsWeight_def, hfac_ne, Fintype.card_perm]
  · have hne_univ : (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ (Set.univ : Set HeightFun))).Nonempty :=
      ⟨1, by simp⟩
    rw [ldpLogAvg_eq_coe_of_nonempty r N Set.univ hne_univ, EReal.coe_nonpos]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hq_le : mallowsParam r N ≤ 1 := by
      rw [mallowsParam_def, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hN_pos.le
    have hsum_le : (∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ (Set.univ : Set HeightFun)),
          mallowsWeight (mallowsParam r N) σ) ≤ (N.factorial : ℝ) := by
      calc _ ≤ ∑ _ : Equiv.Perm (Fin N), (1 : ℝ) :=
          (Finset.sum_le_univ_sum_of_nonneg
            fun σ ↦ (mallowsWeight_pos (mallowsParam_pos r N) σ).le).trans
            (Finset.sum_le_sum fun σ _ ↦ pow_le_one₀ (mallowsParam_pos r N).le hq_le)
        _ = (N.factorial : ℝ) := by simp [Fintype.card_perm]
    have hprod_le : (1 / (N.factorial : ℝ)) * (∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ (Set.univ : Set HeightFun)),
          mallowsWeight (mallowsParam r N) σ) ≤ 1 := by
      have hfac_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
      rw [one_div, inv_mul_le_iff₀ hfac_pos, mul_one]; exact hsum_le
    have hprod_pos : 0 < (1 / (N.factorial : ℝ)) * ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ (Set.univ : Set HeightFun)),
          mallowsWeight (mallowsParam r N) σ :=
      mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N)))
        (Finset.sum_pos (fun σ _ ↦ mallowsWeight_pos (mallowsParam_pos r N) σ) hne_univ)
    exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hN_pos.le)
      (Real.log_nonpos hprod_pos.le hprod_le)
  · let h_ind := HeightFun.equivPermuton.symm Permuton.indep
    refine le_iSup₂_of_le h_ind (Set.mem_univ _) ?_
    have hquad : heightQuadTerm h_ind = 1 / 4 := by
      rw [heightQuadTerm_eq_half_sub_integral, HeightFun.toPermuton_equivPermuton_symm]
      have hae : ∀ᵐ p ∂Permuton.indep.toMeasure, h_ind p.1 p.2 = (1 - p.1) * p.2 := by
        filter_upwards [Permuton.indep.isPermuton.ae_mem_Icc] with p ⟨hp1, hp2⟩
        have hm := h_ind.measureReal_Icc_one_prod_zero_toPermuton hp1 hp2
        rw [HeightFun.toPermuton_equivPermuton_symm, Permuton.indep_def, measureReal_def,
          Measure.prod_prod, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc,
          Measure.restrict_apply measurableSet_Icc,
          Set.inter_eq_left.mpr (Set.Icc_subset_Icc hp1.1 le_rfl),
          Set.inter_eq_left.mpr (Set.Icc_subset_Icc le_rfl hp2.2),
          Real.volume_Icc, Real.volume_Icc, sub_zero, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hp1.2), ENNReal.toReal_ofReal hp2.1] at hm
        exact hm.symm
      rw [integral_congr_ae hae, Permuton.indep_def,
        integral_prod_mul (f := fun x : ℝ ↦ 1 - x) (g := fun y : ℝ ↦ y),
        integral_unitUniformMeasure, integral_unitUniformMeasure]
      have hx : ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (continuous_id'.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
        norm_num
      have hy : ∫ y in (0 : ℝ)..1, y = 1 / 2 := by rw [integral_id]; norm_num
      rw [hx, hy]; ring
    rw [permutonEnergy_def, HeightFun.toPermuton_equivPermuton_symm, klDiv_self, hquad]
    simp; ring_nf; exact le_rfl

/-! ### 2. Proof of Theorem 3.7 (`Theorem_LDP`) at `r = 0` -/

private lemma exists_thickening_energy_lt_of_isClosed {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) {A : Set HeightFun}
    (hA_closed : IsClosed A) {β : ℝ} (hβ : ∀ h ∈ A, permutonEnergy 0 h < (β : EReal)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ restrictedHeightSet x y I,
      (∃ h' ∈ A, dist h h' ≤ δ) → permutonEnergy 0 h < (β : EReal) := by
  by_contra hnot
  push Not at hnot
  have hseq : ∀ j : ℕ, ∃ h ∈ restrictedHeightSet x y I,
      (∃ h' ∈ A, dist h h' ≤ 1 / ((j : ℝ) + 1)) ∧ (β : EReal) ≤ permutonEnergy 0 h :=
    fun j ↦ hnot (1 / ((j : ℝ) + 1)) (by positivity)
  choose hseq_h hh_mem hh_near hh_ge using hseq
  choose hseq_a ha_mem ha_dist using hh_near
  obtain ⟨h_lim, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_restrictedHeightSet x y I).isSeqCompact hh_mem
  have ha_tend : Tendsto (hseq_a ∘ φ) atTop (𝓝 h_lim) := by
    rw [Metric.tendsto_atTop] at hφ_tend ⊢
    intro ε hε
    obtain ⟨J₁, hJ₁⟩ := hφ_tend (ε / 2) (half_pos hε)
    obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max J₁ J₂, fun j hj ↦ ?_⟩
    have hd1 := hJ₁ j (le_of_max_le_left hj)
    have hφj : J₂ ≤ φ j := (le_of_max_le_right hj).trans (hφ_mono.id_le j)
    have hd2 : 1 / ((φ j : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 2 < (J₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hJ₂
      have h2 : (J₂ : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hφj
      have h3 := mul_le_mul_of_nonneg_right h2 hε.le
      linarith
    calc dist (hseq_a (φ j)) h_lim
        ≤ dist (hseq_h (φ j)) (hseq_a (φ j)) + dist (hseq_h (φ j)) h_lim := by
          rw [dist_comm (hseq_h (φ j)) (hseq_a (φ j))]; exact dist_triangle _ _ _
      _ ≤ 1 / ((φ j : ℝ) + 1) + dist (hseq_h (φ j)) h_lim :=
          add_le_add (ha_dist (φ j)) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add hd2 hd1
      _ = ε := add_halves ε
  have hlim_A : h_lim ∈ A :=
    hA_closed.mem_of_tendsto ha_tend (Eventually.of_forall fun _ ↦ ha_mem _)
  have hlt_lim : permutonEnergy 0 h_lim < (β : EReal) := hβ h_lim hlim_A
  have hex_mid : ∃ β' : ℝ, permutonEnergy 0 h_lim < (β' : EReal) ∧ β' < β := by
    by_cases hbot : permutonEnergy 0 h_lim = ⊥
    · exact ⟨β - 1, by rw [hbot]; exact EReal.bot_lt_coe _, by linarith⟩
    · lift permutonEnergy 0 h_lim to ℝ using ⟨permutonEnergy_ne_top 0 h_lim, hbot⟩ with e₀
      rw [EReal.coe_lt_coe_iff] at hlt_lim
      exact ⟨(e₀ + β) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
  obtain ⟨β', hlt_β', hβ'_lt⟩ := hex_mid
  have hev_nhds : ∀ᶠ j in atTop, permutonEnergy 0 (hseq_h (φ j)) < (β' : EReal) :=
    hφ_tend.eventually (upperSemicontinuous_permutonEnergy 0 h_lim (β' : EReal) hlt_β')
  obtain ⟨j, hj⟩ := hev_nhds.exists
  exact not_lt_of_ge (hh_ge (φ j)) (hj.trans (EReal.coe_lt_coe_iff.mpr hβ'_lt))

/-- Epsilon-removal bound in `EReal`: if `a ≤ b + ε` for every `ε > 0`, then `a ≤ b`. -/
theorem ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + (ε : EReal)) : a ≤ b := by
  cases b with
  | top => exact le_top
  | bot =>
    have h1 := h 1 one_pos
    rwa [EReal.bot_add] at h1
  | coe s =>
    cases a with
    | bot => exact bot_le
    | top =>
      exfalso
      have h1 := h 1 one_pos
      rw [← EReal.coe_add] at h1
      exact not_le_of_gt (EReal.coe_lt_top _) h1
    | coe r =>
      refine EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      have h1 := h ε hε
      rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at h1

/-- Closed-set upper bound of `Theorem_LDP` at `r = 0`. -/
theorem theorem_ldp_upper_zero {k l : ℕ} (x : RationalUnitGrid k) (y : RationalUnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (M : ℕ) (hM : 0 < M)
    (hx_div : ∀ u, ∃ m : ℕ, (M : ℚ) * x.pts u = m)
    (hy_div : ∀ v, ∃ m : ℕ, (M : ℚ) * y.pts v = m)
    {A : Set HeightFun} (hA_sub : A ⊆ restrictedHeightSet x.toUnitGrid y.toUnitGrid I)
    (hA_closed : IsClosed A) :
    limsup (fun n : ℕ ↦ @ldpLogAvg 0 (M * (n + 1))
      ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ A) atTop ≤
      ⨆ h ∈ A, permutonEnergy 0 h := by
  have hsup_le0 : (⨆ h ∈ A, permutonEnergy 0 h) ≤ 0 :=
    iSup₂_le fun h _ ↦ (permutonEnergy_le_abs 0 h).trans_eq (by simp)
  have h_forall_beta : ∀ β : ℝ, (⨆ h ∈ A, permutonEnergy 0 h) < (β : EReal) →
      limsup (fun n : ℕ ↦ @ldpLogAvg 0 (M * (n + 1))
        ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ A) atTop ≤ (β : EReal) := by
    intro β hβ_gt
    have hβ_pt : ∀ h ∈ A, permutonEnergy 0 h < (β : EReal) :=
      fun h hh ↦ (le_iSup₂ (f := fun h _ ↦ permutonEnergy 0 h) h hh).trans_lt hβ_gt
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := exists_thickening_energy_lt_of_isClosed
      x.toUnitGrid y.toUnitGrid I hA_closed hβ_pt
    obtain ⟨L₀, hL₀⟩ := exists_nat_gt (8 / ((M : ℝ) * δ))
    let L := L₀ + 1
    have hL_pos : 0 < L := Nat.succ_pos L₀
    have h8_le : 8 / ((M * L : ℕ) : ℝ) ≤ δ := by
      have hML_pos : (0 : ℝ) < ((M * L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM hL_pos)
      rw [div_le_iff₀ hML_pos]
      have h1 : 8 < (L₀ : ℝ) * ((M : ℝ) * δ) :=
        (div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hM) hδ_pos)).mp hL₀
      have h2 : (L₀ : ℝ) < (L : ℝ) := by dsimp [L]; push_cast; linarith
      have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      push_cast; nlinarith
    let m := M * L
    have hev_bound : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        @ldpLogAvg 0 (M * (n + 1)) ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ A ≤
          ((β + ε : ℝ) : EReal) := by
      intro ε hε
      have hlog0 : Tendsto (fun z : ℝ ↦ Real.log z / z) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hsub_top : Tendsto (fun n : ℕ ↦ ((M * (n + 1) : ℕ) + 1 : ℝ)) atTop atTop := by
        refine tendsto_atTop_mono (fun n ↦ ?_)
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        have : n ≤ M * (n + 1) := (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ hM)
        exact_mod_cast Nat.add_le_add_right this 1
      have hsmall : Tendsto (fun n : ℕ ↦
          ((m ^ 2 + 2 * m : ℕ) : ℝ) * 2 *
            (Real.log (((M * (n + 1) : ℕ) + 1 : ℝ)) / (((M * (n + 1) : ℕ) + 1 : ℝ))) +
          ((2 * m : ℕ) : ℝ) / ((M * (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h1 := (hlog0.comp hsub_top).const_mul (((m ^ 2 + 2 * m : ℕ) : ℝ) * 2)
        have h2 : Tendsto (fun n : ℕ ↦ ((2 * m : ℕ) : ℝ) / ((M * (n + 1) : ℕ) : ℝ))
            atTop (𝓝 0) := by
          refine tendsto_const_nhds.div_atTop ?_
          refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
          exact_mod_cast (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ hM)
        simpa using h1.add h2
      filter_upwards [eventually_ge_atTop L, hsmall (Iio_mem_nhds hε)] with n hnL hn_eps
      let n' := n + 1
      let N := M * n'
      have hn'L : L ≤ n' := hnL.trans (Nat.le_succ n)
      have hN_pos_nat : 0 < N := Nat.mul_pos hM (Nat.succ_pos n)
      have : NeZero N := ⟨hN_pos_nat.ne'⟩
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
      let _ : DecidablePred (· ∈ A) := Classical.decPred (· ∈ A)
      let SA := Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ permHeightFun σ ∈ A
      by_cases hSA : SA.Nonempty
      · let Gm := refineDiscreteGrid M L n' hM hL_pos hn'L
        let xm := refineUnitGrid M L n' hM hL_pos hn'L
        let CSet := SA.image (contingencyMatrix Gm Gm)
        have hcard_CSet : CSet.card ≤ (N + 1) ^ (m ^ 2) := by
          let emb : Matrix (Fin m) (Fin m) ℕ → (Fin m × Fin m → Fin (N + 1)) := fun c p ↦
            ⟨min (c p.1 p.2) N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
          have hinj : Set.InjOn emb CSet := by
            intro c₁ hc₁ c₂ hc₂ heq
            obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp hc₁
            obtain ⟨σ₂, _, rfl⟩ := Finset.mem_image.mp hc₂
            ext a b
            have h1 : contingencyMatrix Gm Gm σ₁ a b ≤ N :=
              (Finset.card_filter_le _ _).trans_eq (Finset.card_fin N)
            have h2 : contingencyMatrix Gm Gm σ₂ a b ≤ N :=
              (Finset.card_filter_le _ _).trans_eq (Finset.card_fin N)
            have hv := congrArg (fun f ↦ (f (a, b)).val) heq
            dsimp [emb] at hv
            rwa [Nat.min_eq_left h1, Nat.min_eq_left h2] at hv
          calc CSet.card = (CSet.image emb).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ Fintype.card (Fin m × Fin m → Fin (N + 1)) := Finset.card_le_univ _
            _ = (N + 1) ^ (m ^ 2) := by
                rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, sq]
        have hfib_le : ∀ c ∈ CSet,
            ((SA.filter fun σ ↦ contingencyMatrix Gm Gm σ = c).card : ℝ) / (N.factorial : ℝ) ≤
              ((N + 1 : ℝ) * Real.exp 1) ^ (2 * m) * Real.exp ((N : ℝ) * β) := by
          intro c hc
          obtain ⟨σ₀, hσ₀_SA, hc_eq⟩ := Finset.mem_image.mp hc
          have hrow : ∀ a, ∑ b, c a b = Gm.step a := hc_eq ▸ sum_contingency_row Gm Gm σ₀
          have hcol : ∀ b, ∑ a, c a b = Gm.step b := hc_eq ▸ sum_contingency_col Gm Gm σ₀
          let B : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b ↦ (c a b : ℝ) / N
          have hB0 : ∀ a b, 0 ≤ B a b := fun a b ↦ div_nonneg (Nat.cast_nonneg _) hN_pos.le
          have hB_row : ∀ a, ∑ b, B a b = xm.step a := fun a ↦ by
            dsimp [B]; rw [← Finset.sum_div, ← Nat.cast_sum, hrow a, UnitGrid.step_def,
              refineUnitGrid_apply, refineUnitGrid_apply, ← sub_div,
              ← Nat.cast_sub (Gm.strictMono a.castSucc_lt_succ).le, ← DiscreteGrid.step_def]
          have hB_col : ∀ b, ∑ a, B a b = xm.step b := fun b ↦ by
            dsimp [B]; rw [← Finset.sum_div, ← Nat.cast_sum, hcol b, UnitGrid.step_def,
              refineUnitGrid_apply, refineUnitGrid_apply, ← sub_div,
              ← Nat.cast_sub (Gm.strictMono b.castSucc_lt_succ).le, ← DiscreteGrid.step_def]
          let hB := blockHeightFun xm xm B hB0 hB_row hB_col
          have hvert_eq : ∀ p q : Fin (m + 1), hB (xm p) (xm q) = permHeightFun σ₀ (xm p) (xm q) :=
            fun p q ↦ by
              rw [blockHeightFun_grid_vertex xm xm B hB0 hB_row hB_col p q,
                permHeightFun_contingency_vertex Gm Gm xm xm (fun _ ↦ rfl) (fun _ ↦ rfl) σ₀ p q,
                hc_eq]
              rfl
          have hvert : ∀ p q : Fin (m + 1),
              |hB (xm p) (xm q) - permHeightFun σ₀ (xm p) (xm q)| ≤ 0 := fun p q ↦ by
            rw [hvert_eq p q, sub_self, abs_zero]
          have hdist_le : dist hB (permHeightFun σ₀) ≤ δ := by
            have hd := dist_le_of_grid_vertex_bound xm xm le_rfl (by positivity)
              (refineUnitGrid_step_le M L n' hM hL_pos hn'L)
              (refineUnitGrid_step_le M L n' hM hL_pos hn'L) hvert
            rw [zero_add, show 4 * (2 / ((M * L : ℕ) : ℝ)) = 8 / ((M * L : ℕ) : ℝ) by ring] at hd
            exact hd.trans h8_le
          have hhB_mem : hB ∈ restrictedHeightSet x.toUnitGrid y.toUnitGrid I := by
            have hσ₀_mem := hA_sub (Finset.mem_filter.mp hσ₀_SA).2
            rw [mem_restrictedHeightSet] at hσ₀_mem ⊢
            intro u v hIfalse
            obtain ⟨wu0, _, hwu0⟩ :=
              refineDiscreteGrid_contains_coarse x M L n' hM hL_pos hn'L hx_div u.castSucc
            obtain ⟨wu1, _, hwu1⟩ :=
              refineDiscreteGrid_contains_coarse x M L n' hM hL_pos hn'L hx_div u.succ
            obtain ⟨wv0, _, hwv0⟩ :=
              refineDiscreteGrid_contains_coarse y M L n' hM hL_pos hn'L hy_div v.castSucc
            obtain ⟨wv1, _, hwv1⟩ :=
              refineDiscreteGrid_contains_coarse y M L n' hM hL_pos hn'L hy_div v.succ
            have h0 := hσ₀_mem u v hIfalse
            rw [← hwu0, ← hwu1, ← hwv0, ← hwv1] at h0 ⊢
            rw [hvert_eq, hvert_eq, hvert_eq, hvert_eq]
            exact h0
          have henergy_lt : permutonEnergy 0 hB < (β : EReal) :=
            hδ_spec hB hhB_mem ⟨permHeightFun σ₀, (Finset.mem_filter.mp hσ₀_SA).2, hdist_le⟩
          rw [permutonEnergy_zero_blockHeightFun xm xm B hB0 hB_row hB_col,
            EReal.coe_lt_coe_iff] at henergy_lt
          have hsub_fib : SA.filter (fun σ ↦ contingencyMatrix Gm Gm σ = c) ⊆
              Finset.univ.filter (fun σ ↦ contingencyMatrix Gm Gm σ = c) :=
            fun _ h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩
          have hcount_r : ((Finset.univ.filter fun σ ↦ contingencyMatrix Gm Gm σ = c).card : ℝ) *
              (∏ a : Fin m, ∏ b : Fin m, ((c a b).factorial : ℝ)) =
              (∏ a : Fin m, ((Gm.step a).factorial : ℝ)) *
                (∏ b : Fin m, ((Gm.step b).factorial : ℝ)) :=
            by exact_mod_cast card_perms_with_contingency_mul_prod_factorial Gm Gm c hrow hcol
          have hnum_ub : (∏ a : Fin m, ((Gm.step a).factorial : ℝ)) ≤
              ((N + 1 : ℝ) * Real.exp 1) ^ m *
                (∏ a : Fin m, (Gm.step a : ℝ) ^ Gm.step a) * Real.exp (-(N : ℝ)) := by
            have hstep_le : ∀ a : Fin m, Gm.step a ≤ N := fun a ↦
              (Finset.single_le_sum (f := Gm.step) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ a)).trans_eq Gm.sum_step
            calc (∏ a : Fin m, ((Gm.step a).factorial : ℝ))
                ≤ ∏ a : Fin m, (((N + 1 : ℝ) * Real.exp 1) * (Gm.step a : ℝ) ^ Gm.step a *
                    Real.exp (-(Gm.step a : ℝ))) := by
                  gcongr with a
                  exact factorial_le_pow_mul_exp (hstep_le a)
              _ = ((N + 1 : ℝ) * Real.exp 1) ^ m * (∏ a : Fin m, (Gm.step a : ℝ) ^ Gm.step a) *
                    Real.exp (- ∑ a : Fin m, (Gm.step a : ℝ)) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
                    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib]
              _ = _ := by
                  have hs : ∑ a : Fin m, (Gm.step a : ℝ) = N := by exact_mod_cast Gm.sum_step
                  rw [hs]
          have hden_lb : ((N : ℝ) ^ N * Real.exp (-(N : ℝ))) *
              ((∏ a : Fin m, ∏ b : Fin m, (c a b : ℝ) ^ c a b) * Real.exp (-(N : ℝ))) ≤
              (N.factorial : ℝ) * (∏ a : Fin m, ∏ b : Fin m, ((c a b).factorial : ℝ)) := by
            refine mul_le_mul (pow_mul_exp_neg_le_factorial N) ?_ (by positivity) (by positivity)
            have hc_sum : ∑ a : Fin m, ∑ b : Fin m, (c a b : ℝ) = N := by
              have hr : ∀ a, ∑ b : Fin m, (c a b : ℝ) = (Gm.step a : ℝ) :=
                fun a ↦ by exact_mod_cast hrow a
              simp_rw [hr]; exact_mod_cast Gm.sum_step
            calc (∏ a : Fin m, ∏ b : Fin m, (c a b : ℝ) ^ c a b) * Real.exp (-(N : ℝ))
                = (∏ a : Fin m, ∏ b : Fin m, (c a b : ℝ) ^ c a b) *
                    Real.exp (- ∑ a : Fin m, ∑ b : Fin m, (c a b : ℝ)) := by rw [hc_sum]
              _ = ∏ a : Fin m, ∏ b : Fin m, ((c a b : ℝ) ^ c a b * Real.exp (-(c a b : ℝ))) := by
                  simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
              _ ≤ ∏ a : Fin m, ∏ b : Fin m, ((c a b).factorial : ℝ) := by
                  gcongr with a _ b
                  exact pow_mul_exp_neg_le_factorial (c a b)
          have hfac_prod_pos : 0 < ∏ a : Fin m, ∏ b : Fin m, ((c a b).factorial : ℝ) :=
            Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦
              Nat.cast_pos.mpr (Nat.factorial_pos _)
          have hNfac_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
          have hpow_pos : 0 < ((N : ℝ) ^ N) * ∏ a : Fin m, ∏ b : Fin m, (c a b : ℝ) ^ c a b := by
            refine mul_pos (pow_pos hN_pos N)
              (Finset.prod_pos fun a _ ↦ Finset.prod_pos fun b _ ↦ ?_)
            by_cases h0 : c a b = 0
            · simp [h0]
            · exact pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) _
          have hden_pos : 0 < ((N : ℝ) ^ N * Real.exp (-(N : ℝ))) *
              ((∏ a : Fin m, ∏ b : Fin m, (c a b : ℝ) ^ c a b) * Real.exp (-(N : ℝ))) := by
            have hexp_pos : 0 < Real.exp (-(N : ℝ)) := Real.exp_pos _
            calc 0 < (((N : ℝ) ^ N) * ∏ a : Fin m, ∏ b : Fin m, (c a b : ℝ) ^ c a b) *
                  (Real.exp (-(N : ℝ)) * Real.exp (-(N : ℝ))) :=
                  mul_pos hpow_pos (mul_pos hexp_pos hexp_pos)
              _ = _ := by ring
          have halg :=
            contingency_energy_algebra Gm Gm xm xm (fun _ ↦ rfl) (fun _ ↦ rfl) c hrow hcol
          calc ((SA.filter fun σ ↦ contingencyMatrix Gm Gm σ = c).card : ℝ) / (N.factorial : ℝ)
              ≤ ((Finset.univ.filter fun σ ↦ contingencyMatrix Gm Gm σ = c).card : ℝ) /
                  (N.factorial : ℝ) :=
                div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_fib))
                  hNfac_pos.le
            _ = ((∏ a : Fin m, ((Gm.step a).factorial : ℝ)) *
                  (∏ b : Fin m, ((Gm.step b).factorial : ℝ))) /
                ((N.factorial : ℝ) * ∏ a : Fin m, ∏ b : Fin m, ((c a b).factorial : ℝ)) := by
                rw [div_eq_div_iff hNfac_pos.ne' (mul_pos hNfac_pos hfac_prod_pos).ne']
                linear_combination (N.factorial : ℝ) * hcount_r
            _ ≤ ((((N + 1 : ℝ) * Real.exp 1) ^ m * (∏ a : Fin m, (Gm.step a : ℝ) ^ Gm.step a) *
                    Real.exp (-(N : ℝ))) *
                  (((N + 1 : ℝ) * Real.exp 1) ^ m * (∏ b : Fin m, (Gm.step b : ℝ) ^ Gm.step b) *
                    Real.exp (-(N : ℝ)))) /
                (((N : ℝ) ^ N * Real.exp (-(N : ℝ))) *
                  ((∏ a : Fin m, ∏ b : Fin m, (c a b : ℝ) ^ c a b) * Real.exp (-(N : ℝ)))) :=
                div_le_div₀ (by positivity) (mul_le_mul hnum_ub hnum_ub (by positivity)
                  (by positivity)) hden_pos hden_lb
            _ = ((N + 1 : ℝ) * Real.exp 1) ^ (2 * m) *
                  (((∏ a : Fin m, (Gm.step a : ℝ) ^ Gm.step a) *
                    (∏ b : Fin m, (Gm.step b : ℝ) ^ Gm.step b)) /
                  (((N : ℝ) ^ N) * ∏ a : Fin m, ∏ b : Fin m, (c a b : ℝ) ^ c a b)) := by
                have hexp_ne : Real.exp (-(N : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
                rw [two_mul, pow_add]; field_simp [hexp_ne, hpow_pos.ne']
            _ = ((N + 1 : ℝ) * Real.exp 1) ^ (2 * m) *
                  Real.exp (-(N : ℝ) * ∑ a : Fin m, ∑ b : Fin m,
                    B a b * Real.log (B a b / (xm.step a * xm.step b))) := by rw [halg]
            _ ≤ ((N + 1 : ℝ) * Real.exp 1) ^ (2 * m) * Real.exp ((N : ℝ) * β) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
                nlinarith [henergy_lt.le, hN_pos]
        have htotal : (1 / (N.factorial : ℝ)) *
            (∑ σ ∈ SA, mallowsWeight (mallowsParam 0 N) σ) ≤
            (N + 1 : ℝ) ^ (m ^ 2 + 2 * m) * Real.exp (2 * m) * Real.exp ((N : ℝ) * β) := by
          have hw1 : ∀ σ ∈ SA, mallowsWeight (mallowsParam 0 N) σ = 1 := fun σ _ ↦ by
            simp [mallowsWeight_def]
          rw [Finset.sum_congr rfl hw1, Finset.sum_const, nsmul_eq_mul, mul_one, one_div,
            inv_mul_eq_div]
          have hfib_card : SA.card = ∑ c ∈ CSet,
              (SA.filter fun σ ↦ contingencyMatrix Gm Gm σ = c).card :=
            Finset.card_eq_sum_card_fiberwise fun σ hσ ↦ Finset.mem_image_of_mem _ hσ
          rw [hfib_card, Nat.cast_sum, Finset.sum_div]
          calc ∑ c ∈ CSet, ((SA.filter fun σ ↦ contingencyMatrix Gm Gm σ = c).card : ℝ) /
                (N.factorial : ℝ)
              ≤ ∑ _ ∈ CSet, ((N + 1 : ℝ) * Real.exp 1) ^ (2 * m) * Real.exp ((N : ℝ) * β) :=
                Finset.sum_le_sum hfib_le
            _ = (CSet.card : ℝ) * (((N + 1 : ℝ) * Real.exp 1) ^ (2 * m) *
                  Real.exp ((N : ℝ) * β)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((N + 1 : ℝ) ^ (m ^ 2)) * (((N + 1 : ℝ) * Real.exp 1) ^ (2 * m) *
                  Real.exp ((N : ℝ) * β)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_CSet) (by positivity)
            _ = (N + 1 : ℝ) ^ (m ^ 2 + 2 * m) * Real.exp (2 * m) * Real.exp ((N : ℝ) * β) := by
                rw [mul_pow (N + 1 : ℝ) (Real.exp 1) (2 * m), ← Real.exp_nat_mul, mul_one,
                  pow_add]
                push_cast; ring
        rw [ldpLogAvg_eq_coe_of_nonempty 0 N A hSA, EReal.coe_le_coe_iff]
        have hpos_sum : 0 < (1 / (N.factorial : ℝ)) *
            ∑ σ ∈ SA, mallowsWeight (mallowsParam 0 N) σ :=
          mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos N)))
            (Finset.sum_pos (fun σ _ ↦ mallowsWeight_pos (mallowsParam_pos 0 N) σ) hSA)
        have hlog_ub := Real.log_le_log hpos_sum htotal
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
          Real.log_exp] at hlog_ub
        have hdiv_ub := mul_le_mul_of_nonneg_left hlog_ub (one_div_nonneg.mpr hN_pos.le)
        have hN1_le : (N + 1 : ℝ) ≤ 2 * (N : ℝ) := by
          linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN_pos_nat]
        have hlog_ratio : Real.log (N + 1 : ℝ) / (N : ℝ) ≤
            2 * (Real.log (N + 1 : ℝ) / (N + 1 : ℝ)) := by
          rw [mul_div_assoc', div_le_div_iff₀ hN_pos (by positivity)]
          have hlog_nn : 0 ≤ Real.log (N + 1 : ℝ) := Real.log_nonneg (by linarith)
          nlinarith
        have hcalc : (1 / (N : ℝ)) * (((m ^ 2 + 2 * m : ℕ) : ℝ) * Real.log (N + 1 : ℝ) +
            2 * (m : ℝ) + (N : ℝ) * β) ≤
            β + (((m ^ 2 + 2 * m : ℕ) : ℝ) * 2 * (Real.log (N + 1 : ℝ) / (N + 1 : ℝ)) +
              ((2 * m : ℕ) : ℝ) / (N : ℝ)) := by
          have heq : (1 / (N : ℝ)) * (((m ^ 2 + 2 * m : ℕ) : ℝ) * Real.log (N + 1 : ℝ) +
              2 * (m : ℝ) + (N : ℝ) * β) =
              β + (((m ^ 2 + 2 * m : ℕ) : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ)) +
                ((2 * m : ℕ) : ℝ) / (N : ℝ)) := by
            push_cast; field_simp [hN_pos.ne']; ring
          rw [heq]
          linarith [mul_le_mul_of_nonneg_left hlog_ratio (Nat.cast_nonneg (m ^ 2 + 2 * m))]
        have hn_lt : (((m ^ 2 + 2 * m : ℕ) : ℝ) * 2 * (Real.log (N + 1 : ℝ) / (N + 1 : ℝ)) +
            ((2 * m : ℕ) : ℝ) / (N : ℝ)) < ε := by
          simpa [N, n'] using Set.mem_Iio.mp hn_eps
        linarith
      · simp only [Finset.not_nonempty_iff_eq_empty] at hSA
        rw [ldpLogAvg_eq_of_decidable]
        change ((1 / (N : ℝ) : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ((1 / (N.factorial : ℝ)) *
          ∑ σ ∈ SA, mallowsWeight (mallowsParam 0 N) σ)) ≤ _
        rw [hSA, Finset.sum_empty, mul_zero, ENNReal.ofReal_zero, ENNReal.log_zero,
          EReal.coe_mul_bot_of_pos (one_div_pos.mpr hN_pos)]
        exact bot_le
    refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    calc limsup (fun n : ℕ ↦ @ldpLogAvg 0 (M * (n + 1))
          ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ A) atTop
        ≤ ((β + ε : ℝ) : EReal) := limsup_le_of_le (by isBoundedDefault) (hev_bound ε hε)
      _ = (β : EReal) + (ε : EReal) := EReal.coe_add β ε
  by_cases hbot : (⨆ h ∈ A, permutonEnergy 0 h) = ⊥
  · rw [hbot]
    cases hls : limsup (fun n : ℕ ↦ @ldpLogAvg 0 (M * (n + 1))
        ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ A) atTop with
    | bot => exact le_rfl
    | top =>
      exact absurd (hls ▸ h_forall_beta 0 (hbot ▸ EReal.bot_lt_coe 0))
        (not_le_of_gt (EReal.coe_lt_top 0))
    | coe b =>
      exact absurd (hls ▸ h_forall_beta (b - 1) (hbot ▸ EReal.bot_lt_coe _))
        (not_le_of_gt (EReal.coe_lt_coe_iff.mpr (by linarith)))
  · lift (⨆ h ∈ A, permutonEnergy 0 h) to ℝ using
      ⟨ne_of_lt (hsup_le0.trans_lt (EReal.coe_lt_top 0)), hbot⟩ with S
    refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [← EReal.coe_add]
    exact h_forall_beta (S + ε) (EReal.coe_lt_coe_iff.mpr (by linarith))

private lemma sum_mul_log_div_step {m : ℕ} (z : UnitGrid m) (D : Matrix (Fin m) (Fin m) ℝ)
    (hD0 : ∀ a b, 0 ≤ D a b) (hrow : ∀ a, ∑ b, D a b = z.step a)
    (hcol : ∀ b, ∑ a, D a b = z.step b) :
    (∑ a : Fin m, ∑ b : Fin m, D a b * Real.log (D a b / (z.step a * z.step b))) =
      (∑ a : Fin m, ∑ b : Fin m, D a b * Real.log (D a b)) -
        (∑ a : Fin m, z.step a * Real.log (z.step a)) -
        (∑ b : Fin m, z.step b * Real.log (z.step b)) := by
  have hterm : ∀ (a b : Fin m),
      D a b * Real.log (D a b / (z.step a * z.step b)) =
        D a b * Real.log (D a b) - D a b * Real.log (z.step a) - D a b * Real.log (z.step b) :=
    fun a b ↦ by
      by_cases h0 : D a b = 0
      · simp [h0]
      · have hpos : 0 < D a b := lt_of_le_of_ne (hD0 a b) (Ne.symm h0)
        rw [Real.log_div hpos.ne' (mul_pos (z.step_pos a) (z.step_pos b)).ne',
          Real.log_mul (z.step_pos a).ne' (z.step_pos b).ne']
        ring
  simp_rw [hterm, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
    hrow]
  have hcol_sum : (∑ a : Fin m, ∑ b : Fin m, D a b * Real.log (z.step b)) =
      ∑ b : Fin m, z.step b * Real.log (z.step b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul, hcol b]
  rw [hcol_sum]

/-- Relatively-open-set lower bound of `Theorem_LDP` at `r = 0`. -/
theorem theorem_ldp_lower_zero {k l : ℕ} (x : RationalUnitGrid k) (y : RationalUnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (M : ℕ) (hM : 0 < M)
    (hx_div : ∀ u, ∃ m : ℕ, (M : ℚ) * x.pts u = m)
    (hy_div : ∀ v, ∃ m : ℕ, (M : ℚ) * y.pts v = m)
    {A : Set HeightFun} (hA_open : ∃ U : Set HeightFun, IsOpen U ∧
      A = U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I) :
    (⨆ h ∈ A, permutonEnergy 0 h) ≤
      liminf (fun n : ℕ ↦ @ldpLogAvg 0 (M * (n + 1))
        ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩ A) atTop := by
  rcases hA_open with ⟨U, hU_open, rfl⟩
  refine iSup₂_le fun h₀ ⟨hh₀_U, hh₀_K⟩ ↦ ?_
  by_cases hbot : permutonEnergy 0 h₀ = ⊥
  · rw [hbot]; exact bot_le
  lift permutonEnergy 0 h₀ to ℝ using ⟨permutonEnergy_ne_top 0 h₀, hbot⟩ with E₀ hE₀
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hU_open h₀ hh₀_U
  suffices hall_eps : ∀ ε : ℝ, 0 < ε →
      ((E₀ - ε : ℝ) : EReal) ≤ liminf (fun n : ℕ ↦ @ldpLogAvg 0 (M * (n + 1))
        ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩
        (U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I)) atTop by
    have hsup_eq : (E₀ : EReal) = ⨆ n : ℕ, ((E₀ - 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      refine le_antisymm ?_ (iSup_le fun n ↦ EReal.coe_le_coe_iff.mpr (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith))
      refine ereal_le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
      have h1 : 1 / ((n : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
        linarith
      calc (E₀ : EReal) = (((E₀ - 1 / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
            congr 1; ring
        _ = ((E₀ - 1 / ((n : ℝ) + 1) : ℝ) : EReal) + ((1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
            EReal.coe_add _ _
        _ ≤ (⨆ k : ℕ, ((E₀ - 1 / ((k : ℝ) + 1) : ℝ) : EReal)) + (δ : EReal) :=
            add_le_add (le_iSup (fun k : ℕ ↦ ((E₀ - 1 / ((k : ℝ) + 1) : ℝ) : EReal)) n)
              (EReal.coe_le_coe_iff.mpr h1.le)
    rw [hsup_eq]
    exact iSup_le fun n ↦ hall_eps _ (by positivity)
  intro ε hε
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (32 / ((M : ℝ) * r₀))
  let L := L₀ + 1
  have hL_pos : 0 < L := Nat.succ_pos L₀
  let m := M * L
  have hm_pos : 0 < m := Nat.mul_pos hM hL_pos
  have h16_lt : 16 / (m : ℝ) < r₀ / 2 := by
    have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    rw [div_lt_div_iff₀ hm_r two_pos]
    have h1 : 32 < (L₀ : ℝ) * ((M : ℝ) * r₀) :=
      (div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hM) hr₀_pos)).mp hL₀
    have h2 : (L₀ : ℝ) < (L : ℝ) := by dsimp [L]; push_cast; linarith
    have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    dsimp [m] at hm_r ⊢; push_cast; nlinarith
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (0 : ℝ) 1) Real.continuous_mul_log.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη_pos, hη_uc⟩ := huc (ε / (2 * (m ^ 2 : ℝ)))
    (div_pos hε (mul_pos two_pos (pow_pos (Nat.cast_pos.mpr hm_pos) 2)))
  have hlog0 : Tendsto (fun z : ℝ ↦ Real.log z / z) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hsub_top : Tendsto (fun n : ℕ ↦ ((M * (n + 1) : ℕ) + 1 : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have : n ≤ M * (n + 1) := (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ hM)
    exact_mod_cast Nat.add_le_add_right this 1
  have hN_top : Tendsto (fun n : ℕ ↦ ((M * (n + 1) : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ hM)
  have hsmall_err : Tendsto (fun n : ℕ ↦
      ((m ^ 2 + 1 : ℕ) : ℝ) * 2 *
        (Real.log (((M * (n + 1) : ℕ) + 1 : ℝ)) / (((M * (n + 1) : ℕ) + 1 : ℝ))) +
      ((m ^ 2 + 1 : ℕ) : ℝ) / ((M * (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = (((m ^ 2 + 1 : ℕ) : ℝ) * 2) * 0 + 0 := by ring
    rw [h0]
    exact ((hlog0.comp hsub_top).const_mul (((m ^ 2 + 1 : ℕ) : ℝ) * 2)).add
      ((tendsto_const_nhds (x := ((m ^ 2 + 1 : ℕ) : ℝ))).div_atTop hN_top)
  have hm_div_N : Tendsto (fun n : ℕ ↦ (m : ℝ) / ((M * (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN_top
  have hm3_div_N : Tendsto (fun n : ℕ ↦ ((m ^ 3 : ℕ) : ℝ) / ((M * (n + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN_top
  have hev : ∀ᶠ n : ℕ in atTop,
      ((E₀ - ε : ℝ) : EReal) ≤ @ldpLogAvg 0 (M * (n + 1))
        ⟨(Nat.mul_pos hM (Nat.succ_pos n)).ne'⟩
        (U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I) := by
    filter_upwards [eventually_ge_atTop L,
      hsmall_err (Iio_mem_nhds (half_pos hε)),
      hm_div_N (Iio_mem_nhds hη_pos),
      hm3_div_N (Iio_mem_nhds (half_pos hr₀_pos))] with n hnL herr hη_n hr0_n
    let n' := n + 1
    let N := M * n'
    have hn'L : L ≤ n' := hnL.trans (Nat.le_succ n)
    have hN_pos_nat : 0 < N := Nat.mul_pos hM (Nat.succ_pos n)
    have : NeZero N := ⟨hN_pos_nat.ne'⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos_nat
    let Gm := refineDiscreteGrid M L n' hM hL_pos hn'L
    let xm := refineUnitGrid M L n' hM hL_pos hn'L
    let Bn : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun a b ↦ h₀.toPermuton.toMeasure.real (cellIcc xm xm a b)
    obtain ⟨hBn0, hBn_row, hBn_col, hjensen⟩ :=
      permutonEnergy_zero_le_discretized_blockHeightFun xm xm h₀
    let Wn : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b ↦ (N : ℝ) * Bn a b
    have hWn0 : ∀ a b, 0 ≤ Wn a b := fun a b ↦ mul_nonneg hN_pos.le (hBn0 a b)
    have hxm_step : ∀ a : Fin m, (N : ℝ) * xm.step a = (Gm.step a : ℝ) := fun a ↦ by
      rw [UnitGrid.step_def,
        refineUnitGrid_apply, refineUnitGrid_apply, ← sub_div,
        ← Nat.cast_sub (Gm.strictMono a.castSucc_lt_succ).le, ← DiscreteGrid.step_def]
      exact mul_div_cancel₀ _ hN_pos.ne'
    have hWn_row : ∀ a, ∑ b, Wn a b = (Gm.step a : ℝ) := fun a ↦ by
      dsimp [Wn]; rw [← Finset.mul_sum, hBn_row a, hxm_step a]
    have hWn_col : ∀ b, ∑ a, Wn a b = (Gm.step b : ℝ) := fun b ↦ by
      dsimp [Wn]; rw [← Finset.mul_sum, hBn_col b, hxm_step b]
    obtain ⟨cn, hcn_row, hcn_col, hcn_supp, hcn_err⟩ :=
      exists_nat_matrix_round_marginals Wn Gm.step Gm.step hWn0 hWn_row hWn_col
    let Cn : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b ↦ (cn a b : ℝ) / N
    have hCn0 : ∀ a b, 0 ≤ Cn a b := fun a b ↦ div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hCn_row : ∀ a, ∑ b, Cn a b = xm.step a := fun a ↦ by
      dsimp [Cn]; rw [← Finset.sum_div, ← Nat.cast_sum, hcn_row a, ← hxm_step a,
        mul_div_cancel_left₀ _ hN_pos.ne']
    have hCn_col : ∀ b, ∑ a, Cn a b = xm.step b := fun b ↦ by
      dsimp [Cn]; rw [← Finset.sum_div, ← Nat.cast_sum, hcn_col b, ← hxm_step b,
        mul_div_cancel_left₀ _ hN_pos.ne']
    have hCB_diff : ∀ a b, |Cn a b - Bn a b| ≤ (m : ℝ) / N := fun a b ↦ by
      have heq : Cn a b - Bn a b = ((cn a b : ℝ) - Wn a b) / N := by
        dsimp [Cn, Wn]; field_simp [hN_pos.ne']
      rw [heq, abs_div, abs_of_pos hN_pos]
      exact div_le_div_of_nonneg_right (hcn_err a b) hN_pos.le
    let Sc := Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ contingencyMatrix Gm Gm σ = cn
    have hSc_sub : ∀ σ ∈ Sc,
        permHeightFun σ ∈ U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I := by
      intro σ hσ
      have hσ_cn : contingencyMatrix Gm Gm σ = cn := (Finset.mem_filter.mp hσ).2
      have hmem_K : permHeightFun σ ∈ restrictedHeightSet x.toUnitGrid y.toUnitGrid I := by
        rw [permHeightFun_mem_restrictedHeightSet_iff x y I M n' hN_pos_nat hx_div hy_div σ,
          isRestrictedPerm_iff]
        intro j
        by_contra hnot
        have hIfalse : I ((x.toDiscreteGrid M n' hN_pos_nat hx_div).blockOf (σ j))
            ((y.toDiscreteGrid M n' hN_pos_nat hy_div).blockOf j) = false :=
          Bool.eq_false_iff.mpr hnot
        let a := Gm.blockOf (σ j)
        let b := Gm.blockOf j
        obtain ⟨u, v, hcell_sub⟩ :=
          refineDiscreteGrid_cell_sub_coarse x y M L n' hM hL_pos hn'L hx_div hy_div a b
        have hcell_sub' :
            Set.Icc (xm a.castSucc) (xm a.succ) ×ˢ Set.Icc (xm b.castSucc) (xm b.succ) ⊆
              Set.Icc (x.toUnitGrid u.castSucc) (x.toUnitGrid u.succ) ×ˢ
                Set.Icc (y.toUnitGrid v.castSucc) (y.toUnitGrid v.succ) := by
          change cellIcc xm xm a b ⊆ cellIcc x.toUnitGrid y.toUnitGrid u v at hcell_sub
          simpa only [cellIcc_def] using hcell_sub
        have hu_eq : u = (x.toDiscreteGrid M n' hN_pos_nat hx_div).blockOf (σ j) := by
          apply (x.toDiscreteGrid M n' hN_pos_nat hx_div).eq_blockOf_iff (σ j) u |>.mp
          obtain ⟨ha1, ha2⟩ := Gm.mem_blockOf (σ j)
          have hmid : (((σ j).val : ℝ) + 1 / 2) / N ∈
              Set.Icc (xm a.castSucc) (xm a.succ) := by
            rw [refineUnitGrid_apply, refineUnitGrid_apply]
            have ha1_r : (Gm a.castSucc : ℝ) ≤ (σ j).val := by exact_mod_cast ha1
            have ha2_r : ((σ j).val : ℝ) + 1 ≤ Gm a.succ := by
              exact_mod_cast Nat.succ_le_of_lt ha2
            exact ⟨div_le_div_of_nonneg_right (by linarith) hN_pos.le,
              div_le_div_of_nonneg_right (by linarith) hN_pos.le⟩
          have hcoarse : (((σ j).val : ℝ) + 1 / 2) / N ∈
              Set.Icc (x.toUnitGrid u.castSucc) (x.toUnitGrid u.succ) :=
            (@hcell_sub' ((((σ j).val : ℝ) + 1 / 2) / N, xm b.castSucc)
              ⟨hmid, ⟨le_rfl, (xm.strictMono b.castSucc_lt_succ).le⟩⟩).1
          have hx0 := x.coe_toDiscreteGrid_apply M n' hN_pos_nat hx_div u.castSucc
          have hx1 := x.coe_toDiscreteGrid_apply M n' hN_pos_nat hx_div u.succ
          have h1 : (x.toDiscreteGrid M n' hN_pos_nat hx_div u.castSucc : ℝ) ≤
              (σ j).val + 1 / 2 := by
            have hle := mul_le_mul_of_nonneg_left hcoarse.1 hN_pos.le
            have heq : (N : ℝ) * (((σ j).val + 1 / 2) / N) = (σ j).val + 1 / 2 :=
              mul_div_cancel₀ _ hN_pos.ne'
            rw [heq] at hle
            dsimp only [N] at hle
            push_cast at hle
            linarith [hx0, hle]
          have h2 : ((σ j).val : ℝ) + 1 / 2 ≤
              (x.toDiscreteGrid M n' hN_pos_nat hx_div u.succ : ℝ) := by
            have hle := mul_le_mul_of_nonneg_left hcoarse.2 hN_pos.le
            have heq : (N : ℝ) * (((σ j).val + 1 / 2) / N) = (σ j).val + 1 / 2 :=
              mul_div_cancel₀ _ hN_pos.ne'
            rw [heq] at hle
            dsimp only [N] at hle
            push_cast at hle
            linarith [hx1, hle]
          have h1_nat : x.toDiscreteGrid M n' hN_pos_nat hx_div u.castSucc < (σ j).val + 1 :=
            by exact_mod_cast (by linarith :
              (x.toDiscreteGrid M n' hN_pos_nat hx_div u.castSucc : ℝ) < (σ j).val + 1)
          have h2_nat : (σ j).val < x.toDiscreteGrid M n' hN_pos_nat hx_div u.succ :=
            by exact_mod_cast (by linarith :
              ((σ j).val : ℝ) < x.toDiscreteGrid M n' hN_pos_nat hx_div u.succ)
          exact ⟨Nat.le_of_lt_succ h1_nat, h2_nat⟩
        have hv_eq : v = (y.toDiscreteGrid M n' hN_pos_nat hy_div).blockOf j := by
          apply (y.toDiscreteGrid M n' hN_pos_nat hy_div).eq_blockOf_iff j v |>.mp
          obtain ⟨hb1, hb2⟩ := Gm.mem_blockOf j
          have hmid : ((j.val : ℝ) + 1 / 2) / N ∈
              Set.Icc (xm b.castSucc) (xm b.succ) := by
            rw [refineUnitGrid_apply, refineUnitGrid_apply]
            have hb1_r : (Gm b.castSucc : ℝ) ≤ j.val := by exact_mod_cast hb1
            have hb2_r : (j.val : ℝ) + 1 ≤ Gm b.succ := by
              exact_mod_cast Nat.succ_le_of_lt hb2
            exact ⟨div_le_div_of_nonneg_right (by linarith) hN_pos.le,
              div_le_div_of_nonneg_right (by linarith) hN_pos.le⟩
          have hcoarse : ((j.val : ℝ) + 1 / 2) / N ∈
              Set.Icc (y.toUnitGrid v.castSucc) (y.toUnitGrid v.succ) :=
            (@hcell_sub' (xm a.castSucc, ((j.val : ℝ) + 1 / 2) / N)
              ⟨⟨le_rfl, (xm.strictMono a.castSucc_lt_succ).le⟩, hmid⟩).2
          have hy0 := y.coe_toDiscreteGrid_apply M n' hN_pos_nat hy_div v.castSucc
          have hy1 := y.coe_toDiscreteGrid_apply M n' hN_pos_nat hy_div v.succ
          have h1 : (y.toDiscreteGrid M n' hN_pos_nat hy_div v.castSucc : ℝ) ≤
              j.val + 1 / 2 := by
            have hle := mul_le_mul_of_nonneg_left hcoarse.1 hN_pos.le
            have heq : (N : ℝ) * (((j.val : ℝ) + 1 / 2) / N) = j.val + 1 / 2 :=
              mul_div_cancel₀ _ hN_pos.ne'
            rw [heq] at hle
            dsimp only [N] at hle
            push_cast at hle
            linarith [hy0, hle]
          have h2 : (j.val : ℝ) + 1 / 2 ≤
              (y.toDiscreteGrid M n' hN_pos_nat hy_div v.succ : ℝ) := by
            have hle := mul_le_mul_of_nonneg_left hcoarse.2 hN_pos.le
            have heq : (N : ℝ) * (((j.val : ℝ) + 1 / 2) / N) = j.val + 1 / 2 :=
              mul_div_cancel₀ _ hN_pos.ne'
            rw [heq] at hle
            dsimp only [N] at hle
            push_cast at hle
            linarith [hy1, hle]
          have h1_nat : y.toDiscreteGrid M n' hN_pos_nat hy_div v.castSucc < j.val + 1 :=
            by exact_mod_cast (by linarith :
              (y.toDiscreteGrid M n' hN_pos_nat hy_div v.castSucc : ℝ) < j.val + 1)
          have h2_nat : j.val < y.toDiscreteGrid M n' hN_pos_nat hy_div v.succ :=
            by exact_mod_cast (by linarith :
              (j.val : ℝ) < y.toDiscreteGrid M n' hN_pos_nat hy_div v.succ)
          exact ⟨Nat.le_of_lt_succ h1_nat, h2_nat⟩
        rw [← hu_eq, ← hv_eq] at hIfalse
        have hcell0 : h₀.toPermuton.toMeasure (cellIcc x.toUnitGrid y.toUnitGrid u v) = 0 :=
          (mem_restrictedHeightSet_iff_measure_cellIcc_eq_zero _ _ _ h₀).mp hh₀_K u v hIfalse
        have hBn0_ab : Bn a b = 0 := by
          dsimp only [Bn]
          rw [Matrix.of_apply, measureReal_def, measure_mono_null hcell_sub hcell0,
            ENNReal.toReal_zero]
        have hcn0 : cn a b = 0 := hcn_supp a b (by dsimp [Wn]; rw [hBn0_ab, mul_zero])
        have hpos_card : 0 < contingencyMatrix Gm Gm σ a b :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl, rfl⟩⟩
        rw [hσ_cn, hcn0] at hpos_card
        exact lt_irrefl 0 hpos_card
      have hdist_lt : dist (permHeightFun σ) h₀ < r₀ := by
        let hCn := blockHeightFun xm xm Cn hCn0 hCn_row hCn_col
        have hd1 : dist (permHeightFun σ) hCn ≤ 8 / (m : ℝ) := by
          have hvert0 : ∀ p q : Fin (m + 1),
              |permHeightFun σ (xm p) (xm q) - hCn (xm p) (xm q)| ≤ 0 := fun p q ↦ by
            dsimp only [hCn]
            rw [permHeightFun_contingency_vertex Gm Gm xm xm (fun _ ↦ rfl) (fun _ ↦ rfl) σ p q,
              blockHeightFun_grid_vertex xm xm Cn hCn0 hCn_row hCn_col p q, hσ_cn]
            have hterm : (fun a : Fin m ↦ ∑ b : Fin m,
                if p.val ≤ a.val ∧ b.val < q.val then (cn a b : ℝ) / (M * n' : ℕ) else 0) =
                fun a : Fin m ↦ ∑ b : Fin m,
                if p.val ≤ a.val ∧ b.val < q.val then Cn a b else 0 := funext fun a ↦
              Finset.sum_congr rfl fun b _ ↦ rfl
            rw [hterm, sub_self, abs_zero]
          have hd := dist_le_of_grid_vertex_bound xm xm (le_rfl : (0 : ℝ) ≤ 0) (by positivity)
            (refineUnitGrid_step_le M L n' hM hL_pos hn'L)
            (refineUnitGrid_step_le M L n' hM hL_pos hn'L) hvert0
          calc dist (permHeightFun σ) hCn
              ≤ 0 + 4 * (2 / ((M * L : ℕ) : ℝ)) := hd
            _ = 8 / (m : ℝ) := by dsimp only [m]; ring
        have hd2 : dist hCn h₀ ≤ ((m ^ 3 : ℕ) : ℝ) / N + 8 / (m : ℝ) := by
          have hvert : ∀ p q : Fin (m + 1),
              |hCn (xm p) (xm q) - h₀ (xm p) (xm q)| ≤ ((m ^ 3 : ℕ) : ℝ) / N := fun p q ↦ by
            dsimp only [hCn]
            rw [← discretized_blockHeightFun_grid_vertex xm xm h₀ Bn (fun _ _ ↦ rfl)
              hBn0 hBn_row hBn_col p q,
              blockHeightFun_grid_vertex xm xm Cn hCn0 hCn_row hCn_col p q,
              blockHeightFun_grid_vertex xm xm Bn hBn0 hBn_row hBn_col p q,
              ← Finset.sum_sub_distrib]
            simp_rw [← Finset.sum_sub_distrib]
            calc |∑ a : Fin m, ∑ b : Fin m,
                  ((if p.val ≤ a.val ∧ b.val < q.val then Cn a b else 0) -
                   (if p.val ≤ a.val ∧ b.val < q.val then Bn a b else 0))|
                ≤ ∑ a : Fin m, ∑ b : Fin m,
                  |(if p.val ≤ a.val ∧ b.val < q.val then Cn a b else 0) -
                   (if p.val ≤ a.val ∧ b.val < q.val then Bn a b else 0)| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
              _ ≤ ∑ _ : Fin m, ∑ _ : Fin m, ((m : ℝ) / N) :=
                  Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
                    split_ifs
                    · exact hCB_diff a b
                    · simp [div_nonneg (Nat.cast_nonneg m) hN_pos.le]
              _ = ((m ^ 3 : ℕ) : ℝ) / N := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  push_cast; ring
          have hd := dist_le_of_grid_vertex_bound xm xm (by positivity) (by positivity)
            (refineUnitGrid_step_le M L n' hM hL_pos hn'L)
            (refineUnitGrid_step_le M L n' hM hL_pos hn'L) hvert
          calc dist hCn h₀
              ≤ ((m ^ 3 : ℕ) : ℝ) / N + 4 * (2 / ((M * L : ℕ) : ℝ)) := hd
            _ = ((m ^ 3 : ℕ) : ℝ) / N + 8 / (m : ℝ) := by dsimp only [m]; ring
        exact (dist_triangle _ hCn _).trans_lt (by
          have hr_lt : ((m ^ 3 : ℕ) : ℝ) / N < r₀ / 2 := by
            simpa [N, n'] using Set.mem_Iio.mp hr0_n
          have h88 : (8 : ℝ) / (m : ℝ) + 8 / (m : ℝ) = 16 / (m : ℝ) := by ring
          linarith [hd1, hd2, h16_lt, h88])
      exact ⟨hr₀_ball hdist_lt, hmem_K⟩
    have hcount_r : (Sc.card : ℝ) * (∏ a : Fin m, ∏ b : Fin m, ((cn a b).factorial : ℝ)) =
        (∏ a : Fin m, ((Gm.step a).factorial : ℝ)) *
          (∏ b : Fin m, ((Gm.step b).factorial : ℝ)) :=
      by exact_mod_cast card_perms_with_contingency_mul_prod_factorial Gm Gm cn hcn_row hcn_col
    have hSc_pos : 0 < Sc.card := by
      by_contra h0
      simp only [Nat.not_lt, Nat.le_zero_eq] at h0
      rw [h0, Nat.cast_zero, zero_mul] at hcount_r
      have hpos : 0 < (∏ a : Fin m, ((Gm.step a).factorial : ℝ)) *
          (∏ b : Fin m, ((Gm.step b).factorial : ℝ)) :=
        mul_pos (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
          (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
      linarith
    have hnum_lb : ((∏ a : Fin m, (Gm.step a : ℝ) ^ Gm.step a) * Real.exp (-(N : ℝ))) ≤
        ∏ a : Fin m, ((Gm.step a).factorial : ℝ) := by
      have hs : ∑ a : Fin m, (Gm.step a : ℝ) = N := by exact_mod_cast Gm.sum_step
      calc (∏ a : Fin m, (Gm.step a : ℝ) ^ Gm.step a) * Real.exp (-(N : ℝ))
          = ∏ a : Fin m, ((Gm.step a : ℝ) ^ Gm.step a * Real.exp (-(Gm.step a : ℝ))) := by
            rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib, hs]
        _ ≤ ∏ a : Fin m, ((Gm.step a).factorial : ℝ) := by
            gcongr with a
            exact pow_mul_exp_neg_le_factorial (Gm.step a)
    have hden_ub : (N.factorial : ℝ) * (∏ a : Fin m, ∏ b : Fin m, ((cn a b).factorial : ℝ)) ≤
        ((N + 1 : ℝ) * Real.exp 1) ^ (m ^ 2 + 1) *
          (((N : ℝ) ^ N) * ∏ a : Fin m, ∏ b : Fin m, (cn a b : ℝ) ^ cn a b) *
          Real.exp (-(2 * (N : ℝ))) := by
      have hcn_le : ∀ a b, cn a b ≤ N := fun a b ↦ by
        calc cn a b ≤ ∑ b', cn a b' := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp)
          _ = Gm.step a := hcn_row a
          _ ≤ ∑ a', Gm.step a' := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp)
          _ = N := Gm.sum_step
      have hprod_ub : (∏ a : Fin m, ∏ b : Fin m, ((cn a b).factorial : ℝ)) ≤
          ((N + 1 : ℝ) * Real.exp 1) ^ (m ^ 2) *
            (∏ a : Fin m, ∏ b : Fin m, (cn a b : ℝ) ^ cn a b) * Real.exp (-(N : ℝ)) := by
        have hc_sum : ∑ a : Fin m, ∑ b : Fin m, (cn a b : ℝ) = N := by
          have hr : ∀ a, ∑ b : Fin m, (cn a b : ℝ) = (Gm.step a : ℝ) :=
            fun a ↦ by exact_mod_cast hcn_row a
          simp_rw [hr]; exact_mod_cast Gm.sum_step
        calc (∏ a : Fin m, ∏ b : Fin m, ((cn a b).factorial : ℝ))
            ≤ ∏ a : Fin m, ∏ b : Fin m, (((N + 1 : ℝ) * Real.exp 1) *
                (cn a b : ℝ) ^ cn a b * Real.exp (-(cn a b : ℝ))) := by
              gcongr with a _ b
              exact factorial_le_pow_mul_exp (hcn_le a b)
          _ = ((N + 1 : ℝ) * Real.exp 1) ^ (m ^ 2) *
                (∏ a : Fin m, ∏ b : Fin m, (cn a b : ℝ) ^ cn a b) *
                Real.exp (- ∑ a : Fin m, ∑ b : Fin m, (cn a b : ℝ)) := by
              simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin, ← pow_mul, ← sq, ← mul_pow, ← Real.exp_sum,
                Finset.sum_neg_distrib]
          _ = _ := by rw [hc_sum]
      have hN_ub := factorial_le_pow_mul_exp (le_rfl : N ≤ N)
      calc (N.factorial : ℝ) * (∏ a : Fin m, ∏ b : Fin m, ((cn a b).factorial : ℝ))
          ≤ (((N + 1 : ℝ) * Real.exp 1) * (N : ℝ) ^ N * Real.exp (-(N : ℝ))) *
              (((N + 1 : ℝ) * Real.exp 1) ^ (m ^ 2) *
                (∏ a : Fin m, ∏ b : Fin m, (cn a b : ℝ) ^ cn a b) * Real.exp (-(N : ℝ))) :=
            mul_le_mul hN_ub hprod_ub (by positivity) (by positivity)
        _ = ((N + 1 : ℝ) * Real.exp 1) ^ (m ^ 2 + 1) *
              (((N : ℝ) ^ N) * ∏ a : Fin m, ∏ b : Fin m, (cn a b : ℝ) ^ cn a b) *
              Real.exp (-(2 * (N : ℝ))) := by
            rw [pow_succ]
            have hexp : Real.exp (-(N : ℝ)) * Real.exp (-(N : ℝ)) = Real.exp (-(2 * (N : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
            linear_combination (((N + 1 : ℝ) * Real.exp 1) ^ (m ^ 2 + 1) *
              (((N : ℝ) ^ N) * ∏ a : Fin m, ∏ b : Fin m, (cn a b : ℝ) ^ cn a b)) * hexp
    have halg := contingency_energy_algebra Gm Gm xm xm (fun _ ↦ rfl) (fun _ ↦ rfl) cn
      hcn_row hcn_col
    have hSc_lb : Real.exp (-(N : ℝ) * ∑ a : Fin m, ∑ b : Fin m,
        Cn a b * Real.log (Cn a b / (xm.step a * xm.step b))) /
        (((N + 1 : ℝ) * Real.exp 1) ^ (m ^ 2 + 1)) ≤ (Sc.card : ℝ) / (N.factorial : ℝ) := by
      have hfac_prod_pos : 0 < ∏ a : Fin m, ∏ b : Fin m, ((cn a b).factorial : ℝ) :=
        Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hNfac_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
      have hpow_pos : 0 < ((N : ℝ) ^ N) * ∏ a : Fin m, ∏ b : Fin m, (cn a b : ℝ) ^ cn a b := by
        refine mul_pos (pow_pos hN_pos N) (Finset.prod_pos fun a _ ↦ Finset.prod_pos fun b _ ↦ ?_)
        by_cases h0 : cn a b = 0
        · simp [h0]
        · exact pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) _
      have hratio_eq : (Sc.card : ℝ) / (N.factorial : ℝ) =
          ((∏ a : Fin m, ((Gm.step a).factorial : ℝ)) *
            (∏ b : Fin m, ((Gm.step b).factorial : ℝ))) /
          ((N.factorial : ℝ) * ∏ a : Fin m, ∏ b : Fin m, ((cn a b).factorial : ℝ)) := by
        rw [div_eq_div_iff hNfac_pos.ne' (mul_pos hNfac_pos hfac_prod_pos).ne']
        linear_combination (N.factorial : ℝ) * hcount_r
      rw [hratio_eq, ← halg]
      have hexp2 : Real.exp (-(N : ℝ)) * Real.exp (-(N : ℝ)) = Real.exp (-(2 * (N : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (((∏ a : Fin m, (Gm.step a : ℝ) ^ Gm.step a) *
              (∏ b : Fin m, (Gm.step b : ℝ) ^ Gm.step b)) /
            (((N : ℝ) ^ N) * ∏ a : Fin m, ∏ b : Fin m, (cn a b : ℝ) ^ cn a b)) /
            (((N + 1 : ℝ) * Real.exp 1) ^ (m ^ 2 + 1))
          = ((((∏ a : Fin m, (Gm.step a : ℝ) ^ Gm.step a) * Real.exp (-(N : ℝ))) *
              ((∏ b : Fin m, (Gm.step b : ℝ) ^ Gm.step b) * Real.exp (-(N : ℝ))))) /
            (((N + 1 : ℝ) * Real.exp 1) ^ (m ^ 2 + 1) *
              (((N : ℝ) ^ N) * ∏ a : Fin m, ∏ b : Fin m, (cn a b : ℝ) ^ cn a b) *
              Real.exp (-(2 * (N : ℝ)))) := by
              rw [← hexp2]
              have hexp_ne : Real.exp (-(N : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
              have hc_ne : ((N + 1 : ℝ) * Real.exp 1) ^ (m ^ 2 + 1) ≠ 0 := by positivity
              field_simp [hexp_ne, hpow_pos.ne', hc_ne]
        _ ≤ _ := div_le_div₀ (by positivity) (mul_le_mul hnum_lb hnum_lb (by positivity)
            (by positivity)) (by positivity) hden_ub
    have henergy_Cn_lb : E₀ - ε / 2 ≤ -(∑ a : Fin m, ∑ b : Fin m,
        Cn a b * Real.log (Cn a b / (xm.step a * xm.step b))) := by
      rw [← hE₀, permutonEnergy_zero_blockHeightFun xm xm Bn hBn0 hBn_row hBn_col,
        EReal.coe_le_coe_iff] at hjensen
      have hdiff_eq : (-(∑ a : Fin m, ∑ b : Fin m,
          Cn a b * Real.log (Cn a b / (xm.step a * xm.step b)))) -
          (-(∑ a : Fin m, ∑ b : Fin m,
            Bn a b * Real.log (Bn a b / (xm.step a * xm.step b)))) =
          ∑ a : Fin m, ∑ b : Fin m,
            (Bn a b * Real.log (Bn a b) - Cn a b * Real.log (Cn a b)) := by
        rw [sum_mul_log_div_step xm Cn hCn0 hCn_row hCn_col,
          sum_mul_log_div_step xm Bn hBn0 hBn_row hBn_col]
        calc _ = (∑ a : Fin m, ∑ b : Fin m, Bn a b * Real.log (Bn a b)) -
                   (∑ a : Fin m, ∑ b : Fin m, Cn a b * Real.log (Cn a b)) := by ring
          _ = _ := by rw [← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
      have hterm_lt : ∀ (a b : Fin m),
          |Bn a b * Real.log (Bn a b) - Cn a b * Real.log (Cn a b)| ≤ ε / (2 * (m ^ 2 : ℝ)) :=
        fun a b ↦ by
          have hB1 : Bn a b ≤ 1 := by
            calc Bn a b ≤ ∑ b', Bn a b' :=
                  Finset.single_le_sum (f := Bn a) (fun _ _ ↦ hBn0 a _) (Finset.mem_univ b)
              _ = xm.step a := hBn_row a
              _ ≤ ∑ a', xm.step a' :=
                  Finset.single_le_sum (f := xm.step) (fun _ _ ↦ (xm.step_pos _).le)
                    (Finset.mem_univ a)
              _ = 1 := xm.sum_step_eq_one
          have hC1 : Cn a b ≤ 1 := by
            calc Cn a b ≤ ∑ b', Cn a b' :=
                  Finset.single_le_sum (f := Cn a) (fun _ _ ↦ hCn0 a _) (Finset.mem_univ b)
              _ = xm.step a := hCn_row a
              _ ≤ ∑ a', xm.step a' :=
                  Finset.single_le_sum (f := xm.step) (fun _ _ ↦ (xm.step_pos _).le)
                    (Finset.mem_univ a)
              _ = 1 := xm.sum_step_eq_one
          have hd_lt : dist (Bn a b) (Cn a b) < η := by
            rw [Real.dist_eq, abs_sub_comm]
            exact (hCB_diff a b).trans_lt (by simpa [N, n'] using Set.mem_Iio.mp hη_n)
          exact (Real.dist_eq _ _ ▸ hη_uc (Bn a b) ⟨hBn0 a b, hB1⟩ (Cn a b) ⟨hCn0 a b, hC1⟩
            hd_lt).le
      have habs_sum : |∑ a : Fin m, ∑ b : Fin m,
          (Bn a b * Real.log (Bn a b) - Cn a b * Real.log (Cn a b))| ≤ ε / 2 := by
        calc _ ≤ ∑ a : Fin m, ∑ b : Fin m,
              |Bn a b * Real.log (Bn a b) - Cn a b * Real.log (Cn a b)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _ : Fin m, ∑ _ : Fin m, (ε / (2 * (m ^ 2 : ℝ))) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hterm_lt a b
          _ = ε / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
            field_simp [hm_ne]
      linarith [(abs_le.mp habs_sum).1]
    let _ : DecidablePred (· ∈ U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I) :=
      Classical.decPred _
    let SA := Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦
      permHeightFun σ ∈ U ∩ restrictedHeightSet x.toUnitGrid y.toUnitGrid I
    have hSc_SA : Sc ⊆ SA := fun σ hσ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSc_sub σ hσ⟩
    have hSA_ne : SA.Nonempty := (Finset.card_pos.mp hSc_pos).mono hSc_SA
    rw [ldpLogAvg_eq_coe_of_nonempty 0 N _ hSA_ne, EReal.coe_le_coe_iff]
    have hSA_ge : (Sc.card : ℝ) / (N.factorial : ℝ) ≤
        (1 / (N.factorial : ℝ)) * ∑ σ ∈ SA, mallowsWeight (mallowsParam 0 N) σ := by
      have hw1 : ∀ σ ∈ SA, mallowsWeight (mallowsParam 0 N) σ = 1 := fun σ _ ↦ by
        simp [mallowsWeight_def]
      rw [Finset.sum_congr rfl hw1, Finset.sum_const, nsmul_eq_mul, mul_one, one_div,
        inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hSc_SA))
        (Nat.cast_nonneg _)
    have hSc_lb' : Real.exp ((N : ℝ) * (E₀ - ε / 2)) /
        (((N + 1 : ℝ) * Real.exp 1) ^ (m ^ 2 + 1)) ≤
        (1 / (N.factorial : ℝ)) * ∑ σ ∈ SA, mallowsWeight (mallowsParam 0 N) σ := by
      refine le_trans ?_ (hSc_lb.trans hSA_ge)
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [henergy_Cn_lb, hN_pos]
    have hlog_lb := Real.log_le_log (by positivity) hSc_lb'
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog_lb
    have hdiv_lb := mul_le_mul_of_nonneg_left hlog_lb (one_div_nonneg.mpr hN_pos.le)
    have hN1_le : (N + 1 : ℝ) ≤ 2 * (N : ℝ) := by
      linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN_pos_nat]
    have hlog_ratio : Real.log (N + 1 : ℝ) / (N : ℝ) ≤
        2 * (Real.log (N + 1 : ℝ) / (N + 1 : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hN_pos (by positivity)]
      have hlog_nn : 0 ≤ Real.log (N + 1 : ℝ) := Real.log_nonneg (by linarith)
      nlinarith
    have hcalc : (E₀ - ε / 2) -
        (((m ^ 2 + 1 : ℕ) : ℝ) * 2 * (Real.log (N + 1 : ℝ) / (N + 1 : ℝ)) +
          ((m ^ 2 + 1 : ℕ) : ℝ) / (N : ℝ)) ≤
        (1 / (N : ℝ)) * ((N : ℝ) * (E₀ - ε / 2) -
          ((m ^ 2 + 1 : ℕ) : ℝ) * (Real.log (N + 1 : ℝ) + 1)) := by
      have heq : (1 / (N : ℝ)) * ((N : ℝ) * (E₀ - ε / 2) -
          ((m ^ 2 + 1 : ℕ) : ℝ) * (Real.log (N + 1 : ℝ) + 1)) =
          (E₀ - ε / 2) -
            (((m ^ 2 + 1 : ℕ) : ℝ) * (Real.log (N + 1 : ℝ) / (N : ℝ)) +
              ((m ^ 2 + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        field_simp [hN_pos.ne']
      rw [heq]; linarith [mul_le_mul_of_nonneg_left hlog_ratio (Nat.cast_nonneg (m ^ 2 + 1))]
    have herr_lt : (((m ^ 2 + 1 : ℕ) : ℝ) * 2 * (Real.log (N + 1 : ℝ) / (N + 1 : ℝ)) +
        ((m ^ 2 + 1 : ℕ) : ℝ) / (N : ℝ)) < ε / 2 := by
      simpa [N, n'] using Set.mem_Iio.mp herr
    linarith
  exact le_liminf_of_le (by isBoundedDefault) hev

end Papers.arxiv_2408_14446
end
