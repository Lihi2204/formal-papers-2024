module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angus Gaudry, Vicky Mak-Hau, "A Rapid
   Algorithm for Beam Illumination Patterns and Hopping Time Plan", arXiv:2408.09068,
   https://arxiv.org/abs/2408.09068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2408_09068.Instance1
public import Papers.arxiv_2408_09068.Instance2

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancy Counterexamples for Beam Hopping Time Plans

Compiling Lean 4 counterexamples and discrepancy witnesses on genuine carriers under standard Lean
axioms for the statement discrepancies documented in `README.md#formalization-notes` for
Gaudry and Mak-Hau (`arXiv:2408.09068v1`, `ijcai22.tex`).

## Main declarations

- **Proposition 1 weight set (`paperWeightSet` vs `sharpWeightSet`)**:
  `Papers.arxiv_2408_09068.ins1_paperWeightSet_subset_Icc_ten`,
  `Papers.arxiv_2408_09068.ins1_paperWeightSet_lp_ge`,
  `Papers.arxiv_2408_09068.ins1_paperWeightSet_one_not_mem`,
  `Papers.arxiv_2408_09068.ins1_paperWeightSet_lp_opt_eq`.
- **Formulation 3 continuous-variable integrality remark**:
  `Papers.arxiv_2408_09068.nonIntegralThreeDemands`,
  `Papers.arxiv_2408_09068.nonIntegralThreeDemands_def`,
  `Papers.arxiv_2408_09068.nonIntegralThreeDemands_apply`,
  `Papers.arxiv_2408_09068.nonIntegralThree_min_patterns`,
  `Papers.arxiv_2408_09068.nonIntegralThree_halfInt_optimal`,
  `Papers.arxiv_2408_09068.nonIntegralThree_integral_optimal`.
- **Section 4 three-BIP decomposition graph hypothesis and `j = 1..K` indexing**:
  `Papers.arxiv_2408_09068.completeFour_not_colorable_three`,
  `Papers.arxiv_2408_09068.completeFour_no_three_pattern_form3`,
  `Papers.arxiv_2408_09068.completeFour_no_three_pattern_form3_card`,
  `Papers.arxiv_2408_09068.ins1_dp2_one_to_five_ne`.
- **Section 5 reported maximum demand on `INS1`**:
  `Papers.arxiv_2408_09068.ins1_maxDemand_discrepancy`.
- **Section 5 DP2 versus optimal pattern count on `INS2`**:
  `Papers.arxiv_2408_09068.ins2_dp2_strictly_above_opt`.

## Source correspondence

Anchored to `ijcai22.tex`:

- Section 3.1 (`\label{Model2}`, lines 309, 379–408): `ins1_paperWeightSet_subset_Icc_ten`,
  `ins1_paperWeightSet_lp_ge`, `ins1_paperWeightSet_one_not_mem`,
  `ins1_paperWeightSet_lp_opt_eq`.
- Section 3.2 (`\label{Model3}`, line 466): `nonIntegralThreeDemands`,
  `nonIntegralThreeDemands_def`, `nonIntegralThreeDemands_apply`,
  `nonIntegralThree_min_patterns`, `nonIntegralThree_halfInt_optimal`,
  `nonIntegralThree_integral_optimal`.
- Section 4 (`\label{Sec:DP2}`, line 535): `completeFour_not_colorable_three`,
  `completeFour_no_three_pattern_form3`, `completeFour_no_three_pattern_form3_card`,
  `ins1_dp2_one_to_five_ne`.
- Section 5 (`\label{Sec:results}`, lines 557, 652) and Appendix A (lines 678–681):
  `ins1_maxDemand_discrepancy`.
- Section 5 (`\label{Sec:results}`, Table 1 line 577 vs line 652):
  `ins2_dp2_strictly_above_opt`.

## Formalization Notes

All declarations in this module formalize counterexamples or discrepancy witnesses on canonical
carriers for the five items cataloged in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_09068

/-! ### 1. Proposition 1 under the Section 3.1 weight set `paperWeightSet` (lines 309, 379–408) -/

section Prop1WeightSetCounterexample

/-- For every super-frame count `W`, the distinct-demand-capped candidate weight set
`paperWeightSet W (distinctDemandCount ins1Demands)` is contained in `{1, ..., 10}`, whereas the
maximum beam demand of `ins1Demands` equals `56`. -/
theorem ins1_paperWeightSet_subset_Icc_ten (W : ℕ) :
    paperWeightSet W (distinctDemandCount ins1Demands) ⊆ Finset.Icc 1 10 := by
  intro h hh
  rw [ins1_distinctDemandCount, mem_paperWeightSet_iff] at hh
  exact Finset.mem_Icc.mpr ⟨hh.1, hh.2.trans (Nat.min_le_right W 10)⟩

/-- Over `paperWeightSet W (distinctDemandCount ins1Demands)`, every LP-feasible solution to the
linearized fixed-length super-frame problem on `ins1Graph` and `ins1Demands` has objective value
at least `56 / 10`. -/
theorem ins1_paperWeightSet_lp_ge {P : Type*} [Fintype P] (W : ℕ)
    {z : P → ℕ → ℝ} {y : P → ℕ → Fin 10 → ℝ}
    (h : IsForm2LPFeasible ins1Graph (paperWeightSet W (distinctDemandCount ins1Demands))
      (fun b ↦ (ins1Demands b : ℝ)) z y) :
    (56 : ℝ) / 10 ≤
      fixedSFObj (paperWeightSet W (distinctDemandCount ins1Demands)) z := by
  have h1 : (ins1Demands 1 : ℝ) = (56 : ℝ) := by
    rw [ins1Demands_apply]
    norm_num
  rw [isForm2LPFeasible_iff, isForm1Core_iff] at h
  rcases h with ⟨_, hyIcc, ⟨hyz, _, _⟩, hdem⟩
  let H := paperWeightSet W (distinctDemandCount ins1Demands)
  have hle : (56 : ℝ) ≤ (10 : ℝ) * fixedSFObj H z := by
    calc
      (56 : ℝ) = (ins1Demands 1 : ℝ) := h1.symm
      _ = ∑ p : P, ∑ h' ∈ H, (h' : ℝ) * y p h' 1 := (hdem 1).symm
      _ ≤ ∑ p : P, ∑ h' ∈ H, (10 : ℝ) * z p h' := by
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun h' hh' ↦ ?_
        have hh10 : (h' : ℝ) ≤ (10 : ℝ) :=
          Nat.cast_le.mpr (Finset.mem_Icc.mp (ins1_paperWeightSet_subset_Icc_ten W hh')).2
        have hy0 : 0 ≤ y p h' 1 := (hyIcc p h' 1 hh').1
        calc
          (h' : ℝ) * y p h' 1 ≤ (10 : ℝ) * y p h' 1 := mul_le_mul_of_nonneg_right hh10 hy0
          _ ≤ (10 : ℝ) * z p h' :=
            mul_le_mul_of_nonneg_left (hyz p h' 1 hh') (by norm_num)
      _ = (10 : ℝ) * fixedSFObj H z := by
        rw [fixedSFObj_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
  linarith

/-- For every finite pattern index set `P` and every super-frame count `W`, `1` does not belong to
the LP objective value set
`form2LPValues P ins1Graph (paperWeightSet W (distinctDemandCount ins1Demands))`
`(fun b ↦ (ins1Demands b : ℝ))`. -/
theorem ins1_paperWeightSet_one_not_mem {P : Type*} [Fintype P] (W : ℕ) :
    (1 : ℝ) ∉ form2LPValues P ins1Graph (paperWeightSet W (distinctDemandCount ins1Demands))
      (fun b ↦ (ins1Demands b : ℝ)) := by
  intro hv
  rw [mem_form2LPValues_iff] at hv
  rcases hv with ⟨z, y, hfeas, hobj⟩
  have hge := ins1_paperWeightSet_lp_ge W hfeas
  linarith

/-- On `ins1Graph` and `ins1Demands` with cycle budget `W = 56` and `12` candidate patterns
(`Fin 12`), the LP relaxation over `paperWeightSet 56 (distinctDemandCount ins1Demands)` is
feasible and attains minimum and infimum equal to `56 / 10 ≠ 1`. -/
theorem ins1_paperWeightSet_lp_opt_eq :
    IsLeast (form2LPValues (Fin 12) ins1Graph
      (paperWeightSet 56 (distinctDemandCount ins1Demands))
      (fun b ↦ (ins1Demands b : ℝ))) ((56 : ℝ) / 10) ∧
    sInf (form2LPValues (Fin 12) ins1Graph
      (paperWeightSet 56 (distinctDemandCount ins1Demands))
      (fun b ↦ (ins1Demands b : ℝ))) = (56 : ℝ) / 10 ∧
    sInf (form2LPValues (Fin 12) ins1Graph
      (paperWeightSet 56 (distinctDemandCount ins1Demands))
      (fun b ↦ (ins1Demands b : ℝ))) ≠ 1 := by
  classical
  let H := paperWeightSet 56 (distinctDemandCount ins1Demands)
  have hH_eq : H = Finset.Icc 1 10 := by
    dsimp [H]
    rw [ins1_distinctDemandCount, paperWeightSet_def]
    simp
  have h10_mem : 10 ∈ H := by
    rw [hH_eq]
    exact Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩
  let y : Fin 12 → ℕ → Fin 10 → ℝ :=
    fun _ h' b ↦ if h' = 10 then (ins1Demands b : ℝ) / 120 else 0
  let z : Fin 12 → ℕ → ℝ :=
    fun _ h' ↦ if h' = 10 then (56 : ℝ) / 120 else 0
  have hD_le_56 : ∀ b : Fin 10, (ins1Demands b : ℝ) ≤ 56 := fun b ↦ by
    have hle : ins1Demands b ≤ dp2MaxDemand ins1Demands := le_dp2MaxDemand ins1Demands b
    rw [ins1_dp2MaxDemand] at hle
    exact_mod_cast hle
  have hfeas : IsForm2LPFeasible ins1Graph H (fun b ↦ (ins1Demands b : ℝ)) z y := by
    rw [isForm2LPFeasible_iff, isForm1Core_iff]
    refine ⟨fun _ h' _ ↦ ?_, fun _ h' b _ ↦ ?_, ⟨fun _ h' b _ ↦ ?_, fun _ ↦ ?_,
      fun _ h' b b' _ _ ↦ ?_⟩, fun b ↦ ?_⟩
    · dsimp [z]
      split_ifs <;> norm_num
    · dsimp [y]
      split_ifs
      · refine ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num), ?_⟩
        linarith [hD_le_56 b]
      · norm_num
    · dsimp [z, y]
      split_ifs
      · exact div_le_div_of_nonneg_right (hD_le_56 b) (by norm_num)
      · exact le_rfl
    · dsimp [z]
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd h10_mem hnot]
      norm_num
    · dsimp [y]
      split_ifs
      · linarith [hD_le_56 b, hD_le_56 b']
      · norm_num
    · have hp : ∀ p : Fin 12, ∑ h' ∈ H, (h' : ℝ) * y p h' b = (ins1Demands b : ℝ) / 12 :=
        fun p ↦ by
          rw [Finset.sum_eq_single 10 (fun h' _ hne ↦ by dsimp [y]; simp [hne])
            (fun hnot ↦ absurd h10_mem hnot)]
          dsimp [y]
          ring
      simp_rw [hp, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
  have hobj : fixedSFObj H z = (56 : ℝ) / 10 := by
    rw [fixedSFObj_def]
    have hp : ∀ p : Fin 12, ∑ h' ∈ H, z p h' = (56 : ℝ) / 120 := fun p ↦ by
      dsimp [z]
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd h10_mem hnot]
    simp_rw [hp, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num
  have hleast : IsLeast (form2LPValues (Fin 12) ins1Graph H (fun b ↦ (ins1Demands b : ℝ)))
      ((56 : ℝ) / 10) := by
    refine ⟨(mem_form2LPValues_iff _ _ _ _ _).mpr ⟨z, y, hfeas, hobj.symm⟩, ?_⟩
    rintro v hv
    rw [mem_form2LPValues_iff] at hv
    rcases hv with ⟨z', y', hfeas', rfl⟩
    exact ins1_paperWeightSet_lp_ge 56 hfeas'
  exact ⟨hleast, hleast.csInf_eq, by rw [hleast.csInf_eq]; norm_num⟩

end Prop1WeightSetCounterexample

/-! ### 2. Formulation 3 natural-integrality counterexample (Section 3.2, line 466) -/

section Form3NonIntegralOptimal

/-- Three-beam integer demand profile `[2, 3, 4]` admitting both integral and strictly
half-integral optimal flexible-length super-frame schedules. -/
def nonIntegralThreeDemands (b : Fin 3) : ℕ :=
  match b.1 with
  | 0 => 2 | 1 => 3 | _ => 4

/-- Definitional expansion of `nonIntegralThreeDemands` as a function on `Fin 3`. -/
lemma nonIntegralThreeDemands_def :
    nonIntegralThreeDemands = fun b : Fin 3 ↦
      match b.1 with
      | 0 => 2 | 1 => 3 | _ => 4 := by rfl

/-- Pointwise evaluation of `nonIntegralThreeDemands`. -/
@[simp, grind =]
lemma nonIntegralThreeDemands_apply (b : Fin 3) :
    nonIntegralThreeDemands b =
      match b.1 with
      | 0 => 2 | 1 => 3 | _ => 4 := by rfl

private lemma form3_active_card_eq {P B : Type*} [Fintype P]
    {G : SimpleGraph B} {D : B → ℝ} {M : ℝ}
    {z : P → ℝ} {y : P → B → ℝ} {T : P → ℝ} {x : P → B → ℝ}
    (h : IsForm3UnboundedCardFeasible G D M z y T x) :
    flexSFObj z = ((Finset.univ.filter (fun p : P ↦ z p = 1)).card : ℝ) := by
  classical
  rw [flexSFObj_def]
  have hzbin : ∀ p, Optimization.IsBinary (z p) :=
    ((isForm3UnboundedCardFeasible_iff G D M z y T x).mp h).1
  have hcongr : ∑ p : P, z p =
      ∑ p : P, if p ∈ Finset.univ.filter (fun p : P ↦ z p = 1) then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases (Optimization.isBinary_iff (z p)).mp (hzbin p) with hz0 | hz1
    · rw [hz0, ite_eq_right_iff.mpr fun hm ↦ by simp [hz0] at hm]
    · have hmem : p ∈ Finset.univ.filter (fun q : P ↦ z q = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ p, hz1⟩
      rw [hz1, ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot]
  rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Every unbounded-cardinality feasible solution to the flexible-length super-frame MILP
(`IsForm3UnboundedCardFeasible`) for `nonIntegralThreeDemands` over any finite pattern index set
`P` satisfies `3 ≤ flexSFObj z`. -/
theorem nonIntegralThree_min_patterns {P : Type*} [Fintype P]
    {z : P → ℝ} {y : P → Fin 3 → ℝ} {T : P → ℝ} {x : P → Fin 3 → ℝ}
    (h : IsForm3UnboundedCardFeasible (⊥ : SimpleGraph (Fin 3))
      (fun b ↦ (nonIntegralThreeDemands b : ℝ)) 4 z y T x) :
    3 ≤ flexSFObj z := by
  classical
  obtain ⟨hzbin, hybin, hT_nonneg, _, hcore⟩ :=
    (isForm3UnboundedCardFeasible_iff _ _ _ _ _ _ _).mp h
  obtain ⟨_, _, hdem_all, _⟩ := (isForm3Core_iff _ _ _ _ _ _ _).mp hcore
  let A : Finset P := Finset.univ.filter (fun p : P ↦ z p = 1)
  have hobj : flexSFObj z = (A.card : ℝ) := form3_active_card_eq h
  rw [hobj]
  by_contra hlt
  push Not at hlt
  have hcard : A.card ≤ 2 := by
    have hltNat : A.card < 3 := by exact_mod_cast hlt
    omega
  have hx_mem : ∀ p b, x p b = 0 ∨ x p b = T p := fun p b ↦ by
    rcases (Optimization.isBinary_iff (y p b)).mp (hybin p b) with hy0 | hy1
    · exact Or.inl (h.eq_zero_of_eq_zero hy0)
    · exact Or.inr (h.eq_dwell_of_eq_one hy1)
  have hsumA : ∀ b : Fin 3, ∑ p ∈ A, x p b = (nonIntegralThreeDemands b : ℝ) := fun b ↦ by
    rw [← hdem_all b]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hpA ↦ ?_
    have hz1 : z p ≠ 1 := fun h1 ↦ hpA (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h1⟩)
    have hz0 : z p = 0 := (hzbin p).eq_zero_of_ne_one hz1
    exact h.eq_zero_of_eq_zero (h.eq_zero_of_z_eq_zero hz0 b)
  have hcases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
    have hs0 := hsumA 0
    rw [hA0, Finset.sum_empty, nonIntegralThreeDemands_apply] at hs0
    norm_num at hs0
  · obtain ⟨p₀, hA1⟩ := Finset.card_eq_one.mp h1
    have hval : ∀ b : Fin 3,
        (nonIntegralThreeDemands b : ℝ) = 0 ∨
          (nonIntegralThreeDemands b : ℝ) = T p₀ := fun b ↦ by
      have hs := hsumA b
      rw [hA1, Finset.sum_singleton] at hs
      rw [← hs]
      exact hx_mem p₀ b
    have hpos : ∀ b : Fin 3, (nonIntegralThreeDemands b : ℝ) ≠ 0 := fun b ↦ by
      fin_cases b <;> norm_num [nonIntegralThreeDemands_apply]
    have h0eq : (nonIntegralThreeDemands 0 : ℝ) = T p₀ := (hval 0).resolve_left (hpos 0)
    have h1eq : (nonIntegralThreeDemands 1 : ℝ) = T p₀ := (hval 1).resolve_left (hpos 1)
    simp only [nonIntegralThreeDemands_apply] at h0eq h1eq
    norm_num at h0eq h1eq
    linarith
  · obtain ⟨p₀, p₁, hne, hA2⟩ := Finset.card_eq_two.mp h2
    have hval : ∀ b : Fin 3,
        (nonIntegralThreeDemands b : ℝ) = T p₀ ∨
          (nonIntegralThreeDemands b : ℝ) = T p₁ ∨
          (nonIntegralThreeDemands b : ℝ) = T p₀ + T p₁ := fun b ↦ by
      have hs := hsumA b
      rw [hA2, Finset.sum_pair hne] at hs
      have hpos : (0 : ℝ) < (nonIntegralThreeDemands b : ℝ) := by
        fin_cases b <;> simp [nonIntegralThreeDemands_apply]
      rcases hx_mem p₀ b with hx0 | hx0 <;> rcases hx_mem p₁ b with hx1 | hx1
      · linarith
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr (by linarith))
    have h0nonneg : 0 ≤ T p₀ := hT_nonneg p₀
    have h1nonneg : 0 ≤ T p₁ := hT_nonneg p₁
    rcases hval 0 with c0 | c0 | c0 <;> rcases hval 1 with c1 | c1 | c1 <;>
      rcases hval 2 with c2 | c2 | c2
    all_goals
      simp only [nonIntegralThreeDemands_apply] at c0 c1 c2
      norm_num at c0 c1 c2
      linarith

/-- On `nonIntegralThreeDemands` over the empty interference graph `⊥` with Big-M bound `4` and
simultaneous-beam limit `Nmax = 2`, the half-integral dwell-time schedule `[1 / 2, 3 / 2, 5 / 2]`
is feasible (`IsForm3Feasible`), achieves the minimum objective `flexSFObj z = 3`, and has
non-integral dwell times `T p` and active beam allocations `x p b`. -/
theorem nonIntegralThree_halfInt_optimal :
    ∃ (z : Fin 3 → ℝ) (y : Fin 3 → Fin 3 → ℝ) (T : Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ),
      IsForm3Feasible (⊥ : SimpleGraph (Fin 3))
        (fun b ↦ (nonIntegralThreeDemands b : ℝ)) 4 2 z y T x ∧
      flexSFObj z = 3 ∧
      (∀ p : Fin 3, ∀ k : ℤ, T p ≠ (k : ℝ)) ∧
      (∀ p b : Fin 3, y p b = 1 → ∀ k : ℤ, x p b ≠ (k : ℝ)) := by
  let z : Fin 3 → ℝ := fun _ ↦ 1
  let y : Fin 3 → Fin 3 → ℝ := fun p b ↦ if p.1 + b.1 ≠ 2 then 1 else 0
  let T : Fin 3 → ℝ := fun p ↦
    match p.1 with
    | 0 => 1 / 2 | 1 => 3 / 2 | _ => 5 / 2
  let x : Fin 3 → Fin 3 → ℝ := fun p b ↦ T p * y p b
  have hT_nonneg : ∀ p : Fin 3, 0 ≤ T p := fun p ↦ by fin_cases p <;> norm_num [T]
  have hy_bin : ∀ p b : Fin 3, Optimization.IsBinary (y p b) := fun p b ↦ by
    dsimp [y]; exact Optimization.isBinary_ite _
  have hT_nonint : ∀ p : Fin 3, ∀ k : ℤ, T p ≠ (k : ℝ) := fun p k hk ↦ by
    fin_cases p
    · have h2 : (1 : ℝ) = 2 * (k : ℝ) := by simp [T] at hk; linarith
      have h2z : (1 : ℤ) = 2 * k := by exact_mod_cast h2
      omega
    · have h2 : (3 : ℝ) = 2 * (k : ℝ) := by simp [T] at hk; linarith
      have h2z : (3 : ℤ) = 2 * k := by exact_mod_cast h2
      omega
    · have h2 : (5 : ℝ) = 2 * (k : ℝ) := by simp [T] at hk; linarith
      have h2z : (5 : ℤ) = 2 * k := by exact_mod_cast h2
      omega
  refine ⟨z, y, T, x, ?_, ?_, hT_nonint, fun p b hy1 k ↦ ?_⟩
  · rw [isForm3Feasible_iff, isForm3UnboundedCardFeasible_iff, isForm3Core_iff]
    refine ⟨⟨fun _ ↦ Optimization.isBinary_one, hy_bin, hT_nonneg,
      fun p b ↦ mul_nonneg (hT_nonneg p) (hy_bin p b).nonneg,
      ⟨fun p b ↦ (hy_bin p b).le_one, fun p b ↦ ?_, fun b ↦ ?_, fun p b ↦ ?_,
        fun p b ↦ ?_, fun p b b' hadj ↦ False.elim ((SimpleGraph.bot_adj b b').mp hadj)⟩⟩,
      fun p ↦ ?_⟩
    · fin_cases p <;> fin_cases b <;> norm_num [x, y, T, nonIntegralThreeDemands_apply]
    · fin_cases b <;> simp [Fin.sum_univ_three, x, y, T, nonIntegralThreeDemands_apply] <;>
        norm_num
    · fin_cases p <;> fin_cases b <;> norm_num [x, y, T]
    · fin_cases p <;> fin_cases b <;> norm_num [x, y, T]
    · fin_cases p <;> simp [Fin.sum_univ_three, y] <;> norm_num
  · rw [flexSFObj_def]; simp [z]
  · have hx_eq : x p b = T p := by dsimp [x]; rw [hy1, mul_one]
    exact hx_eq ▸ hT_nonint p k

/-- On `nonIntegralThreeDemands` over the empty interference graph `⊥` with Big-M bound `4` and
simultaneous-beam limit `Nmax = 2`, there also exists an integral feasible 3-pattern schedule
(`T = [2, 3, 4]`) achieving the minimum objective `flexSFObj z = 3`. -/
theorem nonIntegralThree_integral_optimal :
    ∃ (z : Fin 3 → ℝ) (y : Fin 3 → Fin 3 → ℝ) (T : Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ),
      IsForm3Feasible (⊥ : SimpleGraph (Fin 3))
        (fun b ↦ (nonIntegralThreeDemands b : ℝ)) 4 2 z y T x ∧
      flexSFObj z = 3 := by
  let z : Fin 3 → ℝ := fun _ ↦ 1
  let y : Fin 3 → Fin 3 → ℝ := fun p b ↦ if p = b then 1 else 0
  let T : Fin 3 → ℝ := fun p ↦ (nonIntegralThreeDemands p : ℝ)
  let x : Fin 3 → Fin 3 → ℝ := fun p b ↦ T p * y p b
  refine ⟨z, y, T, x, ?_, ?_⟩
  · rw [isForm3Feasible_iff, isForm3UnboundedCardFeasible_iff, isForm3Core_iff]
    refine ⟨⟨fun _ ↦ Optimization.isBinary_one, fun p b ↦ Optimization.isBinary_ite _,
      fun p ↦ Nat.cast_nonneg _, fun p b ↦ mul_nonneg (Nat.cast_nonneg _)
        (Optimization.isBinary_ite _).nonneg,
      ⟨fun p b ↦ (Optimization.isBinary_ite _).le_one, fun p b ↦ ?_, fun b ↦ ?_,
        fun p b ↦ ?_, fun p b ↦ ?_,
        fun p b b' hadj ↦ False.elim ((SimpleGraph.bot_adj b b').mp hadj)⟩⟩,
      fun p ↦ ?_⟩
    · fin_cases p <;> fin_cases b <;> norm_num [x, y, T, nonIntegralThreeDemands_apply]
    · fin_cases b <;> simp [x, y, T, nonIntegralThreeDemands_apply]
    · fin_cases p <;> fin_cases b <;> norm_num [x, y, T, nonIntegralThreeDemands_apply]
    · fin_cases p <;> fin_cases b <;> norm_num [x, y, T, nonIntegralThreeDemands_apply]
    · fin_cases p <;> simp [y]
  · rw [flexSFObj_def]
    simp [z]

end Form3NonIntegralOptimal

/-! ### 3. Section 4 three-BIP decomposition and `j = 1..K` counterexamples (line 535) -/

section DP2Counterexamples

/-- The complete graph `⊤` on `Fin 4` is not 3-colorable, witnessing that decomposing arbitrary
beam layers into at most three independent sets requires a 3-colorability hypothesis on the
interference graph. -/
theorem completeFour_not_colorable_three : ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 := by
  rintro ⟨C⟩
  have hinj : Function.Injective C := fun u v huv ↦ by
    by_contra hne
    exact C.valid ((SimpleGraph.top_adj u v).mpr hne) huv
  have hle : Fintype.card (Fin 4) ≤ Fintype.card (Fin 3) := Fintype.card_le_of_injective C hinj
  simp at hle

/-- Over the complete interference graph `⊤ : SimpleGraph (Fin 4)` with unit beam demands, no
3-pattern unbounded-cardinality feasible solution (`IsForm3UnboundedCardFeasible`) exists for the
flexible-length super-frame MILP. -/
theorem completeFour_no_three_pattern_form3 :
    ∀ (z : Fin 3 → ℝ) (y : Fin 3 → Fin 4 → ℝ) (T : Fin 3 → ℝ) (x : Fin 3 → Fin 4 → ℝ),
      ¬ IsForm3UnboundedCardFeasible (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ (1 : ℝ)) 1 z y T x := by
  intro z y T x h
  rw [isForm3UnboundedCardFeasible_iff, isForm3Core_iff] at h
  rcases h with ⟨_, hy, _, _, ⟨_, hxy, hdem, _, _, hadj⟩⟩
  have hat_most_one : ∀ p : Fin 3, ∑ b : Fin 4, y p b ≤ 1 := fun p ↦ by
    have hle : ∀ b : Fin 4, y p b = 1 → ∑ b' : Fin 4, y p b' ≤ 1 := fun b hb ↦ by
      rw [Finset.sum_eq_single b]
      · exact hb.le
      · intro b' _ hne
        have hadj_le := hadj p b b' ((SimpleGraph.top_adj b b').mpr hne.symm)
        have hb'0 : 0 ≤ y p b' := (hy p b').nonneg
        linarith
      · intro hnot
        exact absurd (Finset.mem_univ b) hnot
    by_cases hex : ∃ b : Fin 4, y p b = 1
    · obtain ⟨b, hb⟩ := hex
      exact hle b hb
    · push Not at hex
      have hzero : ∀ b : Fin 4, y p b = 0 := fun b ↦ (hy p b).eq_zero_of_ne_one (hex b)
      simp [hzero]
  have hsum_ge_one : ∀ b : Fin 4, 1 ≤ ∑ p : Fin 3, y p b := fun b ↦ by
    have hdem_b : ∑ p : Fin 3, x p b = 1 := hdem b
    have hxy_le : ∑ p : Fin 3, x p b ≤ ∑ p : Fin 3, y p b := by
      simpa only [one_mul] using Finset.sum_le_sum fun p _ ↦ hxy p b
    linarith
  have h1 : (4 : ℝ) ≤ ∑ b : Fin 4, ∑ p : Fin 3, y p b := by
    have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hsum_ge_one b
    simpa using hsum
  have h2 : ∑ p : Fin 3, ∑ b : Fin 4, y p b ≤ (3 : ℝ) := by
    have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hat_most_one p
    simpa using hsum
  rw [Finset.sum_comm] at h1
  linarith

/-- Over the complete interference graph `⊤ : SimpleGraph (Fin 4)` with unit beam demands and
simultaneous-beam bound `Nmax = 4`, no 3-pattern feasible solution (`IsForm3Feasible`) exists for
the flexible-length super-frame MILP. -/
theorem completeFour_no_three_pattern_form3_card :
    ∀ (z : Fin 3 → ℝ) (y : Fin 3 → Fin 4 → ℝ) (T : Fin 3 → ℝ) (x : Fin 3 → Fin 4 → ℝ),
      ¬ IsForm3Feasible (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ (1 : ℝ)) 1 4 z y T x :=
  fun z y T x h ↦ completeFour_no_three_pattern_form3 z y T x h.isForm3UnboundedCardFeasible

/-- Summing `dp2Weight j * dp2Pattern ins1Demands j 4` across only the positive bit indices
`j ∈ {1, ..., 5}` omits the unit-weight `j = 0` bit layer and evaluates to
`14 ≠ 15 = ins1Demands 4`. -/
theorem ins1_dp2_one_to_five_ne :
    ∑ j ∈ Finset.Icc 1 5, dp2Weight j * dp2Pattern ins1Demands j 4 = 14 ∧
      ∑ j ∈ Finset.Icc 1 5, dp2Weight j * dp2Pattern ins1Demands j 4 ≠ ins1Demands 4 := by
  have hfull := sum_dp2Weight_mul_dp2Pattern ins1Demands 4
  rw [ins1_dp2NumBits] at hfull
  have hsplit : ∑ j ∈ Finset.range 6, dp2Weight j * dp2Pattern ins1Demands j 4 =
      dp2Weight 0 * dp2Pattern ins1Demands 0 4 +
        ∑ j ∈ Finset.Icc 1 5, dp2Weight j * dp2Pattern ins1Demands j 4 := by
    have hrange : Finset.range 6 = insert 0 (Finset.Icc 1 5) := by decide
    rw [hrange, Finset.sum_insert (by decide)]
  have h4 : ins1Demands 4 = 15 := by
    rw [ins1Demands_apply]
    rfl
  have h0 : dp2Weight 0 * dp2Pattern ins1Demands 0 4 = 1 := by
    rw [dp2Weight_def, dp2Pattern_eq_testBit ins1Demands (by rw [ins1_dp2NumBits]; decide) 4, h4]
    decide
  omega

end DP2Counterexamples

/-! ### 4. Section 5 reported maximum demand discrepancy on `INS1` (lines 557, 652 vs 678–681) -/

section Ins1MaxDemandDiscrepancy

/-- The maximum demand of `ins1Demands` equals `56` (attained at index `1`) rather than `39`,
while `Nat.log 2 39 = Nat.log 2 56` so the binary-logarithmic layer count is unchanged. -/
theorem ins1_maxDemand_discrepancy :
    dp2MaxDemand ins1Demands = 56 ∧
      dp2MaxDemand ins1Demands ≠ 39 ∧
      ins1Demands 1 = 56 ∧
      Nat.log 2 39 = Nat.log 2 56 :=
  ⟨ins1_dp2MaxDemand, by rw [ins1_dp2MaxDemand]; decide,
    by rw [ins1Demands_apply]; rfl, by decide⟩

end Ins1MaxDemandDiscrepancy

/-! ### 5. Section 5 DP2 versus optimal pattern count on `INS2` (Table 1 line 577 vs line 652) -/

section Ins2DP2Suboptimality

/-- On `ins2Demands` over the empty interference graph `⊥`, both the linearized fixed-length
super-frame BILP (`IsForm2Feasible`) and the flexible-length super-frame MILP
(`IsForm3UnboundedCardFeasible`) admit 6-pattern feasible schedules, strictly below the `8`
active binary layers in `dp2ActiveBits ins2Demands`. -/
theorem ins2_dp2_strictly_above_opt :
    (∃ (z₂ : Fin 6 → ℕ → ℝ) (y₂ : Fin 6 → ℕ → Fin 15 → ℝ),
      IsForm2Feasible (⊥ : SimpleGraph (Fin 15)) (sharpWeightSet 156)
        (fun b ↦ (ins2Demands b : ℝ)) z₂ y₂ ∧
      fixedSFObj (sharpWeightSet 156) z₂ = 6) ∧
    (∃ (z₃ : Fin 6 → ℝ) (y₃ : Fin 6 → Fin 15 → ℝ) (T₃ : Fin 6 → ℝ) (x₃ : Fin 6 → Fin 15 → ℝ),
      IsForm3UnboundedCardFeasible (⊥ : SimpleGraph (Fin 15))
        (fun b ↦ (ins2Demands b : ℝ)) 156 z₃ y₃ T₃ x₃ ∧
      flexSFObj z₃ = 6) ∧
    (dp2ActiveBits ins2Demands).card = 8 ∧
    (6 : ℝ) < (8 : ℝ) :=
  ⟨ins2_six_pattern_form2, ins2_six_pattern_form3, ins2_dp2ActiveBits_card, by norm_num⟩

end Ins2DP2Suboptimality

end Papers.arxiv_2408_09068
