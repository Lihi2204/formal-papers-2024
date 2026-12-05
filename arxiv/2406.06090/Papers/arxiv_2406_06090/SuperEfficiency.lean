module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuh-Hwa Franklin Liu and Su-Chuan Shih,
   "Algorithms for Multi-Criteria Decision-Making and Efficiency Analysis Problems",
   arXiv:2406.06090 (v1), https://arxiv.org/abs/2406.06090v1.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2406_06090.Defs

/-!
# Super-Efficiency Virtual Gap Analysis Models (sPT and sTSc): LP Duality & Step II

LP duality theory, complementary slackness, strong duality, literal-bound unboundedness, two-step
goal-price normalization, and super-efficiency bounds for the Pure Technical Super-Efficiency
(`sPT`) and Technical-and-Scalar-Choice Super-Efficiency (`sTSc`) models of Liu and Shih (2024),
`arXiv:2406.06090v1`, Section 3.

## Main declarations

- **sPT & sTSc LP duality, slackness & strong duality**: `sptDual_zero_pi_feasible`,
  `sptPrimal_zero_feasible`, `sptVirtualGap_le_zero_of_feasible`,
  `stscVirtualGap_le_zero_of_feasible`, `spt_duality_gap_eq`, `stsc_duality_gap_eq`,
  `spt_weak_duality`, `stsc_weak_duality`, `spt_complementary_slackness_iff`,
  `stsc_complementary_slackness_iff`, `spt_primalOptimal_of_eq`, `spt_dualOptimal_of_eq`,
  `stsc_primalOptimal_of_eq`, `stsc_dualOptimal_of_eq`,
  `exists_sptPrimalOptimal_and_sptDualOptimal`, `sptVirtualGap_eq_tapObj_of_optimal`,
  `exists_stscPrimalOptimal_and_stscDualOptimal`, `stscObj_eq_tapObj_of_optimal`,
  `spt_peer_pvInput_eq_pvOutput_of_pos_pi`, `stsc_peer_avInput_eq_avOutput_of_pos_pi`,
  `literal_stscPrimal_unbounded_of_pos_obj`, `literal_sptPrimal_unbounded_of_pos_gap`.
- **Step II normalization & efficiency bounds**: `sptGoalScale`, `stscGoalScale`,
  `sptPrimalFeasible_smul`, `stscPrimalFeasible_smul`, `pvOutput_pos_of_pos_sptVirtualGap`,
  `spt_stepII_primalOptimal`, `spt_stepII_dualOptimal`, `spt_stepII_normalization`,
  `spt_stepII_normalization_of_pos_gap`, `stsc_stepII_primalOptimal`,
  `stsc_stepII_dualOptimal`, `stsc_stepII_normalization`, `spt_efficiency_ge_one`,
  `spt_stepII_efficiency_ge_one`, `stsc_efficiency_ge_one`, `stsc_efficiency_gt_one`.

## Source correspondence

`main.tex` (`arXiv:2406.06090v1`):
- `\label{sec:3.1}`, `\label{Eq:54}`–`\label{Eq:67}`, `\label{thm:6}`: `spt_duality_gap_eq`,
  `spt_weak_duality`, `spt_complementary_slackness_iff`, `spt_primalOptimal_of_eq`,
  `spt_dualOptimal_of_eq`, `sptDual_zero_pi_feasible`, `sptPrimal_zero_feasible`,
  `exists_sptPrimalOptimal_and_sptDualOptimal`, `sptVirtualGap_eq_tapObj_of_optimal`,
  `sptGoalScale`, `pvOutput_pos_of_pos_sptVirtualGap`, `spt_stepII_primalOptimal`,
  `spt_stepII_dualOptimal`, `spt_stepII_normalization`, `spt_stepII_normalization_of_pos_gap`,
  `sptVirtualGap_le_zero_of_feasible`, `spt_peer_pvInput_eq_pvOutput_of_pos_pi`,
  `spt_efficiency_ge_one`, `spt_stepII_efficiency_ge_one`, `literal_sptPrimal_unbounded_of_pos_gap`.
- `\label{sec:3.2}`, `\label{Eq:70}`–`\label{Eq:84}`, `\label{thm:7}`: `stsc_duality_gap_eq`,
  `stsc_weak_duality`, `stsc_complementary_slackness_iff`, `stsc_primalOptimal_of_eq`,
  `stsc_dualOptimal_of_eq`, `exists_stscPrimalOptimal_and_stscDualOptimal`,
  `stscObj_eq_tapObj_of_optimal`, `stscVirtualGap_le_zero_of_feasible`,
  `stsc_peer_avInput_eq_avOutput_of_pos_pi`, `literal_stscPrimal_unbounded_of_pos_obj`,
  `stscGoalScale`, `stsc_stepII_primalOptimal`, `stsc_stepII_dualOptimal`,
  `stsc_stepII_normalization`, `stsc_efficiency_ge_one`, `stsc_efficiency_gt_one`.

## Formulation notes

1. **Primal virtual-price bounds (`\label{Eq:60}`–`\label{Eq:61}`,
   `\label{Eq:77}`–`\label{Eq:78}`)**: literal `τ ≤` bounds make positive-gap instances unbounded
   above (`literal_sptPrimal_unbounded_of_pos_gap`, `literal_stscPrimal_unbounded_of_pos_obj`); LP
   duality holds under `IsSPTPrimalFeasible` and `IsSTScPrimalFeasible` (`≤ τ`).
2. **Peer virtual-gap inequalities (`\label{Eq:65}`, `\label{Eq:81}`)**: feasibility enforces `≤ 0`
   for `j ≠ o` (`sptVirtualGap_le_zero_of_feasible`, `stscVirtualGap_le_zero_of_feasible`).
3. **Step-II scaling and efficiency denominator positivity (`\label{Eq:63}`, `\label{thm:6}`,
   `\label{Eq:66}`, `\label{Eq:82}`–`\label{Eq:84}`, `\label{thm:7}`)**: while `0 < pvOutput`
   follows automatically when `0 < tapObj 1 Q P` (`pvOutput_pos_of_pos_sptVirtualGap`), a
   ray-collinear PT-efficient DMU with `tapObj 1 Q P = 0` admits `(v, u) = (0, 0)` with
   `pvOutput = 0`; in `sTSc`, sign-unrestricted `u` allows `superAvOutput < 0` even when
   `0 < stscObj`; and `1 ≤ ptEfficiency` / `1 < stscEfficiency` require `0 < pvInput` and
   `0 < superAvInput` respectively (`Papers.arxiv_2406_06090.SuperBenchmarks`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2406_06090.VirtualGapAnalysis

/-! ### 1. sPT & sTSc LP Duality, Complementary Slackness & Strong Duality -/

section ZeroAndHelpers

/-- Unconditional `sPT` dual feasibility of `(π = 0, Q = 0, P = 1)` at every DMU `o`. -/
theorem sptDual_zero_pi_feasible {I R J : Type*} [Fintype J] [DecidableEq J]
    (D : DecisionMatrix I R J) (o : J) : IsSPTDualFeasible D o 0 0 (fun _ ↦ 1) :=
  isSPTDualFeasible_iff.mpr ⟨fun i ↦ by simp [(D.input_pos i o).le], fun _ ↦ by simp, rfl,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩

/-- Unconditional `sPT` primal feasibility of `(v = 0, u = 0)` whenever `0 ≤ τ`. -/
theorem sptPrimal_zero_feasible {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
    [DecidableEq J] (D : DecisionMatrix I R J) (o : J) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsSPTPrimalFeasible D o τ 0 0 :=
  isSPTPrimalFeasible_iff.mpr ⟨fun _ _ ↦ by simp [sptVirtualGap_def, pvInput_def, pvOutput_def],
    fun _ ↦ by simpa using hτ, fun _ ↦ by simpa using hτ, fun _ ↦ le_rfl⟩

/-- Every peer DMU `j ≠ o` has nonpositive `sptVirtualGap` under `IsSPTPrimalFeasible`. -/
theorem sptVirtualGap_le_zero_of_feasible {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
    [DecidableEq J] {D : DecisionMatrix I R J} {o : J} {τ : ℝ} {v : I → ℝ} {u : R → ℝ}
    (h : IsSPTPrimalFeasible D o τ v u) {j : J} (hj : j ≠ o) : sptVirtualGap D v u j ≤ 0 :=
  h.gap_le_zero hj

/-- Every peer DMU `j ≠ o` has nonpositive `stscVirtualGap` under `IsSTScPrimalFeasible`. -/
theorem stscVirtualGap_le_zero_of_feasible {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
    [DecidableEq J] {D : DecisionMatrix I R J} {o : J} {τ : ℝ} {v : I → ℝ} {u : R → ℝ} {w : ℝ}
    (h : IsSTScPrimalFeasible D o τ v u w) {j : J} (hj : j ≠ o) : stscVirtualGap D v u w j ≤ 0 :=
  h.gap_le_zero hj

private lemma sum_ite_eq_zero_erase {J : Type*} [Fintype J] [DecidableEq J] (o : J)
    (f : J → ℝ) : (∑ j : J, if j = o then 0 else f j) = ∑ j ∈ Finset.univ.erase o, f j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o)]; simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]

private lemma four_nonneg_add_eq_zero_iff {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) : a + b + c + d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  ⟨fun h ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
    fun ⟨e1, e2, e3, e4⟩ ↦ by linarith⟩

end ZeroAndHelpers

section WeakDualityAndSlackness
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J] [DecidableEq J]

/-- Exact algebraic duality-gap decomposition for the super-efficiency `sPT` primal–dual pair. -/
theorem spt_duality_gap_eq {D : DecisionMatrix I R J} {o : J} {π : J → ℝ} {Q : I → ℝ}
    {P : R → ℝ} (hD : IsSPTDualFeasible D o π Q P) (τ : ℝ) (v : I → ℝ) (u : R → ℝ) :
    tapObj τ Q P - sptVirtualGap D v u o =
      (∑ j ∈ Finset.univ.erase o, (-sptVirtualGap D v u j) * π j) +
        (∑ i, (τ - D.input i o * v i) * Q i) + (∑ r, (τ - D.output r o * u r) * P r) +
        ∑ i, v i * (-(∑ j ∈ Finset.univ.erase o, D.input i j * π j) +
          Q i * D.input i o + D.input i o) := by
  have h1 : ∑ j ∈ Finset.univ.erase o, (-sptVirtualGap D v u j) * π j =
      (∑ i, v i * ∑ j ∈ Finset.univ.erase o, D.input i j * π j) -
        ∑ r, u r * ∑ j ∈ Finset.univ.erase o, D.output r j * π j := by
    have hgap : ∀ j, (-sptVirtualGap D v u j) * π j =
        pvInput D v j * π j - pvOutput D u j * π j := fun _ ↦ by rw [sptVirtualGap_def]; ring
    have hin_s : ∑ j ∈ Finset.univ.erase o, pvInput D v j * π j =
        ∑ i, v i * ∑ j ∈ Finset.univ.erase o, D.input i j * π j := by
      simp_rw [pvInput_def, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hout_s : ∑ j ∈ Finset.univ.erase o, pvOutput D u j * π j =
        ∑ r, u r * ∑ j ∈ Finset.univ.erase o, D.output r j * π j := by
      simp_rw [pvOutput_def, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hgap, Finset.sum_sub_distrib, hin_s, hout_s]
  have h24 : (∑ i, (τ - D.input i o * v i) * Q i) +
      (∑ i, v i * (-(∑ j ∈ Finset.univ.erase o, D.input i j * π j) +
        Q i * D.input i o + D.input i o)) =
      (∑ i, Q i * τ) - (∑ i, v i * ∑ j ∈ Finset.univ.erase o, D.input i j * π j) +
        pvInput D v o := by
    rw [pvInput_def, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : ∑ r, (τ - D.output r o * u r) * P r = (∑ r, P r * τ) - pvOutput D u o +
      ∑ r, u r * ∑ j ∈ Finset.univ.erase o, D.output r j * π j := by
    rw [pvOutput_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : P r * D.output r o =
        D.output r o - ∑ j ∈ Finset.univ.erase o, D.output r j * π j := by linarith [hD.output_eq r]
    calc (τ - D.output r o * u r) * P r = P r * τ - u r * (P r * D.output r o) := by ring
      _ = P r * τ - u r * D.output r o +
            u r * ∑ j ∈ Finset.univ.erase o, D.output r j * π j := by rw [hr]; ring
  rw [tapObj_def, sptVirtualGap_def]; linarith

/-- Exact algebraic duality-gap decomposition for the super-efficiency `sTSc` primal–dual pair. -/
theorem stsc_duality_gap_eq {D : DecisionMatrix I R J} {o : J} {κ : ℝ} {π : J → ℝ} {Q : I → ℝ}
    {P : R → ℝ} (hD : IsSTScDualFeasible D o κ π Q P) (τ : ℝ) (v : I → ℝ) (u : R → ℝ) (w : ℝ) :
    tapObj τ Q P - stscObj D o κ v u w =
      (∑ j ∈ Finset.univ.erase o, (-stscVirtualGap D v u w j) * π j) +
        (∑ i, (τ - D.input i o * v i) * Q i) + (∑ r, (τ - D.output r o * u r) * P r) +
        ∑ i, v i * (-(∑ j ∈ Finset.univ.erase o, D.input i j * π j) +
          Q i * D.input i o + D.input i o) := by
  have h1 : (∑ j ∈ Finset.univ.erase o, (-stscVirtualGap D v u w j) * π j) =
      (∑ j ∈ Finset.univ.erase o, (-sptVirtualGap D v u j) * π j) - κ * w := by
    have hsplit : ∀ j, (-stscVirtualGap D v u w j) * π j =
        (-sptVirtualGap D v u j) * π j - w * π j := fun _ ↦ by
      rw [stscVirtualGap_def, sptVirtualGap_def]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hD.sum_erase_pi_eq]; ring
  rw [stscObj_def]
  linarith [spt_duality_gap_eq hD.sptFeasible τ v u, sptVirtualGap_def (D := D) (v := v) (u := u) o]

/-- Weak LP duality for the super-efficiency `sPT` model: `sptVirtualGap D v u o ≤ tapObj τ Q P`. -/
theorem spt_weak_duality {D : DecisionMatrix I R J} {o : J} {τ : ℝ} {π : J → ℝ} {Q : I → ℝ}
    {P : R → ℝ} {v : I → ℝ} {u : R → ℝ} (hD : IsSPTDualFeasible D o π Q P)
    (hP : IsSPTPrimalFeasible D o τ v u) : sptVirtualGap D v u o ≤ tapObj τ Q P := by
  linarith [spt_duality_gap_eq hD τ v u,
    Finset.sum_nonneg fun j (hj : j ∈ Finset.univ.erase o) ↦ mul_nonneg
      (neg_nonneg.mpr (hP.gap_le_zero (Finset.mem_erase.mp hj).1)) (hD.pi_nonneg j),
    Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg (sub_nonneg.mpr (hP.input_le i)) (hD.q_nonneg i),
    Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦
      mul_nonneg (sub_nonneg.mpr (hP.output_le r)) (hD.p_nonneg r),
    Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg (hP.v_nonneg i)
        (show 0 ≤ -(∑ j ∈ Finset.univ.erase o, D.input i j * π j) + Q i * D.input i o +
          D.input i o by linarith [hD.input_le i])]

/-- Weak LP duality for the super-efficiency `sTSc` model: `stscObj D o κ v u w ≤ tapObj τ Q P`. -/
theorem stsc_weak_duality {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ} {π : J → ℝ} {Q : I → ℝ}
    {P : R → ℝ} {v : I → ℝ} {u : R → ℝ} {w : ℝ} (hD : IsSTScDualFeasible D o κ π Q P)
    (hP : IsSTScPrimalFeasible D o τ v u w) : stscObj D o κ v u w ≤ tapObj τ Q P := by
  linarith [stsc_duality_gap_eq hD τ v u w,
    Finset.sum_nonneg fun j (hj : j ∈ Finset.univ.erase o) ↦ mul_nonneg
      (neg_nonneg.mpr (hP.gap_le_zero (Finset.mem_erase.mp hj).1)) (hD.sptFeasible.pi_nonneg j),
    Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg (sub_nonneg.mpr (hP.input_le i)) (hD.sptFeasible.q_nonneg i),
    Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦
      mul_nonneg (sub_nonneg.mpr (hP.output_le r)) (hD.sptFeasible.p_nonneg r),
    Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      mul_nonneg (hP.v_nonneg i)
        (show 0 ≤ -(∑ j ∈ Finset.univ.erase o, D.input i j * π j) + Q i * D.input i o +
          D.input i o by linarith [hD.sptFeasible.input_le i])]

/-- Complementary slackness characterization of zero duality gap for the `sPT` model. -/
theorem spt_complementary_slackness_iff {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} {v : I → ℝ} {u : R → ℝ}
    (hD : IsSPTDualFeasible D o π Q P) (hP : IsSPTPrimalFeasible D o τ v u) :
    tapObj τ Q P = sptVirtualGap D v u o ↔
      (∀ j ∈ Finset.univ.erase o, sptVirtualGap D v u j * π j = 0) ∧
        (∀ i, (τ - D.input i o * v i) * Q i = 0) ∧
        (∀ r, (τ - D.output r o * u r) * P r = 0) ∧
        ∀ i, v i * (-(∑ j ∈ Finset.univ.erase o, D.input i j * π j) +
          Q i * D.input i o + D.input i o) = 0 := by
  have h1 : ∀ j ∈ Finset.univ.erase o, 0 ≤ (-sptVirtualGap D v u j) * π j := fun j hj ↦
    mul_nonneg (neg_nonneg.mpr (hP.gap_le_zero (Finset.mem_erase.mp hj).1)) (hD.pi_nonneg j)
  have h2 : ∀ i, 0 ≤ (τ - D.input i o * v i) * Q i := fun i ↦
    mul_nonneg (sub_nonneg.mpr (hP.input_le i)) (hD.q_nonneg i)
  have h3 : ∀ r, 0 ≤ (τ - D.output r o * u r) * P r := fun r ↦
    mul_nonneg (sub_nonneg.mpr (hP.output_le r)) (hD.p_nonneg r)
  have h4 : ∀ i, 0 ≤ v i * (-(∑ j ∈ Finset.univ.erase o, D.input i j * π j) +
      Q i * D.input i o + D.input i o) := fun i ↦
    mul_nonneg (hP.v_nonneg i) (by linarith [hD.input_le i])
  rw [← sub_eq_zero, spt_duality_gap_eq hD τ v u,
    four_nonneg_add_eq_zero_iff (Finset.sum_nonneg h1) (Finset.sum_nonneg fun i _ ↦ h2 i)
      (Finset.sum_nonneg fun r _ ↦ h3 r) (Finset.sum_nonneg fun i _ ↦ h4 i),
    Finset.sum_eq_zero_iff_of_nonneg h1, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ h2 i),
    Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ h3 r),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ h4 i)]
  simp only [Finset.mem_univ, forall_true_left, neg_mul, neg_eq_zero]

/-- Complementary slackness characterization of zero duality gap for the `sTSc` model. -/
theorem stsc_complementary_slackness_iff {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} {v : I → ℝ} {u : R → ℝ} {w : ℝ}
    (hD : IsSTScDualFeasible D o κ π Q P) (hP : IsSTScPrimalFeasible D o τ v u w) :
    tapObj τ Q P = stscObj D o κ v u w ↔
      (∀ j ∈ Finset.univ.erase o, stscVirtualGap D v u w j * π j = 0) ∧
        (∀ i, (τ - D.input i o * v i) * Q i = 0) ∧
        (∀ r, (τ - D.output r o * u r) * P r = 0) ∧
        ∀ i, v i * (-(∑ j ∈ Finset.univ.erase o, D.input i j * π j) +
          Q i * D.input i o + D.input i o) = 0 := by
  have h1 : ∀ j ∈ Finset.univ.erase o, 0 ≤ (-stscVirtualGap D v u w j) * π j := fun j hj ↦
    mul_nonneg (neg_nonneg.mpr (hP.gap_le_zero (Finset.mem_erase.mp hj).1))
      (hD.sptFeasible.pi_nonneg j)
  have h2 : ∀ i, 0 ≤ (τ - D.input i o * v i) * Q i := fun i ↦
    mul_nonneg (sub_nonneg.mpr (hP.input_le i)) (hD.sptFeasible.q_nonneg i)
  have h3 : ∀ r, 0 ≤ (τ - D.output r o * u r) * P r := fun r ↦
    mul_nonneg (sub_nonneg.mpr (hP.output_le r)) (hD.sptFeasible.p_nonneg r)
  have h4 : ∀ i, 0 ≤ v i * (-(∑ j ∈ Finset.univ.erase o, D.input i j * π j) +
      Q i * D.input i o + D.input i o) := fun i ↦
    mul_nonneg (hP.v_nonneg i) (by linarith [hD.sptFeasible.input_le i])
  rw [← sub_eq_zero, stsc_duality_gap_eq hD τ v u w,
    four_nonneg_add_eq_zero_iff (Finset.sum_nonneg h1) (Finset.sum_nonneg fun i _ ↦ h2 i)
      (Finset.sum_nonneg fun r _ ↦ h3 r) (Finset.sum_nonneg fun i _ ↦ h4 i),
    Finset.sum_eq_zero_iff_of_nonneg h1, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ h2 i),
    Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ h3 r),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ h4 i)]
  simp only [Finset.mem_univ, forall_true_left, neg_mul, neg_eq_zero]

/-- Zero duality gap against an `sPT` dual feasible solution certifies `sPT` primal optimality. -/
theorem spt_primalOptimal_of_eq {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} {v : I → ℝ} {u : R → ℝ}
    (hD : IsSPTDualFeasible D o π Q P) (hP : IsSPTPrimalFeasible D o τ v u)
    (hEq : sptVirtualGap D v u o = tapObj τ Q P) : IsSPTPrimalOptimal D o τ v u :=
  isSPTPrimalOptimal_iff.mpr ⟨hP, fun _ _ hP' ↦ (spt_weak_duality hD hP').trans_eq hEq.symm⟩

/-- Zero duality gap against an `sPT` primal feasible solution certifies `sPT` dual optimality. -/
theorem spt_dualOptimal_of_eq {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} {v : I → ℝ} {u : R → ℝ}
    (hD : IsSPTDualFeasible D o π Q P) (hP : IsSPTPrimalFeasible D o τ v u)
    (hEq : tapObj τ Q P = sptVirtualGap D v u o) : IsSPTDualOptimal D o τ π Q P :=
  isSPTDualOptimal_iff.mpr ⟨hD, fun _ _ _ hD' ↦ hEq.trans_le (spt_weak_duality hD' hP)⟩

/-- Zero duality gap against an `sTSc` dual feasible solution certifies `sTSc` primal optimality. -/
theorem stsc_primalOptimal_of_eq {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} {v : I → ℝ} {u : R → ℝ} {w : ℝ}
    (hD : IsSTScDualFeasible D o κ π Q P) (hP : IsSTScPrimalFeasible D o τ v u w)
    (hEq : stscObj D o κ v u w = tapObj τ Q P) : IsSTScPrimalOptimal D o κ τ v u w :=
  isSTScPrimalOptimal_iff.mpr ⟨hP, fun _ _ _ hP' ↦ (stsc_weak_duality hD hP').trans_eq hEq.symm⟩

/-- Zero duality gap against an `sTSc` primal feasible solution certifies `sTSc` dual optimality. -/
theorem stsc_dualOptimal_of_eq {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} {v : I → ℝ} {u : R → ℝ} {w : ℝ}
    (hD : IsSTScDualFeasible D o κ π Q P) (hP : IsSTScPrimalFeasible D o τ v u w)
    (hEq : tapObj τ Q P = stscObj D o κ v u w) : IsSTScDualOptimal D o κ τ π Q P :=
  isSTScDualOptimal_iff.mpr ⟨hD, fun _ _ _ hD' ↦ hEq.trans_le (stsc_weak_duality hD' hP)⟩

end WeakDualityAndSlackness

section LPBridgeDefs

private abbrev SPTRow (I R J : Type*) := (J ⊕ I) ⊕ (R ⊕ I)

private def sptLPMatrix {I R J : Type*} [DecidableEq I] [DecidableEq R] [DecidableEq J]
    (D : DecisionMatrix I R J) (o : J) : Matrix (SPTRow I R J) (I ⊕ R) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | .inl (.inl j), .inl i => if j = o then 0 else D.input i j
    | .inl (.inl j), .inr r => if j = o then 0 else -D.output r j
    | .inl (.inr i), .inl i' => if i' = i then -D.input i o else 0
    | .inr (.inl r), .inr r' => if r' = r then -D.output r o else 0
    | .inr (.inr i), .inl i' => if i' = i then 1 else 0
    | _, _ => 0

private def sptLPRhs {I R J : Type*} (τ : ℝ) : SPTRow I R J → ℝ
  | .inl (.inr _) | .inr (.inl _) => -τ | _ => 0

private def sptLPCost {I R J : Type*} (D : DecisionMatrix I R J) (o : J) : I ⊕ R → ℝ :=
  Sum.elim (fun i ↦ D.input i o) (fun r ↦ -D.output r o)

private def stscColW {I R J : Type*} [DecidableEq J] (o : J) : Matrix (SPTRow I R J) Unit ℝ :=
  Matrix.of fun row _ ↦ match row with | .inl (.inl j) => if j = o then 0 else -1 | _ => 0

private def stscLPMatrix {I R J : Type*} [DecidableEq I] [DecidableEq R] [DecidableEq J]
    (D : DecisionMatrix I R J) (o : J) : Matrix (SPTRow I R J) ((I ⊕ R) ⊕ Unit) ℝ :=
  Matrix.fromCols (sptLPMatrix D o) (stscColW o)

private def stscLPCost {I R J : Type*} (D : DecisionMatrix I R J) (o : J) (κ : ℝ) :
    (I ⊕ R) ⊕ Unit → ℝ := Sum.elim (sptLPCost D o) (fun _ ↦ -κ)

private lemma sptLPMatrix_mulVec {I R J : Type*} [Fintype I] [Fintype R] [DecidableEq I]
    [DecidableEq R] [DecidableEq J] (D : DecisionMatrix I R J) (o : J) (v : I → ℝ) (u : R → ℝ) :
    sptLPMatrix D o *ᵥ Sum.elim v u = fun row ↦ match row with
      | .inl (.inl j) => if j = o then 0 else -sptVirtualGap D v u j
      | .inl (.inr i) => -D.input i o * v i
      | .inr (.inl r) => -D.output r o * u r
      | .inr (.inr i) => v i := by
  ext row; rcases row with (j | i) | (r | i)
  · simp only [sptLPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr]
    split_ifs
    · simp
    · simp only [sptVirtualGap_def, pvInput_def, pvOutput_def, neg_mul, Finset.sum_neg_distrib]
      linarith [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ mul_comm (D.input i j) (v i),
        Finset.sum_congr rfl fun r (_ : r ∈ Finset.univ) ↦ mul_comm (D.output r j) (u r)]
  · simp [sptLPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ite_mul]
  · simp [sptLPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ite_mul]
  · simp [sptLPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ite_mul]

private lemma sptLPCost_dotProduct {I R J : Type*} [Fintype I] [Fintype R]
    (D : DecisionMatrix I R J) (o : J) (v : I → ℝ) (u : R → ℝ) :
    sptLPCost D o ⬝ᵥ Sum.elim v u = -sptVirtualGap D v u o := by
  simp only [sptLPCost, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    sptVirtualGap_def, pvInput_def, pvOutput_def, neg_mul, Finset.sum_neg_distrib]
  linarith [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ mul_comm (D.input i o) (v i),
    Finset.sum_congr rfl fun r (_ : r ∈ Finset.univ) ↦ mul_comm (D.output r o) (u r)]

private lemma sptLPRhs_dotProduct {I R J : Type*} [Fintype I] [Fintype R] [Fintype J]
    (τ : ℝ) (y : SPTRow I R J → ℝ) :
    sptLPRhs τ ⬝ᵥ y = -tapObj τ (fun i ↦ y (.inl (.inr i))) (fun r ↦ y (.inr (.inl r))) := by
  simp only [sptLPRhs, dotProduct, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, zero_add,
    add_zero, neg_mul, Finset.sum_neg_distrib, tapObj_def]
  linarith [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ mul_comm τ (y (.inl (.inr i))),
    Finset.sum_congr rfl fun r (_ : r ∈ Finset.univ) ↦ mul_comm τ (y (.inr (.inl r)))]

private lemma stscLPCost_dotProduct {I R J : Type*} [Fintype I] [Fintype R]
    (D : DecisionMatrix I R J) (o : J) (κ : ℝ) (z : (I ⊕ R) ⊕ Unit → ℝ) :
    stscLPCost D o κ ⬝ᵥ z =
      -stscObj D o κ (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inl ∘ Sum.inr) (z (.inr ())) := by
  have hz : z = Sum.elim (Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inl ∘ Sum.inr))
      (fun _ ↦ z (.inr ())) := by ext k; rcases k with (i | r) | ⟨⟩ <;> rfl
  nth_rw 1 [hz]
  simp only [stscLPCost, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.univ_punit, Finset.sum_singleton]
  have hspt := sptLPCost_dotProduct D o (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inl ∘ Sum.inr)
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sptVirtualGap_def]
    at hspt
  rw [stscObj_def]; linarith

end LPBridgeDefs

section LPBridge
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J] [DecidableEq J]

private lemma sptLPMatrix_transpose_mulVec [DecidableEq I] [DecidableEq R]
    (D : DecisionMatrix I R J) (o : J) (y : SPTRow I R J → ℝ) :
    (sptLPMatrix D o)ᵀ *ᵥ y = Sum.elim
      (fun i ↦ (∑ j ∈ Finset.univ.erase o, D.input i j * y (.inl (.inl j))) -
        D.input i o * y (.inl (.inr i)) + y (.inr (.inr i)))
      (fun r ↦ -(∑ j ∈ Finset.univ.erase o, D.output r j * y (.inl (.inl j))) -
        D.output r o * y (.inr (.inl r))) := by
  ext col; rcases col with i | r
  · simp only [sptLPMatrix, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl, ite_mul, zero_mul,
      Finset.sum_const_zero, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul]
    linarith [sum_ite_eq_zero_erase o (fun j ↦ D.input i j * y (.inl (.inl j)))]
  · simp only [sptLPMatrix, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inr, ite_mul, zero_mul,
      Finset.sum_const_zero, add_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul]
    have hj := sum_ite_eq_zero_erase o (fun j ↦ -(D.output r j * y (.inl (.inl j))))
    rw [Finset.sum_neg_distrib] at hj; linarith

private def sptDualToLP (D : DecisionMatrix I R J) (o : J) (π : J → ℝ) (Q : I → ℝ)
    (P : R → ℝ) : SPTRow I R J → ℝ
  | .inl (.inl j) => π j | .inl (.inr i) => Q i | .inr (.inl r) => P r
  | .inr (.inr i) =>
      -(∑ j ∈ Finset.univ.erase o, D.input i j * π j) + Q i * D.input i o + D.input i o

private lemma sptDualToLP_feasible [DecidableEq I] [DecidableEq R] {D : DecisionMatrix I R J}
    {o : J} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsSPTDualFeasible D o π Q P) :
    LinearProgramming.IsUnrestrictedIneqDualFeasible (sptLPMatrix D o) (sptLPCost D o)
      (sptDualToLP D o π Q P) := by
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff, sptLPMatrix_transpose_mulVec]
  refine ⟨?_, fun row ↦ ?_⟩
  · ext col; rcases col with i | r
    · simp only [sptDualToLP, sptLPCost, Sum.elim_inl]; ring
    · simp only [sptDualToLP, sptLPCost, Sum.elim_inr]; linarith [hD.output_eq r]
  · rcases row with (j | i) | (r | i)
    · exact hD.pi_nonneg j
    · exact hD.q_nonneg i
    · exact hD.p_nonneg r
    · simp only [sptDualToLP]; linarith [hD.input_le i]

private lemma sptDualFromLP_feasible [DecidableEq I] [DecidableEq R] {D : DecisionMatrix I R J}
    {o : J} {y : SPTRow I R J → ℝ}
    (hy : LinearProgramming.IsUnrestrictedIneqDualFeasible (sptLPMatrix D o) (sptLPCost D o) y) :
    IsSPTDualFeasible D o (fun j ↦ if j = o then 0 else y (.inl (.inl j)))
      (fun i ↦ y (.inl (.inr i))) (fun r ↦ y (.inr (.inl r))) := by
  have hmul := hy.transpose_mulVec_eq
  rw [sptLPMatrix_transpose_mulVec] at hmul; rw [isSPTDualFeasible_iff]
  refine ⟨fun i ↦ ?_, fun r ↦ ?_, by simp, fun j ↦ ?_,
    fun i ↦ hy.nonneg (.inl (.inr i)), fun r ↦ hy.nonneg (.inr (.inl r))⟩
  · have hi := congrFun hmul (.inl i); simp only [Sum.elim_inl, sptLPCost] at hi
    have hsum : (∑ j ∈ Finset.univ.erase o,
          D.input i j * (if j = o then 0 else y (.inl (.inl j)))) =
        ∑ j ∈ Finset.univ.erase o, D.input i j * y (.inl (.inl j)) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    rw [hsum]; linarith [hy.nonneg (.inr (.inr i)), mul_comm (D.input i o) (y (.inl (.inr i)))]
  · have hr := congrFun hmul (.inr r); simp only [Sum.elim_inr, sptLPCost] at hr
    have hsum : (∑ j ∈ Finset.univ.erase o,
          D.output r j * (if j = o then 0 else y (.inl (.inl j)))) =
        ∑ j ∈ Finset.univ.erase o, D.output r j * y (.inl (.inl j)) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    rw [hsum]; linarith [mul_comm (D.output r o) (y (.inr (.inl r)))]
  · split_ifs; exacts [le_rfl, hy.nonneg (.inl (.inl j))]

private lemma sptLPPrimalFeasible_iff [DecidableEq I] [DecidableEq R] (D : DecisionMatrix I R J)
    (o : J) (τ : ℝ) (x : I ⊕ R → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (sptLPMatrix D o) (sptLPRhs τ) x ↔
      IsSPTPrimalFeasible D o τ (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  nth_rw 1 [(Sum.elim_comp_inl_inr x).symm]
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, sptLPMatrix_mulVec,
    isSPTPrimalFeasible_iff]
  refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun i ↦ ?_, fun r ↦ ?_, fun i ↦ h (.inr (.inr i))⟩,
    fun ⟨hgap, hin, hout, hv⟩ row ↦ ?_⟩
  · have h0 := h (.inl (.inl j)); simp only [sptLPRhs, (Finset.mem_erase.mp hj).1, ↓reduceIte] at h0
    linarith
  · have hi := h (.inl (.inr i)); simp only [sptLPRhs] at hi; linarith
  · have hr := h (.inr (.inl r)); simp only [sptLPRhs] at hr; linarith
  · rcases row with (j | i) | (r | i)
    · simp only [sptLPRhs]; split_ifs with hjo
      · exact le_rfl
      · linarith [hgap j (Finset.mem_erase.mpr ⟨hjo, Finset.mem_univ j⟩)]
    · simp only [sptLPRhs]; linarith [hin i]
    · simp only [sptLPRhs]; linarith [hout r]
    · exact hv i

private lemma exists_spt_opt_of_feasible (D : DecisionMatrix I R J) (o : J) (τ : ℝ)
    (hP0 : ∃ v u, IsSPTPrimalFeasible D o τ v u) (hD0 : ∃ π Q P, IsSPTDualFeasible D o π Q P) :
    ∃ (v : I → ℝ) (u : R → ℝ) (π : J → ℝ) (Q : I → ℝ) (P : R → ℝ),
      IsSPTPrimalOptimal D o τ v u ∧ IsSPTDualOptimal D o τ π Q P ∧
        sptVirtualGap D v u o = tapObj τ Q P := by
  classical
  obtain ⟨v₀, u₀, hv₀⟩ := hP0; obtain ⟨π₀, Q₀, P₀, hπ₀⟩ := hD0
  obtain ⟨x, y, hxOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
      ⟨Sum.elim v₀ u₀, (sptLPPrimalFeasible_iff D o τ _).mpr hv₀⟩
      ⟨sptDualToLP D o π₀ Q₀ P₀, sptDualToLP_feasible hπ₀⟩
  have hxFeas := (sptLPPrimalFeasible_iff D o τ x).mp hxOpt.isUnrestrictedIneqPrimalFeasible
  have hyFeas := sptDualFromLP_feasible hyOpt.isUnrestrictedIneqDualFeasible
  have hVal : sptVirtualGap D (x ∘ Sum.inl) (x ∘ Sum.inr) o =
      tapObj τ (fun i ↦ y (.inl (.inr i))) (fun r ↦ y (.inr (.inl r))) := by
    nth_rw 1 [(Sum.elim_comp_inl_inr x).symm] at hEq
    rw [sptLPCost_dotProduct, sptLPRhs_dotProduct] at hEq; linarith
  exact ⟨x ∘ Sum.inl, x ∘ Sum.inr, fun j ↦ if j = o then 0 else y (.inl (.inl j)),
    fun i ↦ y (.inl (.inr i)), fun r ↦ y (.inr (.inl r)),
    spt_primalOptimal_of_eq hyFeas hxFeas hVal,
    spt_dualOptimal_of_eq hyFeas hxFeas hVal.symm, hVal⟩

/-- Unconditional strong LP duality for the super-efficiency `sPT` model. -/
theorem exists_sptPrimalOptimal_and_sptDualOptimal (D : DecisionMatrix I R J) (o : J)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ (v : I → ℝ) (u : R → ℝ) (π : J → ℝ) (Q : I → ℝ) (P : R → ℝ),
      IsSPTPrimalOptimal D o τ v u ∧ IsSPTDualOptimal D o τ π Q P ∧
        sptVirtualGap D v u o = tapObj τ Q P :=
  exists_spt_opt_of_feasible D o τ ⟨0, 0, sptPrimal_zero_feasible D o hτ⟩
    ⟨0, 0, fun _ ↦ 1, sptDual_zero_pi_feasible D o⟩

/-- Zero duality gap for any `sPT` primal optimal `(v, u)` and `sPT` dual optimal `(π, Q, P)`. -/
theorem sptVirtualGap_eq_tapObj_of_optimal {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsSPTPrimalOptimal D o τ v u) (hD : IsSPTDualOptimal D o τ π Q P) :
    sptVirtualGap D v u o = tapObj τ Q P := by
  obtain ⟨v', u', π', Q', P', hP', hD', hEq⟩ :=
    exists_spt_opt_of_feasible D o τ ⟨v, u, hP.feasible⟩ ⟨π, Q, P, hD.feasible⟩
  exact le_antisymm (spt_weak_duality hD.feasible hP.feasible)
    ((hD.tapObj_le hD'.feasible).trans (hEq.symm.trans_le (hP.gap_le hP'.feasible)))

private lemma stscLPPrimalFeasible_iff [DecidableEq I] [DecidableEq R] (D : DecisionMatrix I R J)
    (o : J) (τ : ℝ) (z : (I ⊕ R) ⊕ Unit → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (stscLPMatrix D o) (sptLPRhs τ) z ↔
      IsSTScPrimalFeasible D o τ (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inl ∘ Sum.inr) (z (.inr ())) := by
  have hz : z = Sum.elim (Sum.elim (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inl ∘ Sum.inr))
      (fun _ ↦ z (.inr ())) := by ext k; rcases k with (i | r) | ⟨⟩ <;> rfl
  nth_rw 1 [hz]
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, stscLPMatrix,
    Matrix.fromCols_mulVec_sumElim, sptLPMatrix_mulVec, isSTScPrimalFeasible_iff]
  refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun i ↦ ?_, fun r ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨hgap, hin, hout, hv⟩ row ↦ ?_⟩
  · have h0 := h (.inl (.inl j))
    simp only [sptLPRhs, Pi.add_apply, stscColW, Matrix.mulVec, dotProduct, Fintype.univ_punit,
      Finset.sum_singleton, Matrix.of_apply, (Finset.mem_erase.mp hj).1, ↓reduceIte,
      sptVirtualGap_def, stscVirtualGap_def] at h0 ⊢; linarith
  · have hi := h (.inl (.inr i))
    simp only [sptLPRhs, Pi.add_apply, stscColW, Matrix.mulVec, dotProduct, Fintype.univ_punit,
      Finset.sum_singleton, Matrix.of_apply, zero_mul, add_zero] at hi; linarith
  · have hr := h (.inr (.inl r))
    simp only [sptLPRhs, Pi.add_apply, stscColW, Matrix.mulVec, dotProduct, Fintype.univ_punit,
      Finset.sum_singleton, Matrix.of_apply, zero_mul, add_zero] at hr; linarith
  · simpa [sptLPRhs, stscColW, Matrix.mulVec, dotProduct] using h (.inr (.inr i))
  · rcases row with (j | i) | (r | i)
    · simp only [sptLPRhs, Pi.add_apply, stscColW, Matrix.mulVec, dotProduct, Fintype.univ_punit,
        Finset.sum_singleton, Matrix.of_apply]
      split_ifs with hjo
      · simp
      · have hj := hgap j (Finset.mem_erase.mpr ⟨hjo, Finset.mem_univ j⟩)
        rw [stscVirtualGap_def] at hj; rw [sptVirtualGap_def]; linarith
    · simp only [sptLPRhs, Pi.add_apply, stscColW, Matrix.mulVec, dotProduct, Fintype.univ_punit,
        Finset.sum_singleton, Matrix.of_apply, zero_mul, add_zero]; linarith [hin i]
    · simp only [sptLPRhs, Pi.add_apply, stscColW, Matrix.mulVec, dotProduct, Fintype.univ_punit,
        Finset.sum_singleton, Matrix.of_apply, zero_mul, add_zero]; linarith [hout r]
    · simpa [sptLPRhs, stscColW, Matrix.mulVec, dotProduct] using hv i

private lemma stscColW_transpose_mulVec (o : J) (y : SPTRow I R J → ℝ) :
    (stscColW o)ᵀ *ᵥ y = fun _ ↦ -(∑ j ∈ Finset.univ.erase o, y (.inl (.inl j))) := by
  ext ⟨⟩
  simp only [stscColW, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, ite_mul, neg_one_mul]
  have hj := sum_ite_eq_zero_erase o (fun j ↦ -y (.inl (.inl j)))
  rw [Finset.sum_neg_distrib] at hj; exact hj

private lemma stscDualToLP_feasible [DecidableEq I] [DecidableEq R] {D : DecisionMatrix I R J}
    {o : J} {κ : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hD : IsSTScDualFeasible D o κ π Q P) :
    LinearProgramming.IsUnrestrictedIneqDualFeasible (stscLPMatrix D o) (stscLPCost D o κ)
      (sptDualToLP D o π Q P) := by
  have hspt := sptDualToLP_feasible hD.sptFeasible
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff] at hspt ⊢
  refine ⟨?_, hspt.2⟩
  rw [stscLPMatrix, Matrix.transpose_fromCols, Matrix.fromRows_mulVec, hspt.1,
    stscColW_transpose_mulVec, stscLPCost]
  ext col; rcases col with _ | ⟨⟩
  · rfl
  · simp [sptDualToLP, hD.sum_erase_pi_eq]

private lemma stscDualFromLP_feasible [DecidableEq I] [DecidableEq R] {D : DecisionMatrix I R J}
    {o : J} {κ : ℝ} {y : SPTRow I R J → ℝ}
    (hy : LinearProgramming.IsUnrestrictedIneqDualFeasible (stscLPMatrix D o)
      (stscLPCost D o κ) y) :
    IsSTScDualFeasible D o κ (fun j ↦ if j = o then 0 else y (.inl (.inl j)))
      (fun i ↦ y (.inl (.inr i))) (fun r ↦ y (.inr (.inl r))) := by
  have hmul := hy.transpose_mulVec_eq
  rw [stscLPMatrix, Matrix.transpose_fromCols, Matrix.fromRows_mulVec, stscLPCost] at hmul
  have hspt : LinearProgramming.IsUnrestrictedIneqDualFeasible (sptLPMatrix D o)
      (sptLPCost D o) y :=
    LinearProgramming.isUnrestrictedIneqDualFeasible_iff.mpr
      ⟨funext fun k ↦ congrFun hmul (.inl k), hy.nonneg⟩
  have hw := congrFun hmul (.inr ())
  rw [Sum.elim_inr, Sum.elim_inr, stscColW_transpose_mulVec] at hw
  refine isSTScDualFeasible_iff.mpr ⟨sptDualFromLP_feasible hspt, ?_⟩
  have hsum : (∑ j ∈ Finset.univ.erase o, (if j = o then 0 else y (.inl (.inl j)))) =
      ∑ j ∈ Finset.univ.erase o, y (.inl (.inl j)) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  rw [hsum]; linarith

private lemma exists_stsc_opt_of_feasible (D : DecisionMatrix I R J) (o : J) (κ τ : ℝ)
    (hP0 : ∃ v u w, IsSTScPrimalFeasible D o τ v u w)
    (hD0 : ∃ π Q P, IsSTScDualFeasible D o κ π Q P) :
    ∃ (v : I → ℝ) (u : R → ℝ) (w : ℝ) (π : J → ℝ) (Q : I → ℝ) (P : R → ℝ),
      IsSTScPrimalOptimal D o κ τ v u w ∧ IsSTScDualOptimal D o κ τ π Q P ∧
        stscObj D o κ v u w = tapObj τ Q P := by
  classical
  obtain ⟨v₀, u₀, w₀, hv₀⟩ := hP0; obtain ⟨π₀, Q₀, P₀, hπ₀⟩ := hD0
  obtain ⟨z, y, hzOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
      ⟨Sum.elim (Sum.elim v₀ u₀) (fun _ ↦ w₀), (stscLPPrimalFeasible_iff D o τ _).mpr hv₀⟩
      ⟨sptDualToLP D o π₀ Q₀ P₀, stscDualToLP_feasible hπ₀⟩
  have hzFeas := (stscLPPrimalFeasible_iff D o τ z).mp hzOpt.isUnrestrictedIneqPrimalFeasible
  have hyFeas := stscDualFromLP_feasible hyOpt.isUnrestrictedIneqDualFeasible
  have hVal : stscObj D o κ (z ∘ Sum.inl ∘ Sum.inl) (z ∘ Sum.inl ∘ Sum.inr) (z (.inr ())) =
      tapObj τ (fun i ↦ y (.inl (.inr i))) (fun r ↦ y (.inr (.inl r))) := by
    rw [stscLPCost_dotProduct, sptLPRhs_dotProduct] at hEq; linarith
  exact ⟨z ∘ Sum.inl ∘ Sum.inl, z ∘ Sum.inl ∘ Sum.inr, z (.inr ()),
    fun j ↦ if j = o then 0 else y (.inl (.inl j)), fun i ↦ y (.inl (.inr i)),
    fun r ↦ y (.inr (.inl r)), stsc_primalOptimal_of_eq hyFeas hzFeas hVal,
    stsc_dualOptimal_of_eq hyFeas hzFeas hVal.symm, hVal⟩

/-- Strong LP duality for the super-efficiency `sTSc` model whenever `0 ≤ τ` and a dual feasible
solution exists at SIC scalar `κ`. -/
theorem exists_stscPrimalOptimal_and_stscDualOptimal (D : DecisionMatrix I R J) (o : J)
    {κ τ : ℝ} (hτ : 0 ≤ τ) (hD0 : ∃ π Q P, IsSTScDualFeasible D o κ π Q P) :
    ∃ (v : I → ℝ) (u : R → ℝ) (w : ℝ) (π : J → ℝ) (Q : I → ℝ) (P : R → ℝ),
      IsSTScPrimalOptimal D o κ τ v u w ∧ IsSTScDualOptimal D o κ τ π Q P ∧
        stscObj D o κ v u w = tapObj τ Q P :=
  exists_stsc_opt_of_feasible D o κ τ ⟨0, 0, 0, isSTScPrimalFeasible_iff.mpr
    ⟨fun _ _ ↦ by simp [stscVirtualGap_def, pvInput_def, pvOutput_def],
      fun _ ↦ by simpa using hτ, fun _ ↦ by simpa using hτ, fun _ ↦ le_rfl⟩⟩ hD0

/-- Any pair of `sTSc` primal optimal `(v, u, w)` and `sTSc` dual optimal `(π, Q, P)` has zero
duality gap `stscObj D o κ v u w = tapObj τ Q P`. -/
theorem stscObj_eq_tapObj_of_optimal {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsSTScPrimalOptimal D o κ τ v u w) (hD : IsSTScDualOptimal D o κ τ π Q P) :
    stscObj D o κ v u w = tapObj τ Q P := by
  obtain ⟨v', u', w', π', Q', P', hP', hD', hEq⟩ :=
    exists_stsc_opt_of_feasible D o κ τ ⟨v, u, w, hP.feasible⟩ ⟨π, Q, P, hD.feasible⟩
  exact le_antisymm (stsc_weak_duality hD.feasible hP.feasible)
    ((hD.tapObj_le hD'.feasible).trans (hEq.symm.trans_le (hP.obj_le hP'.feasible)))

/-- At any optimal `sPT` primal–dual pair, every active peer `j ≠ o` (`0 < π j`) has zero
`sptVirtualGap` and `pvInput D v j = pvOutput D u j`. -/
theorem spt_peer_pvInput_eq_pvOutput_of_pos_pi {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsSPTPrimalOptimal D o τ v u) (hD : IsSPTDualOptimal D o τ π Q P)
    {j : J} (hj : j ≠ o) (hπ : 0 < π j) :
    sptVirtualGap D v u j = 0 ∧ pvInput D v j = pvOutput D u j := by
  have hcs := ((spt_complementary_slackness_iff hD.feasible hP.feasible).mp
    (sptVirtualGap_eq_tapObj_of_optimal hP hD).symm).1 j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hgap : sptVirtualGap D v u j = 0 := (mul_eq_zero.mp hcs).resolve_right hπ.ne'
  exact ⟨hgap, by rw [sptVirtualGap_def] at hgap; linarith⟩

/-- At any optimal `sTSc` primal–dual pair, every active peer `j ≠ o` (`0 < π j`) has zero
`stscVirtualGap` and equal affected virtual input and output. -/
theorem stsc_peer_avInput_eq_avOutput_of_pos_pi {D : DecisionMatrix I R J} {o : J} {κ τ γ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsSTScPrimalOptimal D o κ τ v u w) (hD : IsSTScDualOptimal D o κ τ π Q P)
    {j : J} (hj : j ≠ o) (hπ : 0 < π j) :
    stscVirtualGap D v u w j = 0 ∧ superAvInput D v γ w j = superAvOutput D u γ w j := by
  have hcs := ((stsc_complementary_slackness_iff hD.feasible hP.feasible).mp
    (stscObj_eq_tapObj_of_optimal hP hD).symm).1 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hgap : stscVirtualGap D v u w j = 0 := (mul_eq_zero.mp hcs).resolve_right hπ.ne'
  refine ⟨hgap, ?_⟩
  linarith [superAvOutput_sub_superAvInput_eq_stscVirtualGap D v u γ w j]

/-- Under `IsLiteralSTScPrimalFeasible` (`τ ≤`), any feasible solution at `0 ≤ τ` with positive
`stscObj` scales to make `stscObj` arbitrarily large. -/
theorem literal_stscPrimal_unbounded_of_pos_obj {D : DecisionMatrix I R J} {o : J} {κ τ : ℝ}
    (hτ : 0 ≤ τ) {v : I → ℝ} {u : R → ℝ} {w : ℝ}
    (hfeas : IsLiteralSTScPrimalFeasible D o τ v u w) (hpos : 0 < stscObj D o κ v u w) (M : ℝ) :
    ∃ (v' : I → ℝ) (u' : R → ℝ) (w' : ℝ),
      IsLiteralSTScPrimalFeasible D o τ v' u' w' ∧ M < stscObj D o κ v' u' w' := by
  let t : ℝ := max 1 ((max M 0 + 1) / stscObj D o κ v u w)
  have ht1 : 1 ≤ t := le_max_left _ _; have ht0 : 0 ≤ t := zero_le_one.trans ht1
  obtain ⟨hgap, hin, hout, hv⟩ := isLiteralSTScPrimalFeasible_iff.mp hfeas
  refine ⟨t • v, t • u, t * w, isLiteralSTScPrimalFeasible_iff.mpr ⟨fun j hj ↦ ?_, fun i ↦ ?_,
    fun r ↦ ?_, fun i ↦ mul_nonneg ht0 (hv i)⟩, ?_⟩
  · rw [stscVirtualGap_smul]; exact mul_nonpos_of_nonneg_of_nonpos ht0 (hgap j hj)
  · dsimp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hin i, mul_le_mul_of_nonneg_right ht1 hτ]
  · dsimp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hout r, mul_le_mul_of_nonneg_right ht1 hτ]
  · rw [stscObj_smul]
    linarith [(div_le_iff₀ hpos).mp (le_max_right (1 : ℝ) ((max M 0 + 1) / _)),
      mul_comm t (stscObj D o κ v u w), le_max_left M 0]

/-- Under `IsLiteralSPTPrimalFeasible` (`τ ≤`), any feasible solution at `0 ≤ τ` with positive
`sptVirtualGap` scales to make `sptVirtualGap` arbitrarily large. -/
theorem literal_sptPrimal_unbounded_of_pos_gap {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    (hτ : 0 ≤ τ) {v : I → ℝ} {u : R → ℝ} (hfeas : IsLiteralSPTPrimalFeasible D o τ v u)
    (hpos : 0 < sptVirtualGap D v u o) (M : ℝ) :
    ∃ (v' : I → ℝ) (u' : R → ℝ),
      IsLiteralSPTPrimalFeasible D o τ v' u' ∧ M < sptVirtualGap D v' u' o := by
  obtain ⟨hgap, hin, hout, hv⟩ := isLiteralSPTPrimalFeasible_iff.mp hfeas
  let t : ℝ := max 1 ((max M 0 + 1) / sptVirtualGap D v u o)
  have ht1 : 1 ≤ t := le_max_left _ _; have ht0 : 0 ≤ t := zero_le_one.trans ht1
  refine ⟨t • v, t • u, isLiteralSPTPrimalFeasible_iff.mpr ⟨fun j hj ↦ ?_, fun i ↦ ?_,
    fun r ↦ ?_, fun i ↦ mul_nonneg ht0 (hv i)⟩, ?_⟩
  · rw [sptVirtualGap_smul]; exact mul_nonpos_of_nonneg_of_nonpos ht0 (hgap j hj)
  · dsimp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hin i, mul_le_mul_of_nonneg_right ht1 hτ]
  · dsimp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hout r, mul_le_mul_of_nonneg_right ht1 hτ]
  · rw [sptVirtualGap_smul]
    linarith [(div_le_iff₀ hpos).mp (le_max_right (1 : ℝ) ((max M 0 + 1) / _)),
      mul_comm t (sptVirtualGap D v u o), le_max_left M 0]

end LPBridge

/-! ### 2. Step II Normalization & Super-Efficiency Bounds (sPT and sTSc) -/

section GoalScaleDefs
variable {I R J : Type*} [Fintype R]

/-- Step II goal-price normalization scalar `1 / pvOutput D u o` for the `sPT` model. -/
noncomputable def sptGoalScale (D : DecisionMatrix I R J) (u : R → ℝ) (o : J) : ℝ :=
  1 / pvOutput D u o

theorem sptGoalScale_def (D : DecisionMatrix I R J) (u : R → ℝ) (o : J) :
    sptGoalScale D u o = 1 / pvOutput D u o := rfl

/-- Step II goal-price normalization scalar `1 / superAvOutput D u γ (κ * w) o` for `sTSc`. -/
noncomputable def stscGoalScale (D : DecisionMatrix I R J) (u : R → ℝ) (γ κ w : ℝ) (o : J) : ℝ :=
  1 / superAvOutput D u γ (κ * w) o

theorem stscGoalScale_def (D : DecisionMatrix I R J) (u : R → ℝ) (γ κ w : ℝ) (o : J) :
    stscGoalScale D u γ κ w o = 1 / superAvOutput D u γ (κ * w) o := rfl

end GoalScaleDefs

section StepIIScaling
variable {I R J : Type*} [Fintype I] [Fintype R] [Fintype J] [DecidableEq J]

/-- Positive scaling of an `sPT` primal feasible multiplier preserves feasibility at `t * τ`. -/
theorem sptPrimalFeasible_smul {D : DecisionMatrix I R J} {o : J} {τ : ℝ} {v : I → ℝ}
    {u : R → ℝ} {t : ℝ} (ht : 0 ≤ t) (h : IsSPTPrimalFeasible D o τ v u) :
    IsSPTPrimalFeasible D o (t * τ) (t • v) (t • u) := by
  obtain ⟨hgap, hin, hout, hv⟩ := isSPTPrimalFeasible_iff.mp h
  exact isSPTPrimalFeasible_iff.mpr ⟨fun j hj ↦ by
    rw [sptVirtualGap_smul]; exact mul_nonpos_of_nonneg_of_nonpos ht (hgap j hj),
    fun i ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hin i],
    fun r ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hout r],
    fun i ↦ mul_nonneg ht (hv i)⟩

/-- Positive scaling of an `sTSc` primal feasible `(v, u, w)` preserves feasibility at `t * τ`. -/
theorem stscPrimalFeasible_smul {D : DecisionMatrix I R J} {o : J} {τ : ℝ} {v : I → ℝ}
    {u : R → ℝ} {w t : ℝ} (ht : 0 ≤ t) (h : IsSTScPrimalFeasible D o τ v u w) :
    IsSTScPrimalFeasible D o (t * τ) (t • v) (t • u) (t * w) := by
  obtain ⟨hgap, hin, hout, hv⟩ := isSTScPrimalFeasible_iff.mp h
  exact isSTScPrimalFeasible_iff.mpr ⟨fun j hj ↦ by
    rw [stscVirtualGap_smul]; exact mul_nonpos_of_nonneg_of_nonpos ht (hgap j hj),
    fun i ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hin i],
    fun r ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; nlinarith [hout r],
    fun i ↦ mul_nonneg ht (hv i)⟩

/-- Any `sPT` primal-feasible `(v, u)` with strictly positive super-efficiency gap
`0 < sptVirtualGap D v u o` has strictly positive pure virtual output `0 < pvOutput D u o`. -/
theorem pvOutput_pos_of_pos_sptVirtualGap {D : DecisionMatrix I R J} {o : J} {τ : ℝ}
    {v : I → ℝ} {u : R → ℝ} (hP : IsSPTPrimalFeasible D o τ v u)
    (hGap : 0 < sptVirtualGap D v u o) : 0 < pvOutput D u o := by
  have hIn : 0 ≤ pvInput D v o := pvInput_nonneg hP.v_nonneg o
  rw [sptVirtualGap_def] at hGap
  linarith

/-- Step II primal optimality for the `sPT` model (`pvOutput = 1` at `τ = sptGoalScale D u o`). -/
theorem spt_stepII_primalOptimal {D : DecisionMatrix I R J} {o : J} {v : I → ℝ} {u : R → ℝ}
    (hOpt : IsSPTPrimalOptimal D o 1 v u) (hpv : 0 < pvOutput D u o) :
    IsSPTPrimalOptimal D o (sptGoalScale D u o)
      (sptGoalScale D u o • v) (sptGoalScale D u o • u) ∧
      pvOutput D (sptGoalScale D u o • u) o = 1 := by
  set t := sptGoalScale D u o; have ht : 0 < t := one_div_pos.mpr hpv
  refine ⟨isSPTPrimalOptimal_iff.mpr ⟨by simpa using sptPrimalFeasible_smul ht.le hOpt.feasible,
    fun v' u' h' ↦ ?_⟩, ?_⟩
  · have h1 : IsSPTPrimalFeasible D o 1 (t⁻¹ • v') (t⁻¹ • u') := by
      simpa [inv_mul_cancel₀ ht.ne'] using sptPrimalFeasible_smul (inv_nonneg.mpr ht.le) h'
    have hle := hOpt.gap_le h1; rw [sptVirtualGap_smul] at hle; rw [sptVirtualGap_smul]
    have hmul := mul_le_mul_of_nonneg_left hle ht.le
    rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hmul
  · rw [pvOutput_smul, show t = sptGoalScale D u o from rfl, sptGoalScale_def,
      one_div_mul_cancel hpv.ne']

/-- Step II dual optimality for the `sPT` model at every `0 < τ`. -/
theorem spt_stepII_dualOptimal {D : DecisionMatrix I R J} {o : J} {π : J → ℝ} {Q : I → ℝ}
    {P : R → ℝ} (hOpt : IsSPTDualOptimal D o 1 π Q P) {τ : ℝ} (hτ : 0 < τ) :
    IsSPTDualOptimal D o τ π Q P :=
  isSPTDualOptimal_iff.mpr ⟨hOpt.feasible, fun _ Q' P' h' ↦ by
    rw [show tapObj τ Q P = τ * tapObj 1 Q P by simpa using tapObj_smul τ 1 (Q := Q) (P := P),
      show tapObj τ Q' P' = τ * tapObj 1 Q' P' by simpa using tapObj_smul τ 1 (Q := Q') (P := P')]
    exact mul_le_mul_of_nonneg_left (hOpt.tapObj_le h') hτ.le⟩

/-- Complete Step II normalization summary for the `sPT` model. -/
theorem spt_stepII_normalization {D : DecisionMatrix I R J} {o : J} {v : I → ℝ} {u : R → ℝ}
    {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ} (hP : IsSPTPrimalOptimal D o 1 v u)
    (hD : IsSPTDualOptimal D o 1 π Q P) (hpv : 0 < pvOutput D u o) :
    let t := sptGoalScale D u o
    IsSPTPrimalOptimal D o t (t • v) (t • u) ∧ IsSPTDualOptimal D o t π Q P ∧
      pvOutput D (t • u) o = 1 ∧ tapObj t Q P = t * tapObj 1 Q P ∧
      sptVirtualGap D (t • v) (t • u) o = t * sptVirtualGap D v u o ∧
      sptVirtualGap D (t • v) (t • u) o = tapObj t Q P ∧
      sptVirtualGap D (t • v) (t • u) o ≤ 1 ∧
      (sptVirtualGap D (t • v) (t • u) o < 1 ↔ 0 < pvInput D v o) ∧
      ptEfficiency D (t • v) (t • u) o = ptEfficiency D v u o := by
  intro t; have ht : 0 < t := one_div_pos.mpr hpv
  obtain ⟨hP2, hpv1⟩ := spt_stepII_primalOptimal hP hpv
  have hD2 := spt_stepII_dualOptimal hD ht
  have hpvIn_nn : 0 ≤ pvInput D (t • v) o := pvInput_nonneg hP2.feasible.v_nonneg o
  have hgap_eq : sptVirtualGap D (t • v) (t • u) o = 1 - pvInput D (t • v) o := by
    rw [sptVirtualGap_def, hpv1]; ring
  refine ⟨hP2, hD2, hpv1, by simpa using tapObj_smul t 1 (Q := Q) (P := P),
    sptVirtualGap_smul t o, sptVirtualGap_eq_tapObj_of_optimal hP2 hD2, by linarith, ?_, ?_⟩
  · rw [hgap_eq, pvInput_smul]
    exact ⟨fun hlt ↦ pos_of_mul_pos_right (by linarith) ht.le, fun hp ↦ by linarith [mul_pos ht hp]⟩
  · rw [ptEfficiency_def, ptEfficiency_def, pvOutput_smul, pvInput_smul,
      mul_div_mul_left _ _ ht.ne']

/-- Step II `sPT` normalization under strictly positive Step I super-efficiency gap
`0 < tapObj 1 Q P`, deriving `0 < pvOutput D u o` and `0 < sptVirtualGap D (t • v) (t • u) o`
automatically without an extra `pvOutput` hypothesis. -/
theorem spt_stepII_normalization_of_pos_gap {D : DecisionMatrix I R J} {o : J}
    {v : I → ℝ} {u : R → ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsSPTPrimalOptimal D o 1 v u) (hD : IsSPTDualOptimal D o 1 π Q P)
    (hGap : 0 < tapObj 1 Q P) :
    let t := sptGoalScale D u o
    0 < pvOutput D u o ∧ 0 < t ∧
      IsSPTPrimalOptimal D o t (t • v) (t • u) ∧ IsSPTDualOptimal D o t π Q P ∧
      pvOutput D (t • u) o = 1 ∧ tapObj t Q P = t * tapObj 1 Q P ∧
      0 < sptVirtualGap D (t • v) (t • u) o ∧
      sptVirtualGap D (t • v) (t • u) o = tapObj t Q P ∧
      sptVirtualGap D (t • v) (t • u) o ≤ 1 ∧
      (sptVirtualGap D (t • v) (t • u) o < 1 ↔ 0 < pvInput D v o) ∧
      ptEfficiency D (t • v) (t • u) o = ptEfficiency D v u o := by
  intro t
  have hGap1 : 0 < sptVirtualGap D v u o :=
    (sptVirtualGap_eq_tapObj_of_optimal hP hD).symm ▸ hGap
  have hpv : 0 < pvOutput D u o := pvOutput_pos_of_pos_sptVirtualGap hP.feasible hGap1
  have ht : 0 < t := one_div_pos.mpr hpv
  obtain ⟨hP2, hD2, hpv1, htap2, hgap_smul, hgap_eq, hle1, hlt1, heff⟩ :=
    spt_stepII_normalization hP hD hpv
  exact ⟨hpv, ht, hP2, hD2, hpv1, htap2, hgap_smul ▸ mul_pos ht hGap1, hgap_eq, hle1, hlt1, heff⟩

/-- Step II primal optimality for the `sTSc` model. -/
theorem stsc_stepII_primalOptimal {D : DecisionMatrix I R J} {o : J} {κ γ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} (hOpt : IsSTScPrimalOptimal D o κ 1 v u w)
    (hpv : 0 < superAvOutput D u γ (κ * w) o) :
    IsSTScPrimalOptimal D o κ (stscGoalScale D u γ κ w o)
      (stscGoalScale D u γ κ w o • v) (stscGoalScale D u γ κ w o • u)
      (stscGoalScale D u γ κ w o * w) ∧
      superAvOutput D (stscGoalScale D u γ κ w o • u) γ
        (κ * (stscGoalScale D u γ κ w o * w)) o = 1 := by
  set t := stscGoalScale D u γ κ w o; have ht : 0 < t := one_div_pos.mpr hpv
  refine ⟨isSTScPrimalOptimal_iff.mpr ⟨by simpa using stscPrimalFeasible_smul ht.le hOpt.feasible,
    fun v' u' w' h' ↦ ?_⟩, ?_⟩
  · have h1 : IsSTScPrimalFeasible D o 1 (t⁻¹ • v') (t⁻¹ • u') (t⁻¹ * w') := by
      simpa [inv_mul_cancel₀ ht.ne'] using stscPrimalFeasible_smul (inv_nonneg.mpr ht.le) h'
    have hle := hOpt.obj_le h1; rw [stscObj_smul] at hle; rw [stscObj_smul]
    have hmul := mul_le_mul_of_nonneg_left hle ht.le
    rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hmul
  · rw [show κ * (t * w) = t * (κ * w) by ring, superAvOutput_smul,
      show t = stscGoalScale D u γ κ w o from rfl, stscGoalScale_def, one_div_mul_cancel hpv.ne']

/-- Step II dual optimality for the `sTSc` model at every `0 < τ`. -/
theorem stsc_stepII_dualOptimal {D : DecisionMatrix I R J} {o : J} {κ : ℝ} {π : J → ℝ}
    {Q : I → ℝ} {P : R → ℝ} (hOpt : IsSTScDualOptimal D o κ 1 π Q P) {τ : ℝ} (hτ : 0 < τ) :
    IsSTScDualOptimal D o κ τ π Q P :=
  isSTScDualOptimal_iff.mpr ⟨hOpt.feasible, fun _ Q' P' h' ↦ by
    rw [show tapObj τ Q P = τ * tapObj 1 Q P by simpa using tapObj_smul τ 1 (Q := Q) (P := P),
      show tapObj τ Q' P' = τ * tapObj 1 Q' P' by simpa using tapObj_smul τ 1 (Q := Q') (P := P')]
    exact mul_le_mul_of_nonneg_left (hOpt.tapObj_le h') hτ.le⟩

/-- Complete Step II normalization summary for the `sTSc` model. -/
theorem stsc_stepII_normalization {D : DecisionMatrix I R J} {o : J} {κ γ : ℝ}
    {v : I → ℝ} {u : R → ℝ} {w : ℝ} {π : J → ℝ} {Q : I → ℝ} {P : R → ℝ}
    (hP : IsSTScPrimalOptimal D o κ 1 v u w) (hD : IsSTScDualOptimal D o κ 1 π Q P)
    (hpv : 0 < superAvOutput D u γ (κ * w) o) :
    let t := stscGoalScale D u γ κ w o
    IsSTScPrimalOptimal D o κ t (t • v) (t • u) (t * w) ∧ IsSTScDualOptimal D o κ t π Q P ∧
      superAvOutput D (t • u) γ (κ * (t * w)) o = 1 ∧ tapObj t Q P = t * tapObj 1 Q P ∧
      stscObj D o κ (t • v) (t • u) (t * w) = t * stscObj D o κ v u w ∧
      stscObj D o κ (t • v) (t • u) (t * w) = tapObj t Q P ∧
      (stscObj D o κ (t • v) (t • u) (t * w) < 1 ↔ 0 < superAvInput D v γ (κ * w) o) ∧
      stscEfficiency D (t • v) (t • u) γ (κ * (t * w)) o =
        stscEfficiency D v u γ (κ * w) o := by
  intro t; have ht : 0 < t := one_div_pos.mpr hpv
  obtain ⟨hP2, hpv1⟩ := stsc_stepII_primalOptimal hP hpv
  have hD2 := stsc_stepII_dualOptimal hD ht
  have hdiff := superAvOutput_sub_superAvInput_eq_stscObj D o κ (t • v) (t • u) γ (t * w)
  have hmul : κ * (t * w) = t * (κ * w) := by ring
  refine ⟨hP2, hD2, hpv1, by simpa using tapObj_smul t 1 (Q := Q) (P := P), stscObj_smul κ t w,
    stscObj_eq_tapObj_of_optimal hP2 hD2, ?_, ?_⟩
  · rw [← hdiff, hpv1, hmul, superAvInput_smul]
    exact ⟨fun hlt ↦ pos_of_mul_pos_right (by linarith) ht.le, fun hp ↦ by linarith [mul_pos ht hp]⟩
  · rw [stscEfficiency_def, stscEfficiency_def, hmul, superAvOutput_smul, superAvInput_smul,
      mul_div_mul_left _ _ ht.ne']

end StepIIScaling

section EfficiencyBounds
variable {I R J : Type*} [Fintype I] [Fintype R]

/-- Repaired super-efficiency lower bound for `sPT`: when `0 ≤ sptVirtualGap` and `0 < pvInput`,
`1 ≤ ptEfficiency` (and `1 < ptEfficiency` iff `0 < sptVirtualGap`). -/
theorem spt_efficiency_ge_one {D : DecisionMatrix I R J} {v : I → ℝ} {u : R → ℝ} {o : J}
    (hgap : 0 ≤ sptVirtualGap D v u o) (hα : 0 < pvInput D v o) :
    1 ≤ ptEfficiency D v u o ∧ (0 < sptVirtualGap D v u o ↔ 1 < ptEfficiency D v u o) := by
  rw [sptVirtualGap_def] at hgap ⊢; rw [ptEfficiency_def]
  exact ⟨(one_le_div hα).mpr (by linarith),
    ⟨fun hp ↦ (one_lt_div hα).mpr (by linarith),
      fun hlt ↦ by have := (one_lt_div hα).mp hlt; linarith⟩⟩

/-- Step II optimal `sPT` efficiency bound under `0 ≤ τ` and `0 < pvInput D v o`. -/
theorem spt_stepII_efficiency_ge_one [Fintype J] [DecidableEq J] {D : DecisionMatrix I R J}
    {o : J} {τ : ℝ} (hτ : 0 ≤ τ) {v : I → ℝ} {u : R → ℝ} (hOpt : IsSPTPrimalOptimal D o τ v u)
    (hα : 0 < pvInput D v o) : 1 ≤ ptEfficiency D v u o := by
  have hle := hOpt.gap_le (sptPrimal_zero_feasible D o hτ)
  exact (spt_efficiency_ge_one (by simpa [sptVirtualGap_def, pvInput_def, pvOutput_def] using hle)
    hα).1

/-- Repaired super-efficiency lower bound for `sTSc` when `0 ≤ stscObj` and `0 < superAvInput`. -/
theorem stsc_efficiency_ge_one {D : DecisionMatrix I R J} {o : J} {κ γ w : ℝ}
    {v : I → ℝ} {u : R → ℝ} (hobj : 0 ≤ stscObj D o κ v u w)
    (hα : 0 < superAvInput D v γ (κ * w) o) : 1 ≤ stscEfficiency D v u γ (κ * w) o := by
  rw [stscEfficiency_def]
  exact (one_le_div hα).mpr (by linarith [superAvOutput_sub_superAvInput_eq_stscObj D o κ v u γ w])

/-- Repaired strict super-efficiency lower bound for `sTSc` when `0 < stscObj` and
`0 < superAvInput`. -/
theorem stsc_efficiency_gt_one {D : DecisionMatrix I R J} {o : J} {κ γ w : ℝ}
    {v : I → ℝ} {u : R → ℝ} (hobj : 0 < stscObj D o κ v u w)
    (hα : 0 < superAvInput D v γ (κ * w) o) : 1 < stscEfficiency D v u γ (κ * w) o := by
  rw [stscEfficiency_def]
  exact (one_lt_div hα).mpr (by linarith [superAvOutput_sub_superAvInput_eq_stscObj D o κ v u γ w])

end EfficiencyBounds

end Papers.arxiv_2406_06090.VirtualGapAnalysis
