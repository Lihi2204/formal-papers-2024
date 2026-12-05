module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Brüning, Anne Driemel, Alperen
   Ergür, Heiko Röglin, "On the number of iterations of the DBA algorithm", arXiv:2401.05841,
   https://arxiv.org/abs/2401.05841. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05841.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2401_05841.OleinikThom

/-!
# Worst-Case and Geometric Upper Bounds for DBA (`arXiv:2401.05841`, Section 2)

This module formalizes Section 2 of Brüning–Driemel–Ergür–Röglin (`main.tex:180-291`)
unconditionally under standard Lean axioms:

## Main results

* `totalWarpingDist_eq_inertia_add`: the parallel-axis / inertia identity
  `Ψ_π(x) = I_π + ∑_i |S_i(π)| · ‖x_i - c_i(π)‖²` (`main.tex:258`).
* `dba_cell_visit_at_most_once`: **Lemma `lem:cell_visit`** (`main.tex:217-219`).
* `card_irredundantWarpingPaths_le`: **Observation `obs:countingwarpingpaths`**
  (`main.tex:236-238`), together with `nonunique_optimal_warpingPaths_counterexample` showing that
  without tie-breaking / irredundancy, all `3 > 2` Delannoy paths at `m = k = 2` are optimal.
* `warpingDiffFamily_components_bound`: **Lemma `arrangement`** (`main.tex:232-234`).
* `dba_worstcase_iterations_bound`, `dbaMaxSteps_le_exp_bound`: **Theorem `thm:worstcasebound`**
  (`main.tex:246-248`) and the `O((2n)^{dk} 2^{8mdk²})` corollary used in Section 3.
* `inertia_le_of_isNormalized`: **Lemma `normalization`** (`main.tex:264-266`).
* `dba_steps_le_of_normalized_separated`: **Theorem `niceupperbound`** (`main.tex:273-276`).
-/

public section

namespace Papers.arxiv_2401_05841

open scoped BigOperators RealInnerProductSpace

/-! ### Part 1: Inertia Identity and Strict Monotonicity Along DBA Runs (`main.tex:255-258`) -/

/-- Parallel-axis / inertia identity for a single cluster `S` in `EuclideanSpace ℝ (Fin d)`:
`∑_{p ∈ S} ‖y_p - x‖² = ∑_{p ∈ S} (‖y_p‖² - ‖c‖²) + |S| · ‖x - c‖²` where `c` is the mean of `S`. -/
private theorem sum_sqEuclidDist_eq_inertia_add {d : ℕ} {α : Type*} (S : Finset α)
    (y : α → EuclideanSpace ℝ (Fin d)) (hS : S.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    let c : EuclideanSpace ℝ (Fin d) := (S.card : ℝ)⁻¹ • ∑ p ∈ S, y p
    ∑ p ∈ S, sqEuclidDist (y p) x =
      (∑ p ∈ S, (‖y p‖ ^ 2 - ‖c‖ ^ 2)) + (S.card : ℝ) * sqEuclidDist x c := by
  intro c
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  have hsum_y : ∑ p ∈ S, y p = (S.card : ℝ) • c := by
    dsimp only [c]; rw [smul_smul, mul_inv_cancel₀ hcard, one_smul]
  have hexp : ∀ u v : EuclideanSpace ℝ (Fin d),
      sqEuclidDist u v = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := fun u v ↦ by
    rw [sqEuclidDist_eq_norm_sq, norm_sub_sq_real]
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← sum_inner, hsum_y, real_inner_smul_left, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, real_inner_comm c x]
  ring

/-- **Inertia identity** (`main.tex:258`): for `0 < n` and any valid assignment map `π`,
`Ψ_π(x) = I_π + ∑_{i : Fin k} |S_i(π)| · ‖x_i - c_i(π)‖²`. -/
theorem totalWarpingDist_eq_inertia_add {d n m k : ℕ} (hn : 0 < n)
    (X : PointSeqInstance d n m) (π : AssignmentMap n m k) (x : PointSeq d k) :
    totalWarpingDist X π x =
      inertia X π + ∑ i : Fin k, ((clusterIndices π i).card : ℝ) *
        sqEuclidDist (x i) (meanCenter X π i) := by
  rw [totalWarpingDist_eq_sum_clusterIndices, inertia_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : (clusterIndices π i).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le hn (le_card_clusterIndices π i))
  simpa only [meanCenter_eq_smul_sum] using
    sum_sqEuclidDist_eq_inertia_add (clusterIndices π i) (fun p ↦ X p.1 p.2) hne (x i)

/-- At `x = C_π`, the total warping distance equals the inertia (`main.tex:257`). -/
theorem totalWarpingDist_meanSeq_eq_inertia {d n m k : ℕ} (hn : 0 < n)
    (X : PointSeqInstance d n m) (π : AssignmentMap n m k) :
    totalWarpingDist X π (meanSeq X π) = inertia X π := by
  rw [totalWarpingDist_eq_inertia_add hn]
  have h0 : ∑ i : Fin k, ((clusterIndices π i).card : ℝ) *
      sqEuclidDist (meanSeq X π i) (meanCenter X π i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [meanSeq_apply, sqEuclidDist_eq_zero_iff]
  rw [h0, add_zero]

/-- The inertia `I_π` is nonnegative whenever `0 < n`. -/
theorem inertia_nonneg {d n m k : ℕ} (hn : 0 < n)
    (X : PointSeqInstance d n m) (π : AssignmentMap n m k) : 0 ≤ inertia X π := by
  rw [← totalWarpingDist_meanSeq_eq_inertia hn]
  exact totalWarpingDist_nonneg X π (meanSeq X π)

/-- Mean optimality (`main.tex:256`): `Ψ_π(C_π) ≤ Ψ_π(x)` for every center sequence `x`. -/
theorem totalWarpingDist_meanSeq_le {d n m k : ℕ} (hn : 0 < n)
    (X : PointSeqInstance d n m) (π : AssignmentMap n m k) (x : PointSeq d k) :
    totalWarpingDist X π (meanSeq X π) ≤ totalWarpingDist X π x := by
  rw [totalWarpingDist_meanSeq_eq_inertia hn, totalWarpingDist_eq_inertia_add hn]
  have hnn : 0 ≤ ∑ i : Fin k, ((clusterIndices π i).card : ℝ) *
      sqEuclidDist (x i) (meanCenter X π i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (sqEuclidDist_nonneg _ _)
  linarith

/-- Along any DBA run (`0 < n`), the potential `j ↦ Ψ_{π_j}(C_{π_j})` is strictly decreasing. -/
theorem totalWarpingDist_meanSeq_strictAnti {d n m k T : ℕ} (hn : 0 < n)
    {X : PointSeqInstance d n m} (run : DBARun X k T) :
    StrictAnti (fun j : Fin (T +
      1) ↦ totalWarpingDist X (run.assign j) (meanSeq X (run.assign j))) := by
  refine Fin.strictAnti_iff_succ_lt.mpr fun j ↦ ?_
  calc totalWarpingDist X (run.assign j.succ) (meanSeq X (run.assign j.succ))
      ≤ totalWarpingDist X (run.assign j.succ) (meanSeq X (run.assign j.castSucc)) :=
        totalWarpingDist_meanSeq_le hn X _ _
    _ < totalWarpingDist X (run.assign j.castSucc) (meanSeq X (run.assign j.castSucc)) :=
        run.strict_decrease j

/-! ### Part 2: Lemma `lem:cell_visit` (`main.tex:217-228`) -/

/-- **Lemma `lem:cell_visit`** (`main.tex:217-219`): An irredundant DBA run does not visit any
connected component of the realizable sign conditions of `warpingDiffFamily X` more than once
among its non-final iterates `0, ..., T - 1` (i.e. except possibly the very last converged step). -/
theorem dba_cell_visit_at_most_once {d n m k T : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 0 < k)
    {X : PointSeqInstance d n m} (run : DBARun X k T) (hirr : run.IsIrredundant)
    {i j : Fin T} (hij : i < j) :
    connectedComponentIn
      (signConditionSet (warpingDiffFamily X)
        (polySignVector (warpingDiffFamily X) (flattenSeq (meanSeq X (run.assign i.castSucc)))))
      (flattenSeq (meanSeq X (run.assign i.castSucc))) ≠
    connectedComponentIn
      (signConditionSet (warpingDiffFamily X)
        (polySignVector (warpingDiffFamily X) (flattenSeq (meanSeq X (run.assign j.castSucc)))))
      (flattenSeq (meanSeq X (run.assign j.castSucc))) := by
  intro heq
  set xi := flattenSeq (meanSeq X (run.assign i.castSucc))
  set xj := flattenSeq (meanSeq X (run.assign j.castSucc))
  have hxj_mem : xj ∈ connectedComponentIn
      (signConditionSet (warpingDiffFamily X) (polySignVector (warpingDiffFamily X) xi)) xi := by
    rw [heq]; exact mem_connectedComponentIn (mem_signConditionSet_iff.mpr rfl)
  have hsign : polySignVector (warpingDiffFamily X) xj = polySignVector (warpingDiffFamily X) xi :=
    mem_signConditionSet_iff.mp (connectedComponentIn_subset _ _ hxj_mem)
  -- Show `run.assign i.succ` is ALSO optimal for `meanSeq X (run.assign j.castSucc)`!
  have hopt_j : IsOptimalAssignment X (meanSeq X (run.assign j.castSucc)) (run.assign i.succ) := by
    rw [isOptimalAssignment_iff]
    intro r
    rw [isOptimalWarpingPath_iff]
    intro w'
    obtain ⟨w₀, hw₀_irr, hw₀_opt⟩ :=
      exists_irredundant_isOptimalWarpingPath hm hk (X r) (meanSeq X (run.assign j.castSucc))
    let idx : WarpingDiffIdx n m k :=
      (r, ⟨run.assign i.succ r, (AssignmentMap.isIrredundant_iff.mp
        (DBARun.isIrredundant_iff.mp hirr i.succ)) r⟩, ⟨w₀, hw₀_irr⟩)
    have hi_le : MvPolynomial.eval xi (warpingDiffFamily (k := k) X idx) ≤ 0 := by
      rw [eval_warpingDiffFamily]
      have hopt_i := isOptimalWarpingPath_iff.mp
        (isOptimalAssignment_iff.mp (run.optimal_step i) r) w₀
      linarith
    have hsi_ne_pos : polySignVector (warpingDiffFamily (k := k) X) xi idx ≠ 1 := by
      intro hpos
      rw [polySignVector_apply] at hpos
      rcases lt_trichotomy (MvPolynomial.eval xi (warpingDiffFamily (k := k) X idx)) 0 with
        h | h | h
      · rw [sign_neg h] at hpos; exact absurd hpos (by decide)
      · rw [h, sign_zero] at hpos; exact absurd hpos (by decide)
      · linarith
    have hsj_ne_pos : polySignVector (warpingDiffFamily (k := k) X) xj idx ≠ 1 := by
      rwa [congrFun hsign idx]
    have hj_le : MvPolynomial.eval xj (warpingDiffFamily (k := k) X idx) ≤ 0 := by
      by_contra hgt
      have hpos : polySignVector (warpingDiffFamily (k := k) X) xj idx = 1 := by
        rw [polySignVector_apply]; exact sign_pos (not_le.mp hgt)
      exact hsj_ne_pos hpos
    rw [eval_warpingDiffFamily] at hj_le
    have h1 : warpingCost (X r) (meanSeq X (run.assign j.castSucc)) (run.assign i.succ r) ≤
        warpingCost (X r) (meanSeq X (run.assign j.castSucc)) w₀ := by linarith
    exact h1.trans (isOptimalWarpingPath_iff.mp hw₀_opt w')
  -- Split on `j.val = i.val + 1` vs `i.val + 1 < j.val`:
  by_cases hsucc : j.val = i.val + 1
  · have hjeq : j.castSucc = i.succ := Fin.ext hsucc
    have hdec := run.strict_decrease j
    rw [hjeq] at hdec
    have hle := hopt_j.totalWarpingDist_le (run.assign j.succ)
    rw [hjeq] at hle
    linarith
  · have hlt_idx : i.succ < j.castSucc := by
      change i.val + 1 < j.val
      have : i.val < j.val := hij
      omega
    have hanti := totalWarpingDist_meanSeq_strictAnti hn run hlt_idx
    have hle1 := totalWarpingDist_meanSeq_le hn X (run.assign i.succ)
      (meanSeq X (run.assign j.castSucc))
    have hle2 := hopt_j.totalWarpingDist_le (run.assign j.castSucc)
    linarith

/-- Consequence of Lemma `lem:cell_visit`: every irredundant `T`-step DBA run satisfies
`T ≤ (signConditionComponents (warpingDiffFamily (k := k) X)).ncard`. -/
theorem dba_steps_le_signConditionComponents {d n m k T : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 0 < k)
    {X : PointSeqInstance d n m} (run : DBARun X k T) (hirr : run.IsIrredundant) :
    T ≤ (signConditionComponents (warpingDiffFamily (k := k) X)).ncard := by
  let cell : Fin T → Set ((Fin k × Fin d) → ℝ) := fun i ↦
    connectedComponentIn
      (signConditionSet (warpingDiffFamily (k := k) X)
        (polySignVector (warpingDiffFamily (k := k) X)
          (flattenSeq (meanSeq X (run.assign i.castSucc)))))
      (flattenSeq (meanSeq X (run.assign i.castSucc)))
  have hinj : Function.Injective cell := by
    intro i j heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (dba_cell_visit_at_most_once hn hm hk run hirr hlt)
    · rfl
    · exact absurd heq.symm (dba_cell_visit_at_most_once hn hm hk run hirr hgt)
  calc T = (Set.range cell).ncard := by
        rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    _ ≤ (signConditionComponents (warpingDiffFamily (k := k) X)).ncard :=
        Set.ncard_le_ncard
          (Set.range_subset_iff.mpr fun i ↦ mem_signConditionComponents_iff.mpr ⟨_, rfl⟩)
          (finite_signConditionComponents (warpingDiffFamily (k := k) X))

/-! ### Part 3: Observation `obs:countingwarpingpaths` (`main.tex:236-242`) -/

/-- Step codes along a warping path: `0` = `(1, 0)` (right), `1` = `(0, 1)` (up), `2` = `(1, 1)`. -/
private def warpingStepCode {m₁ m₂ : ℕ} (a b : Fin m₁ × Fin m₂) : Fin 3 :=
  if b.1.val = a.1.val + 1 then
    if b.2.val = a.2.val + 1 then 2 else 0
  else 1

/-- Extract the list of step codes `0, 1, 2` from a list of grid vertices. -/
private def stepCodes : ∀ {m₁ m₂ : ℕ}, List (Fin m₁ × Fin m₂) → List (Fin 3)
  | _, _, [] => []
  | _, _, [_] => []
  | _, _, a :: b :: rest => warpingStepCode a b :: stepCodes (b :: rest)

/-- Encode step codes into `{R, U}`-lattice steps (`true = R`, `false = U`, `D ↦ [true, false]`). -/
private def encodeSteps : List (Fin 3) → List Bool
  | [] => []
  | c :: rest =>
    match c with
    | 0 => true :: encodeSteps rest
    | 1 => false :: encodeSteps rest
    | 2 => true :: false :: encodeSteps rest

/-- Greedy left-to-right decoder inverse to `encodeSteps` on L-turn-free (`¬(0, 1)`) step lists. -/
private def decodeSteps : List Bool → List (Fin 3)
  | [] => []
  | true :: false :: rest => 2 :: decodeSteps rest
  | true :: rest => 0 :: decodeSteps rest
  | false :: rest => 1 :: decodeSteps rest

private theorem decodeSteps_encodeSteps : ∀ (s : List (Fin 3)),
    (∀ r (hr : r + 1 < s.length), ¬(s[r] = 0 ∧ s[r + 1] = 1)) →
    decodeSteps (encodeSteps s) = s
  | [], _ => rfl
  | [c], _ => by fin_cases c <;> rfl
  | c₁ :: c₂ :: rest, hno => by
    have htail : ∀ r (hr : r + 1 < (c₂ :: rest).length),
        ¬((c₂ :: rest)[r] = 0 ∧ (c₂ :: rest)[r + 1] = 1) :=
      fun r hr ↦ hno (r + 1) (by simp at hr ⊢; omega)
    have ih := decodeSteps_encodeSteps (c₂ :: rest) htail
    have h01 : ¬(c₁ = 0 ∧ c₂ = 1) := hno 0 (by simp)
    fin_cases c₁
    · fin_cases c₂
      · simpa [encodeSteps, decodeSteps] using ih
      · exact absurd ⟨rfl, rfl⟩ h01
      · simpa [encodeSteps, decodeSteps] using ih
    · simpa [encodeSteps, decodeSteps] using ih
    · simpa [encodeSteps, decodeSteps] using ih

private theorem stepCodes_getElem {m₁ m₂ : ℕ} :
    ∀ (l : List (Fin m₁ × Fin m₂)) (r : ℕ) (hr : r + 1 < l.length),
      r < (stepCodes l).length ∧
        (stepCodes l)[r]'(by
          induction l generalizing r with
          | nil => simp at hr
          | cons a l ih =>
            cases l with
            | nil => simp at hr
            | cons b t =>
              cases r with
              | zero => simp [stepCodes]
              | succ r' =>
                simp only [stepCodes, List.length_cons]
                exact Nat.succ_lt_succ (ih r' (by simp only [List.length_cons] at hr ⊢; omega))) =
        warpingStepCode l[r] l[r + 1]
  | [], _, hr => by simp at hr
  | [_], _, hr => by simp at hr
  | a :: b :: rest, 0, _ => ⟨by simp [stepCodes], by simp [stepCodes]⟩
  | a :: b :: rest, r + 1, hr => by
    have ih := stepCodes_getElem (b :: rest) r (by simp only [List.length_cons] at hr ⊢; omega)
    exact ⟨by simp only [stepCodes, List.length_cons]; exact Nat.succ_lt_succ ih.1,
      by simp only [stepCodes, List.getElem_cons_succ]; exact ih.2⟩

private theorem stepCodes_length {m₁ m₂ : ℕ} :
    ∀ (l : List (Fin m₁ × Fin m₂)), l ≠ [] → (stepCodes l).length = l.length - 1
  | [], h => absurd rfl h
  | [_], _ => by simp [stepCodes]
  | _ :: b :: rest, _ => by
    have ih := stepCodes_length (b :: rest) (List.cons_ne_nil _ _)
    simp only [stepCodes, List.length_cons] at ih ⊢
    omega

private theorem stepCodes_inj {m₁ m₂ : ℕ} :
    ∀ (l₁ l₂ : List (Fin m₁ × Fin m₂)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      l₁.IsChain IsWarpingStep → l₂.IsChain IsWarpingStep →
      l₁.head h₁ = l₂.head h₂ → stepCodes l₁ = stepCodes l₂ → l₁ = l₂
  | [], _, h₁, _, _, _, _, _ => absurd rfl h₁
  | _, [], _, h₂, _, _, _, _ => absurd rfl h₂
  | [a], [b], _, _, _, _, hhd, _ => by simp only [List.head_cons] at hhd; rw [hhd]
  | [_], _ :: _ :: _, _, _, _, _, _, hsc => by simp [stepCodes] at hsc
  | _ :: _ :: _, [_], _, _, _, _, _, hsc => by simp [stepCodes] at hsc
  | a₁ :: b₁ :: t₁, a₂ :: b₂ :: t₂, _, _, hc₁, hc₂, hhd, hsc => by
    simp only [List.head_cons] at hhd
    subst hhd
    simp only [stepCodes, List.cons.injEq] at hsc
    have hs₁ : IsWarpingStep a₁ b₁ := List.isChain_cons_cons.mp hc₁ |>.1
    have hs₂ : IsWarpingStep a₁ b₂ := List.isChain_cons_cons.mp hc₂ |>.1
    have hb : b₁ = b₂ := by
      have hcode := hsc.1
      unfold warpingStepCode at hcode
      rcases (isWarpingStep_iff _ _).mp hs₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases (isWarpingStep_iff _ _).mp hs₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
        simp [h1a, h1b, h2a, h2b] at hcode
      · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    subst hb
    congr 1
    exact stepCodes_inj (b₁ :: t₁) (b₁ :: t₂) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (List.isChain_cons_cons.mp hc₁).2 (List.isChain_cons_cons.mp hc₂).2 rfl hsc.2

private theorem encodeSteps_counts {m₁ m₂ : ℕ} :
    ∀ (l : List (Fin m₁ × Fin m₂)) (hl : l ≠ []), l.IsChain IsWarpingStep →
      (encodeSteps (stepCodes l)).count true = (l.getLast hl).1.val - (l.head hl).1.val ∧
      (encodeSteps (stepCodes l)).count false = (l.getLast hl).2.val - (l.head hl).2.val ∧
      (l.head hl).1.val ≤ (l.getLast hl).1.val ∧
      (l.head hl).2.val ≤ (l.getLast hl).2.val
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => by simp [stepCodes, encodeSteps]
  | a :: b :: rest, _, hc => by
    have hstep := (List.isChain_cons_cons.mp hc).1
    have ih := encodeSteps_counts (b :: rest) (List.cons_ne_nil _ _)
      (List.isChain_cons_cons.mp hc).2
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b rest)] at ih ⊢
    simp only [stepCodes]
    rcases (isWarpingStep_iff _ _).mp hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hcode : warpingStepCode a b = 1 := by simp [warpingStepCode, h1]
      rw [hcode]; simp [encodeSteps]; omega
    · have hcode : warpingStepCode a b = 0 := by simp [warpingStepCode, h1, h2]
      rw [hcode]; simp [encodeSteps]; omega
    · have hcode : warpingStepCode a b = 2 := by simp [warpingStepCode, h1, h2]
      rw [hcode]; simp [encodeSteps]; omega

/-- **Observation `obs:countingwarpingpaths` (binomial bound)** (`main.tex:236-238`):
`|W*_{m, k}| ≤ Nat.choose (m + k - 2) (m - 1)` for all `m, k : ℕ`. -/
theorem card_irredundantWarpingPaths_le_choose (m k : ℕ) :
    (irredundantWarpingPaths m k).card ≤ Nat.choose (m + k - 2) (m - 1) := by
  have henc_len : ∀ w : WarpingPath m k,
      (encodeSteps (stepCodes w.toList)).length = m + k - 2 ∧
      (encodeSteps (stepCodes w.toList)).count true = m - 1 := by
    intro w
    obtain ⟨hc1, hc2, _, _⟩ := encodeSteps_counts w.toList w.nonempty w.chain
    have hlen : ∀ L : List Bool, L.length = L.count true + L.count false := by
      intro L
      induction L with
      | nil => simp
      | cons b t ih => cases b <;> simp <;> omega
    have hlen' := hlen (encodeSteps (stepCodes w.toList))
    have hhd1 := w.head_eq.1; have hhd2 := w.head_eq.2
    have hlt1 := w.last_eq.1; have hlt2 := w.last_eq.2
    omega
  let enc : WarpingPath m k → Finset (Fin (m + k - 2)) := fun w ↦
    Finset.univ.filter fun i : Fin (m + k - 2) ↦
      (encodeSteps (stepCodes w.toList))[i.val]'(by rw [(henc_len w).1]; exact i.isLt) = true
  have henc_card : ∀ w : WarpingPath m k, (enc w).card = m - 1 := by
    intro w
    obtain ⟨hlen, hct⟩ := henc_len w
    have hlist_count : ∀ (L : List Bool),
        (Finset.univ.filter fun i : Fin L.length ↦ L[i.val] = true).card = L.count true := by
      intro L
      induction L with
      | nil => simp
      | cons b t ih =>
        rw [Finset.card_filter]
        change (∑ i : Fin (t.length + 1), if (b :: t)[i.val] = true then 1 else 0) = _
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
          List.count_cons]
        rw [← Finset.card_filter, ih]
        cases b
        · simp
        · simp; omega
    let L := encodeSteps (stepCodes w.toList)
    have hLlen : L.length = m + k - 2 := hlen
    have hbi : (enc w).card = (Finset.univ.filter fun i : Fin L.length ↦ L[i.val] = true).card := by
      refine Finset.card_bij (fun (i : Fin (m + k - 2)) _ ↦ (⟨i.val, by omega⟩ : Fin L.length))
        (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi ↦ ?_)
      · simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · refine ⟨⟨i.val, by omega⟩, ?_, Fin.ext rfl⟩
        simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
    rw [hbi, hlist_count L, hct]
  have henc_inj : Set.InjOn enc (irredundantWarpingPaths m k) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hirr₁ : w₁.IsIrredundant := mem_irredundantWarpingPaths_iff.mp hw₁
    have hirr₂ : w₂.IsIrredundant := mem_irredundantWarpingPaths_iff.mp hw₂
    have hL_eq : encodeSteps (stepCodes w₁.toList) = encodeSteps (stepCodes w₂.toList) := by
      obtain ⟨hl1, _⟩ := henc_len w₁; obtain ⟨hl2, _⟩ := henc_len w₂
      refine List.ext_getElem (by omega) fun i hi1 hi2 ↦ ?_
      have hmem : (⟨i, by omega⟩ : Fin (m + k - 2)) ∈ enc w₁ ↔
          (⟨i, by omega⟩ : Fin (m + k - 2)) ∈ enc w₂ := by rw [heq]
      simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : (encodeSteps (stepCodes w₁.toList))[i] <;>
        cases h2 : (encodeSteps (stepCodes w₂.toList))[i] <;> simp_all
    have hno_lturn : ∀ (w : WarpingPath m k), w.IsIrredundant →
        ∀ r (hr : r + 1 < (stepCodes w.toList).length),
          ¬((stepCodes w.toList)[r] = 0 ∧ (stepCodes w.toList)[r + 1] = 1) := by
      intro w hirr r hr ⟨h0, h1⟩
      have hlen := stepCodes_length w.toList w.nonempty
      have hr2 : r + 2 < w.toList.length := by omega
      have hs0 := (stepCodes_getElem w.toList r (by omega)).2
      have hs1 := (stepCodes_getElem w.toList (r + 1) (by omega)).2
      rw [h0] at hs0; rw [h1] at hs1
      have hst0 := (isWarpingStep_iff _ _).mp (List.isChain_iff_getElem.mp w.chain r (by omega))
      have hst1 := (isWarpingStep_iff _ _).mp
        (List.isChain_iff_getElem.mp w.chain (r + 1) (by omega))
      unfold warpingStepCode at hs0 hs1
      rcases hst0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ | ⟨a0, b0⟩ <;>
        rcases hst1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        simp [a0, b0, a1, b1] at hs0 hs1
      have hfin := (w.isIrredundant_iff_fin.mp hirr) ⟨r, by omega⟩
      dsimp only at hfin
      have heq_idx : w.toList[r + 2] = w.toList[r + 1 + 1] := rfl
      exact hfin ⟨by rw [heq_idx]; omega, by rw [heq_idx]; omega⟩
    have hsc_eq : stepCodes w₁.toList = stepCodes w₂.toList := by
      rw [← decodeSteps_encodeSteps _ (hno_lturn w₁ hirr₁), hL_eq,
        decodeSteps_encodeSteps _ (hno_lturn w₂ hirr₂)]
    have hhd : w₁.toList.head w₁.nonempty = w₂.toList.head w₂.nonempty :=
      Prod.ext (Fin.ext (by rw [w₁.head_eq.1, w₂.head_eq.1]))
        (Fin.ext (by rw [w₁.head_eq.2, w₂.head_eq.2]))
    exact WarpingPath.ext (stepCodes_inj w₁.toList w₂.toList w₁.nonempty w₂.nonempty
      w₁.chain w₂.chain hhd hsc_eq)
  have hsub : (irredundantWarpingPaths m k).image enc ⊆
      (Finset.univ : Finset (Fin (m + k - 2))).powersetCard (m - 1) := by
    intro S hS
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, henc_card w⟩
  calc (irredundantWarpingPaths m k).card
      = ((irredundantWarpingPaths m k).image enc).card :=
        (Finset.card_image_of_injOn henc_inj).symm
    _ ≤ ((Finset.univ : Finset (Fin (m + k - 2))).powersetCard (m - 1)).card :=
        Finset.card_le_card hsub
    _ = Nat.choose (m + k - 2) (m - 1) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Hockey-stick identity `∑_{j=0}^a C(j + b, b) = C(a + b + 1, b + 1)`. -/
private theorem sum_choose_hockey (a b : ℕ) :
    ∑ j ∈ Finset.range (a + 1), Nat.choose (j + b) b = Nat.choose (a + b + 1) (b + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, show a + 1 + b = a + b + 1 by omega]
    rw [show a + b + 1 + 1 = (a + b + 1) + 1 by omega, Nat.choose_succ_succ (a + b + 1) b,
      add_comm]

/-- Elementary binomial bound `Nat.choose (a + b) b ≤ (a + 1) ^ b`. -/
private theorem choose_add_le_pow (a b : ℕ) : Nat.choose (a + b) b ≤ (a + 1) ^ b := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = a + b + 1 by omega, ← sum_choose_hockey]
    calc ∑ j ∈ Finset.range (a + 1), Nat.choose (j + b) b
        ≤ ∑ j ∈ Finset.range (a + 1), (j + 1) ^ b := Finset.sum_le_sum fun j _ ↦ ih j
      _ ≤ ∑ _j ∈ Finset.range (a + 1), (a + 1) ^ b :=
          Finset.sum_le_sum fun j hj ↦
            Nat.pow_le_pow_left (by simp only [Finset.mem_range] at hj; omega) b
      _ = (a + 1) ^ (b + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ']

/-- **Observation `obs:countingwarpingpaths` (full inequality)** (`main.tex:236-238`):
`|W*_{m, k}| ≤ Nat.choose (m + k - 2) (m - 1) ≤ min (m ^ (k - 1)) (k ^ (m - 1))`. -/
theorem card_irredundantWarpingPaths_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (irredundantWarpingPaths m k).card ≤ Nat.choose (m + k - 2) (m - 1) ∧
    Nat.choose (m + k - 2) (m - 1) ≤ min (m ^ (k - 1)) (k ^ (m - 1)) := by
  refine ⟨card_irredundantWarpingPaths_le_choose m k, le_min ?_ ?_⟩
  · have h1 : Nat.choose (m + k - 2) (m - 1) = Nat.choose ((m - 1) + (k - 1)) (k - 1) := by
      rw [show m + k - 2 = (m - 1) + (k - 1) by omega, Nat.choose_symm_add]
    rw [h1]
    simpa [Nat.sub_add_cancel hm] using choose_add_le_pow (m - 1) (k - 1)
  · have h1 : Nat.choose (m + k - 2) (m - 1) = Nat.choose ((k - 1) + (m - 1)) (m - 1) := by
      congr 1; omega
    rw [h1]
    simpa [Nat.sub_add_cancel hk] using choose_add_le_pow (k - 1) (m - 1)

/-- Formalization note witness (`main.tex:147,236-242`): for `m = k = 2` and constant zero
sequences `γ₁ = γ₂ = (0, 0)` in `ℝ¹`, all `3` Delannoy warping paths (including the two L-turn
paths) are optimal (`warpingCost = 0`), showing that `|W*_{m, k}| ≤ C(m+k-2, m-1) = 2` strictly
requires restricting to irredundant (or uniquely optimal) warping paths rather than all tied
optimal paths. -/
theorem nonunique_optimal_warpingPaths_counterexample :
    ∃ (γ₁ γ₂ : PointSeq 1 2) (S : Finset (WarpingPath 2 2)),
      S.card = 3 ∧ ∀ w ∈ S, IsOptimalWarpingPath γ₁ γ₂ w := by
  let γ : PointSeq 1 2 := fun _ ↦ 0
  let p00 : Fin 2 × Fin 2 := (0, 0)
  let p01 : Fin 2 × Fin 2 := (0, 1)
  let p10 : Fin 2 × Fin 2 := (1, 0)
  let p11 : Fin 2 × Fin 2 := (1, 1)
  let wD : WarpingPath 2 2 :=
    ⟨[p00, p11], by decide, by decide, by decide, by decide⟩
  let wRU : WarpingPath 2 2 :=
    ⟨[p00, p10, p11], by decide, by decide, by decide, by decide⟩
  let wUR : WarpingPath 2 2 :=
    ⟨[p00, p01, p11], by decide, by decide, by decide, by decide⟩
  have h12 : wD ≠ wRU := by intro h; have := congrArg WarpingPath.toList h; simp [wD, wRU] at this
  have h13 : wD ≠ wUR := by intro h; have := congrArg WarpingPath.toList h; simp [wD, wUR] at this
  have h23 : wRU ≠ wUR := by
    intro h; have := congrArg WarpingPath.toList h
    simp [wRU, wUR, p10, p01] at this
  refine ⟨γ, γ, {wD, wRU, wUR}, ?_, fun w _ ↦ ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  · rw [isOptimalWarpingPath_iff]
    intro w'
    have h0 : warpingCost γ γ w = 0 := by
      rw [warpingCost_eq_list_sum]
      exact List.sum_eq_zero fun x hx ↦ by
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
        simp [γ, sqEuclidDist_eq_zero_iff]
    rw [h0]
    exact warpingCost_nonneg γ γ w'

/-! ### Part 4: Lemma `arrangement` and Theorem `thm:worstcasebound` (`main.tex:232-248`) -/

/-- **Lemma `arrangement`** (`main.tex:232-234`): There exists a universal constant `C > 0` such
that for all `d, n, m, k ≥ 1` and every input instance `X : PointSeqInstance d n m`, the number of
connected components of realizable sign conditions of `warpingDiffFamily (k := k) X` is at most
`C * (2 * n * |W*_{m, k}|^2) ^ (d * k)`. -/
theorem warpingDiffFamily_components_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d n m k : ℕ}, 1 ≤ d → 1 ≤ n → 1 ≤ m → 1 ≤ k →
        ∀ (X : PointSeqInstance d n m),
          ((signConditionComponents (warpingDiffFamily (k := k) X)).ncard : ℝ) ≤
            C * ((2 * (n : ℝ) * ((irredundantWarpingPaths m k).card : ℝ) ^ 2) ^ (d * k)) := by
  obtain ⟨C, hC_pos, hC⟩ := oleinik_petrovsky_thom_milnor_quadratic_fintype
  refine ⟨C, hC_pos, ?_⟩
  intro d n m k hd hn hm hk X
  have hirr_pos : 1 ≤ (irredundantWarpingPaths m k).card := by
    obtain ⟨w, hw_irr, -⟩ := exists_irredundant_isOptimalWarpingPath hm hk (X ⟨0, hn⟩) (fun _ ↦ 0)
    exact Finset.card_pos.mpr ⟨w, mem_irredundantWarpingPaths_iff.mpr hw_irr⟩
  have hcard_var : Fintype.card (Fin k × Fin d) = d * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hcard_idx : Fintype.card (WarpingDiffIdx n m k) =
      n * (irredundantWarpingPaths m k).card ^ 2 :=
    card_warpingDiffIdx n m k
  have h1 : 1 ≤ Fintype.card (Fin k × Fin d) := by rw [hcard_var]; exact Nat.mul_pos hd hk
  have h2 : 1 ≤ Fintype.card (WarpingDiffIdx n m k) := by
    rw [hcard_idx]; exact Nat.mul_pos hn (Nat.pow_pos hirr_pos)
  have hbound := hC h1 h2 (warpingDiffFamily (k := k) X)
    (totalDegree_warpingDiffFamily_le (k := k) X)
  rw [hcard_var, hcard_idx] at hbound
  push_cast at hbound
  simpa [mul_assoc] using hbound

/-- **Theorem `thm:worstcasebound`** (`main.tex:246-248`): There exists a universal constant
`C > 0` such that for all `d, n, m, k ≥ 1`, every input instance `X : PointSeqInstance d n m`,
and every irredundant `T`-step DBA run on `X`,
`T ≤ C * (2 * n) ^ (d * k) * (Nat.choose (m + k - 2) (m - 1)) ^ (2 * d * k)`. -/
theorem dba_worstcase_iterations_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {d n m k T : ℕ}, 1 ≤ d → 1 ≤ n → 1 ≤ m → 1 ≤ k →
        ∀ {X : PointSeqInstance d n m} (run : DBARun X k T), run.IsIrredundant →
          (T : ℝ) ≤ C * ((2 * (n : ℝ)) ^ (d * k)) *
            ((Nat.choose (m + k - 2) (m - 1) : ℝ) ^ (2 * d * k)) := by
  obtain ⟨C, hC_pos, hC⟩ := warpingDiffFamily_components_bound
  refine ⟨C, hC_pos, ?_⟩
  intro d n m k T hd hn hm hk X run hirr
  have hT_le : (T : ℝ) ≤ ((signConditionComponents (warpingDiffFamily (k := k) X)).ncard : ℝ) := by
    exact_mod_cast dba_steps_le_signConditionComponents hn hm hk run hirr
  have hW_le : ((irredundantWarpingPaths m k).card : ℝ) ≤ (Nat.choose (m + k - 2) (m - 1) : ℝ) := by
    exact_mod_cast card_irredundantWarpingPaths_le_choose m k
  calc (T : ℝ)
      ≤ ((signConditionComponents (warpingDiffFamily (k := k) X)).ncard : ℝ) := hT_le
    _ ≤ C * ((2 * (n : ℝ) * ((irredundantWarpingPaths m k).card : ℝ) ^ 2) ^ (d * k)) :=
        hC hd hn hm hk X
    _ ≤ C * ((2 * (n : ℝ) * (Nat.choose (m + k - 2) (m - 1) : ℝ) ^ 2) ^ (d * k)) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hC_pos.le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hW_le 2)
          (by positivity)
    _ = C * ((2 * (n : ℝ)) ^ (d * k)) *
          ((Nat.choose (m + k - 2) (m - 1) : ℝ) ^ (2 * d * k)) := by
        rw [mul_pow, ← pow_mul, mul_assoc]
        congr 2; ring

/-- Section 3 worst-case bound (`main.tex:352`): for `k ≤ m` (and `d, n, m, k ≥ 1`),
every irredundant `T`-step DBA run satisfies `T ≤ C * (2 * n) ^ (d * k) * 2 ^ (8 * m * d * k ^ 2)`,
and the same bound holds for `dbaMaxSteps k X`. -/
theorem dbaMaxSteps_le_exp_bound :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {d n m k : ℕ}, 1 ≤ d → 1 ≤ n → 1 ≤ m → 1 ≤ k → k ≤ m →
        ∀ (X : PointSeqInstance d n m),
          (dbaMaxSteps k X : ℝ) ≤ C * ((2 * (n : ℝ)) ^ (d * k)) *
            ((2 : ℝ) ^ (8 * m * d * k ^ 2)) := by
  obtain ⟨C, hC_pos, hC⟩ := dba_worstcase_iterations_bound
  refine ⟨max 1 C, le_max_left 1 C, ?_⟩
  intro d n m k hd hn hm hk hkm X
  let B : ℝ := max 1 C * ((2 * (n : ℝ)) ^ (d * k)) * ((2 : ℝ) ^ (8 * m * d * k ^ 2))
  have hT_le_B : ∀ T, (∃ run : DBARun X k T, run.IsIrredundant) → (T : ℝ) ≤ B := by
    rintro T ⟨run, hirr⟩
    have h1 := hC hd hn hm hk run hirr
    have hch_le : Nat.choose (m + k - 2) (m - 1) ≤ 2 ^ (m + k - 2) :=
      Nat.choose_le_two_pow (m + k - 2) (m - 1)
    have hchR : (Nat.choose (m + k - 2) (m - 1) : ℝ) ≤ (2 : ℝ) ^ (m + k - 2) := by
      exact_mod_cast hch_le
    have hexp_le : (m + k - 2) * (2 * d * k) ≤ 8 * m * d * k ^ 2 := by
      have hmk : m + k - 2 ≤ 2 * m := by omega
      have h1' : (m + k - 2) * (2 * d * k) ≤ (2 * m) * (2 * d * k) :=
        Nat.mul_le_mul_right _ hmk
      have h2' : (2 * m) * (2 * d * k) = 4 * m * d * k := by ring
      have h3' : 4 * m * d * k ≤ 8 * m * d * (k * k) := by
        have hk1 : k ≤ k * k := Nat.le_mul_self k
        calc 4 * m * d * k ≤ 4 * m * d * (k * k) := Nat.mul_le_mul_left _ hk1
          _ ≤ 8 * m * d * (k * k) := by
              have : 4 ≤ 8 := by omega
              calc 4 * m * d * (k * k) = 4 * (m * d * (k * k)) := by ring
                _ ≤ 8 * (m * d * (k * k)) := Nat.mul_le_mul_right _ this
                _ = 8 * m * d * (k * k) := by ring
      rw [sq]; omega
    have hpow_le : ((Nat.choose (m + k - 2) (m - 1) : ℝ) ^ (2 * d * k)) ≤
        (2 : ℝ) ^ (8 * m * d * k ^ 2) := by
      calc ((Nat.choose (m + k - 2) (m - 1) : ℝ) ^ (2 * d * k))
          ≤ ((2 : ℝ) ^ (m + k - 2)) ^ (2 * d * k) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hchR _
        _ = (2 : ℝ) ^ ((m + k - 2) * (2 * d * k)) := (pow_mul 2 _ _).symm
        _ ≤ (2 : ℝ) ^ (8 * m * d * k ^ 2) :=
            pow_le_pow_right₀ (by norm_num) hexp_le
    calc (T : ℝ)
        ≤ C * ((2 * (n : ℝ)) ^ (d * k)) *
            ((Nat.choose (m + k - 2) (m - 1) : ℝ) ^ (2 * d * k)) := h1
      _ ≤ max 1 C * ((2 * (n : ℝ)) ^ (d * k)) * ((2 : ℝ) ^ (8 * m * d * k ^ 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))
            hpow_le (by positivity) (by positivity)
  have hle_nat : dbaMaxSteps k X ≤ Nat.floor B :=
    dbaMaxSteps_le fun T run hirr ↦ Nat.le_floor (hT_le_B T ⟨run, hirr⟩)
  exact (Nat.cast_le.mpr hle_nat).trans (Nat.floor_le (by dsimp only [B]; positivity))

/-! ### Part 5: Lemma `normalization` and Theorem `niceupperbound` (`main.tex:264-290`) -/

/-- **Lemma `normalization`** (`main.tex:264-266`): If the input instance `X` satisfies the
normalization property with parameter `B ≥ 0`, then for every valid assignment map `α`,
`I_α ≤ B * n * (m + k)`. -/
theorem inertia_le_of_isNormalized {d n m k : ℕ} {X : PointSeqInstance d n m} {B : ℝ}
    (hB : 0 ≤ B) (hnorm : IsNormalized X B) (α : AssignmentMap n m k) :
    inertia X α ≤ B * (n : ℝ) * ((m : ℝ) + (k : ℝ)) := by
  have hsum_card : ∑ i : Fin k, (clusterIndices α i).card ≤ n * (m + k) := by
    rw [sum_card_clusterIndices]
    calc ∑ j : Fin n, (α j).toList.length
        ≤ ∑ _j : Fin n, (m + k) := Finset.sum_le_sum fun j _ ↦ by
          have := (α j).length_le; omega
      _ = n * (m + k) := by simp
  calc inertia X α
      = ∑ i : Fin k, ∑ p ∈ clusterIndices α i, (‖X p.1 p.2‖ ^ 2 - ‖meanCenter X α i‖ ^ 2) :=
        inertia_eq_sum X α
    _ ≤ ∑ i : Fin k, ∑ _p ∈ clusterIndices α i, B := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦ ?_
        linarith [isNormalized_iff.mp hnorm p.1 p.2, sq_nonneg ‖meanCenter X α i‖]
    _ = B * ((∑ i : Fin k, (clusterIndices α i).card : ℕ) : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ B * ((n * (m + k) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_card) hB
    _ = B * (n : ℝ) * ((m : ℝ) + (k : ℝ)) := by push_cast; ring

/-- **Theorem `niceupperbound`** (`main.tex:273-276`): If `X` satisfies the normalization property
with parameter `B > 0` and the separation property with parameter `ε > 0`, then every `T`-step DBA
run on `X` satisfies `T ≤ B * (m + k) / ε` (in fact `T * ε ≤ B * (m + k)`, and strictly `<`
when `T ≥ 1`). -/
theorem dba_steps_le_of_normalized_separated {d n m k T : ℕ} (hn : 0 < n)
    {X : PointSeqInstance d n m} {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hnorm : IsNormalized X B) (hsep : IsSeparated (k := k) X ε)
    (run : DBARun X k T) :
    (T : ℝ) ≤ B * ((m : ℝ) + (k : ℝ)) / ε := by
  -- Step potential decrease: `I_{π_{j+1}} + n * ε < I_{π_j}` for every `j : Fin T`!
  have hstep : ∀ j : Fin T,
      inertia X (run.assign j.succ) + (n : ℝ) * ε < inertia X (run.assign j.castSucc) := by
    intro j
    have hdec := run.strict_decrease j
    rw [totalWarpingDist_meanSeq_eq_inertia hn, totalWarpingDist_eq_inertia_add hn] at hdec
    have hne : run.assign j.castSucc ≠ run.assign j.succ := by
      intro heq
      have h0 := run.strict_decrease j
      rw [heq] at h0
      exact lt_irrefl _ h0
    have hdist_ge : ε ≤ seqSqDist (meanSeq X (run.assign j.castSucc))
        (meanSeq X (run.assign j.succ)) := isSeparated_iff.mp hsep _ _ hne
    have hsum_ge : (n : ℝ) * seqSqDist (meanSeq X (run.assign j.castSucc))
        (meanSeq X (run.assign j.succ)) ≤
        ∑ i : Fin k, ((clusterIndices (run.assign j.succ) i).card : ℝ) *
          sqEuclidDist (meanSeq X (run.assign j.castSucc) i) (meanCenter X (run.assign j.succ) i)
            := by
      rw [seqSqDist_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [meanSeq_apply]
      have hcard : (n : ℝ) ≤ ((clusterIndices (run.assign j.succ) i).card : ℝ) := by
        exact_mod_cast le_card_clusterIndices (run.assign j.succ) i
      exact mul_le_mul_of_nonneg_right hcard (sqEuclidDist_nonneg _ _)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  -- Telescoping induction on `t ≤ T`: `I_{π_t} + t * (n * ε) ≤ I_{π_0}`!
  have htele : ∀ t (ht : t ≤ T),
      inertia X (run.assign ⟨t, by omega⟩) + (t : ℝ) * ((n : ℝ) * ε) ≤
        inertia X (run.assign ⟨0, by omega⟩) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := hstep ⟨t, by omega⟩
      simp only [Fin.succ_mk, Fin.castSucc_mk] at h2
      push_cast
      linarith
  have hfinal := htele T le_rfl
  have hI_nn : 0 ≤ inertia X (run.assign ⟨T, by omega⟩) := inertia_nonneg hn X _
  have hI0_le : inertia X (run.assign ⟨0, by omega⟩) ≤ B * (n : ℝ) * ((m : ℝ) + (k : ℝ)) :=
    inertia_le_of_isNormalized hB.le hnorm _
  have hprod : (T : ℝ) * ((n : ℝ) * ε) ≤ B * (n : ℝ) * ((m : ℝ) + (k : ℝ)) := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hε]
  nlinarith

/-- Corollary of Theorem `niceupperbound` for `dbaMaxSteps k X`. -/
theorem dbaMaxSteps_le_of_normalized_separated {d n m k : ℕ} (hn : 0 < n)
    {X : PointSeqInstance d n m} {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hnorm : IsNormalized X B) (hsep : IsSeparated (k := k) X ε) :
    (dbaMaxSteps k X : ℝ) ≤ B * ((m : ℝ) + (k : ℝ)) / ε := by
  have hle_nat : dbaMaxSteps k X ≤ Nat.floor (B * ((m : ℝ) + (k : ℝ)) / ε) :=
    dbaMaxSteps_le fun T run _ ↦
      Nat.le_floor (dba_steps_le_of_normalized_separated hn hB hε hnorm hsep run)
  exact (Nat.cast_le.mpr hle_nat).trans (Nat.floor_le (by positivity))

/-! ### Part 6: Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate witness (`d = 2, n = 1, m = 3, k = 2`, 3 distinct points in `ℝ²`)
satisfying `IsNormalized`, `IsSeparated`, and admitting a nontrivial 1-step irredundant DBA run. -/
theorem exists_nontrivial_normalized_separated_dbaRun :
    ∃ (X : PointSeqInstance 2 1 3) (B ε : ℝ) (run : DBARun X 2 1),
      0 < B ∧ 0 < ε ∧ IsNormalized X B ∧ IsSeparated (k := 2) X ε ∧
      run.IsIrredundant ∧ run.IsConverged := by
  -- Non-collinear witness: `q0 = (0, 0), q1 = (3, 0), q2 = (4, 1)` where all warping paths
  -- have distinct means and `wA = [(0,0),(1,0),(2,1)]` steps cleanly to `wB = [(0,0),(1,1),(2,1)]`.
  let q0 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
  let q1 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, 0]
  let q2 : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![4, 1]
  let X' : PointSeqInstance 2 1 3 := fun _ t ↦ match t with | 0 => q0 | 1 => q1 | 2 => q2
  have hsq : ∀ (a b c d : ℝ),
      sqEuclidDist ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b])
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![c, d]) = (a - c) ^ 2 + (b - d) ^ 2 := by
    intro a b c d; rw [sqEuclidDist_eq_sum, Fin.sum_univ_two]; simp
  have hnormX : IsNormalized X' 17 := by
    rw [isNormalized_iff]
    intro j t
    rw [Subsingleton.elim j 0]
    fin_cases t <;>
      simp [X', q0, q1, q2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;> norm_num
  -- Every `w : WarpingPath 3 2` is determined by its subset of `Fin 3 × Fin 2` (`(0,0)` and `(2,1)`
  -- always in `w`):
  -- Classify all valid `w : WarpingPath 3 2` via their `(S₀, S₁)` intervals (5 possible paths
  -- total)!
  let wA : WarpingPath 3 2 := ⟨[(0, 0), (1, 0), (2, 1)], by decide, by decide, by decide, by decide⟩
  let wB : WarpingPath 3 2 := ⟨[(0, 0), (1, 1), (2, 1)], by decide, by decide, by decide, by decide⟩
  let wC : WarpingPath 3 2 :=
    ⟨[(0, 0), (0, 1), (1, 1), (2, 1)], by decide, by decide, by decide, by decide⟩
  let wD : WarpingPath 3 2 :=
    ⟨[(0, 0), (1, 0), (1, 1), (2, 1)], by decide, by decide, by decide, by decide⟩
  let wE : WarpingPath 3 2 :=
    ⟨[(0, 0), (1, 0), (2, 0), (2, 1)], by decide, by decide, by decide, by decide⟩
  have hall_w : ∀ w : WarpingPath 3 2, w = wA ∨ w = wB ∨ w = wC ∨ w = wD ∨ w = wE := by
    intro w
    rcases w with ⟨l, hne, hhd, hlt, hch⟩
    -- Unroll `l` step-by-step from head `(0, 0)` using `IsWarpingStep`!
    cases l with
    | nil => exact absurd rfl hne
    | cons a l1 =>
      have ha : a = (0, 0) := Prod.ext (Fin.ext hhd.1) (Fin.ext hhd.2)
      subst ha
      cases l1 with
      | nil => simp at hlt
      | cons b l2 =>
        have hab := (List.isChain_cons_cons.mp hch).1
        have hch1 := (List.isChain_cons_cons.mp hch).2
        have hb : b = (0, 1) ∨ b = (1, 0) ∨ b = (1, 1) := by
          rcases b with ⟨b1, b2⟩
          fin_cases b1 <;> fin_cases b2 <;> simp [isWarpingStep_iff] at hab ⊢
        rcases hb with rfl | rfl | rfl
        · -- `(0,0) :: (0,1) :: l2`: must go `(1,1)` then `(2,1)`!
          cases l2 with
          | nil => simp at hlt
          | cons c l3 =>
            have hbc := (List.isChain_cons_cons.mp hch1).1
            have hch2 := (List.isChain_cons_cons.mp hch1).2
            have hc : c = (1, 1) := by
              rcases c with ⟨c1, c2⟩
              fin_cases c1 <;> fin_cases c2 <;> simp [isWarpingStep_iff] at hbc ⊢
            subst hc
            cases l3 with
            | nil => simp at hlt
            | cons d l4 =>
              have hcd := (List.isChain_cons_cons.mp hch2).1
              have hch3 := (List.isChain_cons_cons.mp hch2).2
              have hd' : d = (2, 1) := by
                rcases d with ⟨d1, d2⟩
                fin_cases d1 <;> fin_cases d2 <;> simp [isWarpingStep_iff] at hcd ⊢
              subst hd'
              cases l4 with
              | nil => right; right; left; rfl
              | cons e _ =>
                have hde := (List.isChain_cons_cons.mp hch3).1
                rcases e with ⟨e1, e2⟩
                fin_cases e1 <;> fin_cases e2 <;> simp [isWarpingStep_iff] at hde
        · -- `(0,0) :: (1,0) :: l2`: next is `(1,1)`, `(2,0)`, or `(2,1)`!
          cases l2 with
          | nil => simp at hlt
          | cons c l3 =>
            have hbc := (List.isChain_cons_cons.mp hch1).1
            have hch2 := (List.isChain_cons_cons.mp hch1).2
            have hc : c = (1, 1) ∨ c = (2, 0) ∨ c = (2, 1) := by
              rcases c with ⟨c1, c2⟩
              fin_cases c1 <;> fin_cases c2 <;> simp [isWarpingStep_iff] at hbc ⊢
            rcases hc with rfl | rfl | rfl
            · cases l3 with
              | nil => simp at hlt
              | cons d l4 =>
                have hcd := (List.isChain_cons_cons.mp hch2).1
                have hch3 := (List.isChain_cons_cons.mp hch2).2
                have hd' : d = (2, 1) := by
                  rcases d with ⟨d1, d2⟩
                  fin_cases d1 <;> fin_cases d2 <;> simp [isWarpingStep_iff] at hcd ⊢
                subst hd'
                cases l4 with
                | nil => right; right; right; left; rfl
                | cons e _ =>
                  have hde := (List.isChain_cons_cons.mp hch3).1
                  rcases e with ⟨e1, e2⟩
                  fin_cases e1 <;> fin_cases e2 <;> simp [isWarpingStep_iff] at hde
            · cases l3 with
              | nil => simp at hlt
              | cons d l4 =>
                have hcd := (List.isChain_cons_cons.mp hch2).1
                have hch3 := (List.isChain_cons_cons.mp hch2).2
                have hd' : d = (2, 1) := by
                  rcases d with ⟨d1, d2⟩
                  fin_cases d1 <;> fin_cases d2 <;> simp [isWarpingStep_iff] at hcd ⊢
                subst hd'
                cases l4 with
                | nil => right; right; right; right; rfl
                | cons e _ =>
                  have hde := (List.isChain_cons_cons.mp hch3).1
                  rcases e with ⟨e1, e2⟩
                  fin_cases e1 <;> fin_cases e2 <;> simp [isWarpingStep_iff] at hde
            · cases l3 with
              | nil => left; rfl
              | cons e _ =>
                have hde := (List.isChain_cons_cons.mp hch2).1
                rcases e with ⟨e1, e2⟩
                fin_cases e1 <;> fin_cases e2 <;> simp [isWarpingStep_iff] at hde
        · -- `(0,0) :: (1,1) :: l2`: must end with `(2,1)`!
          cases l2 with
          | nil => simp at hlt
          | cons c l3 =>
            have hbc := (List.isChain_cons_cons.mp hch1).1
            have hch2 := (List.isChain_cons_cons.mp hch1).2
            have hc : c = (2, 1) := by
              rcases c with ⟨c1, c2⟩
              fin_cases c1 <;> fin_cases c2 <;> simp [isWarpingStep_iff] at hbc ⊢
            subst hc
            cases l3 with
            | nil => right; left; rfl
            | cons e _ =>
              have hde := (List.isChain_cons_cons.mp hch2).1
              rcases e with ⟨e1, e2⟩
              fin_cases e1 <;> fin_cases e2 <;> simp [isWarpingStep_iff] at hde
  -- Compute exact means for all 5 paths:
  -- `wA`: `((3/2, 0), (4, 1))`; `wB`: `((0, 0), (7/2, 1/2))`;
  -- `wC`: `((0, 0), (7/3, 1/3))`; `wD`: `((3/2, 0), (7/2, 1/2))`; `wE`: `((7/3, 1/3), (4, 1))`.
  -- All 5 mean sequences are pairwise distinct with squared distance `≥ 1/2`!
  let πA : AssignmentMap 1 3 2 := fun _ ↦ wA
  let πB : AssignmentMap 1 3 2 := fun _ ↦ wB
  let πC : AssignmentMap 1 3 2 := fun _ ↦ wC
  let πD : AssignmentMap 1 3 2 := fun _ ↦ wD
  let πE : AssignmentMap 1 3 2 := fun _ ↦ wE
  have hmean_eval : ∀ (w : WarpingPath 3 2) (i : Fin 2) (a b : ℝ),
      (∑ p ∈ clusterIndices (fun _ : Fin 1 ↦ w) i, (X' p.1 p.2 0)) =
        ((clusterIndices (fun _ : Fin 1 ↦ w) i).card : ℝ) * a →
      (∑ p ∈ clusterIndices (fun _ : Fin 1 ↦ w) i, (X' p.1 p.2 1)) =
        ((clusterIndices (fun _ : Fin 1 ↦ w) i).card : ℝ) * b →
      meanCenter X' (fun _ : Fin 1 ↦ w) i = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b] := by
    intro w i a b ha hb
    have hcard0 : ((clusterIndices (fun _ : Fin 1 ↦ w) i).card : ℝ) ≠ 0 := by
      have := le_card_clusterIndices (fun _ : Fin 1 ↦ w) i
      exact Nat.cast_ne_zero.mpr (by omega)
    have hsum_c : ∀ (k : Fin 2),
        (∑ p ∈ clusterIndices (fun _ : Fin 1 ↦ w) i, X' p.1 p.2) k =
          ∑ p ∈ clusterIndices (fun _ : Fin 1 ↦ w) i, X' p.1 p.2 k := by
      intro k
      induction (clusterIndices (fun _ : Fin 1 ↦ w) i) using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
    ext k
    rw [meanCenter_eq_smul_sum, PiLp.smul_apply, smul_eq_mul, hsum_c k]
    fin_cases k
    · change ((clusterIndices (fun _ : Fin 1 ↦ w) i).card : ℝ)⁻¹ *
        (∑ p ∈ clusterIndices (fun _ : Fin 1 ↦ w) i, X' p.1 p.2 0) = a
      rw [ha, inv_mul_cancel_left₀ hcard0]
    · change ((clusterIndices (fun _ : Fin 1 ↦ w) i).card : ℝ)⁻¹ *
        (∑ p ∈ clusterIndices (fun _ : Fin 1 ↦ w) i, X' p.1 p.2 1) = b
      rw [hb, inv_mul_cancel_left₀ hcard0]
  have hciA0 : clusterIndices πA 0 = {(0, 0), (0, 1)} := by
    ext ⟨j, t⟩; rw [mem_clusterIndices_iff]; fin_cases j; fin_cases t <;> simp [πA, wA]
  have hciA1 : clusterIndices πA 1 = {(0, 2)} := by
    ext ⟨j, t⟩; rw [mem_clusterIndices_iff]; fin_cases j; fin_cases t <;> simp [πA, wA]
  have hciB0 : clusterIndices πB 0 = {(0, 0)} := by
    ext ⟨j, t⟩; rw [mem_clusterIndices_iff]; fin_cases j; fin_cases t <;> simp [πB, wB]
  have hciB1 : clusterIndices πB 1 = {(0, 1), (0, 2)} := by
    ext ⟨j, t⟩; rw [mem_clusterIndices_iff]; fin_cases j; fin_cases t <;> simp [πB, wB]
  have hciC0 : clusterIndices πC 0 = {(0, 0)} := by
    ext ⟨j, t⟩; rw [mem_clusterIndices_iff]; fin_cases j; fin_cases t <;> simp [πC, wC]
  have hciC1 : clusterIndices πC 1 = {(0, 0), (0, 1), (0, 2)} := by
    ext ⟨j, t⟩; rw [mem_clusterIndices_iff]; fin_cases j; fin_cases t <;> simp [πC, wC]
  have hciD0 : clusterIndices πD 0 = {(0, 0), (0, 1)} := by
    ext ⟨j, t⟩; rw [mem_clusterIndices_iff]; fin_cases j; fin_cases t <;> simp [πD, wD]
  have hciD1 : clusterIndices πD 1 = {(0, 1), (0, 2)} := by
    ext ⟨j, t⟩; rw [mem_clusterIndices_iff]; fin_cases j; fin_cases t <;> simp [πD, wD]
  have hciE0 : clusterIndices πE 0 = {(0, 0), (0, 1), (0, 2)} := by
    ext ⟨j, t⟩; rw [mem_clusterIndices_iff]; fin_cases j; fin_cases t <;> simp [πE, wE]
  have hciE1 : clusterIndices πE 1 = {(0, 2)} := by
    ext ⟨j, t⟩; rw [mem_clusterIndices_iff]; fin_cases j; fin_cases t <;> simp [πE, wE]
  have hmcA0 : meanCenter X' πA 0 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3 / 2, 0] := by
    apply hmean_eval <;> rw [hciA0] <;> simp [X', q0, q1]; norm_num
  have hmcA1 : meanCenter X' πA 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![4, 1] := by
    apply hmean_eval <;> rw [hciA1] <;> simp [X', q2]
  have hmcB0 : meanCenter X' πB 0 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0] := by
    apply hmean_eval <;> rw [hciB0] <;> simp [X', q0]
  have hmcB1 : meanCenter X' πB 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![7 / 2, 1 / 2] := by
    apply hmean_eval <;> rw [hciB1] <;> simp [X', q1, q2]; norm_num
  have hmcC0 : meanCenter X' πC 0 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0] := by
    apply hmean_eval <;> rw [hciC0] <;> simp [X', q0]
  have hmcC1 : meanCenter X' πC 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![7 / 3, 1 / 3] := by
    apply hmean_eval <;> rw [hciC1] <;> simp [X', q0, q1, q2]; norm_num
  have hmcD0 : meanCenter X' πD 0 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3 / 2, 0] := by
    apply hmean_eval <;> rw [hciD0] <;> simp [X', q0, q1]; norm_num
  have hmcD1 : meanCenter X' πD 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![7 / 2, 1 / 2] := by
    apply hmean_eval <;> rw [hciD1] <;> simp [X', q1, q2]; norm_num
  have hmcE0 : meanCenter X' πE 0 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![7 / 3, 1 / 3] := by
    apply hmean_eval <;> rw [hciE0] <;> simp [X', q0, q1, q2]; norm_num
  have hmcE1 : meanCenter X' πE 1 = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![4, 1] := by
    apply hmean_eval <;> (rw [hciE1]; simp [X', q2])
  have hsepX : IsSeparated (k := 2) X' (1 / 2) := by
    rw [isSeparated_iff]
    intro α β hne
    have hα : α = πA ∨ α = πB ∨ α = πC ∨ α = πD ∨ α = πE := by
      rcases hall_w (α 0) with h | h | h | h | h <;>
        [left; (right; left); (right; right; left); (right; right; right; left);
          (right; right; right; right)] <;>
        exact funext fun j ↦ by rw [Subsingleton.elim j 0]; exact h
    have hβ : β = πA ∨ β = πB ∨ β = πC ∨ β = πD ∨ β = πE := by
      rcases hall_w (β 0) with h | h | h | h | h <;>
        [left; (right; left); (right; right; left); (right; right; right; left);
          (right; right; right; right)] <;>
        exact funext fun j ↦ by rw [Subsingleton.elim j 0]; exact h
    rcases hα with rfl | rfl | rfl | rfl | rfl <;>
      rcases hβ with rfl | rfl | rfl | rfl | rfl <;>
      (try exact absurd rfl hne) <;>
      simp only [seqSqDist_eq_sum, Fin.sum_univ_two, meanSeq_apply,
        hmcA0, hmcA1, hmcB0, hmcB1, hmcC0, hmcC1, hmcD0, hmcD1, hmcE0, hmcE1, hsq] <;>
      norm_num
  -- Verify `πB` is strictly better than `πA` at `C_{πA}` AND optimal at both `C_{πA}` and `C_{πB}`!
  have hopt_at_A : IsOptimalAssignment X' (meanSeq X' πA) πB := by
    rw [isOptimalAssignment_iff]
    intro j; rw [isOptimalWarpingPath_iff]; intro w; rw [Subsingleton.elim j 0]
    rcases hall_w w with rfl | rfl | rfl | rfl | rfl <;>
      simp only [warpingCost_eq_list_sum, πB, wA, wB, wC, wD, wE, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, X', meanSeq_apply, hmcA0, hmcA1, q0, q1, q2, hsq] <;>
      norm_num
  have hopt_at_B : IsOptimalAssignment X' (meanSeq X' πB) πB := by
    rw [isOptimalAssignment_iff]
    intro j; rw [isOptimalWarpingPath_iff]; intro w; rw [Subsingleton.elim j 0]
    rcases hall_w w with rfl | rfl | rfl | rfl | rfl <;>
      simp only [warpingCost_eq_list_sum, πB, wA, wB, wC, wD, wE, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, X', meanSeq_apply, hmcB0, hmcB1, q0, q1, q2, hsq] <;>
      norm_num
  have hdec : totalWarpingDist X' πB (meanSeq X' πA) < totalWarpingDist X' πA (meanSeq X' πA) := by
    simp only [totalWarpingDist_eq_sum, Fin.sum_univ_one, warpingCost_eq_list_sum, πA, πB, wA, wB,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, X', meanSeq_apply,
      hmcA0, hmcA1, q0, q1, q2, hsq]
    norm_num
  let run : DBARun X' 2 1 :=
    { assign := fun t ↦ if t.val = 0 then πA else πB
      optimal_step := fun j ↦ by fin_cases j; simpa using hopt_at_A
      strict_decrease := fun j ↦ by fin_cases j; simpa using hdec }
  refine ⟨X', 17, 1 / 2, run, by norm_num, by norm_num, hnormX, hsepX, ?_, ?_⟩
  · rw [DBARun.isIrredundant_iff]
    intro t; rw [AssignmentMap.isIrredundant_iff]; intro j
    fin_cases j; fin_cases t <;>
      (dsimp only [run, πA, πB]; rw [WarpingPath.isIrredundant_iff_fin]; intro r;
        fin_cases r; decide)
  · rw [DBARun.isConverged_iff]
    simpa [run] using hopt_at_B

end Papers.arxiv_2401_05841
