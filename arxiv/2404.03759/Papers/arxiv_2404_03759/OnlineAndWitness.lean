module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Abolfazl Hashemi, "Localized
   Distributional Robustness in Submodular Multi-Task Subset Selection", arXiv:2404.03759 (v1),
   https://arxiv.org/abs/2404.03759v1, DOI: https://doi.org/10.1109/TSP.2024.3492165. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03759.Defs
public import Papers.arxiv_2404_03759.KLDuality
public import Papers.arxiv_2404_03759.DecompositionAndApprox

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Online Time-Robust Weights and Multi-Task Coverage Witness

Formalization of the Time-Robust online geometric-weight scheme (`\eqref{eq:tr}`,
`main.tex:628–643`) together with a concrete nontrivial `Fin 3` multi-task `saturatedCoverage`
instantiation jointly realizing Theorem 2 and repaired Theorem 3 in *Localized Distributional
Robustness in Submodular Multi-Task Subset Selection* (`arXiv:2404.03759v1`).

## Main declarations

* **Online Time-Robust weights & boundary cases (`L628–643`)**:
  `sum_onlineGeomWeights`, `isProbDist_onlineGeomWeights`,
  `sum_onlineGeomWeights_mul_eq_onlineObjSum`, `onlineObjSum_one`, `onlineObjSum_zero`,
  `stochasticGreedy_onlineRobust_approx`.
* **Multi-task coverage witness**: `exists_nontrivial_saturatedCoverage_robust_witness`.

## Source correspondence

* `main.tex` (`arXiv:2404.03759v1`):
  Section 5 (`\eqref{eq:tr}`, `L628–643`) and Sections 4 (`prop:main`, repaired Theorem 3).

## Formalization Notes

* `main.tex:643` omits the `γ^{t_w}` term at `t = 1` in `Γ`; formalized here via the normalized
  weights `onlineGeomWeights` matching `L631` (see `ErrataAndCounterexamples.lean` for
  `not_isProbDist_onlinePaperWeights`).
-/

public section

open scoped BigOperators
open ProbabilityTheory Optimization

namespace Papers.arxiv_2404_03759

/-! ### Online geometric weights and Time-Robust approximation (`\eqref{eq:tr}`, `L628–643`) -/

section OnlineGeometricWeights

private lemma geom_range_tail_sum (gamma : ℝ) (m : ℕ) :
    gamma ^ m + (1 - gamma) * ∑ j ∈ Finset.range m, gamma ^ j = 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    linarith

private lemma geom_tail_sum_add_pow (gamma : ℝ) (m : ℕ) :
    gamma ^ m + (1 - gamma) * ∑ j : Fin m, gamma ^ (m - 1 - j.val) = 1 := by
  have hrev : ∑ j : Fin m, gamma ^ (m - 1 - j.val) = ∑ j ∈ Finset.range m, gamma ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ gamma ^ j)]
    refine Fintype.sum_equiv (Fin.revPerm) _ _ fun j ↦ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  rw [hrev]
  exact geom_range_tail_sum gamma m

/-- The repaired online weights `onlineGeomWeights tw gamma` always sum to `1` for `[NeZero tw]`. -/
theorem sum_onlineGeomWeights (tw : ℕ) [NeZero tw] (gamma : ℝ) :
    ∑ t : Fin tw, onlineGeomWeights tw gamma t = 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne tw)
  subst hm
  rw [Fin.sum_univ_succ]
  have h0 : onlineGeomWeights (m + 1) gamma 0 = gamma ^ m := by
    simp [onlineGeomWeights_apply]
  have hsucc : ∀ j : Fin m,
      onlineGeomWeights (m + 1) gamma j.succ = (1 - gamma) * gamma ^ (m - 1 - j.val) :=
    fun j ↦ by
      simp only [onlineGeomWeights_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      congr 2
      omega
  rw [h0, Finset.sum_congr rfl fun j _ ↦ hsucc j, ← Finset.mul_sum]
  exact geom_tail_sum_add_pow gamma m

/-- For `[NeZero tw]` and `gamma ∈ [0, 1]`, the corrected geometric weights
`onlineGeomWeights tw gamma` form a probability distribution on `Fin tw`. -/
theorem isProbDist_onlineGeomWeights (tw : ℕ) [NeZero tw] {gamma : ℝ}
    (hgamma : gamma ∈ Set.Icc 0 1) :
    IsProbDist (onlineGeomWeights tw gamma) := by
  rw [isProbDist_iff]
  refine ⟨fun t ↦ ?_, sum_onlineGeomWeights tw gamma⟩
  rw [onlineGeomWeights_apply]
  split_ifs
  · exact pow_nonneg hgamma.1 _
  · exact mul_nonneg (sub_nonneg.mpr hgamma.2) (pow_nonneg hgamma.1 _)

/-- The weighted objective sum with respect to `onlineGeomWeights tw gamma` equals `onlineObjSum`
from `L631` of `main.tex` identically. -/
theorem sum_onlineGeomWeights_mul_eq_onlineObjSum {E : Type*} (tw : ℕ) [NeZero tw]
    (f : Fin tw → Finset E → ℝ) (gamma : ℝ) (S : Finset E) :
    ∑ t : Fin tw, onlineGeomWeights tw gamma t * f t S = onlineObjSum tw f gamma S := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne tw)
  subst hm
  rw [onlineObjSum_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0_lhs : onlineGeomWeights (m + 1) gamma 0 = gamma ^ m := by
    simp [onlineGeomWeights_apply]
  have h0_rhs : (⟨0, Nat.pos_of_ne_zero (NeZero.ne (m + 1))⟩ : Fin (m + 1)) = 0 := rfl
  have hsucc : ∀ j : Fin m,
      onlineGeomWeights (m + 1) gamma j.succ = (1 - gamma) * gamma ^ (m - 1 - j.val) :=
    fun j ↦ by
      simp only [onlineGeomWeights_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      congr 2
      omega
  have hrhs_term : ∀ j : Fin m,
      gamma ^ (m + 1 - (j.succ.val + 1)) * f j.succ S = gamma ^ (m - 1 - j.val) * f j.succ S :=
    fun j ↦ by
      congr 2
      simp only [Fin.val_succ]
      omega
  rw [h0_lhs, h0_rhs, Finset.sum_congr rfl fun j _ ↦ by rw [hsucc j],
    Finset.sum_congr rfl fun j _ ↦ hrhs_term j, mul_add, Finset.mul_sum]
  simp only [Nat.succ_eq_add_one, Fin.val_zero, zero_add, Nat.add_sub_cancel]
  have hcoeff0 : gamma ^ (m + 1) * f 0 S + (1 - gamma) * (gamma ^ m * f 0 S) =
      gamma ^ m * f 0 S := by
    rw [pow_succ']
    ring
  have htail : ∑ j : Fin m, (1 - gamma) * gamma ^ (m - 1 - j.val) * f j.succ S =
      ∑ j : Fin m, (1 - gamma) * (gamma ^ (m - 1 - j.val) * f j.succ S) :=
    Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  rw [htail]
  linarith [hcoeff0]

/-- At `γ = 1`, `onlineObjSum` places all weight on the oldest task `f 0` (`main.tex:634`). -/
theorem onlineObjSum_one {E : Type*} (tw : ℕ) [NeZero tw] (f : Fin tw → Finset E → ℝ)
    (S : Finset E) :
    onlineObjSum tw f 1 S = f ⟨0, Nat.pos_of_ne_zero (NeZero.ne tw)⟩ S := by
  simp [onlineObjSum_def]

/-- At `γ = 0`, `onlineObjSum` places all weight on the latest task `f ⟨tw - 1, ...⟩`
(`main.tex:634`). -/
theorem onlineObjSum_zero {E : Type*} (tw : ℕ) [NeZero tw] (f : Fin tw → Finset E → ℝ)
    (S : Finset E) :
    onlineObjSum tw f 0 S =
      f ⟨tw - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne tw)) zero_lt_one⟩ S := by
  have htw : 1 ≤ tw := Nat.pos_of_ne_zero (NeZero.ne tw)
  rw [← sum_onlineGeomWeights_mul_eq_onlineObjSum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨tw - 1, Nat.sub_lt htw zero_lt_one⟩)]
  have hlast : onlineGeomWeights tw 0 ⟨tw - 1, Nat.sub_lt htw zero_lt_one⟩ = 1 := by
    rw [onlineGeomWeights_apply]
    split_ifs with h0
    · rw [show tw - 1 = 0 from h0]
      simp
    · rw [show tw - (tw - 1 + 1) = 0 by omega]
      simp
  have hrest : ∑ t ∈ Finset.univ.erase ⟨tw - 1, Nat.sub_lt htw zero_lt_one⟩,
      onlineGeomWeights tw 0 t * f t S = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hne : t.val ≠ tw - 1 := fun heq ↦
      (Finset.mem_erase.mp ht).1 (Fin.ext heq)
    rw [onlineGeomWeights_apply]
    split_ifs with h0
    · have hexp_ne : tw - 1 ≠ 0 := fun h ↦ hne (h0.trans h.symm)
      rw [zero_pow hexp_ne, zero_mul]
    · have hexp_ne : tw - (t.val + 1) ≠ 0 := by omega
      rw [zero_pow hexp_ne, mul_zero, zero_mul]
  rw [hlast, one_mul, hrest, add_zero]

/-- **Time-Robust online approximation corollary (`\eqref{eq:tr}`, `main.tex:637–643`)**:
applying Theorem 2 and repaired Theorem 3 to the normalized geometric weights
`onlineGeomWeights tw gamma` yields weak submodularity and the Stochastic Greedy bound for online
multi-step selection. -/
theorem stochasticGreedy_onlineRobust_approx {E : Type*} [Fintype E] [DecidableEq E]
    (tw : ℕ) [NeZero tw] {f : Fin tw → Finset E → ℝ} {gamma lam : ℝ}
    (hgamma : gamma ∈ Set.Icc 0 1) (hlam : 0 < lam)
    (hf0 : ∀ t, f t ∅ = 0) (hf_mono : ∀ t, Monotone (f t))
    (hf_sub : ∀ t, TauCeti.IsSubmodular (f t)) {K r : ℕ} (hK : 1 ≤ K) {D S_star : Finset E}
    (hSD : S_star ⊆ D) (hSK : S_star.card ≤ K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr_lb : ((D.card : ℝ) / K) * Real.log (1 / ε) ≤ r) :
    IsPolymatroidFn (robustAtomSum f (onlineGeomWeights tw gamma) lam) ∧
      robustObj f (onlineGeomWeights tw gamma) lam S_star -
          (1 / Real.exp 1 + ε) *
            (lam * robustAtomSum f (onlineGeomWeights tw gamma) lam S_star /
              (1 - robustAtomSum f (onlineGeomWeights tw gamma) lam S_star)) ≤
        stochasticGreedyExpected (robustObj f (onlineGeomWeights tw gamma) lam)
          (fun x U ↦ robustObj f (onlineGeomWeights tw gamma) lam (insert x U)) D r K := by
  have hQ := isProbDist_onlineGeomWeights tw hgamma
  exact ⟨isPolymatroidFn_robustAtomSum hf0 hf_mono hf_sub hQ.nonneg hlam,
    stochasticGreedy_robustObj_approx hQ hlam hf0 hf_mono hf_sub hK hSD hSK hε0 hε1 hr_lb⟩

end OnlineGeometricWeights

/-! ### Nontrivial multi-task `saturatedCoverage` instantiation on `Fin 3` -/

section SaturatedCoverageWitness

/-- **Nontrivial joint instantiation of Theorem 2 and repaired Theorem 3**:
constructs two distinct `saturatedCoverage` polymatroid tasks on `Fin 3`, an unequal prior
`Q = binaryPrior (1 / 3)` (`Q 0 ≠ Q 1`), `lam = 1`, `K = 2`, `r = 2`, `ε = 1 / 2`, and optimal
subset `S_star = {0, 1}`, verifying all hypotheses jointly and deriving a strictly positive lower
bound on `stochasticGreedyExpected` for both the `robustAtomSum`-driven and `robustObj`-driven
runs. -/
theorem exists_nontrivial_saturatedCoverage_robust_witness :
    ∃ (f : Fin 2 → Finset (Fin 3) → ℝ) (Q : Fin 2 → ℝ) (S_star : Finset (Fin 3)),
      IsProbDist Q ∧ Q 0 ≠ Q 1 ∧ f 0 ≠ f 1 ∧
      (∀ i : Fin 2, IsPolymatroidFn (f i)) ∧
      IsPolymatroidFn (robustAtomSum f Q 1) ∧
      Monotone (robustObj f Q 1) ∧
      S_star.card ≤ 2 ∧
      (∀ S : Finset (Fin 3), S.card ≤ 2 → robustObj f Q 1 S ≤ robustObj f Q 1 S_star) ∧
      ((Finset.univ : Finset (Fin 3)).card : ℝ) / 2 * Real.log (1 / (1 / 2 : ℝ)) ≤ (2 : ℕ) ∧
      0 < robustObj f Q 1 S_star - (1 / Real.exp 1 + (1 / 2 : ℝ)) *
        (1 * robustAtomSum f Q 1 S_star / (1 - robustAtomSum f Q 1 S_star)) ∧
      robustObj f Q 1 S_star - (1 / Real.exp 1 + (1 / 2 : ℝ)) *
          (1 * robustAtomSum f Q 1 S_star / (1 - robustAtomSum f Q 1 S_star)) ≤
        stochasticGreedyExpected (robustObj f Q 1)
          (fun x U ↦ robustAtomSum f Q 1 (insert x U)) Finset.univ 2 2 ∧
      robustObj f Q 1 S_star - (1 / Real.exp 1 + (1 / 2 : ℝ)) *
          (1 * robustAtomSum f Q 1 S_star / (1 - robustAtomSum f Q 1 S_star)) ≤
        stochasticGreedyExpected (robustObj f Q 1)
          (fun x U ↦ robustObj f Q 1 (insert x U)) Finset.univ 2 2 := by
  let s₀ : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) then 1 else 0
  let s₁ : Fin 3 → Fin 3 → ℝ := fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then 1 else 0
  let α : ℝ := 1 / 60
  let f : Fin 2 → Finset (Fin 3) → ℝ := fun t ↦
    if t = 0 then saturatedCoverage s₀ α else saturatedCoverage s₁ α
  let Q : Fin 2 → ℝ := binaryPrior (1 / 3)
  let S_star : Finset (Fin 3) := {0, 1}
  have hs₀_nn : ∀ i j : Fin 3, 0 ≤ s₀ i j := fun i j ↦ by dsimp [s₀]; split_ifs <;> norm_num
  have hs₁_nn : ∀ i j : Fin 3, 0 ≤ s₁ i j := fun i j ↦ by dsimp [s₁]; split_ifs <;> norm_num
  have hα_nn : 0 ≤ α := by norm_num [α]
  have hQ : IsProbDist Q := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hQ_neq : Q 0 ≠ Q 1 := by
    simp [Q, binaryPrior_zero, binaryPrior_one]; norm_num
  have hf_poly : ∀ i : Fin 2, IsPolymatroidFn (f i) := fun i ↦ by
    fin_cases i
    · exact isPolymatroidFn_saturatedCoverage hs₀_nn hα_nn
    · exact isPolymatroidFn_saturatedCoverage hs₁_nn hα_nn
  have hf0 : ∀ i : Fin 2, f i ∅ = 0 := fun i ↦ (hf_poly i).map_empty
  have hf_mono : ∀ i : Fin 2, Monotone (f i) := fun i ↦ (hf_poly i).monotone
  have hf_sub : ∀ i : Fin 2, TauCeti.IsSubmodular (f i) := fun i ↦ (hf_poly i).submodular
  have hf_neq : f 0 ≠ f 1 := by
    intro heq
    have hpt := congrArg (fun φ : Finset (Fin 3) → ℝ ↦ φ {0}) heq
    dsimp [f] at hpt
    simp only [Fin.isValue, one_ne_zero, saturatedCoverage_def, Fin.sum_univ_three,
      Finset.sum_singleton, s₀, s₁, α] at hpt
    norm_num at hpt
  have hh_poly : IsPolymatroidFn (robustAtomSum f Q 1) :=
    isPolymatroidFn_robustAtomSum hf0 hf_mono hf_sub hQ.nonneg zero_lt_one
  have hG_mono : Monotone (robustObj f Q 1) := monotone_robustObj hQ hf_mono zero_lt_one
  have hS_star_card : S_star.card ≤ 2 := by decide
  have hf_val₀ : f 0 S_star = 1 / 20 := by
    simp only [f, ↓reduceIte, saturatedCoverage_def, Fin.sum_univ_three, S_star, s₀, α]; norm_num
  have hf_val₁ : f 1 S_star = 1 / 20 := by
    simp only [f, one_ne_zero, ↓reduceIte, saturatedCoverage_def, Fin.sum_univ_three, S_star, s₁, α]
    norm_num
  have hf_le_star : ∀ (i : Fin 2) (S : Finset (Fin 3)), f i S ≤ 1 / 20 := fun i S ↦ by
    have hle3 : ∀ s : Fin 3 → Fin 3 → ℝ, saturatedCoverage s α S ≤ 3 * α := fun s ↦ by
      rw [saturatedCoverage_def, Fin.sum_univ_three]
      linarith [min_le_left α (∑ j ∈ S, s 0 j), min_le_left α (∑ j ∈ S, s 1 j),
        min_le_left α (∑ j ∈ S, s 2 j)]
    fin_cases i
    · exact (hle3 s₀).trans_eq (by norm_num [α])
    · exact (hle3 s₁).trans_eq (by norm_num [α])
  have hS_star_opt : ∀ S : Finset (Fin 3), S.card ≤ 2 →
      robustObj f Q 1 S ≤ robustObj f Q 1 S_star := fun S _ ↦ by
    rw [robustObj_def, robustObj_def, Fin.sum_univ_two, Fin.sum_univ_two, hf_val₀, hf_val₁]
    have hsum_ge : Q 0 * Real.exp (-(1 / 20 : ℝ) / 1) + Q 1 * Real.exp (-(1 / 20 : ℝ) / 1) ≤
        Q 0 * Real.exp (-f 0 S / 1) + Q 1 * Real.exp (-f 1 S / 1) := by
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [hf_le_star 0 S])) (hQ.nonneg 0)
      · exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [hf_le_star 1 S])) (hQ.nonneg 1)
    have hpos_star : 0 < Q 0 * Real.exp (-(1 / 20 : ℝ) / 1) +
        Q 1 * Real.exp (-(1 / 20 : ℝ) / 1) := by
      have := gibbsPartition_pos f hQ 1 S_star
      simpa [Fin.sum_univ_two, hf_val₀, hf_val₁] using this
    linarith [Real.log_le_log hpos_star hsum_ge]
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hlb : ((Finset.univ : Finset (Fin 3)).card : ℝ) / 2 * Real.log (1 / (1 / 2 : ℝ)) ≤
      (2 : ℕ) := by
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, one_div, inv_inv]
    linarith
  have hsumQ : Q 0 + Q 1 = 1 := by simpa [Fin.sum_univ_two] using hQ.sum_eq_one
  have hfac : Q 0 * Real.exp (-(1 / 20 : ℝ) / 1) + Q 1 * Real.exp (-(1 / 20 : ℝ) / 1) =
      Real.exp (-(1 / 20 : ℝ)) := by
    calc Q 0 * Real.exp (-(1 / 20 : ℝ) / 1) + Q 1 * Real.exp (-(1 / 20 : ℝ) / 1)
        = (Q 0 + Q 1) * Real.exp (-(1 / 20 : ℝ)) := by ring_nf
      _ = Real.exp (-(1 / 20 : ℝ)) := by rw [hsumQ, one_mul]
  have hG_star : robustObj f Q 1 S_star = 1 / 20 := by
    rw [robustObj_def, Fin.sum_univ_two, hf_val₀, hf_val₁, hfac, Real.log_exp]; norm_num
  have hh_star : robustAtomSum f Q 1 S_star = 1 - Real.exp (-(1 / 20 : ℝ)) := by
    have h1 := one_sub_robustAtomSum_eq (f := f) hQ 1 S_star
    rw [Fin.sum_univ_two, hf_val₀, hf_val₁] at h1
    linarith [hfac]
  have hgap_pos : 0 < robustObj f Q 1 S_star - (1 / Real.exp 1 + (1 / 2 : ℝ)) *
      (1 * robustAtomSum f Q 1 S_star / (1 - robustAtomSum f Q 1 S_star)) := by
    have hexp_half : (3 / 2 : ℝ) < Real.exp (1 / 2) := by
      linarith [Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
    have hexp_one : (9 / 4 : ℝ) < Real.exp 1 := by
      have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hinv_e : 1 / Real.exp 1 + (1 / 2 : ℝ) < 17 / 18 := by
      have h1 : 1 / Real.exp 1 < 4 / 9 := by rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith
      linarith
    have hratio_le :
        1 * robustAtomSum f Q 1 S_star / (1 - robustAtomSum f Q 1 S_star) ≤ 1 / 19 := by
      rw [hh_star, show 1 - (1 - Real.exp (-(1 / 20 : ℝ))) = Real.exp (-(1 / 20 : ℝ)) by ring,
        one_mul]
      have hexp_lb : (19 / 20 : ℝ) ≤ Real.exp (-(1 / 20 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 20 : ℝ))]
      rw [div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hprod_lt : (1 / Real.exp 1 + (1 / 2 : ℝ)) *
        (1 * robustAtomSum f Q 1 S_star / (1 - robustAtomSum f Q 1 S_star)) < 1 / 20 := by
      have h1 : (1 / Real.exp 1 + (1 / 2 : ℝ)) *
          (1 * robustAtomSum f Q 1 S_star / (1 - robustAtomSum f Q 1 S_star)) ≤
          (1 / Real.exp 1 + (1 / 2 : ℝ)) * (1 / 19) :=
        mul_le_mul_of_nonneg_left hratio_le (by positivity)
      have h2 : (1 / Real.exp 1 + (1 / 2 : ℝ)) * (1 / 19) < (17 / 18 : ℝ) * (1 / 19) := by linarith
      linarith
    rw [hG_star]
    linarith
  have happrox₁ := stochasticGreedy_robustObj_approx_via_atomSum hQ zero_lt_one hf0 hf_mono hf_sub
    (K := 2) (r := 2) (by decide) (Finset.subset_univ _) hS_star_card
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hlb
  have happrox₂ := stochasticGreedy_robustObj_approx hQ zero_lt_one hf0 hf_mono hf_sub
    (K := 2) (r := 2) (by decide) (Finset.subset_univ _) hS_star_card
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hlb
  exact ⟨f, Q, S_star, hQ, hQ_neq, hf_neq, hf_poly, hh_poly, hG_mono, hS_star_card,
    hS_star_opt, hlb, hgap_pos, happrox₁, happrox₂⟩

end SaturatedCoverageWitness

end Papers.arxiv_2404_03759
