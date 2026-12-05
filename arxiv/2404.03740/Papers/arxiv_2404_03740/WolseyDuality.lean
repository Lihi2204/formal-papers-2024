module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Michael Hibbard, Takashi
   Tanaka, Ufuk Topcu, Abolfazl Hashemi, "Randomized Greedy Methods for Weak Submodular Sensor
   Selection with Robustness Considerations", arXiv:2404.03740 (arXiv:2404.03740v2),
   https://arxiv.org/abs/2404.03740, DOI: https://doi.org/10.1016/j.automatica.2024.111984.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2404_03740.DualTrajectory

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Record-Index Weak-Submodular Wolsey Duality Envelope

Establishes the record-index summation-by-parts weak-submodular Wolsey dual envelope
`sum_cost_mul_eff_le_of_trajectory`, together with maximum singleton utility `maxSingletonVal` and
minimum positive trajectory marginal return `drgMinPosGain`.

## Main declarations

* `Papers.arxiv_2404_03740.maxSingletonVal`, `Papers.arxiv_2404_03740.drgPosGainPairs`,
  `Papers.arxiv_2404_03740.drgMinPosGain`, `Papers.arxiv_2404_03740.drgDetMinPosGain`
* `Papers.arxiv_2404_03740.sum_cost_mul_eff_le_of_trajectory`

## Source correspondence

Formalizes the weak-duality relaxation envelope underlying `\label{eq:dg-bound}`
(`main.tex:551–554`) and `\label{thm:dual}` (`main.tex:562–579, 709–711`) in
`main.tex` (`arXiv:2404.03740v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_03740

open scoped ENNReal

section SingletonVal

variable {E : Type*} [Fintype E]

/-- Maximum singleton value `M = max_{j ∈ E} f {j}` over a finite ground set `E` (`0` if empty). -/
noncomputable def maxSingletonVal (f : Finset E → ℝ) : ℝ :=
  if h : (Finset.univ : Finset E).Nonempty then Finset.univ.sup' h (fun j ↦ f {j}) else 0

/-- Definitional formula for `maxSingletonVal`. -/
theorem maxSingletonVal_def (f : Finset E → ℝ) :
    maxSingletonVal f =
      if h : (Finset.univ : Finset E).Nonempty then Finset.univ.sup' h (fun j ↦ f {j})
      else 0 := by rfl

/-- Every singleton utility `f {j}` is bounded above by `maxSingletonVal f`. -/
theorem singleton_le_maxSingletonVal (f : Finset E → ℝ) (j : E) :
    f {j} ≤ maxSingletonVal f := by
  have hne : (Finset.univ : Finset E).Nonempty := ⟨j, Finset.mem_univ j⟩
  rw [maxSingletonVal_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_sup' (fun k ↦ f {k}) (Finset.mem_univ j)

/-- On a nonempty ground set, `maxSingletonVal f ≤ B` whenever `f {j} ≤ B` for all `j : E`. -/
theorem maxSingletonVal_le [Nonempty E] {f : Finset E → ℝ} {B : ℝ} (hB : ∀ j, f {j} ≤ B) :
    maxSingletonVal f ≤ B := by
  rw [maxSingletonVal_def, dite_eq_left_of_eq_true (eq_true Finset.univ_nonempty)]
  exact Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ hB j

/-- Truncating `f` at any level `k : ℝ` cannot increase `maxSingletonVal`. -/
theorem maxSingletonVal_truncSetFn_le (f : Finset E → ℝ) (k : ℝ) :
    maxSingletonVal (truncSetFn f k) ≤ maxSingletonVal f := by
  rw [maxSingletonVal_def]; split_ifs with h
  · exact Finset.sup'_le h _ fun j _ ↦ (min_le_left _ _).trans (singleton_le_maxSingletonVal f j)
  · rw [maxSingletonVal_def, dite_eq_right_of_eq_false (eq_false h)]

end SingletonVal

section WolseyDuality

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Active step-element pairs `(t, j)` with `t < drgSteps f c A R` and strictly positive
`marginalReturn f j (drgSeq f c A R t)`. -/
noncomputable def drgPosGainPairs (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ)
    (R : ℕ → Finset E) : Finset (ℕ × E) :=
  @Finset.filter (ℕ × E) (fun p ↦ 0 < marginalReturn f p.2 (drgSeq f c A R p.1))
    (Classical.decPred _) (Finset.range (drgSteps f c A R) ×ˢ Finset.univ)

@[simp, grind =] theorem mem_drgPosGainPairs_iff {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ}
    {R : ℕ → Finset E} {p : ℕ × E} :
    p ∈ drgPosGainPairs f c A R ↔
      p.1 < drgSteps f c A R ∧ 0 < marginalReturn f p.2 (drgSeq f c A R p.1) := by
  simp [drgPosGainPairs, @Finset.mem_filter]

/-- Minimum strictly positive marginal return `marginalReturn f j (drgSeq f c A R t)` across all
active steps `t < drgSteps f c A R` and elements `j : E` (defaulting to `1` if empty). -/
noncomputable def drgMinPosGain (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) : ℝ :=
  if h : (drgPosGainPairs f c A R).Nonempty then
    (drgPosGainPairs f c A R).inf' h (fun p ↦ marginalReturn f p.2 (drgSeq f c A R p.1))
  else 1

/-- Definitional formula for `drgMinPosGain`. -/
theorem drgMinPosGain_def (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) :
    drgMinPosGain f c A R =
      if h : (drgPosGainPairs f c A R).Nonempty then
        (drgPosGainPairs f c A R).inf' h (fun p ↦ marginalReturn f p.2 (drgSeq f c A R p.1))
      else 1 := by rfl

/-- `drgMinPosGain f c A R` is strictly positive for all inputs. -/
theorem drgMinPosGain_pos (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) (R : ℕ → Finset E) :
    0 < drgMinPosGain f c A R := by
  rw [drgMinPosGain]; split_ifs with h
  · exact (Finset.lt_inf'_iff h).mpr fun p hp ↦ (mem_drgPosGainPairs_iff.mp hp).2
  · exact zero_lt_one

/-- Every strictly positive marginal return at an active step `t < drgSteps f c A R` is at least
`drgMinPosGain f c A R`. -/
theorem drgMinPosGain_le_of_pos {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ} {R : ℕ → Finset E}
    {t : ℕ} {j : E} (ht : t < drgSteps f c A R)
    (hpos : 0 < marginalReturn f j (drgSeq f c A R t)) :
    drgMinPosGain f c A R ≤ marginalReturn f j (drgSeq f c A R t) := by
  have hp : (t, j) ∈ drgPosGainPairs f c A R := mem_drgPosGainPairs_iff.mpr ⟨ht, hpos⟩
  have hne : (drgPosGainPairs f c A R).Nonempty := ⟨(t, j), hp⟩
  rw [drgMinPosGain, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.inf'_le (fun p : ℕ × E ↦ marginalReturn f p.2 (drgSeq f c A R p.1)) hp

/-- Any uniform lower bound `m₀` on positive step marginal returns bounds `drgMinPosGain` from
below whenever `IsWeakSubmodular f`, `A ≤ f Finset.univ`, and `0 < drgSteps f c A R`. -/
theorem le_drgMinPosGain {f : Finset E → ℝ} {c : E → ℝ} {A m₀ : ℝ} {R : ℕ → Finset E}
    (hf : IsWeakSubmodular f) (hA : A ≤ f Finset.univ) (hL : 0 < drgSteps f c A R)
    (hm₀ : ∀ t < drgSteps f c A R, ∀ j : E,
      0 < marginalReturn f j (drgSeq f c A R t) → m₀ ≤ marginalReturn f j (drgSeq f c A R t)) :
    m₀ ≤ drgMinPosGain f c A R := by
  obtain ⟨j₀, _, hj₀⟩ := exists_pos_marginalReturn_of_lt hf hA (lt_drgSteps_iff.mp hL).1
  have hne : (drgPosGainPairs f c A R).Nonempty := ⟨(0, j₀), mem_drgPosGainPairs_iff.mpr ⟨hL, hj₀⟩⟩
  rw [drgMinPosGain, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.le_inf' hne _ fun p hp ↦
    hm₀ p.1 (mem_drgPosGainPairs_iff.mp hp).1 p.2 (mem_drgPosGainPairs_iff.mp hp).2

/-- Minimum positive step marginal return along deterministic Greedy (`R = fun _ ↦ Finset.univ`). -/
noncomputable def drgDetMinPosGain (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) : ℝ :=
  drgMinPosGain f c A (fun _ ↦ Finset.univ)

/-- Definitional formula for `drgDetMinPosGain`. -/
theorem drgDetMinPosGain_def (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) :
    drgDetMinPosGain f c A = drgMinPosGain f c A (fun _ ↦ Finset.univ) := by rfl

/-- `drgDetMinPosGain f c A` is strictly positive. -/
theorem drgDetMinPosGain_pos (f : Finset E → ℝ) (c : E → ℝ) (A : ℝ) :
    0 < drgDetMinPosGain f c A :=
  drgMinPosGain_pos f c A (fun _ ↦ Finset.univ)

private lemma marginalReturn_insert_eq_of_zero {g : Finset E → ℝ} (hg : IsWeakSubmodular g)
    {S : Finset E} {d : E} (hd : marginalReturn g d S = 0) (j : E) :
    marginalReturn g j (insert d S) = marginalReturn g j S := by
  by_cases hjd : j ∈ insert d S
  · rcases Finset.mem_insert.mp hjd with rfl | hjS
    · rw [marginalReturn_of_mem g (Finset.mem_insert_self j S), hd]
    · rw [marginalReturn_of_mem g hjd, marginalReturn_of_mem g hjS]
  · by_cases hdS : d ∈ S
    · rw [Finset.insert_eq_of_mem hdS]
    · have hd_not : d ∉ insert j S := fun hmem ↦ by
        rcases Finset.mem_insert.mp hmem with rfl | hmemS
        · exact hjd (Finset.mem_insert_self d S)
        · exact hdS hmemS
      have hd_ins : marginalReturn g d (insert j S) = 0 :=
        (isWeakSubmodular_iff_zero_imp.mp hg).2 (Finset.subset_insert j S) hd_not hd
      rw [marginalReturn_def] at hd hd_ins ⊢
      rw [marginalReturn_def, Finset.insert_comm]
      linarith

private noncomputable def recIdx (L t₀ : ℕ) (gain θ : ℕ → ℝ) : ℕ → ℕ
  | 0 => t₀
  | q + 1 =>
      @dite ℕ (∃ s, recIdx L t₀ gain θ q < s ∧ s < L ∧ 0 < gain s ∧
          θ (recIdx L t₀ gain θ q) < θ s) (Classical.dec _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ L)

private lemma recIdx_le {L t₀ : ℕ} (ht₀ : t₀ < L) (gain θ : ℕ → ℝ) (q : ℕ) :
    recIdx L t₀ gain θ q ≤ L := by
  cases q with
  | zero => exact ht₀.le
  | succ q =>
    classical
    rw [recIdx]; split_ifs with h
    · exact (@Nat.find_spec _ (Classical.decPred _) h).2.1.le
    · exact le_rfl

private lemma recIdx_lt_succ {L t₀ : ℕ} (gain θ : ℕ → ℝ) {q : ℕ}
    (hq : recIdx L t₀ gain θ q < L) :
    recIdx L t₀ gain θ q < recIdx L t₀ gain θ (q + 1) := by
  classical
  rw [recIdx]; split_ifs with h
  · exact (@Nat.find_spec _ (Classical.decPred _) h).1
  · exact hq

private lemma recIdx_eq_L_of_eq {L t₀ : ℕ} (gain θ : ℕ → ℝ) {q : ℕ}
    (hq : recIdx L t₀ gain θ q = L) :
    recIdx L t₀ gain θ (q + 1) = L := by
  classical
  rw [recIdx]; split_ifs with h
  · obtain ⟨s, hs1, hs2, _⟩ := h; omega
  · rfl

private lemma recIdx_self_eq_L {L t₀ : ℕ} (ht₀ : t₀ < L) (gain θ : ℕ → ℝ) :
    recIdx L t₀ gain θ L = L := by
  by_contra hne
  have hlt_all : ∀ q ≤ L, recIdx L t₀ gain θ q < L := fun q hq ↦ by
    refine lt_of_le_of_ne (recIdx_le ht₀ gain θ q) fun heq ↦ hne ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hq
    have hprop : ∀ m, recIdx L t₀ gain θ (q + m) = L := fun m ↦ by
      induction m with
      | zero => simpa using heq
      | succ m ih => rw [Nat.add_succ, recIdx_eq_L_of_eq gain θ ih]
    exact hd ▸ hprop d
  have hge : ∀ q ≤ L, t₀ + q ≤ recIdx L t₀ gain θ q := fun q hq ↦ by
    induction q with
    | zero => simp [recIdx]
    | succ q ih =>
      have hstep := recIdx_lt_succ gain θ (hlt_all q (Nat.le_of_succ_le hq))
      have hprev := ih (Nat.le_of_succ_le hq)
      omega
  have hLL := (hge L le_rfl).trans_lt (hlt_all L le_rfl)
  omega

private lemma recIdx_properties {L t₀ : ℕ} (ht₀ : t₀ < L) {gain θ : ℕ → ℝ} (hg₀ : 0 < gain t₀) :
    ∃ K : ℕ, 1 ≤ K ∧ K ≤ L ∧ recIdx L t₀ gain θ K = L ∧
      (∀ q < K, recIdx L t₀ gain θ q < recIdx L t₀ gain θ (q + 1)) ∧
      (∀ q < K, 0 < gain (recIdx L t₀ gain θ q)) ∧
      (∀ q, q + 1 < K → θ (recIdx L t₀ gain θ q) < θ (recIdx L t₀ gain θ (q + 1))) ∧
      (∀ q < K, ∀ s, recIdx L t₀ gain θ q ≤ s → s < recIdx L t₀ gain θ (q + 1) →
        0 < gain s → θ s ≤ θ (recIdx L t₀ gain θ q)) := by
  have hexK : ∃ k, recIdx L t₀ gain θ k = L := ⟨L, recIdx_self_eq_L ht₀ gain θ⟩
  let K := @Nat.find _ (Classical.decPred _) hexK
  have hKL_eq : recIdx L t₀ gain θ K = L := @Nat.find_spec _ (Classical.decPred _) hexK
  have hKL : K ≤ L := @Nat.find_min' _ (Classical.decPred _) hexK L (recIdx_self_eq_L ht₀ gain θ)
  have hlt_L : ∀ q < K, recIdx L t₀ gain θ q < L := fun q hq ↦
    lt_of_le_of_ne (recIdx_le ht₀ gain θ q)
      (@Nat.find_min _ (Classical.decPred _) hexK q hq)
  have hK1 : 1 ≤ K := by
    by_contra! h0
    have hK0 : @Nat.find _ (Classical.decPred _) hexK = 0 := Nat.lt_one_iff.mp h0
    dsimp only [K] at hKL_eq
    rw [hK0] at hKL_eq
    exact ht₀.ne hKL_eq
  refine ⟨K, hK1, hKL, hKL_eq, fun q hq ↦ recIdx_lt_succ gain θ (hlt_L q hq), ?_, ?_, ?_⟩
  · intro q hq
    cases q with
    | zero => simpa [recIdx] using hg₀
    | succ q' =>
      have hsucc_lt := hlt_L (q' + 1) hq
      classical
      rw [recIdx] at hsucc_lt ⊢
      split_ifs at hsucc_lt ⊢ with hex
      · exact (@Nat.find_spec _ (Classical.decPred _) hex).2.2.1
      · exact absurd rfl hsucc_lt.ne
  · intro q hq1
    have hsucc_lt := hlt_L (q + 1) hq1
    classical
    conv_rhs => rw [recIdx]
    rw [recIdx] at hsucc_lt
    split_ifs at hsucc_lt ⊢ with hex
    · exact (@Nat.find_spec _ (Classical.decPred _) hex).2.2.2
    · exact absurd rfl hsucc_lt.ne
  · intro q hq s hs1 hs2 hgs
    rcases hs1.eq_or_lt with rfl | hlt
    · exact le_rfl
    · classical
      rw [recIdx] at hs2
      split_ifs at hs2 with hex
      · have hmin := @Nat.find_min _ (Classical.decPred _) hex s hs2
        have hsL : s < L := hs2.trans (@Nat.find_spec _ (Classical.decPred _) hex).2.1
        by_contra! hgt
        exact hmin ⟨hlt, hsL, hgs, hgt⟩
      · push Not at hex
        exact hex s hlt hs2 hgs

private lemma sum_abel_target {K : ℕ} (hK : 1 ≤ K) (θ a : ℕ → ℝ) :
    ∑ q ∈ Finset.range K, θ q * (a (q + 1) - a q) =
      ∑ q ∈ Finset.range K, (if q = 0 then θ 0 else θ q - θ (q - 1)) * (a K - a q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  clear hK
  rw [Nat.add_comm 1 m]
  induction m with
  | zero => simp
  | succ m ih =>
    have htel : ∑ q ∈ Finset.range (m + 1), (if q = 0 then θ 0 else θ q - θ (q - 1)) = θ m := by
      clear ih
      induction m with
      | zero => simp
      | succ n ihn => rw [Finset.sum_range_succ, ihn]; simp
    have hsplit : ∑ x ∈ Finset.range (m + 1),
        (if x = 0 then θ 0 else θ x - θ (x - 1)) * (a (m + 1 + 1) - a x) =
      (∑ x ∈ Finset.range (m + 1),
        (if x = 0 then θ 0 else θ x - θ (x - 1)) * (a (m + 1) - a x)) +
      (∑ x ∈ Finset.range (m + 1),
        (if x = 0 then θ 0 else θ x - θ (x - 1))) * (a (m + 1 + 1) - a (m + 1)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    conv_lhs => rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ, hsplit, htel]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring

private lemma sum_abel_prefix (R : ℕ) (θ y : ℕ → ℝ) :
    ∑ q ∈ Finset.range (R + 1), (if q = 0 then θ 0 else θ q - θ (q - 1)) * y q =
      (∑ q ∈ Finset.range R, θ q * (y q - y (q + 1))) + θ R * y R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring

private lemma one_sub_inv_le_log {p : ℝ} (hp : 0 < p) : 1 - 1 / p ≤ Real.log p := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  linarith [show p⁻¹ = 1 / p from (one_div p).symm]

private lemma sum_log_telescope (n : ℕ) {w : ℝ} (hw : 0 < w) {y : ℕ → ℝ}
    (hy : ∀ q ≤ n, 0 < y q) :
    ∑ q ∈ Finset.range n, Real.log (w * y q / y (q + 1)) =
      (n : ℝ) * Real.log w + Real.log (y 0 / y n) := by
  induction n with
  | zero => simp [div_self (hy 0 le_rfl).ne']
  | succ n ih =>
    have hyn : 0 < y n := hy n (Nat.le_succ n)
    have hyn1 : 0 < y (n + 1) := hy (n + 1) le_rfl
    have hy0 : 0 < y 0 := hy 0 (Nat.zero_le _)
    rw [Finset.sum_range_succ, ih fun q hq ↦ hy q (hq.trans (Nat.le_succ n)),
      Real.log_div (mul_pos hw hyn).ne' hyn1.ne', Real.log_mul hw.ne' hyn.ne',
      Real.log_div hy0.ne' hyn.ne', Real.log_div hy0.ne' hyn1.ne', Nat.cast_add, Nat.cast_one]
    ring

private lemma weighted_marginal_sum_le {K L : ℕ} {θ y : ℕ → ℝ} {w cj M m₀ : ℝ}
    (hK1 : 1 ≤ K) (hKL : K ≤ L) (hL1 : 1 ≤ L)
    (hw1 : 1 ≤ w) (hcj : 0 < cj) (hm₀_pos : 0 < m₀) (hm₀_le_M : m₀ ≤ M)
    (hθ_nonneg : ∀ q < K, 0 ≤ θ q) (hy_nonneg : ∀ q < K, 0 ≤ y q)
    (hy_zero_prop : ∀ q r, q ≤ r → r < K → y q = 0 → y r = 0)
    (hy_ratio : ∀ q, q + 1 < K → 0 < y (q + 1) → y (q + 1) ≤ w * y q)
    (hθy_le : ∀ q < K, θ q * y q ≤ cj) (hy0_le : y 0 ≤ M)
    (hy_lb : ∀ q < K, 0 < y q → m₀ ≤ y q) :
    ∑ q ∈ Finset.range K, (if q = 0 then θ 0 else θ q - θ (q - 1)) * y q ≤
      cj * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (M / m₀)) := by
  have hw_pos : 0 < w := zero_lt_one.trans_le hw1
  have hlogw_nonneg : 0 ≤ Real.log w := Real.log_nonneg hw1
  have hlogMm_nonneg : 0 ≤ Real.log (M / m₀) :=
    Real.log_nonneg ((one_le_div hm₀_pos).mpr hm₀_le_M)
  by_cases hy0 : y 0 = 0
  · rw [Finset.sum_eq_zero fun q hq ↦ by
      rw [hy_zero_prop 0 q (Nat.zero_le q) (Finset.mem_range.mp hq) hy0, mul_zero]]
    have hL_nonneg : 0 ≤ (L : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hL1)
    exact mul_nonneg hcj.le (by positivity)
  · have hy0_pos : 0 < y 0 := lt_of_le_of_ne (hy_nonneg 0 hK1) (Ne.symm hy0)
    classical
    let posSet := (Finset.range K).filter (fun q ↦ 0 < y q)
    have hpos_ne : posSet.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK1, hy0_pos⟩⟩
    let R := posSet.max' hpos_ne
    have hR_mem : R ∈ posSet := Finset.max'_mem posSet hpos_ne
    have hR_lt_K : R < K := Finset.mem_range.mp (Finset.mem_filter.mp hR_mem).1
    have hy_pos_le_R : ∀ q ≤ R, 0 < y q := fun q hqR ↦ by
      rcases (hy_nonneg q (hqR.trans_lt hR_lt_K)).eq_or_lt with hq0 | hq_pos
      · exact absurd (hy_zero_prop q R hqR hR_lt_K hq0.symm) (Finset.mem_filter.mp hR_mem).2.ne'
      · exact hq_pos
    have hsum_restrict : ∑ q ∈ Finset.range K, (if q = 0 then θ 0 else θ q - θ (q - 1)) * y q =
        ∑ q ∈ Finset.range (R + 1), (if q = 0 then θ 0 else θ q - θ (q - 1)) * y q := by
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hR_lt_K)) ?_).symm
      intro q hqK hnot
      have hgt : R < q := by simpa [Finset.mem_range] using hnot
      have hq_not_pos : ¬ (0 < y q) := fun hqp ↦
        hgt.not_ge (Finset.le_max' posSet q (Finset.mem_filter.mpr ⟨hqK, hqp⟩))
      rw [le_antisymm (not_lt.mp hq_not_pos) (hy_nonneg q (Finset.mem_range.mp hqK)), mul_zero]
    rw [hsum_restrict, sum_abel_prefix]
    have hstep_bound : ∀ q ∈ Finset.range R,
        θ q * (y q - y (q + 1)) ≤ cj * Real.log (w * y q / y (q + 1)) := by
      intro q hqR_mem
      have hqR : q < R := Finset.mem_range.mp hqR_mem
      have hqK : q < K := hqR.trans hR_lt_K
      have hyq_pos : 0 < y q := hy_pos_le_R q hqR.le
      have hyq1_pos : 0 < y (q + 1) := hy_pos_le_R (q + 1) hqR
      set p := w * y q / y (q + 1)
      have hp_ge_one : 1 ≤ p := (one_le_div hyq1_pos).mpr (hy_ratio q (by omega) hyq1_pos)
      rcases le_or_gt (y (q + 1)) (y q) with hdec | hinc
      · have hθ_le_div : θ q ≤ cj / y q := (le_div_iff₀ hyq_pos).mpr (hθy_le q hqK)
        have h1 : θ q * (y q - y (q + 1)) ≤ cj * (1 - y (q + 1) / y q) :=
          (mul_le_mul_of_nonneg_right hθ_le_div (sub_nonneg.mpr hdec)).trans_eq
            (by field_simp [hyq_pos.ne'])
        have h2 : 1 - y (q + 1) / y q ≤ 1 - 1 / p := by
          have hp_inv : 1 / p = y (q + 1) / (w * y q) := by dsimp only [p]; rw [one_div, inv_div]
          rw [hp_inv]
          linarith [div_le_div_of_nonneg_left hyq1_pos.le hyq_pos
            (le_mul_of_one_le_left hyq_pos.le hw1)]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (h2.trans (one_sub_inv_le_log (zero_lt_one.trans_le hp_ge_one))) hcj.le)
      · exact (mul_nonpos_of_nonneg_of_nonpos (hθ_nonneg q hqK) (sub_nonpos.mpr hinc.le)).trans
          (mul_nonneg hcj.le (Real.log_nonneg hp_ge_one))
    have hsum_le := Finset.sum_le_sum hstep_bound
    rw [← Finset.mul_sum, sum_log_telescope R hw_pos hy_pos_le_R] at hsum_le
    have hR_le_L1 : (R : ℝ) ≤ (L : ℝ) - 1 := by
      have hcast : (R : ℝ) + 1 ≤ (L : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hR_lt_K).trans hKL
      linarith
    have hyR_pos : 0 < y R := hy_pos_le_R R le_rfl
    have hlog_le : Real.log (y 0 / y R) ≤ Real.log (M / m₀) :=
      Real.log_le_log (div_pos hy0_pos hyR_pos)
        ((div_le_div_of_nonneg_right hy0_le hyR_pos.le).trans
          (div_le_div_of_nonneg_left (hm₀_pos.le.trans hm₀_le_M) hm₀_pos (hy_lb R hR_lt_K hyR_pos)))
    have hmulw_le : (R : ℝ) * Real.log w ≤ ((L : ℝ) - 1) * Real.log w :=
      mul_le_mul_of_nonneg_right hR_le_L1 hlogw_nonneg
    calc
      (∑ q ∈ Finset.range R, θ q * (y q - y (q + 1))) + θ R * y R
          ≤ cj * ((R : ℝ) * Real.log w + Real.log (y 0 / y R)) + cj :=
        add_le_add hsum_le (hθy_le R hR_lt_K)
      _ = cj * (1 + (R : ℝ) * Real.log w + Real.log (y 0 / y R)) := by ring
      _ ≤ cj * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (M / m₀)) :=
        mul_le_mul_of_nonneg_left (by linarith) hcj.le

private lemma sum_Ico_sub_telescope (F : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ s ∈ Finset.Ico a b, (F (s + 1) - F s) = F b - F a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih]
    ring

private lemma sum_Ico_partition {K : ℕ} {idx : ℕ → ℕ} (hmono : ∀ q < K, idx q ≤ idx (q + 1))
    (h : ℕ → ℝ) :
    ∑ q ∈ Finset.range K, ∑ s ∈ Finset.Ico (idx q) (idx (q + 1)), h s =
      ∑ s ∈ Finset.Ico (idx 0) (idx K), h s := by
  induction K with
  | zero => simp
  | succ k ih =>
    have h0k : idx 0 ≤ idx k := by
      clear ih
      induction k with
      | zero => exact le_rfl
      | succ m ihm =>
        exact (ihm fun q hq ↦ hmono q (by omega)).trans (hmono m (by omega))
    rw [Finset.sum_range_succ, ih fun q hq ↦ hmono q (Nat.lt_succ_of_lt hq),
      Finset.sum_Ico_consecutive h h0k (hmono k (Nat.lt_succ_self k))]

private lemma record_per_elem_bound {g : Finset E → ℝ} {c : E → ℝ} {w M m₀ : ℝ}
    {L K t₀ : ℕ} {σ : ℕ → E} {η : ℕ → ℝ} {idx : ℕ → ℕ}
    (hg : IsWeakSubmodular g) (hw1 : 1 ≤ w) (hw : weakSubmodularityConst g ≤ w)
    (hc : ∀ j, 0 < c j) (hK1 : 1 ≤ K) (hKL : K ≤ L) (hL1 : 1 ≤ L)
    (hm₀_pos : 0 < m₀) (hm₀_le_M : m₀ ≤ M)
    (hη_nonneg : ∀ t < L, 0 ≤ η t)
    (h_eff : ∀ t < L, ∀ j ∉ (Finset.range t).image σ,
      η t * (marginalReturn g j ((Finset.range t).image σ) / c j) ≤
        marginalReturn g (σ t) ((Finset.range t).image σ) / c (σ t))
    (hidx0 : idx 0 = t₀)
    (hidx_lt : ∀ q < K, idx q < idx (q + 1))
    (hidx_mono_on : ∀ q₁ q₂, q₁ ≤ q₂ → q₂ ≤ K → idx q₁ ≤ idx q₂)
    (hidx_le_L : ∀ q ≤ K, idx q ≤ L)
    (hidx_gain : ∀ q < K, 0 < marginalReturn g (σ (idx q)) ((Finset.range (idx q)).image σ))
    (hmrg_t₀_eq : ∀ j : E, marginalReturn g j ((Finset.range t₀).image σ) = g {j})
    {j : E} (hj_M : g {j} ≤ M)
    (hj_m₀ : ∀ t < L, 0 < marginalReturn g j ((Finset.range t).image σ) →
      m₀ ≤ marginalReturn g j ((Finset.range t).image σ)) :
    let T := fun t ↦ (Finset.range t).image σ
    let gain := fun t ↦ marginalReturn g (σ t) (T t)
    let θ_raw := fun s ↦
      @dite ℝ (0 < gain s) (Classical.dec _) (fun _ ↦ c (σ s) * η s / gain s) (fun _ ↦ 0)
    let θ := fun q ↦ θ_raw (idx q)
    let u := fun q ↦ if q = 0 then θ 0 else θ q - θ (q - 1)
    ∑ q ∈ Finset.range K, u q * marginalReturn g j (T (idx q)) ≤
      c j * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (M / m₀)) := by
  let T : ℕ → Finset E := fun t ↦ (Finset.range t).image σ
  have hT_mono : Monotone T := monotone_nat_of_le_succ fun t ↦ by
    simp [T, Finset.range_add_one, Finset.image_insert, Finset.subset_insert]
  let gain : ℕ → ℝ := fun t ↦ marginalReturn g (σ t) (T t)
  let θ_raw : ℕ → ℝ := fun s ↦
    @dite ℝ (0 < gain s) (Classical.dec _) (fun _ ↦ c (σ s) * η s / gain s) (fun _ ↦ 0)
  let θ : ℕ → ℝ := fun q ↦ θ_raw (idx q)
  have hθ_nonneg : ∀ q < K, 0 ≤ θ q := fun q hq ↦ by
    have hidx_q_L : idx q < L := (hidx_lt q hq).trans_le (hidx_le_L (q + 1) hq)
    have hgp : 0 < gain (idx q) := hidx_gain q hq
    dsimp only [θ, θ_raw]; rw [dite_eq_left_of_eq_true (eq_true hgp)]
    exact div_nonneg (mul_nonneg (hc _).le (hη_nonneg _ hidx_q_L)) hgp.le
  refine weighted_marginal_sum_le hK1 hKL hL1 hw1 (hc j) hm₀_pos hm₀_le_M hθ_nonneg
    (fun q _ ↦ hg.marginalReturn_nonneg j (T (idx q))) ?_ ?_ ?_ ?_ ?_
  · intro q r hqr hrK hyq0
    by_cases hjTr : j ∈ T (idx r)
    · exact marginalReturn_of_mem g hjTr
    · exact (isWeakSubmodular_iff_zero_imp.mp hg).2
        (hT_mono (hidx_mono_on q r hqr hrK.le)) hjTr hyq0
  · intro q hq1K hyq1_pos
    have hj_not : j ∉ T (idx (q + 1)) := fun hmem ↦ hyq1_pos.ne' (marginalReturn_of_mem g hmem)
    exact hg.marginalReturn_le_mul_of_le hw
      (hT_mono (hidx_lt q (Nat.lt_of_succ_lt hq1K)).le) hj_not
  · intro q hqK
    by_cases hjTq : j ∈ T (idx q)
    · rw [marginalReturn_of_mem g hjTq, mul_zero]; exact (hc j).le
    · have hidx_q_L : idx q < L := (hidx_lt q hqK).trans_le (hidx_le_L (q + 1) hqK)
      have hgp : 0 < gain (idx q) := hidx_gain q hqK
      have heff_q := h_eff (idx q) hidx_q_L j hjTq
      dsimp only [θ, θ_raw]; rw [dite_eq_left_of_eq_true (eq_true hgp)]
      have hmul1 : η (idx q) * (marginalReturn g j (T (idx q)) / c j) *
          (c (σ (idx q)) * c j) ≤
          (gain (idx q) / c (σ (idx q))) * (c (σ (idx q)) * c j) :=
        mul_le_mul_of_nonneg_right heff_q (mul_pos (hc _) (hc j)).le
      have hlhs : η (idx q) * (marginalReturn g j (T (idx q)) / c j) * (c (σ (idx q)) * c j) =
          c (σ (idx q)) * η (idx q) * marginalReturn g j (T (idx q)) := by
        field_simp [(hc j).ne']
      have hrhs : (gain (idx q) / c (σ (idx q))) * (c (σ (idx q)) * c j) =
          gain (idx q) * c j := by
        field_simp [(hc (σ (idx q))).ne']
      rw [hlhs, hrhs] at hmul1
      rw [div_mul_eq_mul_div, div_le_iff₀ hgp, mul_comm (c j)]
      exact hmul1
  · rw [hidx0, hmrg_t₀_eq j]; exact hj_M
  · intro q hqK hyq_pos
    exact hj_m₀ (idx q) ((hidx_lt q hqK).trans_le (hidx_le_L (q + 1) hqK)) hyq_pos

/-- **Record-index weak-submodular Wolsey duality bound for general trajectories**: for any
normalized weak-submodular objective `g` bounded above by `A > 0` with
`weakSubmodularityConst g ≤ w` (`1 ≤ w`), positive element costs `c`, feasible target set `S_opt`
(`A ≤ g S_opt`), and any `L`-step sequence `σ : ℕ → E` reaching `A ≤ g ((Finset.range L).image σ)`
with nonnegative step efficiencies `η` satisfying the greedy ratio comparison on `g`, the
efficiency-weighted cost sum `∑_{t < L} c (σ t) * η t` is bounded by
`w * setCost c S_opt * (1 + (L - 1) * log w + log (M / m₀))`. -/
theorem sum_cost_mul_eff_le_of_trajectory {g : Finset E → ℝ} {c : E → ℝ} {A w M m₀ : ℝ}
    {S_opt : Finset E} {L : ℕ} {σ : ℕ → E} {η : ℕ → ℝ}
    (hg : IsWeakSubmodular g) (hg0 : g ∅ = 0) (hg_le : ∀ S, g S ≤ A)
    (hA_pos : 0 < A) (hw1 : 1 ≤ w) (hw : weakSubmodularityConst g ≤ w)
    (hc : ∀ j, 0 < c j) (hopt : A ≤ g S_opt)
    (hTL : A ≤ g ((Finset.range L).image σ))
    (hη_nonneg : ∀ t < L, 0 ≤ η t)
    (hη_zero : ∀ t < L, marginalReturn g (σ t) ((Finset.range t).image σ) = 0 → η t = 0)
    (h_eff : ∀ t < L, ∀ j ∉ (Finset.range t).image σ,
      η t * (marginalReturn g j ((Finset.range t).image σ) / c j) ≤
        marginalReturn g (σ t) ((Finset.range t).image σ) / c (σ t))
    (hM : ∀ j ∈ S_opt, g {j} ≤ M) (hm₀_pos : 0 < m₀)
    (hm₀ : ∀ t < L, ∀ j ∈ S_opt,
      0 < marginalReturn g j ((Finset.range t).image σ) →
        m₀ ≤ marginalReturn g j ((Finset.range t).image σ)) :
    ∑ t ∈ Finset.range L, c (σ t) * η t ≤
      w * setCost c S_opt * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (M / m₀)) := by
  let T : ℕ → Finset E := fun t ↦ (Finset.range t).image σ
  have hT0 : T 0 = ∅ := by simp [T]
  have hT_succ : ∀ t, T (t + 1) = insert (σ t) (T t) := fun t ↦ by
    simp [T, Finset.range_add_one, Finset.image_insert]
  have hTL_eq : g (T L) = A := le_antisymm (hg_le (T L)) hTL
  have hL1 : 1 ≤ L := by
    by_contra! hL0; obtain rfl : L = 0 := Nat.lt_one_iff.mp hL0; rw [hT0, hg0] at hTL_eq; linarith
  have hm₀_le_M : m₀ ≤ M := by
    have hex_j : ∃ j ∈ S_opt, 0 < g {j} := by
      by_contra! hall0
      have hsum0 : ∑ j ∈ S_opt, g {j} ≤ 0 := Finset.sum_nonpos hall0
      linarith [hopt, (hg.le_weakSubmodularityConst_mul_sum_singleton hg0 S_opt).trans
        (mul_nonpos_of_nonneg_of_nonpos (weakSubmodularityConst_nonneg g) hsum0)]
    obtain ⟨j₁, hj₁_mem, hj₁_pos⟩ := hex_j
    have hmg₁ : 0 < marginalReturn g j₁ (T 0) := by
      rwa [hT0, marginalReturn_empty_of_map_empty hg0]
    exact (hm₀ 0 hL1 j₁ hj₁_mem hmg₁).trans
      ((by rw [hT0, marginalReturn_empty_of_map_empty hg0] :
        marginalReturn g j₁ (T 0) = g {j₁}).trans_le (hM j₁ hj₁_mem))
  let gain : ℕ → ℝ := fun t ↦ marginalReturn g (σ t) (T t)
  have hgain_nonneg : ∀ t, 0 ≤ gain t := fun t ↦ hg.marginalReturn_nonneg (σ t) (T t)
  have hex_pos : ∃ t, t < L ∧ 0 < gain t := by
    by_contra! hall0
    have htel := sum_marginalReturn_range g σ L
    have hsum_gain : ∑ t ∈ Finset.range L, gain t = A := by
      simpa only [T, gain, hg0, sub_zero, hTL_eq] using htel
    linarith [Finset.sum_nonpos fun t ht ↦ hall0 t (Finset.mem_range.mp ht)]
  let t₀ := @Nat.find _ (Classical.decPred _) hex_pos
  obtain ⟨ht₀_lt, hgain_t₀⟩ := @Nat.find_spec _ (Classical.decPred _) hex_pos
  have hzero_before : ∀ s < t₀, gain s = 0 := fun s hs ↦
    le_antisymm (not_lt.mp fun hpos ↦
      @Nat.find_min _ (Classical.decPred _) hex_pos s hs ⟨hs.trans ht₀_lt, hpos⟩) (hgain_nonneg s)
  have hmrg_t₀_eq : ∀ j : E, marginalReturn g j (T t₀) = g {j} := by
    have haux : ∀ s ≤ t₀, ∀ j : E, marginalReturn g j (T s) = g {j} := fun s hs ↦ by
      induction s with
      | zero => intro j; rw [hT0, marginalReturn_empty_of_map_empty hg0]
      | succ s ihs =>
        intro j
        rw [hT_succ, marginalReturn_insert_eq_of_zero hg (hzero_before s (Nat.lt_of_succ_le hs)),
          ihs (Nat.le_of_succ_le hs)]
    exact haux t₀ le_rfl
  let θ_raw : ℕ → ℝ := fun s ↦
    @dite ℝ (0 < gain s) (Classical.dec _) (fun _ ↦ c (σ s) * η s / gain s) (fun _ ↦ 0)
  have hsum_from_t₀ : ∑ s ∈ Finset.range L, c (σ s) * η s =
      ∑ s ∈ Finset.Ico t₀ L, θ_raw s * (g (T (s + 1)) - g (T s)) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le t₀) ht₀_lt.le]
    have hpre0 : ∑ s ∈ Finset.Ico 0 t₀, c (σ s) * η s = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hs_lt : s < t₀ := (Finset.mem_Ico.mp hs).2
        rw [hη_zero s (hs_lt.trans ht₀_lt) (hzero_before s hs_lt), mul_zero]
    rw [hpre0, zero_add]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsL : s < L := (Finset.mem_Ico.mp hs).2
    rw [hT_succ s, ← marginalReturn_def]
    change c (σ s) * η s = θ_raw s * gain s
    by_cases hgs : 0 < gain s
    · dsimp only [θ_raw]; rw [dite_eq_left_of_eq_true (eq_true hgs)]
      exact (div_mul_cancel₀ _ hgs.ne').symm
    · have hg_eq0 : gain s = 0 := le_antisymm (not_lt.mp hgs) (hgain_nonneg s)
      rw [hη_zero s hsL hg_eq0, hg_eq0, mul_zero, mul_zero]
  obtain ⟨K, hK1, hKL, hidxK, hidx_lt, hidx_gain, hidx_θ_inc, hidx_max⟩ :=
    recIdx_properties (θ := θ_raw) ht₀_lt hgain_t₀
  set idx := recIdx L t₀ gain θ_raw
  have hidx0 : idx 0 = t₀ := rfl
  have hidx_mono_on : ∀ q₁ q₂, q₁ ≤ q₂ → q₂ ≤ K → idx q₁ ≤ idx q₂ := by
    intro q₁ q₂ h12 h2K
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
    clear h12
    induction d with
    | zero => simp
    | succ d ihd => exact le_trans (ihd (by omega)) (hidx_lt (q₁ + d) (by omega)).le
  have hidx_le_L : ∀ q ≤ K, idx q ≤ L := fun q hq ↦ (hidx_mono_on q K hq le_rfl).trans_eq hidxK
  have hblock_le : ∀ q ∈ Finset.range K,
      ∑ s ∈ Finset.Ico (idx q) (idx (q + 1)), θ_raw s * (g (T (s + 1)) - g (T s)) ≤
        θ_raw (idx q) * (g (T (idx (q + 1))) - g (T (idx q))) := fun q hq_mem ↦ by
    have hq : q < K := Finset.mem_range.mp hq_mem
    rw [← sum_Ico_sub_telescope (fun s ↦ g (T s)) (hidx_lt q hq).le, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    obtain ⟨hs1, hs2⟩ := Finset.mem_Ico.mp hs
    have hdiff_eq : g (T (s + 1)) - g (T s) = gain s := by rw [hT_succ]; rfl
    rw [hdiff_eq]
    by_cases hgs : 0 < gain s
    · exact mul_le_mul_of_nonneg_right (hidx_max q hq s hs1 hs2 hgs) hgs.le
    · rw [le_antisymm (not_lt.mp hgs) (hgain_nonneg s), mul_zero, mul_zero]
  have hpart := sum_Ico_partition (idx := idx) (fun q hq ↦ (hidx_lt q hq).le)
    (fun s ↦ θ_raw s * (g (T (s + 1)) - g (T s)))
  rw [hidx0, hidxK] at hpart
  let θ : ℕ → ℝ := fun q ↦ θ_raw (idx q)
  let a : ℕ → ℝ := fun q ↦ g (T (idx q))
  let u : ℕ → ℝ := fun q ↦ if q = 0 then θ 0 else θ q - θ (q - 1)
  have hu_nonneg : ∀ q < K, 0 ≤ u q := fun q hq ↦ by
    cases q with
    | zero =>
      have hg_idx0 : 0 < gain (idx 0) := hidx_gain 0 (Nat.pos_of_ne_zero (by omega))
      simp only [u, ↓reduceIte, θ, θ_raw, dite_eq_left_of_eq_true (eq_true hg_idx0)]
      exact div_nonneg (mul_nonneg (hc _).le (hη_nonneg _ ht₀_lt)) hg_idx0.le
    | succ q' =>
      simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      exact sub_nonneg.mpr (hidx_θ_inc q' hq).le
  have hcost_le_dual : ∑ s ∈ Finset.range L, c (σ s) * η s ≤
      ∑ q ∈ Finset.range K, u q * (A - a q) := by
    rw [hsum_from_t₀, ← hpart]
    refine (Finset.sum_le_sum hblock_le).trans_eq ?_
    have hab := sum_abel_target hK1 θ a
    rwa [show a K = A by simp [a, hidxK, hTL_eq]] at hab
  have hA_sub_le : ∀ q < K, A - a q ≤ w * ∑ j ∈ S_opt, marginalReturn g j (T (idx q)) :=
    fun q _ ↦ by
      have h1 : A - g (T (idx q)) ≤ g (T (idx q) ∪ S_opt) - g (T (idx q)) := by
        linarith [hopt, hg.monotone (Finset.subset_union_right (s₁ := T (idx q)) (s₂ := S_opt))]
      have h2 := hg.union_sub_le_mul_sum_sdiff hw (T (idx q)) S_opt
      have hsdiff_sum : ∑ j ∈ S_opt \ T (idx q), marginalReturn g j (T (idx q)) =
          ∑ j ∈ S_opt, marginalReturn g j (T (idx q)) :=
        Finset.sum_subset Finset.sdiff_subset fun j hjS hjnot ↦
          marginalReturn_of_mem g
            (by by_contra hnotT; exact hjnot (Finset.mem_sdiff.mpr ⟨hjS, hnotT⟩))
      rw [hsdiff_sum] at h2; exact h1.trans h2
  have hdual_swap : ∑ q ∈ Finset.range K, u q * (A - a q) ≤
      w * ∑ j ∈ S_opt, ∑ q ∈ Finset.range K, u q * marginalReturn g j (T (idx q)) := by
    calc
      ∑ q ∈ Finset.range K, u q * (A - a q)
          ≤ ∑ q ∈ Finset.range K, u q * (w * ∑ j ∈ S_opt, marginalReturn g j (T (idx q))) :=
        Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
          (hA_sub_le q (Finset.mem_range.mp hq)) (hu_nonneg q (Finset.mem_range.mp hq))
      _ = w * ∑ q ∈ Finset.range K, ∑ j ∈ S_opt, u q * marginalReturn g j (T (idx q)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← mul_assoc, mul_comm _ w, mul_assoc, Finset.mul_sum]
      _ = w * ∑ j ∈ S_opt, ∑ q ∈ Finset.range K, u q * marginalReturn g j (T (idx q)) := by
        rw [Finset.sum_comm]
  have hper_elem : ∀ j ∈ S_opt,
      ∑ q ∈ Finset.range K, u q * marginalReturn g j (T (idx q)) ≤
        c j * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (M / m₀)) := fun j hj_opt ↦
    record_per_elem_bound hg hw1 hw hc hK1 hKL hL1 hm₀_pos hm₀_le_M hη_nonneg h_eff hidx0
      hidx_lt hidx_mono_on hidx_le_L hidx_gain hmrg_t₀_eq (hM j hj_opt)
      (fun t ht hpos ↦ hm₀ t ht j hj_opt hpos)
  calc
    ∑ s ∈ Finset.range L, c (σ s) * η s ≤ ∑ q ∈ Finset.range K, u q * (A - a q) := hcost_le_dual
    _ ≤ w * ∑ j ∈ S_opt, ∑ q ∈ Finset.range K, u q * marginalReturn g j (T (idx q)) := hdual_swap
    _ ≤ w * ∑ j ∈ S_opt, c j * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (M / m₀)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_elem) (zero_le_one.trans hw1)
    _ = w * setCost c S_opt * (1 + ((L : ℝ) - 1) * Real.log w + Real.log (M / m₀)) := by
      rw [← Finset.sum_mul, setCost_def]; ring


end WolseyDuality

end Papers.arxiv_2404_03740

end
