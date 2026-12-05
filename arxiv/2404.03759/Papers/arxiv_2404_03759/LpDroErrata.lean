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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $L^\infty$ and $L^1$ Inner DRO Equivalence Errata and Exact $L^1$ Dual Form

Formalization of the $L^\infty$ and $L^1$ inner DRO equivalence refutations
(`\eqref{eq:equivalence}`, `main.tex:189–195` and `L205`) together with the exact closed-form
$L^1$ variational formula in *Localized Distributional Robustness in Submodular Multi-Task Subset
Selection* (`arXiv:2404.03759v1`).

## Main declarations

* **General nonnegativity & $L^1$ closed form**: `linfDroInnerObj_nonneg`,
  `l1DroInnerObj_nonneg`, `l1DroInnerObj_ge_sum_min`, `isLeast_l1DroInnerObj`,
  `sInf_l1DroInnerObj_eq`.
* **Refutations of `\eqref{eq:equivalence}`**: `exists_linf_dro_equivalence_counterexample`,
  `exists_l1_dro_equivalence_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2404.03759v1`):
  Section 3, `\eqref{eq:equivalence}` (`L189–195`) and `L205`.

## Formalization Notes

* `\eqref{eq:equivalence}` claims that minimizing `∑ i, P i * f i S + λ ‖P - Q‖_∞` (and
  similarly with `‖P - Q‖_1` at `L205`) over `P ∈ Δ_n` equals `min_i (f_i(S) - λ Q_i)`. On a
  `Fin 2` unit-coverage witness with `Q = ![1/2, 1/2]`, `λ = 1`, and `S = {0}`, both `L^∞` and
  `L^1` inner infima equal `1/2 > 0`, whereas `min_i (f_i(S) - Q_i) = -1/2 < 0`. The true `L^1`
  minimum is `∑ i, Q_i * min (f_i(S), min_j f_j(S) + 2λ)`.
-/

public section

open scoped BigOperators
open ProbabilityTheory Optimization

namespace Papers.arxiv_2404_03759

private lemma inf'_univ_fin_two (g : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty g = min (g 0) (g 1) := by
  refine le_antisymm (le_min (Finset.inf'_le g (Finset.mem_univ 0))
    (Finset.inf'_le g (Finset.mem_univ 1))) ?_
  rw [Finset.le_inf'_iff]
  intro i _
  fin_cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

private def twoTaskUnitCover (i : Fin 2) (S : Finset (Fin 2)) : ℝ :=
  ∑ e ∈ S, if e = i then (1 : ℝ) else 0

private lemma isPolymatroidFn_twoTaskUnitCover (i : Fin 2) :
    IsPolymatroidFn (twoTaskUnitCover i) :=
  isPolymatroidFn_finsetSum fun e ↦ by split_ifs <;> norm_num

private lemma twoTaskUnitCover_univ_pos (i : Fin 2) : 0 < twoTaskUnitCover i Finset.univ := by
  dsimp only [twoTaskUnitCover]
  rw [Fin.sum_univ_two]
  fin_cases i <;> norm_num

private lemma twoTaskUnitCover_zero_singleton : twoTaskUnitCover 0 {0} = 1 := by
  simp [twoTaskUnitCover]

private lemma twoTaskUnitCover_one_singleton : twoTaskUnitCover 1 {0} = 0 := by
  simp [twoTaskUnitCover]

/-! ### $L^\infty$ and $L^1$ inner DRO equivalence discrepancies and exact $L^1$ dual form -/

section LpDroErrata

/-- Under nonnegative task values `0 ≤ f i S`, `0 ≤ lam`, and `IsProbDist P`, the `L^∞` inner DRO
objective `linfDroInnerObj f Q P lam S` is always nonnegative. -/
theorem linfDroInnerObj_nonneg {ι E : Type*} [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset E) (hf : ∀ i, 0 ≤ f i S) (hP : IsProbDist P) :
    0 ≤ linfDroInnerObj f Q P lam S := by
  rw [linfDroInnerObj_apply]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP.nonneg i) (hf i))
    (mul_nonneg hlam dist_nonneg)

/-- Under nonnegative task values `0 ≤ f i S`, `0 ≤ lam`, and `IsProbDist P`, the `L^1` inner DRO
objective `l1DroInnerObj f Q P lam S` is always nonnegative. -/
theorem l1DroInnerObj_nonneg {ι E : Type*} [Fintype ι] (f : ι → Finset E → ℝ) (Q P : ι → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (S : Finset E) (hf : ∀ i, 0 ≤ f i S) (hP : IsProbDist P) :
    0 ≤ l1DroInnerObj f Q P lam S := by
  rw [l1DroInnerObj_apply]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hP.nonneg i) (hf i))
    (mul_nonneg hlam (StarCone.l1Dist_nonneg P Q))

private lemma l1Dist_eq_two_mul_sum_max_sub {ι : Type*} [Fintype ι] {P Q : ι → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    StarCone.l1Dist P Q = 2 * ∑ i : ι, max (Q i - P i) 0 := by
  have hzero : ∑ i : ι, (Q i - P i) = 0 := by
    rw [Finset.sum_sub_distrib, hQ.sum_eq_one, hP.sum_eq_one, sub_self]
  have hdecomp : ∀ i : ι, |P i - Q i| = 2 * max (Q i - P i) 0 - (Q i - P i) := fun i ↦ by
    rcases le_total (P i) (Q i) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  calc
    StarCone.l1Dist P Q = ∑ i : ι, |P i - Q i| := StarCone.l1Dist_eq_sum P Q
    _ = ∑ i : ι, (2 * max (Q i - P i) 0 - (Q i - P i)) := Finset.sum_congr rfl fun i _ ↦ hdecomp i
    _ = 2 * (∑ i : ι, max (Q i - P i) 0) - ∑ i : ι, (Q i - P i) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 2 * ∑ i : ι, max (Q i - P i) 0 := by rw [hzero, sub_zero]

private lemma mul_min_le_mul_add_max_sub {q p a b : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (ha : 0 ≤ a) :
    q * min a b ≤ p * a + b * max (q - p) 0 := by
  rcases le_total q p with hqp | hpq
  · rw [max_eq_right (sub_nonpos.mpr hqp), mul_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left (min_le_left a b) hq).trans (mul_le_mul_of_nonneg_right hqp ha)
  · rw [max_eq_left (sub_nonneg.mpr hpq)]
    have h1 : p * min a b ≤ p * a := mul_le_mul_of_nonneg_left (min_le_left a b) hp
    have h2 : (q - p) * min a b ≤ (q - p) * b :=
      mul_le_mul_of_nonneg_left (min_le_right a b) (sub_nonneg.mpr hpq)
    calc
      q * min a b = p * min a b + (q - p) * min a b := by ring
      _ ≤ p * a + (q - p) * b := add_le_add h1 h2
      _ = p * a + b * (q - p) := by ring

/-- Exact lower bound for the `L^1`-regularized DRO inner problem: for any `lam : ℝ` and any
probability distributions `Q, P : ι → ℝ` (`IsProbDist`), `l1DroInnerObj f Q P lam S` is bounded
below by `∑ i, Q i * min (f i S) (m + 2 * lam)`, where `m = min_j f_j(S)`. -/
theorem l1DroInnerObj_ge_sum_min {ι E : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → Finset E → ℝ) {Q P : ι → ℝ} (hQ : IsProbDist Q) (hP : IsProbDist P)
    (lam : ℝ) (S : Finset E) :
    ∑ i : ι, Q i *
        min (f i S) ((Finset.univ.inf' Finset.univ_nonempty fun j ↦ f j S) + 2 * lam) ≤
      l1DroInnerObj f Q P lam S := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ f j S
  have hm_le : ∀ i : ι, m ≤ f i S := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  have hmin_shift : ∀ i : ι, min (f i S) (m + 2 * lam) = m + min (f i S - m) (2 * lam) :=
    fun i ↦ by
      rcases le_total (f i S) (m + 2 * lam) with h | h
      · have h' : f i S - m ≤ 2 * lam := by linarith
        rw [min_eq_left h, min_eq_left h']; ring
      · have h' : 2 * lam ≤ f i S - m := by linarith
        rw [min_eq_right h, min_eq_right h']
  have hterm : ∀ i : ι,
      Q i * min (f i S - m) (2 * lam) ≤ P i * (f i S - m) + (2 * lam) * max (Q i - P i) 0 :=
    fun i ↦ mul_min_le_mul_add_max_sub (hQ.nonneg i) (hP.nonneg i) (sub_nonneg.mpr (hm_le i))
  have hsum_term := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hlhs_eq : ∑ i : ι, Q i * min (f i S) (m + 2 * lam) =
      m + ∑ i : ι, Q i * min (f i S - m) (2 * lam) := by
    simp_rw [hmin_shift, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hQ.sum_eq_one, one_mul]
  have hrhs_eq : ∑ i : ι, (P i * (f i S - m) + (2 * lam) * max (Q i - P i) 0) =
      l1DroInnerObj f Q P lam S - m := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i : ι, P i * (f i S - m) = (∑ i : ι, P i * f i S) - m := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.sum_eq_one, one_mul]
    have h2 : ∑ i : ι, (2 * lam) * max (Q i - P i) 0 = lam * StarCone.l1Dist P Q := by
      rw [← Finset.mul_sum, l1Dist_eq_two_mul_sum_max_sub hP hQ]; ring
    rw [h1, h2, l1DroInnerObj_apply]; ring
  change ∑ i : ι, Q i * min (f i S) (m + 2 * lam) ≤ _
  linarith [hlhs_eq, hrhs_eq, hsum_term]

/-- **Exact closed form of the `L^1`-regularized inner DRO problem** (`IsLeast` form):
for `IsProbDist Q` and `0 ≤ lam`, the minimum of `l1DroInnerObj f Q P lam S` over `IsProbDist P`
equals `∑ i, Q i * min (f i S) (min_j f_j(S) + 2 * lam)`, attained by shifting all mass from tasks
with `f i S > m + 2 * lam` onto a minimizing task `i₀`. -/
theorem isLeast_l1DroInnerObj {ι E : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q) {lam : ℝ} (hlam : 0 ≤ lam)
    (S : Finset E) :
    IsLeast ((fun P : ι → ℝ ↦ l1DroInnerObj f Q P lam S) '' {P | IsProbDist P})
      (∑ i : ι, Q i *
        min (f i S) ((Finset.univ.inf' Finset.univ_nonempty fun j ↦ f j S) + 2 * lam)) := by
  classical
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ f j S
  refine ⟨?_, ?_⟩
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j ↦ f j S
    have hfi₀ : f i₀ S = m := hi₀.symm
    let M : ℝ := ∑ j : ι, if f j S ≤ m + 2 * lam then 0 else Q j
    let P : ι → ℝ := fun i ↦
      (if f i S ≤ m + 2 * lam then Q i else 0) + if i = i₀ then M else 0
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact le_rfl
      · exact hQ.nonneg j
    have hP : IsProbDist P := by
      rw [isProbDist_iff]
      refine ⟨fun i ↦ add_nonneg (by split_ifs; exacts [hQ.nonneg i, le_rfl])
        (by split_ifs; exacts [hM_nn, le_rfl]), ?_⟩
      simp_rw [P, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte, M, ← Finset.sum_add_distrib]
      have hsplit : ∀ j : ι,
          (if f j S ≤ m + 2 * lam then Q j else 0) +
            (if f j S ≤ m + 2 * lam then 0 else Q j) = Q j := fun j ↦ by
        split_ifs <;> ring
      simp_rw [hsplit, hQ.sum_eq_one]
    have hi₀_le : f i₀ S ≤ m + 2 * lam := by linarith
    have hmax_pt : ∀ i : ι, max (Q i - P i) 0 = if f i S ≤ m + 2 * lam then 0 else Q i :=
      fun i ↦ by
        by_cases hi : i = i₀
        · rw [hi]
          have hsub : Q i₀ - P i₀ = -M := by dsimp only [P]; simp [hi₀_le]
          rw [hsub, max_eq_right (neg_nonpos.mpr hM_nn),
            ite_eq_left_iff.mpr fun h ↦ absurd hi₀_le h]
        · dsimp only [P]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, add_zero]
          split_ifs with hle <;> simp [hQ.nonneg i]
    have hl1 : StarCone.l1Dist P Q = 2 * M := by
      rw [l1Dist_eq_two_mul_sum_max_sub hP hQ]
      simp_rw [hmax_pt, M]
    have hsum_f : ∑ i : ι, P i * f i S =
        (∑ i : ι, if f i S ≤ m + 2 * lam then Q i * f i S else 0) + M * m := by
      have hpt : ∀ i : ι, P i * f i S =
          (if f i S ≤ m + 2 * lam then Q i * f i S else 0) + if i = i₀ then M * m else 0 :=
        fun i ↦ by
          dsimp only [P]
          by_cases hi : i = i₀
          · rw [hi]; simp [hfi₀, add_mul]
          · simp only [hi, ite_false, add_zero]; split_ifs <;> ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
    have hobj : l1DroInnerObj f Q P lam S = ∑ i : ι, Q i * min (f i S) (m + 2 * lam) := by
      rw [l1DroInnerObj_apply, hl1, hsum_f]
      have hM_mul : M * (m + 2 * lam) = ∑ i : ι, if f i S ≤ m + 2 * lam then 0 else
          Q i * (m + 2 * lam) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      have htot : (∑ i : ι, if f i S ≤ m + 2 * lam then Q i * f i S else 0) +
          (∑ i : ι, if f i S ≤ m + 2 * lam then 0 else Q i * (m + 2 * lam)) =
          ∑ i : ι, Q i * min (f i S) (m + 2 * lam) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          split_ifs with hle
          · rw [add_zero, min_eq_left hle]
          · rw [zero_add, min_eq_right (le_of_not_ge hle)]
      linarith
    exact ⟨P, hP, hobj⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact l1DroInnerObj_ge_sum_min f hQ hP lam S

/-- Exact `sInf` form of `isLeast_l1DroInnerObj`. -/
theorem sInf_l1DroInnerObj_eq {ι E : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q) {lam : ℝ} (hlam : 0 ≤ lam)
    (S : Finset E) :
    sInf ((fun P : ι → ℝ ↦ l1DroInnerObj f Q P lam S) '' {P | IsProbDist P}) =
      ∑ i : ι, Q i *
        min (f i S) ((Finset.univ.inf' Finset.univ_nonempty fun j ↦ f j S) + 2 * lam) :=
  (isLeast_l1DroInnerObj f hQ hlam S).csInf_eq

/-- Counterexample refuting the $L^\infty$ inner DRO equivalence with `min_i (f_i(S) - λ Q_i)`:
for the 2-task additive coverage family `f i S = ∑ e ∈ S, 1_{e = i}` on `Fin 2` with
`Q = ![1/2, 1/2]`, `lam = 1`, `K = 1`, and `S = {0}`, every `P ∈ Δ_2` gives
`1/2 ≤ linfDroInnerObj f Q P 1 S` (attained at `1/2`), whereas `min_i (f_i(S) - Q_i) = -1/2`. -/
theorem exists_linf_dro_equivalence_counterexample :
    ∃ (f : Fin 2 → Finset (Fin 2) → ℝ) (Q : Fin 2 → ℝ) (S : Finset (Fin 2)),
      (∀ i, IsPolymatroidFn (f i)) ∧ (∀ i, 0 < f i Finset.univ) ∧
      IsProbDist Q ∧ S.card ≤ 1 ∧
      IsLeast ((fun P : Fin 2 → ℝ ↦ linfDroInnerObj f Q P 1 S) '' {P | IsProbDist P}) (1 / 2) ∧
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦ f i S - 1 * Q i) = -(1 / 2) ∧
      ∀ P : Fin 2 → ℝ, IsProbDist P →
        (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦ f i S - 1 * Q i) < 0 ∧
        0 < linfDroInnerObj f Q P 1 S := by
  let Q : Fin 2 → ℝ := binaryPrior (1 / 2)
  let S : Finset (Fin 2) := {0}
  have hQ : IsProbDist Q := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hQ0 : Q 0 = 1 / 2 := binaryPrior_zero (1 / 2)
  have hQ1 : Q 1 = 1 / 2 := by
    rw [show Q = binaryPrior (1 / 2) from rfl, binaryPrior_one]; norm_num
  have hmin : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
      twoTaskUnitCover i S - 1 * Q i) = -(1 / 2) := by
    rw [inf'_univ_fin_two, twoTaskUnitCover_zero_singleton, twoTaskUnitCover_one_singleton,
      hQ0, hQ1]
    norm_num
  have hleast : IsLeast
      ((fun P : Fin 2 → ℝ ↦ linfDroInnerObj twoTaskUnitCover Q P 1 S) '' {P | IsProbDist P})
      (1 / 2) := by
    refine ⟨⟨Q, hQ, ?_⟩, ?_⟩
    · dsimp only
      rw [linfDroInnerObj_apply, Fin.sum_univ_two, dist_self,
        twoTaskUnitCover_zero_singleton, twoTaskUnitCover_one_singleton, hQ0]
      simp
    · rintro _ ⟨P, hP, rfl⟩
      dsimp only
      rw [linfDroInnerObj_apply, Fin.sum_univ_two,
        twoTaskUnitCover_zero_singleton, twoTaskUnitCover_one_singleton]
      have habs : Q 0 - P 0 ≤ |P 0 - Q 0| := by linarith [neg_le_abs (P 0 - Q 0)]
      have hdist : |P 0 - Q 0| ≤ dist P Q := by
        rw [dist_eq_norm, ← Real.norm_eq_abs]
        exact norm_le_pi_norm (P - Q) 0
      rw [hQ0] at habs hdist
      linarith [hP.nonneg 1, habs, hdist]
  refine ⟨twoTaskUnitCover, Q, S, isPolymatroidFn_twoTaskUnitCover, twoTaskUnitCover_univ_pos, hQ,
    by simp [S], hleast, hmin, fun P hP ↦ ?_⟩
  have hhalf : 1 / 2 ≤ linfDroInnerObj twoTaskUnitCover Q P 1 S := hleast.2 ⟨P, hP, rfl⟩
  exact ⟨by linarith [hmin], by linarith⟩

/-- Counterexample refuting the $L^1$ inner DRO equivalence with `min_i (f_i(S) - λ Q_i)`: on the
same `Fin 2` instance with `Q = ![1/2, 1/2]`, `lam = 1`, `K = 1`, and `S = {0}`,
`l1DroInnerObj f Q P 1 S` has exact minimum `1/2` over `IsProbDist P`, whereas
`min_i (f_i(S) - Q_i) = -1/2`. -/
theorem exists_l1_dro_equivalence_counterexample :
    ∃ (f : Fin 2 → Finset (Fin 2) → ℝ) (Q : Fin 2 → ℝ) (S : Finset (Fin 2)),
      (∀ i, IsPolymatroidFn (f i)) ∧ (∀ i, 0 < f i Finset.univ) ∧
      IsProbDist Q ∧ S.card ≤ 1 ∧
      IsLeast ((fun P : Fin 2 → ℝ ↦ l1DroInnerObj f Q P 1 S) '' {P | IsProbDist P}) (1 / 2) ∧
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦ f i S - 1 * Q i) = -(1 / 2) ∧
      ∀ P : Fin 2 → ℝ, IsProbDist P →
        (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦ f i S - 1 * Q i) < 0 ∧
        0 < l1DroInnerObj f Q P 1 S := by
  let Q : Fin 2 → ℝ := binaryPrior (1 / 2)
  let S : Finset (Fin 2) := {0}
  have hQ : IsProbDist Q := isProbDist_binaryPrior (by norm_num) (by norm_num)
  have hQ0 : Q 0 = 1 / 2 := binaryPrior_zero (1 / 2)
  have hQ1 : Q 1 = 1 / 2 := by
    rw [show Q = binaryPrior (1 / 2) from rfl, binaryPrior_one]; norm_num
  have hmin : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦
      twoTaskUnitCover i S - 1 * Q i) = -(1 / 2) := by
    rw [inf'_univ_fin_two, twoTaskUnitCover_zero_singleton, twoTaskUnitCover_one_singleton,
      hQ0, hQ1]
    norm_num
  have hleast_raw :=
    isLeast_l1DroInnerObj twoTaskUnitCover hQ (by norm_num : (0 : ℝ) ≤ 1) S
  have hm_val : (Finset.univ.inf' Finset.univ_nonempty fun j : Fin 2 ↦
      twoTaskUnitCover j S) = 0 := by
    rw [inf'_univ_fin_two, twoTaskUnitCover_zero_singleton, twoTaskUnitCover_one_singleton]
    norm_num
  have hsum_val : (∑ i : Fin 2, Q i * min (twoTaskUnitCover i S)
      ((Finset.univ.inf' Finset.univ_nonempty fun j : Fin 2 ↦ twoTaskUnitCover j S) + 2 * 1)) =
      1 / 2 := by
    rw [hm_val, Fin.sum_univ_two, twoTaskUnitCover_zero_singleton, twoTaskUnitCover_one_singleton,
      hQ0, hQ1]
    norm_num
  rw [hsum_val] at hleast_raw
  refine ⟨twoTaskUnitCover, Q, S, isPolymatroidFn_twoTaskUnitCover, twoTaskUnitCover_univ_pos, hQ,
    by simp [S], hleast_raw, hmin, fun P hP ↦ ?_⟩
  have hhalf : 1 / 2 ≤ l1DroInnerObj twoTaskUnitCover Q P 1 S := hleast_raw.2 ⟨P, hP, rfl⟩
  exact ⟨by linarith [hmin], by linarith⟩

end LpDroErrata

end Papers.arxiv_2404_03759
