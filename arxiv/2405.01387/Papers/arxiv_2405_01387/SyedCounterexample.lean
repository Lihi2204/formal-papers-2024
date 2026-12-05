module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Abernethy, Robert E. Schapire, Umar
   Syed, "Lexicographic Optimization: Algorithms and Stability", arXiv:2405.01387,
   https://arxiv.org/abs/2405.01387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01387.ZeroSumMWU

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Syed's Constant-Stepsize MWU Non-Convergence Counterexample

Formalization of Syed (2010), Theorem 3.7 as summarized in Section 5.3 (`paper.tex:693-695`) of
Abernethy, Schapire, and Syed, *Lexicographic Optimization: Algorithms and Stability*
(`arXiv:2405.01387`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_01387.syedCounterexampleMatrix`: the family of `3 × 4` payoff matrices
  `M_b` parametrized by `b : ℕ`.
- `Papers.arxiv_2405_01387.lexmaxSet_syedMatrix`,
  `Papers.arxiv_2405_01387.isColLexMaxStrategy_syedMatrix_iff`: for `b ≥ 2`, `![0, 1, 0, 0]` is
  the unique lexicographically optimal column strategy, achieving payoff `![1, 0, 0]`.
- `Papers.arxiv_2405_01387.syed_mwu_alternates_of_exp_gt`,
  `Papers.arxiv_2405_01387.syed_mwu_alternates`: along every constant-stepsize MWU trajectory
  (`η > 0`, `b ≥ 2`, `3 < exp (2 * η * b)`), the column plays alternate between `Pi.single 2 1`
  and `Pi.single 0 1`.
- `Papers.arxiv_2405_01387.syed_mwu_no_convergence_of_exp_gt`,
  `Papers.arxiv_2405_01387.syed_mwu_no_convergence`,
  `Papers.arxiv_2405_01387.not_tendsto_mwuAvgQ_syedMatrix`,
  `Papers.arxiv_2405_01387.exists_syed_mwu_no_convergence`: non-convergence of `mwuAvgQ q T` to
  the unique lexicographic column strategy (`‖mwuAvgQ q T - ![0, 1, 0, 0]‖ ≥ 1`,
  `lexDistort ≥ 1 / 2`, `¬ Tendsto ...`), together with an explicit trajectory witness.

## Formalization Notes

- `paper.tex:694` writes "row player" instead of "column player" for `q̄_T`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2405_01387

section SyedCounterexample

/-- The `3 × 4` payoff matrix from Syed (2010), Theorem 3.7 (`paper.tex:693-695`). -/
def syedCounterexampleMatrix (b : ℕ) : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of ![![-(b : ℝ), 1, (b : ℝ), -(b : ℝ)],
              ![-(b : ℝ), 0, (b : ℝ), -(b : ℝ)],
              ![(b : ℝ), 0, -(b : ℝ), -(b : ℝ)]]

theorem syedCounterexampleMatrix_def (b : ℕ) :
    syedCounterexampleMatrix b = Matrix.of ![![-(b : ℝ), 1, (b : ℝ), -(b : ℝ)],
      ![-(b : ℝ), 0, (b : ℝ), -(b : ℝ)], ![(b : ℝ), 0, -(b : ℝ), -(b : ℝ)]] := by rfl

@[simp]
theorem syedCounterexampleMatrix_apply (b : ℕ) (i : Fin 3) (j : Fin 4) :
    syedCounterexampleMatrix b i j = ![![-(b : ℝ), 1, (b : ℝ), -(b : ℝ)],
      ![-(b : ℝ), 0, (b : ℝ), -(b : ℝ)], ![(b : ℝ), 0, -(b : ℝ), -(b : ℝ)]] i j := by rfl

private lemma sortedCoord_swap02_eq {x : Fin 3 → ℝ} (hx : x 2 ≤ x 1 ∧ x 1 ≤ x 0) :
    Multiobjective.sortedCoord x = ![x 2, x 1, x 0] := by
  have hmono : Monotone (x ∘ Equiv.swap (0 : Fin 3) 2) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [Equiv.swap_apply_def] at hab ⊢ <;> linarith
  ext i; rw [Multiobjective.sortedCoord_eq_of_monotone hmono i]
  fin_cases i <;> simp [Equiv.swap_apply_def]

private lemma sortedCoord_zero_le_apply {k : ℕ} [NeZero k] (x : Fin k → ℝ) (i : Fin k) :
    Multiobjective.sortedCoord x 0 ≤ x i := by
  simpa [Multiobjective.sortedCoord_apply] using
    Multiobjective.monotone_sortedCoord x (Fin.zero_le ((Tuple.sort x).symm i))

private lemma syedMatrix_mulVec_eq (b : ℕ) (q : Fin 4 → ℝ) :
    syedCounterexampleMatrix b *ᵥ q =
      ![-(b : ℝ) * q 0 + q 1 + (b : ℝ) * q 2 - (b : ℝ) * q 3,
        -(b : ℝ) * q 0 + (b : ℝ) * q 2 - (b : ℝ) * q 3,
        (b : ℝ) * q 0 - (b : ℝ) * q 2 - (b : ℝ) * q 3] := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, syedCounterexampleMatrix_apply] <;> ring

private lemma syedMatrix_mulVec_single_one (b : ℕ) :
    syedCounterexampleMatrix b *ᵥ ![0, 1, 0, 0] = ![1, 0, 0] := by
  rw [syedMatrix_mulVec_eq]; ext i; fin_cases i <;> norm_num

private lemma syedMatrix_mulVec_sorted_of_nonneg_sorted0 {b : ℕ} (hb : 2 ≤ b) {q : Fin 4 → ℝ}
    (hq : q ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 4) ↦ ⇑t.weights))
    (h0 : 0 ≤ Multiobjective.sortedCoord (syedCounterexampleMatrix b *ᵥ q) 0) :
    q 3 = 0 ∧ q 0 = q 2 ∧ syedCounterexampleMatrix b *ᵥ q = ![q 1, 0, 0] := by
  have hmem := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hq
  have h1 := h0.trans (sortedCoord_zero_le_apply _ 1)
  have h2 := h0.trans (sortedCoord_zero_le_apply _ 2)
  rw [syedMatrix_mulVec_eq] at h1 h2; simp at h1 h2
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hq3 : q 3 = 0 := by nlinarith [hmem.1 3]
  have hq02 : q 0 = q 2 := by nlinarith
  refine ⟨hq3, hq02, ?_⟩
  rw [syedMatrix_mulVec_eq, hq3, hq02]; ext i; fin_cases i <;> simp

/-- For `b ≥ 2`, the unique lexicographic maximum of `{M_b q : q ∈ Δ_4}` is `![1, 0, 0]`. -/
theorem lexmaxSet_syedMatrix {b : ℕ} (hb : 2 ≤ b) :
    Multiobjective.lexmaxSet ((fun q ↦ syedCounterexampleMatrix b *ᵥ q) ''
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin 4) ↦ ⇑t.weights)) = {![1, 0, 0]} := by
  have h100_s : Multiobjective.sortedCoord (![1, 0, 0] : Fin 3 → ℝ) = ![0, 0, 1] :=
    sortedCoord_swap02_eq ⟨le_rfl, zero_le_one⟩
  have hq1_mem : (![0, 1, 0, 0] : Fin 4 → ℝ) ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin 4) ↦ ⇑t.weights) :=
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_four]⟩
  have h100_mem : (![1, 0, 0] : Fin 3 → ℝ) ∈ (fun q ↦ syedCounterexampleMatrix b *ᵥ q) ''
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin 4) ↦ ⇑t.weights) :=
    ⟨![0, 1, 0, 0], hq1_mem, syedMatrix_mulVec_single_one b⟩
  have hle_all : ∀ q ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 4) ↦ ⇑t.weights),
      Multiobjective.lexSortedLe (syedCounterexampleMatrix b *ᵥ q) ![1, 0, 0] := by
    intro q hq; rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt, h100_s]
    by_cases h0 : 0 ≤ Multiobjective.sortedCoord (syedCounterexampleMatrix b *ᵥ q) 0
    · obtain ⟨_, _, hvec⟩ := syedMatrix_mulVec_sorted_of_nonneg_sorted0 hb hq h0
      have hmem := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hq
      have hsum : q 0 + q 1 + q 2 + q 3 = 1 := by simpa [Fin.sum_univ_four] using hmem.2
      have hq1_le : q 1 ≤ 1 := by linarith [hmem.1 0, hmem.1 2, hmem.1 3]
      rw [hvec, sortedCoord_swap02_eq ⟨le_rfl, hmem.1 1⟩]
      rcases hq1_le.eq_or_lt with hq1_eq | hq1_lt
      · exact Or.inl fun i ↦ by fin_cases i <;> simp [hq1_eq]
      · exact Or.inr ⟨2, fun j hj ↦ by fin_cases j <;> simp at hj ⊢, by simpa using hq1_lt⟩
    · push Not at h0
      exact Or.inr ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simpa using h0⟩
  ext x; rw [Set.mem_singleton_iff, Multiobjective.mem_lexmaxSet_iff]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hmax⟩
    have hge := hmax ![1, 0, 0] h100_mem; dsimp only at hge
    rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt, h100_s] at hge
    have h0 : 0 ≤ Multiobjective.sortedCoord (syedCounterexampleMatrix b *ᵥ q) 0 := by
      rcases hge with heq | ⟨j, hpre, hjlt⟩
      · simpa using (heq 0).le
      · rcases eq_or_ne j 0 with rfl | hj
        · simp at hjlt; exact hjlt.le
        · simpa using (hpre 0 (Fin.pos_iff_ne_zero.mpr hj)).le
    obtain ⟨_, _, hvec⟩ := syedMatrix_mulVec_sorted_of_nonneg_sorted0 hb hq h0
    have hmem := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hq
    have hq1_ge : 1 ≤ q 1 := by
      rw [hvec, sortedCoord_swap02_eq ⟨le_rfl, hmem.1 1⟩] at hge
      rcases hge with heq | ⟨j, _, hjlt⟩
      · simpa using (heq 2).le
      · rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
          norm_num at hjlt; linarith
    have hsum : q 0 + q 1 + q 2 + q 3 = 1 := by simpa [Fin.sum_univ_four] using hmem.2
    have hq1_eq : q 1 = 1 := by linarith [hmem.1 0, hmem.1 2, hmem.1 3]
    dsimp only; rw [hvec, hq1_eq]
  · rintro rfl; exact ⟨h100_mem, fun y ⟨q, hq, hy⟩ ↦ hy ▸ hle_all q hq⟩

/-- `![0, 1, 0, 0]` is the unique lexicographically optimal column strategy for
`syedCounterexampleMatrix b` (`b ≥ 2`). -/
theorem isColLexMaxStrategy_syedMatrix_iff {b : ℕ} (hb : 2 ≤ b) (q : Fin 4 → ℝ) :
    IsColLexMaxStrategy (syedCounterexampleMatrix b) q ↔ q = ![0, 1, 0, 0] := by
  rw [isColLexMaxStrategy_iff, lexmaxSet_syedMatrix hb, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq, heq⟩
    have h0 : 0 ≤ Multiobjective.sortedCoord (syedCounterexampleMatrix b *ᵥ q) 0 := by
      rw [heq, sortedCoord_swap02_eq ⟨le_rfl, zero_le_one⟩]; norm_num
    obtain ⟨hq3, hq02, hvec⟩ := syedMatrix_mulVec_sorted_of_nonneg_sorted0 hb hq h0
    have hq1 : q 1 = 1 := by simpa using congr_fun (hvec.symm.trans heq) 0
    have hmem := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hq
    have hsum : q 0 + q 1 + q 2 + q 3 = 1 := by simpa [Fin.sum_univ_four] using hmem.2
    have hq0 : q 0 = 0 := by linarith [hmem.1 0, hmem.1 2]
    ext j; fin_cases j <;> simp [hq0, hq1, show q 2 = 0 by linarith, hq3]
  · rintro rfl
    exact ⟨Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
      ⟨fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_four]⟩,
      syedMatrix_mulVec_single_one b⟩

private lemma simplex_linear_max_iff {k : ℕ} {v : Fin k → ℝ} (k₀ : Fin k)
    (hmax : ∀ j ≠ k₀, v j < v k₀) {q : Fin k → ℝ}
    (hq : q ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin k) ↦ ⇑t.weights)) :
    (∀ q' ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin k) ↦ ⇑t.weights),
      ∑ j : Fin k, v j * q' j ≤ ∑ j : Fin k, v j * q j) ↔ q = Pi.single k₀ 1 := by
  have hm := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hq
  have hv_le : ∀ j : Fin k, v j ≤ v k₀ := fun j ↦
    if h : j = k₀ then h ▸ le_rfl else (hmax j h).le
  have hsingle_val : ∑ j : Fin k, v j * (Pi.single k₀ (1 : ℝ) : Fin k → ℝ) j = v k₀ := by
    simp [Pi.single_apply]
  constructor
  · intro h
    have h1 := h (Pi.single k₀ 1) (piSingle_mem_stdSimplex k₀); rw [hsingle_val] at h1
    have hdiff_eq : ∑ j : Fin k, (v k₀ - v j) * q j = v k₀ - ∑ j : Fin k, v j * q j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hm.2, mul_one]
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ (v k₀ - v j) * q j := fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hv_le j)) (hm.1 j)
    have hzero : ∑ j : Fin k, (v k₀ - v j) * q j = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg hnn)
    have hj0 : ∀ j ≠ k₀, q j = 0 := fun j hj ↦
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero j
        (Finset.mem_univ j))).resolve_left (sub_ne_zero.mpr (hmax j hj).ne')
    have hk0 : q k₀ = 1 := by
      have hs := hm.2
      rwa [Finset.sum_eq_single k₀ (fun j _ hj ↦ hj0 j hj)
        (fun h' ↦ absurd (Finset.mem_univ k₀) h')] at hs
    ext j; by_cases hj : j = k₀ <;> [subst hj; skip] <;> simp [Pi.single_eq_of_ne, *]
  · rintro rfl q' hq'
    have hm' := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hq'
    rw [hsingle_val]
    calc ∑ j : Fin k, v j * q' j ≤ ∑ j : Fin k, v k₀ * q' j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hv_le j) (hm'.1 j)
      _ = v k₀ := by rw [← Finset.mul_sum, hm'.2, mul_one]

private lemma syed_unif_max_iff {b : ℕ} (hb : 2 ≤ b) {q : Fin 4 → ℝ}
    (hq : q ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 4) ↦ ⇑t.weights)) :
    (∀ q' ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 4) ↦ ⇑t.weights),
      ∑ i : Fin 3, ∑ j : Fin 4, ((1 : ℝ) / 3) * syedCounterexampleMatrix b i j * q' j ≤
        ∑ i : Fin 3, ∑ j : Fin 4, ((1 : ℝ) / 3) * syedCounterexampleMatrix b i j * q j) ↔
      q = Pi.single 2 1 := by
  let v : Fin 4 → ℝ := ![-(b : ℝ) / 3, 1 / 3, (b : ℝ) / 3, -(b : ℝ)]
  have hcalc : ∀ u : Fin 4 → ℝ,
      ∑ i : Fin 3, ∑ j : Fin 4, ((1 : ℝ) / 3) * syedCounterexampleMatrix b i j * u j =
        ∑ j : Fin 4, v j * u j := fun u ↦ by
    simp [v, Fin.sum_univ_three, Fin.sum_univ_four, syedCounterexampleMatrix_apply]; ring
  simp_rw [hcalc]
  have hb_ge : (2 : ℝ) ≤ b := by exact_mod_cast hb
  exact simplex_linear_max_iff 2 (fun j hj ↦ by
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
      rfl | rfl | rfl | rfl <;> [skip; skip; exact absurd rfl hj; skip] <;>
      simp [v] <;> linarith) hq

private lemma syed_step1_max_iff {b : ℕ} (hb : 2 ≤ b) {η : ℝ}
    (hexp : 3 < Real.exp (2 * η * b)) {q : Fin 4 → ℝ}
    (hq : q ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 4) ↦ ⇑t.weights)) :
    (∀ q' ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin 4) ↦ ⇑t.weights),
      ∑ i : Fin 3, ∑ j : Fin 4,
          (Real.exp (-η * ![(b : ℝ), (b : ℝ), -(b : ℝ)] i) /
            ∑ r : Fin 3, Real.exp (-η * ![(b : ℝ), (b : ℝ), -(b : ℝ)] r)) *
            syedCounterexampleMatrix b i j * q' j ≤
        ∑ i : Fin 3, ∑ j : Fin 4,
          (Real.exp (-η * ![(b : ℝ), (b : ℝ), -(b : ℝ)] i) /
            ∑ r : Fin 3, Real.exp (-η * ![(b : ℝ), (b : ℝ), -(b : ℝ)] r)) *
            syedCounterexampleMatrix b i j * q j) ↔ q = Pi.single 0 1 := by
  let eneg : ℝ := Real.exp (-(η * b))
  let epos : ℝ := Real.exp (η * b)
  set Z : ℝ := ∑ r : Fin 3, Real.exp (-η * ![(b : ℝ), (b : ℝ), -(b : ℝ)] r)
  have hZ_pos : 0 < Z := by
    rw [show Z = 2 * eneg + epos by simp [Z, Fin.sum_univ_three, eneg, epos, neg_mul]; ring]
    positivity
  let v : Fin 4 → ℝ := ![(b : ℝ) * (epos - 2 * eneg) / Z, eneg / Z,
    (b : ℝ) * (2 * eneg - epos) / Z, -(b : ℝ) * (2 * eneg + epos) / Z]
  have hcalc : ∀ u : Fin 4 → ℝ, ∑ i : Fin 3, ∑ j : Fin 4,
      (Real.exp (-η * ![(b : ℝ), (b : ℝ), -(b : ℝ)] i) / Z) *
        syedCounterexampleMatrix b i j * u j = ∑ j : Fin 4, v j * u j := fun u ↦ by
    simp [v, Fin.sum_univ_three, Fin.sum_univ_four, syedCounterexampleMatrix_apply, neg_mul,
      show Real.exp (-(η * b)) = eneg from rfl, show Real.exp (η * b) = epos from rfl]
    field_simp [hZ_pos.ne']; ring
  simp_rw [hcalc]
  have hgt_epos : 3 * eneg < epos := by
    have hprod : epos * epos = Real.exp (2 * η * b) := by
      dsimp [epos]; rw [← Real.exp_add]; congr 1; ring
    have hinv : eneg * epos = 1 := by dsimp [eneg, epos]; rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (η * b)]
  have hb_ge : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have heneg_pos : 0 < eneg := Real.exp_pos _
  have hepos_pos : 0 < epos := Real.exp_pos _
  exact simplex_linear_max_iff 0 (fun j hj ↦ by
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with
      rfl | rfl | rfl | rfl <;> [exact absurd rfl hj; skip; skip; skip] <;>
      · dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_fin_one]
        exact div_lt_div_of_pos_right (by nlinarith) hZ_pos) hq

private lemma syed_mulVec_single2 (b : ℕ) :
    syedCounterexampleMatrix b *ᵥ (Pi.single 2 1 : Fin 4 → ℝ) = ![(b : ℝ), (b : ℝ), -(b : ℝ)] := by
  rw [syedMatrix_mulVec_eq]; ext i; fin_cases i <;> simp

private lemma syed_pair_sum (b : ℕ) (q : ℕ → Fin 4 → ℝ) (m : ℕ)
    (hm : ∀ s < m, q (2 * s) = Pi.single 2 1 ∧ q (2 * s + 1) = Pi.single 0 1) :
    ∑ s' ∈ Finset.range (2 * m), syedCounterexampleMatrix b *ᵥ q s' = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpair : syedCounterexampleMatrix b *ᵥ (Pi.single 2 1 : Fin 4 → ℝ) +
        syedCounterexampleMatrix b *ᵥ (Pi.single 0 1 : Fin 4 → ℝ) = 0 := by
      rw [syedMatrix_mulVec_eq, syedMatrix_mulVec_eq]; ext i; fin_cases i <;> simp
    rw [(by omega : 2 * (m + 1) = 2 * m + 1 + 1), Finset.sum_range_succ, Finset.sum_range_succ,
      ih (fun s hs ↦ hm s (hs.trans (Nat.lt_succ_self m))), (hm m (Nat.lt_succ_self m)).1,
      (hm m (Nat.lt_succ_self m)).2, zero_add, hpair]

private lemma syed_ceiled_exp_gt {η : ℝ} (hη : 0 < η) :
    3 < Real.exp (2 * η * (max 2 (Nat.ceil (2 / η) + 1) : ℕ)) := by
  set b : ℕ := max 2 (Nat.ceil (2 / η) + 1)
  have hb_ge : 2 / η ≤ b :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _))
  have h2ηb : 2 ≤ 2 * η * b := by linarith [(div_le_iff₀' hη).mp hb_ge]
  linarith [Real.add_one_lt_exp (show (2 * η * b : ℝ) ≠ 0 by linarith)]

private lemma syed_mwuWeights_even (b : ℕ) (η : ℝ) (q : ℕ → Fin 4 → ℝ) (k : ℕ)
    (hk : ∀ s < k, q (2 * s) = Pi.single 2 1 ∧ q (2 * s + 1) = Pi.single 0 1) :
    mwuWeights (syedCounterexampleMatrix b) (fun _ ↦ η) q (2 * k) = fun _ ↦ (1 : ℝ) / 3 := by
  cases k with
  | zero => ext i; simp
  | succ k' =>
    rw [(by omega : 2 * (k' + 1) = (2 * k' + 1) + 1)]; ext i; rw [mwuWeights_succ_apply]
    have h0 : ∀ j : Fin 3, ∑ s' ∈ Finset.range (2 * k' + 1 + 1),
        (syedCounterexampleMatrix b *ᵥ q s') j = 0 := fun j ↦ by
      rw [← Finset.sum_apply, (by omega : 2 * k' + 1 + 1 = 2 * (k' + 1)),
        syed_pair_sum b q (k' + 1) hk, Pi.zero_apply]
    simp_rw [h0, mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]; norm_num

private lemma syed_mwuWeights_odd (b : ℕ) (η : ℝ) (q : ℕ → Fin 4 → ℝ) (k : ℕ)
    (hk : ∀ s < k, q (2 * s) = Pi.single 2 1 ∧ q (2 * s + 1) = Pi.single 0 1)
    (hqk : q (2 * k) = Pi.single 2 1) (i : Fin 3) :
    mwuWeights (syedCounterexampleMatrix b) (fun _ ↦ η) q (2 * k + 1) i =
      Real.exp (-η * ![(b : ℝ), (b : ℝ), -(b : ℝ)] i) /
        ∑ r : Fin 3, Real.exp (-η * ![(b : ℝ), (b : ℝ), -(b : ℝ)] r) := by
  have hsum : ∀ j : Fin 3, ∑ s' ∈ Finset.range (2 * k + 1),
      (syedCounterexampleMatrix b *ᵥ q s') j = ![(b : ℝ), (b : ℝ), -(b : ℝ)] j := fun j ↦ by
    rw [Finset.sum_range_succ, ← Finset.sum_apply, syed_pair_sum b q k hk, Pi.zero_apply,
      zero_add, hqk, syed_mulVec_single2]
  rw [mwuWeights_succ_apply]; simp_rw [hsum]

/-- Along ANY `IsMwuTrajectory` on `syedCounterexampleMatrix b` with constant stepsize `η`
satisfying `2 ≤ b` and `3 < Real.exp (2 * η * b)`, the iterates alternate strictly between
`Pi.single 2 1` and `Pi.single 0 1`. -/
theorem syed_mwu_alternates_of_exp_gt {b : ℕ} (hb : 2 ≤ b) {η : ℝ}
    (hexp : 3 < Real.exp (2 * η * b)) {p : ℕ → Fin 3 → ℝ} {q : ℕ → Fin 4 → ℝ}
    (htraj : IsMwuTrajectory (syedCounterexampleMatrix b) (fun _ ↦ η) p q) (k : ℕ) :
    p (2 * k) = (fun _ ↦ (1 : ℝ) / 3) ∧
      q (2 * k) = Pi.single 2 1 ∧ q (2 * k + 1) = Pi.single 0 1 := by
  have htr := isMwuTrajectory_iff.mp htraj
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hp_even : p (2 * k) = fun _ ↦ (1 : ℝ) / 3 :=
      htr.2.2.2 ▸ syed_mwuWeights_even b η q k fun s hs ↦ (ih s hs).2
    have hq_even : q (2 * k) = Pi.single 2 1 :=
      (syed_unif_max_iff hb (htr.2.2.1 (2 * k)).1).mp fun q' hq' ↦ by
        simpa only [hp_even] using (htr.2.2.1 (2 * k)).2 q' hq'
    have hp_odd : ∀ i : Fin 3, p (2 * k + 1) i =
        Real.exp (-η * ![(b : ℝ), (b : ℝ), -(b : ℝ)] i) /
          ∑ r : Fin 3, Real.exp (-η * ![(b : ℝ), (b : ℝ), -(b : ℝ)] r) := fun i ↦
      htr.2.2.2 ▸ syed_mwuWeights_odd b η q k (fun s hs ↦ (ih s hs).2) hq_even i
    have hq_odd : q (2 * k + 1) = Pi.single 0 1 :=
      (syed_step1_max_iff hb hexp (htr.2.2.1 (2 * k + 1)).1).mp fun q' hq' ↦ by
        simpa only [hp_odd] using (htr.2.2.1 (2 * k + 1)).2 q' hq'
    exact ⟨hp_even, hq_even, hq_odd⟩

/-- Along ANY `IsMwuTrajectory` on `syedCounterexampleMatrix (max 2 (Nat.ceil (2 / η) + 1))`
with constant stepsize `η > 0`, iterates alternate between `Pi.single 2 1` and `Pi.single 0 1`.
-/
theorem syed_mwu_alternates {η : ℝ} (hη : 0 < η) {p : ℕ → Fin 3 → ℝ} {q : ℕ → Fin 4 → ℝ}
    (htraj : IsMwuTrajectory (syedCounterexampleMatrix (max 2 (Nat.ceil (2 / η) + 1)))
      (fun _ ↦ η) p q) (k : ℕ) :
    p (2 * k) = (fun _ ↦ (1 : ℝ) / 3) ∧
      q (2 * k) = Pi.single 2 1 ∧ q (2 * k + 1) = Pi.single 0 1 :=
  syed_mwu_alternates_of_exp_gt (le_max_left 2 _) (syed_ceiled_exp_gt hη) htraj k

/-- Constant-stepsize MWU on `syedCounterexampleMatrix b` (`2 ≤ b`, `3 < Real.exp (2 * η * b)`)
never converges to `![0, 1, 0, 0]`: for `T ≥ 1`, `mwuAvgQ q T 1 = 0`,
`1 ≤ ‖mwuAvgQ q T - ![0, 1, 0, 0]‖`, and `1 / 2 ≤ lexDistort Set.univ ![1, 0, 0] (M_b *ᵥ q̄_T)`.
-/
theorem syed_mwu_no_convergence_of_exp_gt {b : ℕ} (hb : 2 ≤ b) {η : ℝ}
    (hexp : 3 < Real.exp (2 * η * b)) {p : ℕ → Fin 3 → ℝ} {q : ℕ → Fin 4 → ℝ}
    (htraj : IsMwuTrajectory (syedCounterexampleMatrix b) (fun _ ↦ η) p q)
    {T : ℕ} (hT : 1 ≤ T) :
    mwuAvgQ q T 1 = 0 ∧ 1 ≤ ‖mwuAvgQ q T - ![0, 1, 0, 0]‖ ∧
      1 / 2 ≤ Multiobjective.lexDistort Set.univ ![1, 0, 0]
        (syedCounterexampleMatrix b *ᵥ mwuAvgQ q T) := by
  have halt := syed_mwu_alternates_of_exp_gt hb hexp htraj
  have hq1 : ∀ t : ℕ, q t 1 = 0 := fun t ↦ by
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [(by omega : k + k = 2 * k), (halt k).2.1]; simp
    · rw [(halt k).2.2]; simp
  have havg1 : mwuAvgQ q T 1 = 0 := by simp [mwuAvgQ_apply, hq1]
  have hnorm : 1 ≤ ‖mwuAvgQ q T - ![0, 1, 0, 0]‖ := by
    have h1 : (1 : ℝ) = ‖(mwuAvgQ q T - ![0, 1, 0, 0] : Fin 4 → ℝ) 1‖ := by
      rw [Pi.sub_apply, havg1]; norm_num [Real.norm_eq_abs]
    exact h1.trans_le (norm_le_pi_norm (mwuAvgQ q T - ![0, 1, 0, 0]) 1)
  have h100_s : Multiobjective.sortedCoord (![1, 0, 0] : Fin 3 → ℝ) = ![0, 0, 1] :=
    sortedCoord_swap02_eq ⟨le_rfl, zero_le_one⟩
  have hmul_sum : syedCounterexampleMatrix b *ᵥ mwuAvgQ q T =
      (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, syedCounterexampleMatrix b *ᵥ q t := by
    rw [mwuAvgQ_def, Matrix.mulVec_smul]; congr 1; ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  have hdist : 1 / 2 ≤ Multiobjective.lexDistort Set.univ ![1, 0, 0]
      (syedCounterexampleMatrix b *ᵥ mwuAvgQ q T) := by
    have hle := (Multiobjective.lexDistort_le_iff
      (Multiobjective.lexDistort_nonneg Set.univ ![1, 0, 0]
        (syedCounterexampleMatrix b *ᵥ mwuAvgQ q T))).mp le_rfl
    rcases Nat.even_or_odd T with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [(by omega : k + k = 2 * k)] at hmul_sum hle ⊢
      rw [hmul_sum, syed_pair_sum b q k fun s _ ↦ (halt s).2, smul_zero] at hle ⊢
      have h0_s : Multiobjective.sortedCoord (0 : Fin 3 → ℝ) = ![0, 0, 0] :=
        sortedCoord_swap02_eq ⟨le_rfl, le_rfl⟩
      have h2 := hle 2 (Set.mem_univ 2); rw [h100_s, h0_s] at h2; norm_num at h2; linarith
    · have hodd : ∑ t ∈ Finset.range (2 * k + 1), syedCounterexampleMatrix b *ᵥ q t =
          ![(b : ℝ), (b : ℝ), -(b : ℝ)] := by
        rw [Finset.sum_range_succ, syed_pair_sum b q k fun s _ ↦ (halt s).2, zero_add,
          (halt k).2.1, syed_mulVec_single2]
      set r : ℝ := (b : ℝ) / (2 * k + 1 : ℕ)
      have hr_pos : 0 ≤ r := by positivity
      have hvec : (1 / ((2 * k + 1 : ℕ) : ℝ)) • ![(b : ℝ), (b : ℝ), -(b : ℝ)] = ![r, r, -r] := by
        ext i; fin_cases i <;> simp [r, div_eq_inv_mul, mul_comm]
      rw [hmul_sum, hodd, hvec] at hle ⊢
      have hsr : Multiobjective.sortedCoord (![r, r, -r] : Fin 3 → ℝ) = ![-r, r, r] :=
        sortedCoord_swap02_eq ⟨by simp; linarith, le_rfl⟩
      have h0 := hle 0 (Set.mem_univ 0); have h2 := hle 2 (Set.mem_univ 2)
      rw [h100_s, hsr] at h0 h2; norm_num at h0 h2; linarith
  exact ⟨havg1, hnorm, hdist⟩

/-- Constant-stepsize MWU on `syedCounterexampleMatrix (max 2 (Nat.ceil (2 / η) + 1))` never
converges to `![0, 1, 0, 0]`. -/
theorem syed_mwu_no_convergence {η : ℝ} (hη : 0 < η) {p : ℕ → Fin 3 → ℝ} {q : ℕ → Fin 4 → ℝ}
    (htraj : IsMwuTrajectory (syedCounterexampleMatrix (max 2 (Nat.ceil (2 / η) + 1)))
      (fun _ ↦ η) p q) {T : ℕ} (hT : 1 ≤ T) :
    mwuAvgQ q T 1 = 0 ∧ 1 ≤ ‖mwuAvgQ q T - ![0, 1, 0, 0]‖ ∧
      1 / 2 ≤ Multiobjective.lexDistort Set.univ ![1, 0, 0]
        (syedCounterexampleMatrix (max 2 (Nat.ceil (2 / η) + 1)) *ᵥ mwuAvgQ q T) :=
  syed_mwu_no_convergence_of_exp_gt (le_max_left 2 _) (syed_ceiled_exp_gt hη) htraj hT

/-- Filter-limit formulation of Syed (2010), Theorem 3.7 (`paper.tex:693-695`): `mwuAvgQ q T`
does not converge to any `IsColLexMaxStrategy`, and its lexicographic distortion does not tend to
`0` as `T → ∞`. -/
theorem not_tendsto_mwuAvgQ_syedMatrix {b : ℕ} (hb : 2 ≤ b) {η : ℝ}
    (hexp : 3 < Real.exp (2 * η * b)) {p : ℕ → Fin 3 → ℝ} {q : ℕ → Fin 4 → ℝ}
    (htraj : IsMwuTrajectory (syedCounterexampleMatrix b) (fun _ ↦ η) p q) :
    (∀ qStar, IsColLexMaxStrategy (syedCounterexampleMatrix b) qStar →
      ¬ Filter.Tendsto (mwuAvgQ q) Filter.atTop (nhds qStar)) ∧
    ¬ Filter.Tendsto
      (fun T ↦ Multiobjective.lexDistort Set.univ ![1, 0, 0]
        (syedCounterexampleMatrix b *ᵥ mwuAvgQ q T))
      Filter.atTop (nhds 0) := by
  refine ⟨fun qStar hqStar htend ↦ ?_, fun htend ↦ ?_⟩
  · rw [isColLexMaxStrategy_syedMatrix_iff hb] at hqStar; subst hqStar
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
    have h1 := (syed_mwu_no_convergence_of_exp_gt hb hexp htraj (le_max_right N 1)).2.1
    have h2 := hN (max N 1) (le_max_left N 1)
    rw [dist_eq_norm] at h2; linarith
  · obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 4) (by norm_num)
    have h1 := (syed_mwu_no_convergence_of_exp_gt hb hexp htraj (le_max_right N 1)).2.2
    have h2 := hN (max N 1) (le_max_left N 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Multiobjective.lexDistort_nonneg _ _ _)] at h2
    linarith

/-- Non-vacuity witness for `syed_mwu_no_convergence` and `not_tendsto_mwuAvgQ_syedMatrix` for
every `η > 0`. -/
theorem exists_syed_mwu_no_convergence {η : ℝ} (hη : 0 < η) :
    ∃ (b : ℕ) (p : ℕ → Fin 3 → ℝ) (q : ℕ → Fin 4 → ℝ),
      2 ≤ b ∧ IsMwuTrajectory (syedCounterexampleMatrix b) (fun _ ↦ η) p q ∧
        (∀ T ≥ 1, mwuAvgQ q T 1 = 0 ∧ 1 ≤ ‖mwuAvgQ q T - ![0, 1, 0, 0]‖ ∧
          1 / 2 ≤ Multiobjective.lexDistort Set.univ ![1, 0, 0]
            (syedCounterexampleMatrix b *ᵥ mwuAvgQ q T)) ∧
        (∀ qStar, IsColLexMaxStrategy (syedCounterexampleMatrix b) qStar →
          ¬ Filter.Tendsto (mwuAvgQ q) Filter.atTop (nhds qStar)) := by
  set b : ℕ := max 2 (Nat.ceil (2 / η) + 1)
  have hb : 2 ≤ b := le_max_left 2 _
  let q : ℕ → Fin 4 → ℝ := fun t ↦ if Even t then Pi.single 2 1 else Pi.single 0 1
  let p : ℕ → Fin 3 → ℝ := mwuWeights (syedCounterexampleMatrix b) (fun _ ↦ η) q
  have hq_even : ∀ k : ℕ, q (2 * k) = Pi.single 2 1 := fun k ↦ by simp [q]
  have hq_odd : ∀ k : ℕ, q (2 * k + 1) = Pi.single 0 1 := fun k ↦
    ite_eq_right_iff.mpr fun ⟨m, hm⟩ ↦ by omega
  have htraj : IsMwuTrajectory (syedCounterexampleMatrix b) (fun _ ↦ η) p q := by
    rw [isMwuTrajectory_iff]
    refine ⟨by omega, by omega, fun t ↦ ?_, rfl⟩
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [(by omega : k + k = 2 * k)]
      refine ⟨hq_even k ▸ piSingle_mem_stdSimplex 2, ?_⟩
      simpa only [p, syed_mwuWeights_even b η q k fun s _ ↦ ⟨hq_even s, hq_odd s⟩] using
        (syed_unif_max_iff hb (hq_even k ▸ piSingle_mem_stdSimplex 2)).mpr (hq_even k)
    · refine ⟨hq_odd k ▸ piSingle_mem_stdSimplex 0, ?_⟩
      simpa only [p, syed_mwuWeights_odd b η q k (fun s _ ↦ ⟨hq_even s, hq_odd s⟩) (hq_even k)]
        using (syed_step1_max_iff hb (syed_ceiled_exp_gt hη)
          (hq_odd k ▸ piSingle_mem_stdSimplex 0)).mpr (hq_odd k)
  exact ⟨b, p, q, hb, htraj, fun T hT ↦ syed_mwu_no_convergence hη htraj hT,
    (not_tendsto_mwuAvgQ_syedMatrix hb (syed_ceiled_exp_gt hη) htraj).1⟩

end SyedCounterexample

end Papers.arxiv_2405_01387
