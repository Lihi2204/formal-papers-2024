module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Qiping Yang, Salman Salamatian, Ziteng
   Sun, Ananda Theertha Suresh, Ahmad Beirami, "Asymptotics of Language Model Alignment",
   arXiv:2404.01730 (v1), https://arxiv.org/abs/2404.01730. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01730.MemorylessTypes

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Best-of-$N$ Alignment: Exact PMF, Non-Memorylessness, Exchangeability, and KL Bound

Formalization of Section 2 Definition 3 and Section 4.2 (Example 2 / Table 1, Lemma 5, and
Lemma 6) of Yang, Salamatian, Sun, Suresh, and Beirami (arXiv:2404.01730v1).

## Main declarations

- `Papers.arxiv_2404_01730.bestOfNMaxIdx`, `Papers.arxiv_2404_01730.bestOfNWeight`,
  `Papers.arxiv_2404_01730.bestOfNPMF`, `Papers.arxiv_2404_01730.bestOfNPMF_apply`,
  `Papers.arxiv_2404_01730.bestOfNPMF_one`,
  `Papers.arxiv_2404_01730.bestOfNPMF_apply_eq_cumul`
- `Papers.arxiv_2404_01730.example2RefPMF`, `Papers.arxiv_2404_01730.example2SymbolReward`,
  `Papers.arxiv_2404_01730.example2BestOf2`,
  `Papers.arxiv_2404_01730.example2BestOf2_table`,
  `Papers.arxiv_2404_01730.example2BestOf2_marginal_fst_zero`,
  `Papers.arxiv_2404_01730.example2BestOf2_not_product`
- `Papers.arxiv_2404_01730.bestOfNPMF_comp_perm`, `Papers.arxiv_2404_01730.bestOfNPMF_swap`
- `Papers.arxiv_2404_01730.bestOfNPMF_toReal_le`,
  `Papers.arxiv_2404_01730.realKL_bestOfNPMF_le_log`,
  `Papers.arxiv_2404_01730.realKL_bestOfNPMF_le_log_of_any`

## Source correspondence

- `main.tex` (arXiv:2404.01730v1):
  - Definition 3 (best-of-$N$, L340–347): `bestOfNMaxIdx`, `bestOfNWeight`, `bestOfNPMF`,
    `bestOfNPMF_one`, `bestOfNPMF_apply_eq_cumul`.
  - Example 2 & Table 1 (L906–933):
    `example2RefPMF`, `example2SymbolReward`, `example2BestOf2`, `example2BestOf2_table`,
    `example2BestOf2_marginal_fst_zero`, `example2BestOf2_not_product`.
  - Lemma 5 (exchangeability, L936–948): `bestOfNPMF_comp_perm`, `bestOfNPMF_swap`.
  - Lemma 6 (KL upper bound $\log N$, L954–962): `bestOfNPMF_toReal_le`,
    `realKL_bestOfNPMF_le_log`, `realKL_bestOfNPMF_le_log_of_any`.

## Formalization notes

- `realKL_bestOfNPMF_le_log` assumes full support `hp : ∀ y, p y ≠ 0` (satisfied under
  Assumption 1), while `realKL_bestOfNPMF_le_log_of_any` proves the same $\log N$ upper bound for
  any discrete PMF `p` using `bestOfNPMF_support_subset`.
-/

public section

open Filter Topology MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2404_01730

/-! ### 1. Definition 3: Best-of-$N$ distribution and closed-form PMF -/

section BestOfNDefinition

/-- The set of argmax indices $\{k \in \mathrm{Fin}\,N \mid \forall j, s(y_j) \le s(y_k)\}$
for a tuple `ys : Fin N → Y` scored by `s : Y → ℝ`. -/
noncomputable def bestOfNMaxIdx {Y : Type*} {N : ℕ} (s : Y → ℝ) (ys : Fin N → Y) :
    Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun k : Fin N ↦ ∀ j : Fin N, s (ys j) ≤ s (ys k)

/-- Definitional unfolding of `bestOfNMaxIdx`. -/
lemma bestOfNMaxIdx_def {Y : Type*} {N : ℕ} (s : Y → ℝ) (ys : Fin N → Y) :
    bestOfNMaxIdx s ys =
      let _ := Classical.decEq Y
      Finset.univ.filter fun k : Fin N ↦ ∀ j : Fin N, s (ys j) ≤ s (ys k) := by
  unfold bestOfNMaxIdx; congr

/-- Membership in `bestOfNMaxIdx s ys`. -/
@[simp, grind =]
lemma mem_bestOfNMaxIdx_iff {Y : Type*} {N : ℕ} (s : Y → ℝ) (ys : Fin N → Y) (k : Fin N) :
    k ∈ bestOfNMaxIdx s ys ↔ ∀ j : Fin N, s (ys j) ≤ s (ys k) := by
  classical
  simp [bestOfNMaxIdx]

/-- When `1 ≤ N`, `bestOfNMaxIdx s ys` is nonempty. -/
lemma bestOfNMaxIdx_nonempty {Y : Type*} {N : ℕ} (hN : 1 ≤ N) (s : Y → ℝ) (ys : Fin N → Y) :
    (bestOfNMaxIdx s ys).Nonempty := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun j : Fin N ↦ s (ys j))
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact ⟨k, (mem_bestOfNMaxIdx_iff s ys k).mpr fun j ↦ hk j (Finset.mem_univ j)⟩

/-- Real-valued probability weight assigned to `y : Y` by best-of-$N$ on reference `p : PMF Y`
with score `s : Y → ℝ` and uniform tie-breaking over `bestOfNMaxIdx s ys`. -/
noncomputable def bestOfNWeight {Y : Type*} [Fintype Y] [DecidableEq Y] (N : ℕ)
    (p : PMF Y) (s : Y → ℝ) (y : Y) : ℝ :=
  ∑ ys : Fin N → Y, (∏ k : Fin N, (p (ys k)).toReal) *
    (((bestOfNMaxIdx s ys).filter fun k ↦ ys k = y).card : ℝ) /
      ((bestOfNMaxIdx s ys).card : ℝ)

/-- Definitional unfolding of `bestOfNWeight`. -/
lemma bestOfNWeight_def {Y : Type*} [Fintype Y] [DecidableEq Y] (N : ℕ)
    (p : PMF Y) (s : Y → ℝ) (y : Y) :
    bestOfNWeight N p s y =
      ∑ ys : Fin N → Y, (∏ k : Fin N, (p (ys k)).toReal) *
        (((bestOfNMaxIdx s ys).filter fun k ↦ ys k = y).card : ℝ) /
          ((bestOfNMaxIdx s ys).card : ℝ) := by
  unfold bestOfNWeight; rfl

private lemma bestOfNWeight_nonneg {Y : Type*} [Fintype Y] [DecidableEq Y] (N : ℕ)
    (p : PMF Y) (s : Y → ℝ) (y : Y) : 0 ≤ bestOfNWeight N p s y := by
  rw [bestOfNWeight_def]
  exact Finset.sum_nonneg fun ys _ ↦ div_nonneg (mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- Normalization of `bestOfNWeight N p s` to `1` in `ℝ≥0∞` whenever `1 ≤ N`. -/
lemma bestOfNWeight_sum_one {Y : Type*} [Fintype Y] [DecidableEq Y] {N : ℕ}
    (hN : 1 ≤ N) (p : PMF Y) (s : Y → ℝ) :
    ∑ y : Y, ENNReal.ofReal (bestOfNWeight N p s y) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ bestOfNWeight_nonneg N p s y]
  have hsum : ∑ y : Y, bestOfNWeight N p s y = 1 := by
    simp_rw [bestOfNWeight_def, mul_div_assoc]; rw [Finset.sum_comm]
    have hinner : ∀ ys : Fin N → Y,
        ∑ y : Y, (∏ k : Fin N, (p (ys k)).toReal) *
          ((((bestOfNMaxIdx s ys).filter fun k ↦ ys k = y).card : ℝ) /
            ((bestOfNMaxIdx s ys).card : ℝ)) = ∏ k : Fin N, (p (ys k)).toReal := fun ys ↦ by
      rw [← Finset.mul_sum, ← Finset.sum_div]
      have hcard : ∑ y : Y, (((bestOfNMaxIdx s ys).filter fun k ↦ ys k = y).card : ℝ) =
          ((bestOfNMaxIdx s ys).card : ℝ) := by
        exact_mod_cast (by
          rw [← Finset.card_biUnion fun a _ b _ hab ↦
            Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ hab (h1.symm.trans h2)]
          congr 1; ext k; simp)
      rw [hcard, div_self (Nat.cast_pos.mpr (bestOfNMaxIdx_nonempty hN s ys).card_pos).ne', mul_one]
    simp_rw [hinner, ← Fintype.prod_sum (fun (_ : Fin N) (y : Y) ↦ (p y).toReal)]
    simp [p.sum_toReal_eq_one]
  rw [hsum, ENNReal.ofReal_one]

/-- Definition 3 (`main.tex:340-346`): the best-of-$N$ distribution $\pi_N$ on `Y` obtained by
drawing $N$ i.i.d. samples from `p : PMF Y` and selecting uniformly among the maximizers of
`s : Y → ℝ`. -/
noncomputable def bestOfNPMF {Y : Type*} [Fintype Y] [DecidableEq Y] {N : ℕ}
    (hN : 1 ≤ N) (p : PMF Y) (s : Y → ℝ) : PMF Y :=
  PMF.ofFintype (fun y : Y ↦ ENNReal.ofReal (bestOfNWeight N p s y))
    (bestOfNWeight_sum_one hN p s)

/-- Definitional unfolding of `bestOfNPMF`. -/
lemma bestOfNPMF_def {Y : Type*} [Fintype Y] [DecidableEq Y] {N : ℕ}
    (hN : 1 ≤ N) (p : PMF Y) (s : Y → ℝ) :
    bestOfNPMF hN p s =
      PMF.ofFintype (fun y : Y ↦ ENNReal.ofReal (bestOfNWeight N p s y))
        (bestOfNWeight_sum_one hN p s) := by
  unfold bestOfNPMF; rfl

/-- Real-valued pointwise mass of `bestOfNPMF hN p s`. -/
@[simp, grind =]
lemma bestOfNPMF_apply {Y : Type*} [Fintype Y] [DecidableEq Y] {N : ℕ}
    (hN : 1 ≤ N) (p : PMF Y) (s : Y → ℝ) (y : Y) :
    (bestOfNPMF hN p s y).toReal =
      ∑ ys : Fin N → Y, (∏ k : Fin N, (p (ys k)).toReal) *
        (((bestOfNMaxIdx s ys).filter fun k ↦ ys k = y).card : ℝ) /
          ((bestOfNMaxIdx s ys).card : ℝ) := by
  unfold bestOfNPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (bestOfNWeight_nonneg N p s y),
    bestOfNWeight_def]

/-- Best-of-1 coincides with the reference distribution (`main.tex:345`): $\pi_1 = p$. -/
theorem bestOfNPMF_one {Y : Type*} [Fintype Y] [DecidableEq Y] (p : PMF Y) (s : Y → ℝ) :
    bestOfNPMF (le_refl 1) p s = p := by
  ext y
  refine (ENNReal.toReal_eq_toReal_iff'
    ((bestOfNPMF (le_refl 1) p s).apply_ne_top y) (p.apply_ne_top y)).mp ?_
  rw [bestOfNPMF_apply]
  have hmax1 : ∀ ys : Fin 1 → Y, bestOfNMaxIdx s ys = {0} := fun ys ↦ by
    ext k; fin_cases k; simp [Fin.forall_fin_one]
  simp_rw [hmax1, Finset.card_singleton, Nat.cast_one, div_one, Fin.prod_univ_one]
  have hrew : ∀ ys : Fin 1 → Y,
      (p (ys 0)).toReal * ((({(0 : Fin 1)} : Finset (Fin 1)).filter fun k ↦ ys k = y).card : ℝ) =
      if ys 0 = y then (p y).toReal else 0 := fun ys ↦ by
    by_cases h0 : ys 0 = y <;> simp [h0, Finset.filter_singleton]
  simp_rw [hrew]
  simpa [Equiv.funUnique] using
    Equiv.sum_comp (Equiv.funUnique (Fin 1) Y) (fun z : Y ↦ if z = y then (p y).toReal else 0)

/-- Strict cumulative distribution function $F_{<}(y) = \sum_{z : s(z) < s(y)} p(z)$. -/
noncomputable def cumulLt {Y : Type*} [Fintype Y] (p : PMF Y) (s : Y → ℝ) (y : Y) : ℝ := by
  classical
  exact ∑ z ∈ Finset.univ.filter (fun z : Y ↦ s z < s y), (p z).toReal

/-- Definitional unfolding of `cumulLt`. -/
lemma cumulLt_def {Y : Type*} [Fintype Y] (p : PMF Y) (s : Y → ℝ) (y : Y) :
    cumulLt p s y =
      let _ := Classical.decEq Y
      ∑ z ∈ Finset.univ.filter (fun z : Y ↦ s z < s y), (p z).toReal := by
  unfold cumulLt; congr

/-- Inclusive cumulative distribution function $F_{\le}(y) = \sum_{z : s(z) \le s(y)} p(z)$. -/
noncomputable def cumulLe {Y : Type*} [Fintype Y] (p : PMF Y) (s : Y → ℝ) (y : Y) : ℝ := by
  classical
  exact ∑ z ∈ Finset.univ.filter (fun z : Y ↦ s z ≤ s y), (p z).toReal

/-- Definitional unfolding of `cumulLe`. -/
lemma cumulLe_def {Y : Type*} [Fintype Y] (p : PMF Y) (s : Y → ℝ) (y : Y) :
    cumulLe p s y =
      let _ := Classical.decEq Y
      ∑ z ∈ Finset.univ.filter (fun z : Y ↦ s z ≤ s y), (p z).toReal := by
  unfold cumulLe; congr

/-- Closed-form PMF formula for best-of-$N$ with uniform tie-breaking (`beirami2024theoretical`
Lemma 1, `main.tex:347`):
$$\pi_N(y) = \frac{p(y)}{F_{\le}(y) - F_{<}(y)} \left(F_{\le}(y)^N - F_{<}(y)^N\right).$$ -/
theorem bestOfNPMF_apply_eq_cumul {Y : Type*} [Fintype Y] [DecidableEq Y] {N : ℕ}
    (hN : 1 ≤ N) (p : PMF Y) (s : Y → ℝ) (y : Y) :
    (bestOfNPMF hN p s y).toReal =
      ((p y).toReal / (cumulLe p s y - cumulLt p s y)) *
        (cumulLe p s y ^ N - cumulLt p s y ^ N) := by
  classical
  let S_lt := Finset.univ.filter fun z : Y ↦ s z < s y
  let S_eq := Finset.univ.filter fun z : Y ↦ s z = s y
  let F_lt := cumulLt p s y; let F_le := cumulLe p s y
  let F_eq := ∑ z ∈ S_eq, (p z).toReal
  have hF_split : F_le = F_lt + F_eq := by
    dsimp only [F_le, F_lt, F_eq, cumulLe, cumulLt, S_lt, S_eq]
    rw [show (Finset.univ.filter fun z : Y ↦ s z ≤ s y) = S_lt ∪ S_eq by
        ext z; simp [S_lt, S_eq, le_iff_lt_or_eq],
      Finset.sum_union (Finset.disjoint_filter.mpr fun z _ h1 h2 ↦ h1.ne h2)]
  have hpy_le_Feq : (p y).toReal ≤ F_eq :=
    Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (by simp [S_eq])
  have hdiff : F_le - F_lt = F_eq := by linarith
  rcases eq_or_lt_of_le (le_trans ENNReal.toReal_nonneg hpy_le_Feq) with hFeq0 | hFeq_pos
  · have hpy0 : (p y).toReal = 0 := le_antisymm (hFeq0 ▸ hpy_le_Feq) ENNReal.toReal_nonneg
    rw [bestOfNPMF_apply, hdiff, ← hFeq0, div_zero, zero_mul]
    refine Finset.sum_eq_zero fun ys _ ↦ ?_
    by_cases hex : ∃ k : Fin N, ys k = y
    · obtain ⟨k₀, hk₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hk₀, hpy0]), zero_mul, zero_div]
    · push Not at hex; simp [Finset.filter_eq_empty_iff.mpr fun k _ ↦ hex k]
  · suffices hmul : F_eq * (bestOfNPMF hN p s y).toReal = (p y).toReal * (F_le ^ N - F_lt ^ N) by
      rw [hdiff, div_mul_eq_mul_div, eq_div_iff hFeq_pos.ne']; linarith
    let P_good : (Fin N → Y) → Prop := fun ys ↦
      (∀ k : Fin N, s (ys k) ≤ s y) ∧ ∃ k : Fin N, s (ys k) = s y
    rw [bestOfNPMF_apply, ← Finset.sum_filter_of_ne (p := P_good) (fun ys _ hne ↦ by
      by_contra hnot
      have hfilt : ((bestOfNMaxIdx s ys).filter fun k ↦ ys k = y) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun k hk hyk ↦ hnot
          ⟨hyk ▸ (mem_bestOfNMaxIdx_iff s ys k).mp hk, ⟨k, by rw [hyk]⟩⟩
      simp [hfilt] at hne)]
    let bOf : (Fin N → Y) → (Fin N → Bool) := fun ys k ↦ decide (s (ys k) = s y)
    let actSet : (Fin N → Bool) → Finset (Fin N) := fun b ↦ Finset.univ.filter fun k ↦ b k = true
    have hmax_on : ∀ ys : Fin N → Y, P_good ys → bestOfNMaxIdx s ys = actSet (bOf ys) := by
      intro ys ⟨hle, k₀, hk₀⟩; ext k
      simp only [mem_bestOfNMaxIdx_iff, actSet, bOf, Finset.mem_filter, Finset.mem_univ,
        true_and, decide_eq_true_eq]
      exact ⟨fun h ↦ le_antisymm (hle k) (hk₀ ▸ h k₀), fun h j ↦ h ▸ hle j⟩
    let B_ne : Finset (Fin N → Bool) := Finset.univ.filter fun b ↦ (actSet b).Nonempty
    have hmaps : ∀ ys ∈ Finset.univ.filter P_good, bOf ys ∈ B_ne := fun ys hys ↦ by
      obtain ⟨_, k₀, hk₀⟩ := (Finset.mem_filter.mp hys).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k₀, by simp [actSet, bOf, hk₀]⟩⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    have hfiber : ∀ b ∈ B_ne,
        F_eq * ∑ ys ∈ (Finset.univ.filter P_good).filter (fun ys ↦ bOf ys = b),
          (∏ k : Fin N, (p (ys k)).toReal) *
            (((bestOfNMaxIdx s ys).filter fun k ↦ ys k = y).card : ℝ) /
              ((bestOfNMaxIdx s ys).card : ℝ) =
        (p y).toReal * ∏ k : Fin N, if b k then F_eq else F_lt := fun b hb ↦ by
      have hb_ne : (actSet b).Nonempty := (Finset.mem_filter.mp hb).2
      have hcard_pos : (0 : ℝ) < (actSet b).card := Nat.cast_pos.mpr hb_ne.card_pos
      have h_in_fiber : (Finset.univ.filter P_good).filter (fun ys ↦ bOf ys = b) =
          Fintype.piFinset (fun j : Fin N ↦ if b j then S_eq else S_lt) := by
        ext ys; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_good, bOf, S_eq, S_lt,
          Fintype.mem_piFinset]
        refine ⟨fun ⟨⟨hle, _⟩, hbeq⟩ k ↦ ?_, fun hall ↦ ⟨⟨fun k ↦ ?_, ?_⟩, funext fun k ↦ ?_⟩⟩
        · have hk := congrFun hbeq k
          cases hbk : b k <;> simp only [hbk, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter,
            Finset.mem_univ, true_and, decide_eq_false_iff_not, decide_eq_true_eq] at hk ⊢
          exacts [lt_of_le_of_ne (hle k) hk, hk]
        · have hk := hall k; cases hbk : b k <;> simp [hbk] at hk <;> exact hk.le
        · obtain ⟨k₀, hk₀⟩ := hb_ne; have hk := hall k₀
          simp only [(Finset.mem_filter.mp hk₀).2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
            true_and] at hk; exact ⟨k₀, hk⟩
        · have hk := hall k
          cases hbk : b k <;> simp only [hbk, Bool.false_eq_true, ↓reduceIte,
            Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exacts [decide_eq_false hk.ne, decide_eq_true hk]
      have hterm_eq : ∀ ys ∈ (Finset.univ.filter P_good).filter (fun ys ↦ bOf ys = b),
          (∏ k : Fin N, (p (ys k)).toReal) *
            (((bestOfNMaxIdx s ys).filter fun k ↦ ys k = y).card : ℝ) /
              ((bestOfNMaxIdx s ys).card : ℝ) =
          (∑ k ∈ actSet b,
            (∏ j : Fin N, (p (ys j)).toReal) * (if ys k = y then (1 : ℝ) else 0)) /
              ((actSet b).card : ℝ) := fun ys hys ↦ by
        rw [hmax_on ys (Finset.mem_filter.mp (Finset.mem_filter.mp hys).1).2,
          (Finset.mem_filter.mp hys).2, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        exact congrArg (· / _)
          (Finset.sum_congr rfl fun k _ ↦ by by_cases hky : ys k = y <;> simp [hky])
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div, Finset.sum_comm]
      have h_each_k : ∀ k ∈ actSet b,
          F_eq * ∑ ys ∈ (Finset.univ.filter P_good).filter (fun ys ↦ bOf ys = b),
            (∏ j : Fin N, (p (ys j)).toReal) * (if ys k = y then (1 : ℝ) else 0) =
          (p y).toReal * ∏ j : Fin N, if b j then F_eq else F_lt := fun k hk ↦ by
        rw [h_in_fiber]
        simp_rw [show ∀ ys : Fin N → Y, (∏ j : Fin N, (p (ys j)).toReal) *
            (if ys k = y then (1 : ℝ) else 0) =
          ∏ j : Fin N, (p (ys j)).toReal *
            (if j = k then (if ys j = y then (1 : ℝ) else 0) else 1) from fun ys ↦ by
          rw [Finset.prod_mul_distrib]; congr 1
          rw [Finset.prod_eq_single k (fun _ _ hjk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hjk)
            (fun hk' ↦ (hk' (Finset.mem_univ k)).elim), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]]
        rw [← Finset.prod_univ_sum (t := fun j : Fin N ↦ if b j then S_eq else S_lt)
            (f := fun (j : Fin N) (x : Y) ↦
              (p x).toReal * (if j = k then (if x = y then (1 : ℝ) else 0) else 1)),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        have hbk : b k = true := (Finset.mem_filter.mp hk).2
        simp only [hbk, ↓reduceIte, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp only [ite_eq_left_iff.mpr fun hy_not ↦ absurd (by simp [S_eq] : y ∈ S_eq) hy_not]
        have h_erase : ∀ j ∈ Finset.univ.erase k,
            (∑ x ∈ if b j then S_eq else S_lt,
              if j = k then if x = y then (p x).toReal else 0 else (p x).toReal) =
            if b j then F_eq else F_lt := fun j hj ↦ by
          simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte]
          split_ifs <;> simp [F_eq, F_lt, cumulLt_def, S_lt]
        rw [Finset.prod_congr rfl h_erase]; ring
      rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_congr rfl h_each_k, Finset.sum_const,
        nsmul_eq_mul, mul_div_cancel_left₀ _ hcard_pos.ne']
    rw [Finset.sum_congr rfl hfiber, ← Finset.mul_sum]; congr 1
    have hpow_sum : F_le ^ N = ∑ b : Fin N → Bool, ∏ k : Fin N, if b k then F_eq else F_lt := by
      rw [hF_split, add_comm]; simpa [Fintype.sum_bool] using
        Fintype.prod_sum (fun (_ : Fin N) (a : Bool) ↦ if a then F_eq else F_lt)
    have hsplit_b := Finset.sum_sdiff (Finset.subset_univ B_ne)
      (f := fun b : Fin N → Bool ↦ ∏ k : Fin N, if b k then F_eq else F_lt)
    rw [show (Finset.univ : Finset (Fin N → Bool)) \ B_ne = {(fun _ : Fin N ↦ false)} from by
      ext b; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, B_ne, actSet,
        Finset.mem_filter, Finset.not_nonempty_iff_eq_empty, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun k ↦ by
          by_contra hbk
          exact Finset.filter_eq_empty_iff.mp h (Finset.mem_univ k) (Bool.not_eq_false _ |>.mp hbk),
        fun h ↦ Finset.filter_eq_empty_iff.mpr fun k _ ↦ by simp [congrFun h k]⟩,
      Finset.sum_singleton] at hsplit_b
    simp only [↓reduceIte, Bool.false_eq_true, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hsplit_b
    linarith

end BestOfNDefinition

/-! ### 2. Example 2: Best-of-$N$ is not a product distribution (`main.tex:906-933`, Table 1) -/

section Example2NotProduct

/-- Reference categorical distribution $p = (2/10, 3/10, 5/10)$ on $\mathrm{Fin}\,3$ in Example 2
(`main.tex:908-909`). -/
noncomputable def example2RefPMF : PMF (Fin 3) :=
  PMF.ofFintype (fun k : Fin 3 ↦ ENNReal.ofReal (![(2 / 10 : ℝ), 3 / 10, 5 / 10] k)) <| by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Definitional unfolding of `example2RefPMF`. -/
lemma example2RefPMF_def (k : Fin 3) :
    example2RefPMF k = ENNReal.ofReal (![(2 / 10 : ℝ), 3 / 10, 5 / 10] k) := by
  unfold example2RefPMF; rw [PMF.ofFintype_apply]

/-- Coordinate evaluation of `example2RefPMF`. -/
@[simp]
lemma example2RefPMF_apply_toReal (k : Fin 3) :
    (example2RefPMF k).toReal = ![(2 / 10 : ℝ), 3 / 10, 5 / 10] k := by
  rw [example2RefPMF_def, ENNReal.toReal_ofReal]; fin_cases k <;> norm_num

/-- Symbol reward $r = (\log 6, 0, \log 2)$ on $\mathrm{Fin}\,3$ in Example 2
(`main.tex:909-910`). -/
noncomputable def example2SymbolReward : Fin 3 → ℝ :=
  ![Real.log 6, 0, Real.log 2]

/-- Definitional unfolding of `example2SymbolReward`. -/
lemma example2SymbolReward_def :
    example2SymbolReward = ![Real.log 6, 0, Real.log 2] := by
  unfold example2SymbolReward; rfl

/-- Additive sequence reward $r(y_1, y_2) = r(y_1) + r(y_2)$ for $m = 2$ in Example 2. -/
noncomputable def example2SeqReward (y : Fin 2 → Fin 3) : ℝ :=
  example2SymbolReward (y 0) + example2SymbolReward (y 1)

/-- Definitional unfolding of `example2SeqReward`. -/
lemma example2SeqReward_def (y : Fin 2 → Fin 3) :
    example2SeqReward y = example2SymbolReward (y 0) + example2SymbolReward (y 1) := by
  unfold example2SeqReward; rfl

/-- The best-of-2 distribution $\pi_2^2$ on $\mathrm{Fin}\,2 \to \mathrm{Fin}\,3$ in Example 2
(`main.tex:908-932`). -/
noncomputable def example2BestOf2 : PMF (Fin 2 → Fin 3) :=
  bestOfNPMF (by omega : 1 ≤ 2) (pmfPi 2 example2RefPMF) example2SeqReward

/-- Definitional unfolding of `example2BestOf2`. -/
lemma example2BestOf2_def :
    example2BestOf2 =
      bestOfNPMF (by omega : 1 ≤ 2) (pmfPi 2 example2RefPMF) example2SeqReward := by
  unfold example2BestOf2; rfl

private noncomputable def example2ExpWeight (y : Fin 2 → Fin 3) : ℝ :=
  (![(6 : ℝ), 1, 2] (y 0)) * (![(6 : ℝ), 1, 2] (y 1))

private lemma example2ExpWeight_pos (y : Fin 2 → Fin 3) : 0 < example2ExpWeight y := by
  dsimp only [example2ExpWeight]; generalize ha : y 0 = a, hb : y 1 = b
  fin_cases a <;> fin_cases b <;> norm_num

private lemma example2SeqReward_eq_log (y : Fin 2 → Fin 3) :
    example2SeqReward y = Real.log (example2ExpWeight y) := by
  rw [example2SeqReward_def, example2SymbolReward_def, example2ExpWeight]
  generalize ha : y 0 = a, hb : y 1 = b
  fin_cases a <;> fin_cases b <;> dsimp <;>
    try simp only [add_zero, zero_add, mul_one, one_mul, Real.log_one]
  all_goals rw [← Real.log_mul (by norm_num) (by norm_num)]

private lemma example2SeqReward_lt_iff (z y : Fin 2 → Fin 3) :
    example2SeqReward z < example2SeqReward y ↔ example2ExpWeight z < example2ExpWeight y := by
  rw [example2SeqReward_eq_log, example2SeqReward_eq_log]
  exact Real.log_lt_log_iff (example2ExpWeight_pos z) (example2ExpWeight_pos y)

private lemma example2SeqReward_le_iff (z y : Fin 2 → Fin 3) :
    example2SeqReward z ≤ example2SeqReward y ↔ example2ExpWeight z ≤ example2ExpWeight y := by
  rw [example2SeqReward_eq_log, example2SeqReward_eq_log]
  exact Real.log_le_log_iff (example2ExpWeight_pos z) (example2ExpWeight_pos y)

private lemma example2_sum_univ (f : (Fin 2 → Fin 3) → ℝ) :
    ∑ z : Fin 2 → Fin 3, f z =
      f ![0, 0] + f ![0, 1] + f ![0, 2] + f ![1, 0] + f ![1, 1] + f ![1, 2] +
      f ![2, 0] + f ![2, 1] + f ![2, 2] := by
  let e : (Fin 3 × Fin 3) ≃ (Fin 2 → Fin 3) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun y ↦ (y 0, y 1),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun y ↦ by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, e, Equiv.coe_fn_mk]; ring

private lemma example2_pmfPi_eval (a b : Fin 3) :
    (pmfPi 2 example2RefPMF ![a, b]).toReal =
      (![(2 / 10 : ℝ), 3 / 10, 5 / 10] a) * (![(2 / 10 : ℝ), 3 / 10, 5 / 10] b) := by
  rw [pmfPi_apply_toReal, Fin.prod_univ_two]; simp

/-- Table 1 (`tab:product`, `main.tex:920-932`): exact rational values of all 9 entries of
$\pi_2^2(y_1, y_2)$ in Example 2. -/
theorem example2BestOf2_table :
    (example2BestOf2 ![0, 0]).toReal = 49 / 625 ∧
    (example2BestOf2 ![0, 1]).toReal = 21 / 250 ∧
    (example2BestOf2 ![0, 2]).toReal = 43 / 250 ∧
    (example2BestOf2 ![1, 0]).toReal = 21 / 250 ∧
    (example2BestOf2 ![1, 1]).toReal = 81 / 10000 ∧
    (example2BestOf2 ![1, 2]).toReal = 9 / 125 ∧
    (example2BestOf2 ![2, 0]).toReal = 43 / 250 ∧
    (example2BestOf2 ![2, 1]).toReal = 9 / 125 ∧
    (example2BestOf2 ![2, 2]).toReal = 103 / 400 := by
  rw [example2BestOf2_def]
  simp only [bestOfNPMF_apply_eq_cumul, cumulLt, cumulLe, Finset.sum_filter,
    example2SeqReward_lt_iff, example2SeqReward_le_iff, example2_sum_univ,
    example2_pmfPi_eval, example2ExpWeight]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Marginal probability $\pi_2^2(y_1 = 0) = 209 / 625$ in Example 2 (`main.tex:913`). -/
theorem example2BestOf2_marginal_fst_zero :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 2 → Fin 3 ↦ y 0 = 0),
      (example2BestOf2 y).toReal = 209 / 625 := by
  rw [Finset.sum_filter, example2_sum_univ]
  rcases example2BestOf2_table with ⟨h00, h01, h02, _⟩
  simp only [Matrix.cons_val_zero, ↓reduceIte, one_ne_zero, h00, h01, h02]; norm_num

/-- Marginal probability $\pi_2^2(y_2 = 0) = 209 / 625$ in Example 2 (`main.tex:913`). -/
theorem example2BestOf2_marginal_snd_zero :
    ∑ y ∈ Finset.univ.filter (fun y : Fin 2 → Fin 3 ↦ y 1 = 0),
      (example2BestOf2 y).toReal = 209 / 625 := by
  rw [Finset.sum_filter, example2_sum_univ]
  rcases example2BestOf2_table with ⟨h00, _, _, h10, _, _, h20, _⟩
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, one_ne_zero, h00, h10, h20]
  norm_num

/-- Example 2 (`example:best-of-N-not-product`, `main.tex:914-916`):
$\pi_2^2(0, 0) = 49/625 \ne (209/625)^2$, so $\pi_2^2$ is not a product distribution. -/
theorem example2BestOf2_not_product :
    (example2BestOf2 ![0, 0]).toReal ≠ (209 / 625 : ℝ) * (209 / 625) ∧
      ¬ ∃ p₁ p₂ : PMF (Fin 3), ∀ y : Fin 2 → Fin 3, example2BestOf2 y = p₁ (y 0) * p₂ (y 1) := by
  rcases example2BestOf2_table with ⟨h00, h01, h02, h10, _, _, h20, _⟩
  refine ⟨by rw [h00]; norm_num, ?_⟩
  rintro ⟨p₁, p₂, hprod⟩
  have hreal : ∀ a b : Fin 3, (example2BestOf2 ![a, b]).toReal = (p₁ a).toReal * (p₂ b).toReal :=
    fun a b ↦ by simpa [ENNReal.toReal_mul] using congrArg ENNReal.toReal (hprod ![a, b])
  have hs1 : (p₁ 0).toReal + (p₁ 1).toReal + (p₁ 2).toReal = 1 := by
    have h := p₁.sum_toReal_eq_one; rw [Fin.sum_univ_three] at h; linarith
  have hs2 : (p₂ 0).toReal + (p₂ 1).toReal + (p₂ 2).toReal = 1 := by
    have h := p₂.sum_toReal_eq_one; rw [Fin.sum_univ_three] at h; linarith
  have h1 : (p₁ 0).toReal = 209 / 625 := by
    have := hreal 0 0; have := hreal 0 1; have := hreal 0 2
    nlinarith [show (p₁ 0).toReal * ((p₂ 0).toReal + (p₂ 1).toReal + (p₂ 2).toReal) =
      209 / 625 by linarith]
  have h2 : (p₂ 0).toReal = 209 / 625 := by
    have := hreal 0 0; have := hreal 1 0; have := hreal 2 0
    nlinarith [show ((p₁ 0).toReal + (p₁ 1).toReal + (p₁ 2).toReal) * (p₂ 0).toReal =
      209 / 625 by linarith]
  have h00' := hreal 0 0; rw [h00, h1, h2] at h00'; norm_num at h00'

end Example2NotProduct

/-! ### 3. Lemma 5: Exchangeability of best-of-$N$ (`lem:exchangeable`, `main.tex:936-948`) -/

section Exchangeability

/-- Lemma 5 (`lem:exchangeable`, `main.tex:936-948`): under a memoryless reference `pmfPi m p`
and additive symbol reward `z ↦ ∑ i, r (z i)`, the best-of-$N$ sequence distribution is
invariant under any coordinate permutation `σ : Equiv.Perm (Fin m)`. -/
theorem bestOfNPMF_comp_perm {Y : Type*} [Fintype Y] [DecidableEq Y] {N m : ℕ}
    (hN : 1 ≤ N) (p : PMF Y) (r : Y → ℝ) (σ : Equiv.Perm (Fin m)) (y : Fin m → Y) :
    bestOfNPMF hN (pmfPi m p) (fun z : Fin m → Y ↦ ∑ i : Fin m, r (z i)) (y ∘ σ) =
      bestOfNPMF hN (pmfPi m p) (fun z : Fin m → Y ↦ ∑ i : Fin m, r (z i)) y := by
  let s : (Fin m → Y) → ℝ := fun z ↦ ∑ i : Fin m, r (z i)
  let permSeq : (Fin m → Y) ≃ (Fin m → Y) :=
    { toFun := fun z ↦ z ∘ σ, invFun := fun z ↦ z ∘ σ.symm,
      left_inv := fun z ↦ by ext i; simp, right_inv := fun z ↦ by ext i; simp }
  let permTuple : (Fin N → (Fin m → Y)) ≃ (Fin N → (Fin m → Y)) :=
    Equiv.arrowCongr (Equiv.refl (Fin N)) permSeq
  have hs_inv : ∀ z : Fin m → Y, s (permSeq z) = s z := fun z ↦
    Equiv.sum_comp σ (fun i ↦ r (z i))
  have hmax_inv : ∀ ys : Fin N → (Fin m → Y),
      bestOfNMaxIdx s (permTuple ys) = bestOfNMaxIdx s ys := fun ys ↦ by
    ext k; simp only [mem_bestOfNMaxIdx_iff]
    exact forall_congr' fun j ↦ by
      change s (permSeq (ys j)) ≤ s (permSeq (ys k)) ↔ s (ys j) ≤ s (ys k); rw [hs_inv, hs_inv]
  have hreal : (bestOfNPMF hN (pmfPi m p) s (y ∘ σ)).toReal =
      (bestOfNPMF hN (pmfPi m p) s y).toReal := by
    rw [bestOfNPMF_apply, bestOfNPMF_apply, ← Equiv.sum_comp permTuple]
    refine Finset.sum_congr rfl fun ys _ ↦ ?_
    have hprod_eq : ∏ k : Fin N, (pmfPi m p (permTuple ys k)).toReal =
        ∏ k : Fin N, (pmfPi m p (ys k)).toReal := Finset.prod_congr rfl fun k _ ↦ by
      change (pmfPi m p (permSeq (ys k))).toReal = (pmfPi m p (ys k)).toReal
      rw [pmfPi_apply_toReal, pmfPi_apply_toReal]
      exact Equiv.prod_comp σ (fun i : Fin m ↦ (p (ys k i)).toReal)
    have hfilt_eq : ((bestOfNMaxIdx s (permTuple ys)).filter fun k ↦ permTuple ys k = y ∘ σ) =
        ((bestOfNMaxIdx s ys).filter fun k ↦ ys k = y) := by
      rw [hmax_inv]; ext k; simp only [Finset.mem_filter]
      exact and_congr_right fun _ ↦ permSeq.injective.eq_iff
    rw [hprod_eq, hfilt_eq, hmax_inv]
  exact (ENNReal.toReal_eq_toReal_iff'
    ((bestOfNPMF hN (pmfPi m p) s).apply_ne_top (y ∘ σ))
    ((bestOfNPMF hN (pmfPi m p) s).apply_ne_top y)).mp hreal

/-- Coordinate-swap specialization of Lemma 5 (`lem:exchangeable`, `main.tex:937`): swapping
coordinates `i` and `j` leaves the best-of-$N$ probability unchanged. -/
theorem bestOfNPMF_swap {Y : Type*} [Fintype Y] [DecidableEq Y] {N m : ℕ}
    (hN : 1 ≤ N) (p : PMF Y) (r : Y → ℝ) (i j : Fin m) (y : Fin m → Y) :
    bestOfNPMF hN (pmfPi m p) (fun z : Fin m → Y ↦ ∑ l : Fin m, r (z l))
        (y ∘ Equiv.swap i j) =
      bestOfNPMF hN (pmfPi m p) (fun z : Fin m → Y ↦ ∑ l : Fin m, r (z l)) y :=
  bestOfNPMF_comp_perm hN p r (Equiv.swap i j) y

end Exchangeability

/-! ### 4. Lemma 6: KL divergence upper bound $D_{\mathrm{KL}}(\pi_N \Vert p) \le \log N$ -/

section KLUpperBound

/-- Pointwise dominance (`main.tex:954-962`): $\pi_N(y) \le N \, p(y)$ for all $y \in Y$. -/
theorem bestOfNPMF_toReal_le {Y : Type*} [Fintype Y] [DecidableEq Y] {N : ℕ}
    (hN : 1 ≤ N) (p : PMF Y) (s : Y → ℝ) (y : Y) :
    (bestOfNPMF hN p s y).toReal ≤ (N : ℝ) * (p y).toReal := by
  rw [bestOfNPMF_apply]
  have h_ind : ∀ ys : Fin N → Y,
      (((bestOfNMaxIdx s ys).filter fun k ↦ ys k = y).card : ℝ) /
        ((bestOfNMaxIdx s ys).card : ℝ) ≤
      ∑ k : Fin N, if ys k = y then (1 : ℝ) else 0 := fun ys ↦ by
    by_cases hex : ∃ k : Fin N, ys k = y
    · obtain ⟨k₀, hk₀⟩ := hex
      have hpos : (0 : ℝ) < (bestOfNMaxIdx s ys).card :=
        Nat.cast_pos.mpr (bestOfNMaxIdx_nonempty hN s ys).card_pos
      have hfrac : (((bestOfNMaxIdx s ys).filter fun k ↦ ys k = y).card : ℝ) /
          ((bestOfNMaxIdx s ys).card : ℝ) ≤ 1 :=
        (div_le_one hpos).mpr (by exact_mod_cast Finset.card_filter_le _ _)
      have hsum_ge : (1 : ℝ) ≤ ∑ k : Fin N, if ys k = y then (1 : ℝ) else 0 := by
        simpa [hk₀] using Finset.single_le_sum
          (f := fun k : Fin N ↦ if ys k = y then (1 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ k₀)
      linarith
    · push Not at hex; simp [hex]
  calc ∑ ys : Fin N → Y, (∏ k : Fin N, (p (ys k)).toReal) *
          (((bestOfNMaxIdx s ys).filter fun k ↦ ys k = y).card : ℝ) /
            ((bestOfNMaxIdx s ys).card : ℝ)
      ≤ ∑ ys : Fin N → Y, (∏ k : Fin N, (p (ys k)).toReal) *
          ∑ k : Fin N, if ys k = y then (1 : ℝ) else 0 := Finset.sum_le_sum fun ys _ ↦ by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (h_ind ys)
          (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    _ = ∑ _k : Fin N, ∑ a : Y, (p a).toReal * (if a = y then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum, ← pmfPi_apply_toReal]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦
          sum_pmfPi_eval N p k (fun a ↦ if a = y then (1 : ℝ) else 0)
    _ = (N : ℝ) * (p y).toReal := by simp

/-- Lemma 6 (`main.tex:954-962`): $D_{\mathrm{KL}}(\pi_N \Vert p) \le \log N$ for any $N \ge 1$,
full-support reference $p$, and reward/score $s$. -/
theorem realKL_bestOfNPMF_le_log {Y : Type*} [Fintype Y] [DecidableEq Y] {N : ℕ}
    (hN : 1 ≤ N) {p : PMF Y} (hp : ∀ y : Y, p y ≠ 0) (s : Y → ℝ) :
    realKL (bestOfNPMF hN p s) p ≤ Real.log (N : ℝ) := by
  rw [realKL_def]
  calc ∑ y : Y, ((bestOfNPMF hN p s y).toReal *
          Real.log ((bestOfNPMF hN p s y).toReal / (p y).toReal))
      ≤ ∑ y : Y, (bestOfNPMF hN p s y).toReal * Real.log (N : ℝ) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        by_cases hy : bestOfNPMF hN p s y = 0
        · simp [hy]
        · have hπ_pos := ENNReal.toReal_pos hy ((bestOfNPMF hN p s).apply_ne_top y)
          have hp_pos := ENNReal.toReal_pos (hp y) (p.apply_ne_top y)
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hπ_pos hp_pos)
            ((div_le_iff₀ hp_pos).mpr (bestOfNPMF_toReal_le hN p s y))) hπ_pos.le
    _ = Real.log (N : ℝ) := by
        rw [← Finset.sum_mul, (bestOfNPMF hN p s).sum_toReal_eq_one, one_mul]

/-- Support inclusion `(bestOfNPMF hN p s).support ⊆ p.support` for any `p : PMF Y`. -/
lemma bestOfNPMF_support_subset {Y : Type*} [Fintype Y] [DecidableEq Y] {N : ℕ}
    (hN : 1 ≤ N) (p : PMF Y) (s : Y → ℝ) :
    (bestOfNPMF hN p s).support ⊆ p.support := by
  intro y hy
  rw [PMF.mem_support_iff] at hy ⊢
  intro hpy
  have hle := bestOfNPMF_toReal_le hN p s y
  rw [hpy, ENNReal.toReal_zero, mul_zero] at hle
  have hpos := ENNReal.toReal_pos hy ((bestOfNPMF hN p s).apply_ne_top y)
  linarith

/-- If `p` has full support, then `bestOfNPMF hN p s` also has full support for every `N ≥ 1`. -/
lemma bestOfNPMF_apply_ne_zero {Y : Type*} [Fintype Y] [DecidableEq Y] {N : ℕ}
    (hN : 1 ≤ N) {p : PMF Y} (hp : ∀ y : Y, p y ≠ 0) (s : Y → ℝ) (y : Y) :
    bestOfNPMF hN p s y ≠ 0 := by
  let ys₀ : Fin N → Y := fun _ ↦ y
  have hmax_all : bestOfNMaxIdx s ys₀ = Finset.univ := by
    ext k
    simp [ys₀]
  have hfilt_all : ((bestOfNMaxIdx s ys₀).filter fun k ↦ ys₀ k = y) = Finset.univ := by
    ext k
    simp [ys₀]
  have hterm_pos : 0 < (∏ k : Fin N, (p (ys₀ k)).toReal) *
      (((bestOfNMaxIdx s ys₀).filter fun k ↦ ys₀ k = y).card : ℝ) /
        ((bestOfNMaxIdx s ys₀).card : ℝ) := by
    rw [hfilt_all, hmax_all, Finset.card_univ, Fintype.card_fin]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hprod_pos : 0 < ∏ k : Fin N, (p (ys₀ k)).toReal :=
      Finset.prod_pos fun k _ ↦ ENNReal.toReal_pos (hp (ys₀ k)) (p.apply_ne_top (ys₀ k))
    rw [mul_div_cancel_right₀ _ hN_pos.ne']
    exact hprod_pos
  have hle : (∏ k : Fin N, (p (ys₀ k)).toReal) *
        (((bestOfNMaxIdx s ys₀).filter fun k ↦ ys₀ k = y).card : ℝ) /
          ((bestOfNMaxIdx s ys₀).card : ℝ) ≤
      (bestOfNPMF hN p s y).toReal := by
    rw [bestOfNPMF_apply]
    exact Finset.single_le_sum (f := fun ys : Fin N → Y ↦
      (∏ k : Fin N, (p (ys k)).toReal) *
        (((bestOfNMaxIdx s ys).filter fun k ↦ ys k = y).card : ℝ) /
          ((bestOfNMaxIdx s ys).card : ℝ))
      (fun ys _ ↦ div_nonneg (mul_nonneg
        (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Finset.mem_univ ys₀)
  have hpos : 0 < (bestOfNPMF hN p s y).toReal := lt_of_lt_of_le hterm_pos hle
  intro h0
  simp [h0] at hpos

/-- Lemma 6 (`main.tex:954-962`) without full-support hypothesis:
$D_{\mathrm{KL}}(\pi_N \Vert p) \le \log N$ for any $N \ge 1$, discrete PMF $p$, and reward $s$. -/
theorem realKL_bestOfNPMF_le_log_of_any {Y : Type*} [Fintype Y] [DecidableEq Y] {N : ℕ}
    (hN : 1 ≤ N) (p : PMF Y) (s : Y → ℝ) :
    realKL (bestOfNPMF hN p s) p ≤ Real.log (N : ℝ) := by
  rw [realKL_def]
  calc ∑ y : Y, ((bestOfNPMF hN p s y).toReal *
          Real.log ((bestOfNPMF hN p s y).toReal / (p y).toReal))
      ≤ ∑ y : Y, (bestOfNPMF hN p s y).toReal * Real.log (N : ℝ) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        by_cases hy : bestOfNPMF hN p s y = 0
        · simp [hy]
        · have hpy : p y ≠ 0 := (p.mem_support_iff y).mp
            (bestOfNPMF_support_subset hN p s ((bestOfNPMF hN p s).mem_support_iff y |>.mpr hy))
          have hπ_pos := ENNReal.toReal_pos hy ((bestOfNPMF hN p s).apply_ne_top y)
          have hp_pos := ENNReal.toReal_pos hpy (p.apply_ne_top y)
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hπ_pos hp_pos)
            ((div_le_iff₀ hp_pos).mpr (bestOfNPMF_toReal_le hN p s y))) hπ_pos.le
    _ = Real.log (N : ℝ) := by
        rw [← Finset.sum_mul, (bestOfNPMF hN p s).sum_toReal_eq_one, one_mul]

end KLUpperBound

end Papers.arxiv_2404_01730
