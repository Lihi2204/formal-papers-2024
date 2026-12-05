module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Blais, Cameron Seth, "New Graph and
   Hypergraph Container Lemmas with Applications in Property Testing", arXiv:2403.18777,
   https://arxiv.org/abs/2403.18777. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18777.HypergeometricChernoff
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Hypergeometric Median Theorem (Neumann / Kaas–Buhrman)

This module proves that the hypergeometric distribution `H(N, K, n)` places probability at least
`1 / 2` on `{k | ⌊n K / N⌋ ≤ k}` (`main.tex:1087`), unconditionally under standard Lean axioms,
via Hoeffding reduction on the Poisson-binomial representation from `HypergeometricChernoff.lean`
and the Kaas–Buhrman binomial median bound.

## Main results

* `Papers.arxiv_2403_18777.hypergeometric_median_ge_half`: for `K ≤ N`, `n ≤ N`, `0 < N`,
  `(hypergeometricMeasure N K n).real {k | ⌊n K / N⌋ ≤ k} ≥ 1 / 2`.
* `Papers.arxiv_2403_18777.powersetCard_inter_median_ge_half`: direct `Finset.powersetCard`
  counting corollary for uniformly sampled `n`-subsets without replacement.

## References

* R. Kaas and J. M. Buhrman, *Mean, median and mode in binomial distributions*, Statistica
  Neerlandica 34(1), 1980, pp. 13–18.
* P. Neumann, *Über den Median der Binomial- und Poissonverteilung*, Wissenschaftliche
  Zeitschrift der Technischen Universität Dresden 19, 1970, pp. 29–33.
-/

public section

namespace Papers.arxiv_2403_18777

open Finset MeasureTheory ProbabilityTheory Polynomial TauCeti.Probability

/-! ### 3. Hypergeometric Median Theorem (Neumann 1970 / Kaas–Buhrman 1980) -/

section HypergeometricMedian

/-- Exact Poisson-binomial probability mass at `k` for Bernoulli parameters `r : Fin n → ℝ`. -/
private def pbWeight {n : ℕ} (r : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    (∏ i ∈ S, r i) * (∏ i ∈ Sᶜ, (1 - r i))

/-- Upper-tail probability `Pr[∑ Bernoulli(r_i) ≥ m]` for `r : Fin n → ℝ`. -/
private def pbTail {n : ℕ} (r : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun S => m ≤ #S),
    (∏ i ∈ S, r i) * (∏ i ∈ Sᶜ, (1 - r i))

private lemma pbTail_eq_sum_pbWeight {n : ℕ} (r : Fin n → ℝ) (m : ℕ) :
    pbTail r m = ∑ k ∈ Finset.Icc m n, pbWeight r k := by
  classical
  dsimp only [pbTail, pbWeight]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    constructor
    · intro hm
      exact ⟨#S, ⟨hm, by simpa using Finset.card_le_univ S⟩, rfl⟩
    · rintro ⟨k, ⟨hmk, _⟩, rfl⟩; exact hmk
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro S ha hb
    exact hab ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)

private lemma pb_pgf_eq {n : ℕ} (r : Fin n → ℝ) (w : ℝ) :
    ∑ k ∈ Finset.range (n + 1), pbWeight r k * w ^ k =
      ∏ i : Fin n, ((1 - r i) + r i * w) := by
  classical
  have hexp :
      ∏ i : Fin n, ((1 - r i) + r i * w) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ i ∈ S, (r i * w)) * (∏ i ∈ Sᶜ, (1 - r i)) := by
    have hcomm : ∏ i : Fin n, ((1 - r i) + r i * w) = ∏ i : Fin n, (r i * w + (1 - r i)) :=
      Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [show Finset.univ \ S = Sᶜ by ext x; simp]
  rw [hexp]
  have hpart :
      (Finset.univ : Finset (Fin n)).powerset =
        (Finset.range (n + 1)).biUnion fun k => (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext S
    simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, true_and, true_iff]
    exact ⟨#S, by have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega, rfl⟩
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [pbWeight]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSc : #S = k := (Finset.mem_powersetCard.mp hS).2
    rw [Finset.prod_mul_distrib, Finset.prod_const, hSc]
    ring
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro S ha hb
    exact hab ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)

/-- Matching coefficients of two polynomials that agree on all of `ℝ` identifies `pbWeight r k`
with the hypergeometric mass. -/
private lemma pbWeight_eq_hypergeometric_mass {N K n : ℕ}
    {r : Fin n → ℝ}
    (hpgf : ∀ w : ℝ,
      ∑ k ∈ Finset.range (n + 1),
        ((K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ)) * w ^ k =
        ∏ i : Fin n, ((1 - r i) + r i * w))
    {k : ℕ} (hkn : k ≤ n) :
    pbWeight r k = (K.choose k : ℝ) * ((N - K).choose (n - k) : ℝ) / (N.choose n : ℝ) := by
  let p₁ : ℝ[X] := ∑ j ∈ Finset.range (n + 1), C (pbWeight r j) * X ^ j
  let p₂ : ℝ[X] := ∑ j ∈ Finset.range (n + 1),
    C ((K.choose j : ℝ) * ((N - K).choose (n - j) : ℝ) / (N.choose n : ℝ)) * X ^ j
  have heq : p₁ = p₂ := by
    apply Polynomial.funext
    intro w
    change Polynomial.evalRingHom w p₁ = Polynomial.evalRingHom w p₂
    simp only [p₁, p₂, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [pb_pgf_eq r w, ← hpgf w]
  have hc := congrArg (Polynomial.lcoeff ℝ k) heq
  simp only [p₁, p₂, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hc
  have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_ite_eq _ k, Finset.sum_ite_eq _ k] at hc
  simp only [hmem, ↓reduceIte] at hc
  exact hc

private lemma pbTail_zero {n : ℕ} (r : Fin n → ℝ) : pbTail r 0 = 1 := by
  classical
  have hall : (Finset.univ : Finset (Fin n)).powerset.filter (fun S => 0 ≤ #S) =
      (Finset.univ : Finset (Fin n)).powerset :=
    Finset.filter_true_of_mem fun _ _ => Nat.zero_le _
  dsimp only [pbTail]
  rw [hall]
  have hrhs : (∏ i : Fin n, (r i + (1 - r i))) = 1 := by
    refine Finset.prod_eq_one fun i _ => by ring
  have h1 : ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
      (∏ i ∈ S, r i) * (∏ i ∈ Sᶜ, (1 - r i)) = ∏ i : Fin n, (r i + (1 - r i)) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [show Finset.univ \ S = Sᶜ by ext x; simp]
  rw [h1, hrhs]

/-- Splitting `pbTail` on one coordinate `i₀ : Fin (n + 1)` expresses it as an affine non-decreasing
function of `r i₀`. -/
private lemma pbTail_split_one {n : ℕ} (r : Fin (n + 1) → ℝ) (i₀ : Fin (n + 1)) (m : ℕ) :
    pbTail r m =
      (1 - r i₀) * pbTail (r ∘ i₀.succAbove) m +
        r i₀ * pbTail (r ∘ i₀.succAbove) (m - 1) := by
  classical
  let f : Fin n ↪ Fin (n + 1) := ⟨i₀.succAbove, i₀.succAbove_right_injective⟩
  have hcompl : ∀ T : Finset (Fin n),
      (T.map f)ᶜ = insert i₀ (Tᶜ.map f) ∧ (insert i₀ (T.map f))ᶜ = Tᶜ.map f := by
    intro T
    constructor
    · ext x
      simp only [Finset.mem_compl, Finset.mem_map, Finset.mem_insert]
      by_cases hx : x = i₀
      · subst x
        simp only [true_or, iff_true]
        rintro ⟨j, _, hj⟩
        exact Fin.succAbove_ne i₀ j hj
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
        simp only [f, Function.Embedding.coeFn_mk, i₀.succAbove_right_injective.eq_iff,
          exists_eq_right, hx, false_or]
    · ext x
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_map, not_or]
      by_cases hx : x = i₀
      · subst x
        simp only [not_true_eq_false, false_and, false_iff]
        rintro ⟨j, _, hj⟩
        exact Fin.succAbove_ne i₀ j hj
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
        simp only [f, Function.Embedding.coeFn_mk, i₀.succAbove_right_injective.eq_iff,
          exists_eq_right, hx, not_false_eq_true, true_and]
  have hnot : ∀ T : Finset (Fin n), i₀ ∉ T.map f := fun T h => by
    rcases Finset.mem_map.mp h with ⟨j, _, hj⟩
    exact Fin.succAbove_ne i₀ j hj
  -- Partition `powerset.filter (m ≤ #S)` into `i₀ ∉ S` and `i₀ ∈ S`
  set All := (Finset.univ : Finset (Fin (n + 1))).powerset.filter (fun S => m ≤ #S)
  have hpart :
      ∑ S ∈ All, (∏ i ∈ S, r i) * (∏ i ∈ Sᶜ, (1 - r i)) =
        (∑ S ∈ All.filter (fun S => i₀ ∉ S), (∏ i ∈ S, r i) * (∏ i ∈ Sᶜ, (1 - r i))) +
        (∑ S ∈ All.filter (fun S => i₀ ∈ S), (∏ i ∈ S, r i) * (∏ i ∈ Sᶜ, (1 - r i))) := by
    rw [← Finset.sum_filter_add_sum_filter_not All (fun S => i₀ ∈ S), add_comm]
  dsimp only [pbTail]
  rw [hpart]
  congr 1
  · -- `i₀ ∉ S` part
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S _ => S.preimage f (f.injective.injOn)) ?_ ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSAll, hni⟩
      rcases Finset.mem_filter.mp hSAll with ⟨_, hcard⟩
      have hmap : (S.preimage f (f.injective.injOn)).map f = S := by
        ext x
        simp only [Finset.mem_map, Finset.mem_preimage]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          have hne : x ≠ i₀ := fun h => hni (h ▸ hx)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨j, hx, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      have hc : #(S.preimage f (f.injective.injOn)) = #S := by
        rw [← Finset.card_map f, hmap]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      have hmap : ∀ S : Finset (Fin (n + 1)), i₀ ∉ S →
          (S.preimage f (f.injective.injOn)).map f = S := fun S hni => by
        ext x
        simp only [Finset.mem_map, Finset.mem_preimage]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          have hne : x ≠ i₀ := fun h => hni (h ▸ hx)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨j, hx, rfl⟩
      rw [← hmap S₁ h1, ← hmap S₂ h2, heq]
    · intro T hT
      have hcard := (Finset.mem_filter.mp hT).2
      refine ⟨T.map f, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩, hnot T⟩
        simpa using hcard
      · ext j; simp [f]
    · intro S hS
      have hni := (Finset.mem_filter.mp hS).2
      set T := S.preimage f (f.injective.injOn)
      have hmap : T.map f = S := by
        ext x
        simp only [T, Finset.mem_map, Finset.mem_preimage]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          have hne : x ≠ i₀ := fun h => hni (h ▸ hx)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨j, hx, rfl⟩
      rw [← hmap, (hcompl T).1, Finset.prod_insert (hnot Tᶜ), Finset.prod_map, Finset.prod_map]
      simp only [f, Function.Embedding.coeFn_mk, Function.comp_apply]
      ring
  · -- `i₀ ∈ S` part
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S _ => (S.erase i₀).preimage f (f.injective.injOn)) ?_ ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSAll, hi⟩
      rcases Finset.mem_filter.mp hSAll with ⟨_, hcard⟩
      have hmap : ((S.erase i₀).preimage f (f.injective.injOn)).map f = S.erase i₀ := by
        ext x
        simp only [Finset.mem_map, Finset.mem_preimage, Finset.mem_erase]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · rintro ⟨hne, hx⟩
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨j, ⟨hne, hx⟩, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      have hc : #((S.erase i₀).preimage f (f.injective.injOn)) = #S - 1 := by
        rw [← Finset.card_map f, hmap, Finset.card_erase_of_mem hi]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      have hmap : ∀ S : Finset (Fin (n + 1)), i₀ ∈ S →
          insert i₀ (((S.erase i₀).preimage f (f.injective.injOn)).map f) = S := fun S hi => by
        ext x
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨j, ⟨_, hx⟩, rfl⟩)
          · exact hi
          · exact hx
        · intro hx
          by_cases hne : x = i₀
          · exact Or.inl hne
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            exact Or.inr ⟨j, ⟨hne, hx⟩, rfl⟩
      rw [← hmap S₁ h1, ← hmap S₂ h2, heq]
    · intro T hT
      have hcard := (Finset.mem_filter.mp hT).2
      refine ⟨insert i₀ (T.map f), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩,
          Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem (hnot T), Finset.card_map]
        omega
      · ext j
        simp [f]
    · intro S hS
      have hi := (Finset.mem_filter.mp hS).2
      set T := (S.erase i₀).preimage f (f.injective.injOn)
      have hmap : insert i₀ (T.map f) = S := by
        ext x
        simp only [T, Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨j, ⟨_, hx⟩, rfl⟩)
          · exact hi
          · exact hx
        · intro hx
          by_cases hne : x = i₀
          · exact Or.inl hne
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            exact Or.inr ⟨j, ⟨hne, hx⟩, rfl⟩
      rw [← hmap, (hcompl T).2, Finset.prod_insert (hnot T), Finset.prod_map, Finset.prod_map]
      simp only [f, Function.Embedding.coeFn_mk, Function.comp_apply]
      ring

private lemma pbTail_antitone_m {n : ℕ} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : pbTail r m₂ ≤ pbTail r m₁ := by
  classical
  dsimp only [pbTail]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, hSc⟩
    exact Finset.mem_filter.mpr ⟨hSp, hm.trans hSc⟩
  · refine mul_nonneg (Finset.prod_nonneg fun i _ => (hr i).1)
      (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hr i).2)

/-- Coordinate monotonicity: increasing any coordinate in `[0, 1]` cannot decrease `pbTail`. -/
private lemma pbTail_mono_coord :
    ∀ {n : ℕ} {r r' : Fin n → ℝ} (m : ℕ),
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) → (∀ i, 0 ≤ r' i ∧ r' i ≤ 1) →
      (∀ i, r i ≤ r' i) → pbTail r m ≤ pbTail r' m := by
  intro n
  induction n with
  | zero =>
      intro r r' m _ _ _
      have : r = r' := funext fun i => i.elim0
      rw [this]
  | succ n ih =>
      intro r r' m hr hr' hle
      rw [pbTail_split_one r 0 m, pbTail_split_one r' 0 m]
      have h1 := ih (r := r ∘ (0 : Fin (n + 1)).succAbove)
        (r' := r' ∘ (0 : Fin (n + 1)).succAbove) m (fun i => hr _) (fun i => hr' _) (fun i => hle _)
      have h2 := ih (r := r ∘ (0 : Fin (n + 1)).succAbove)
        (r' := r' ∘ (0 : Fin (n + 1)).succAbove) (m - 1) (fun i => hr _) (fun i => hr' _)
        (fun i => hle _)
      have hanti :
          pbTail (r' ∘ (0 : Fin (n + 1)).succAbove) m ≤
            pbTail (r' ∘ (0 : Fin (n + 1)).succAbove) (m - 1) :=
        pbTail_antitone_m (fun i => hr' ((0 : Fin (n + 1)).succAbove i)) (Nat.sub_le m 1)
      have h0_nn : 0 ≤ r 0 := (hr 0).1
      have h0_le1 : r 0 ≤ 1 := (hr 0).2
      have h0'_nn : 0 ≤ r' 0 := (hr' 0).1
      have h0'_le1 : r' 0 ≤ 1 := (hr' 0).2
      have h0_le : r 0 ≤ r' 0 := hle 0
      nlinarith

/-- Two-coordinate expansion of `pbTail`: holding all coordinates other than `i ≠ j` fixed and
keeping `x + y = s` fixed, `pbTail` is affine in the product `x * y`. -/
private lemma pbTail_update_two {n : ℕ} (r : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    ∃ A B C : ℝ, ∀ x y : ℝ,
      pbTail (Function.update (Function.update r i x) j y) m =
        (1 - (x + y)) * A + (x + y) * B + (x * y) * (A - 2 * B + C) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
      cases n with
      | zero => exact j'.elim0
      | succ n =>
          let r1 : Fin (n + 1) → ℝ := r ∘ i.succAbove
          let r2 : Fin n → ℝ := r1 ∘ j'.succAbove
          refine ⟨pbTail r2 m, pbTail r2 (m - 1), pbTail r2 (m - 2), fun x y => ?_⟩
          set q := Function.update (Function.update r i x) (i.succAbove j') y
          have hqi : q i = x := by
            simp [q, hij]
          have hqcomp : q ∘ i.succAbove = Function.update r1 j' y := by
            funext k
            dsimp only [q, r1, Function.comp_def]
            by_cases hk : k = j'
            · subst hk; simp
            · have hne1 : i.succAbove k ≠ i.succAbove j' := i.succAbove_right_injective.ne hk
              have hne2 : i.succAbove k ≠ i := Fin.succAbove_ne i k
              simp [hk, hne1, hne2]
          have hq2 : (Function.update r1 j' y) j' = y := by simp
          have hq2comp : (Function.update r1 j' y) ∘ j'.succAbove = r2 := by
            funext k
            simp [r2, Fin.succAbove_ne j' k]
          rw [pbTail_split_one q i m, hqi, hqcomp,
            pbTail_split_one _ j' m, pbTail_split_one _ j' (m - 1),
            hq2, hq2comp, show m - 1 - 1 = m - 2 by omega]
          ring

/-- Pure binomial tail identity: for constant parameter `p`, `pbTail (fun _ => p) m` equals
`∑_{k=m}^n C(n, k) p^k (1 - p)^(n - k)`. -/
private lemma pbTail_const (n : ℕ) (p : ℝ) (m : ℕ) :
    pbTail (fun _ : Fin n => p) m =
      ∑ k ∈ Finset.Icc m n, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  classical
  rw [pbTail_eq_sum_pbWeight]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  dsimp only [pbWeight]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (∏ _i ∈ S, p) * (∏ _i ∈ Sᶜ, (1 - p)) = p ^ k * (1 - p) ^ (n - k) := by
    intro S hS
    have hSc : #S = k := (Finset.mem_powersetCard.mp hS).2
    have hSc' : #Sᶜ = n - k := by
      rw [Finset.card_compl, Fintype.card_fin, hSc]
    rw [Finset.prod_const, Finset.prod_const, hSc, hSc']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Binomial lower-tail derivative identity:
`d/dt [∑_{j=0}^k C(n, j) t^j (1 - t)^(n - j)] = -(n - k) * C(n, k) * t^k * (1 - t)^(n - k - 1)`. -/
private lemma hasDerivAt_binom_lowerTail (n k : ℕ) (hkn : k < n) (t : ℝ) :
    HasDerivAt
      (fun x : ℝ => ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j))
      (-(((n - k : ℕ) : ℝ) * (n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k - 1))) t := by
  induction k with
  | zero =>
      have hfn : (fun x : ℝ =>
          ∑ j ∈ Finset.range (0 + 1), (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)) =
          ((fun y : ℝ => y ^ n) ∘ fun x : ℝ => 1 - x) := by
        funext x
        simp only [Nat.zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one,
          pow_zero, mul_one, one_mul, Nat.sub_zero, Function.comp_apply]
      rw [hfn]
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      convert (hasDerivAt_pow n (1 - t)).comp t h1 using 1
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero]
      ring
  | succ k ih =>
      have hklt : k < n := by omega
      have hsum : (fun x : ℝ =>
          ∑ j ∈ Finset.range (k + 2), (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)) =
          (fun x : ℝ =>
            (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)) +
            (n.choose (k + 1) : ℝ) * x ^ (k + 1) * (1 - x) ^ (n - (k + 1))) := by
        funext x; rw [Finset.sum_range_succ]
      rw [hsum]
      have hterm : HasDerivAt
          (fun x : ℝ => (n.choose (k + 1) : ℝ) * x ^ (k + 1) * (1 - x) ^ (n - (k + 1)))
          ((n.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * t ^ k) * (1 - t) ^ (n - (k + 1)) +
            (n.choose (k + 1) : ℝ) * t ^ (k + 1) *
              (-(((n - (k + 1) : ℕ) : ℝ) * (1 - t) ^ (n - (k + 1) - 1)))) t := by
        have ha : HasDerivAt (fun x : ℝ => (n.choose (k + 1) : ℝ) * x ^ (k + 1))
            ((n.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * t ^ k)) t := by
          simpa using (hasDerivAt_pow (k + 1) t).const_mul (n.choose (k + 1) : ℝ)
        have hb : HasDerivAt (fun x : ℝ => (1 - x) ^ (n - (k + 1)))
            (-(((n - (k + 1) : ℕ) : ℝ) * (1 - t) ^ (n - (k + 1) - 1))) t := by
          have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub 1
          change HasDerivAt ((fun y : ℝ => y ^ (n - (k + 1))) ∘ fun x : ℝ => 1 - x) _ t
          convert (hasDerivAt_pow (n - (k + 1)) (1 - t)).comp t h1 using 1
          ring
        exact ha.mul hb
      have hadd := (ih hklt).add hterm
      convert hadd using 1
      have hch : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
        have := Nat.choose_succ_right_eq n k
        linarith
      have hchr : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
          ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hch
      have hexp : n - (k + 1) = n - k - 1 := by omega
      rw [hexp]
      calc -(((n - (k + 1) : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) * t ^ (k + 1) *
              (1 - t) ^ (n - k - 1 - 1))
          = -(((n - k : ℕ) : ℝ) * (n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k - 1)) +
              ((((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ)) * t ^ k * (1 - t) ^ (n - k - 1) -
                ((n - (k + 1) : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) * t ^ (k + 1) *
                  (1 - t) ^ (n - k - 1 - 1)) := by
            rw [hchr]; ring
        _ = -(((n - k : ℕ) : ℝ) * (n.choose k : ℝ) * t ^ k * (1 - t) ^ (n - k - 1)) +
              ((n.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * t ^ k) * (1 - t) ^ (n - k - 1) +
                (n.choose (k + 1) : ℝ) * t ^ (k + 1) *
                  (-(((n - (k + 1) : ℕ) : ℝ) * (1 - t) ^ (n - k - 1 - 1)))) := by ring

/-- Helper for Kaas–Buhrman (`2 m > n`): for `1 ≤ k`, `2 k < n`, `q = k / n`, and `0 < u < q`,
`f(q - u) ≤ f(q + u)` where `f(t) = t^k * (1 - t)^(n - k - 1)`. -/
private lemma binom_density_asym {n k : ℕ} (hk_pos : 1 ≤ k) (h2k_lt : 2 * k < n)
    {u : ℝ} (hu0 : 0 < u) (huq : u < (k : ℝ) / (n : ℝ)) :
    ((k : ℝ) / (n : ℝ) - u) ^ k * (1 - ((k : ℝ) / (n : ℝ) - u)) ^ (n - k - 1) ≤
      ((k : ℝ) / (n : ℝ) + u) ^ k * (1 - ((k : ℝ) / (n : ℝ) + u)) ^ (n - k - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set q : ℝ := (k : ℝ) / (n : ℝ)
  have hq_pos : 0 < q := by positivity
  have h2q_lt1 : 2 * q < 1 := by
    dsimp only [q]
    have : 2 * ((k : ℝ) / (n : ℝ)) = ((2 * k : ℕ) : ℝ) / (n : ℝ) := by push_cast; ring
    rw [this, div_lt_one hn_pos]
    exact_mod_cast h2k_lt
  let g : ℝ → ℝ := fun x =>
    (k : ℝ) * Real.log (q + x) + ((n - k - 1 : ℕ) : ℝ) * Real.log (1 - q - x) -
    ((k : ℝ) * Real.log (q - x) + ((n - k - 1 : ℕ) : ℝ) * Real.log (1 - q + x))
  have hg_deriv : ∀ x ∈ Set.Ico (0 : ℝ) q,
      HasDerivAt g
        ((k : ℝ) / (q + x) - ((n - k - 1 : ℕ) : ℝ) / (1 - q - x) +
          (k : ℝ) / (q - x) - ((n - k - 1 : ℕ) : ℝ) / (1 - q + x)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hxq : x < q := hx.2
    have h1 : 0 < q + x := by linarith
    have h2 : 0 < 1 - q - x := by linarith
    have h3 : 0 < q - x := by linarith
    have h4 : 0 < 1 - q + x := by linarith
    have d1 : HasDerivAt (fun t => (k : ℝ) * Real.log (q + t)) ((k : ℝ) / (q + x)) x := by
      have ha : HasDerivAt (fun t : ℝ => q + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add q
      have hb : HasDerivAt (fun t : ℝ => Real.log (q + t)) ((q + x)⁻¹ * 1) x :=
        (Real.hasDerivAt_log h1.ne').comp x ha
      convert hb.const_mul (k : ℝ) using 1; ring
    have d2 : HasDerivAt (fun t => ((n - k - 1 : ℕ) : ℝ) * Real.log (1 - q - t))
        (-(((n - k - 1 : ℕ) : ℝ) / (1 - q - x))) x := by
      have ha : HasDerivAt (fun t : ℝ => 1 - q - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 - q)
      have hb : HasDerivAt (fun t : ℝ => Real.log (1 - q - t)) ((1 - q - x)⁻¹ * (-1)) x :=
        (Real.hasDerivAt_log h2.ne').comp x ha
      convert hb.const_mul ((n - k - 1 : ℕ) : ℝ) using 1; ring
    have d3 : HasDerivAt (fun t => (k : ℝ) * Real.log (q - t)) (-((k : ℝ) / (q - x))) x := by
      have ha : HasDerivAt (fun t : ℝ => q - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub q
      have hb : HasDerivAt (fun t : ℝ => Real.log (q - t)) ((q - x)⁻¹ * (-1)) x :=
        (Real.hasDerivAt_log h3.ne').comp x ha
      convert hb.const_mul (k : ℝ) using 1; ring
    have d4 : HasDerivAt (fun t => ((n - k - 1 : ℕ) : ℝ) * Real.log (1 - q + t))
        (((n - k - 1 : ℕ) : ℝ) / (1 - q + x)) x := by
      have ha : HasDerivAt (fun t : ℝ => 1 - q + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 - q)
      have hb : HasDerivAt (fun t : ℝ => Real.log (1 - q + t)) ((1 - q + x)⁻¹ * 1) x :=
        (Real.hasDerivAt_log h4.ne').comp x ha
      convert hb.const_mul ((n - k - 1 : ℕ) : ℝ) using 1; ring
    have hall := (d1.add d2).sub (d3.add d4)
    convert hall using 1; ring
  have hg_mono : MonotoneOn g (Set.Ico (0 : ℝ) q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 q) ?_ ?_ ?_
    · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ico (0 : ℝ) q := interior_subset hx
      rw [(hg_deriv x hx').deriv]
      have h1 : 0 < q + x := by linarith [hx'.1]
      have h2 : 0 < 1 - q - x := by linarith [hx'.2]
      have h3 : 0 < q - x := by linarith [hx'.2]
      have h4 : 0 < 1 - q + x := by linarith [hx'.1]
      have hnk_le : ((n - k - 1 : ℕ) : ℝ) ≤ (n : ℝ) * (1 - q) := by
        have hcast : ((n - k - 1 : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le (n - k) 1
        have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
        have hnq : (n : ℝ) * (1 - q) = (n : ℝ) - (k : ℝ) := by
          dsimp only [q]; field_simp [hn_pos.ne']
        linarith
      have hk_eq : (k : ℝ) = (n : ℝ) * q := by
        dsimp only [q]; field_simp [hn_pos.ne']
      have hd2 : 0 < q ^ 2 - x ^ 2 := by
        rw [show q ^ 2 - x ^ 2 = (q - x) * (q + x) by ring]
        exact mul_pos h3 h1
      have hd1 : 0 < (1 - q) ^ 2 - x ^ 2 := by
        rw [show (1 - q) ^ 2 - x ^ 2 = (1 - q - x) * (1 - q + x) by ring]
        exact mul_pos h2 h4
      have hsum1 : (k : ℝ) / (q + x) + (k : ℝ) / (q - x) =
          2 * (n : ℝ) * q ^ 2 / (q ^ 2 - x ^ 2) := by
        rw [hk_eq]
        field_simp [h1.ne', h3.ne', hd2.ne']; ring
      have hsum2 : ((n - k - 1 : ℕ) : ℝ) / (1 - q - x) +
          ((n - k - 1 : ℕ) : ℝ) / (1 - q + x) ≤
          2 * (n : ℝ) * (1 - q) ^ 2 / ((1 - q) ^ 2 - x ^ 2) := by
        have hle1 : ((n - k - 1 : ℕ) : ℝ) / (1 - q - x) ≤ (n : ℝ) * (1 - q) / (1 - q - x) :=
          div_le_div_of_nonneg_right hnk_le h2.le
        have hle2 : ((n - k - 1 : ℕ) : ℝ) / (1 - q + x) ≤ (n : ℝ) * (1 - q) / (1 - q + x) :=
          div_le_div_of_nonneg_right hnk_le h4.le
        have hcomb : (n : ℝ) * (1 - q) / (1 - q - x) + (n : ℝ) * (1 - q) / (1 - q + x) =
            2 * (n : ℝ) * (1 - q) ^ 2 / ((1 - q) ^ 2 - x ^ 2) := by
          field_simp [h2.ne', h4.ne', hd1.ne']; ring
        linarith
      have hcomp : 2 * (n : ℝ) * (1 - q) ^ 2 / ((1 - q) ^ 2 - x ^ 2) ≤
          2 * (n : ℝ) * q ^ 2 / (q ^ 2 - x ^ 2) := by
        rw [div_le_div_iff₀ hd1 hd2]
        have hdiff :
            2 * (n : ℝ) * q ^ 2 * ((1 - q) ^ 2 - x ^ 2) -
            2 * (n : ℝ) * (1 - q) ^ 2 * (q ^ 2 - x ^ 2) =
            2 * (n : ℝ) * x ^ 2 * (1 - 2 * q) := by ring
        have hnn : 0 ≤ 2 * (n : ℝ) * x ^ 2 * (1 - 2 * q) := by
          have : 0 < 1 - 2 * q := by linarith
          positivity
        linarith
      linarith
  have hge0 : g 0 ≤ g u := hg_mono ⟨le_rfl, hq_pos⟩ ⟨hu0.le, huq⟩ hu0.le
  have hg0 : g 0 = 0 := by simp [g]
  have h1p : 0 < q + u := by linarith
  have h2p : 0 < 1 - (q + u) := by linarith
  have h1m : 0 < q - u := by linarith
  have h2m : 0 < 1 - (q - u) := by linarith
  have hlog_eq1 : Real.log ((q + u) ^ k * (1 - (q + u)) ^ (n - k - 1)) =
      (k : ℝ) * Real.log (q + u) + ((n - k - 1 : ℕ) : ℝ) * Real.log (1 - q - u) := by
    rw [Real.log_mul (pow_pos h1p k).ne' (pow_pos h2p _).ne',
      Real.log_pow, Real.log_pow, show 1 - (q + u) = 1 - q - u by ring]
  have hlog_eq2 : Real.log ((q - u) ^ k * (1 - (q - u)) ^ (n - k - 1)) =
      (k : ℝ) * Real.log (q - u) + ((n - k - 1 : ℕ) : ℝ) * Real.log (1 - q + u) := by
    rw [Real.log_mul (pow_pos h1m k).ne' (pow_pos h2m _).ne',
      Real.log_pow, Real.log_pow, show 1 - (q - u) = 1 - q + u by ring]
  have hlog_le : Real.log ((q - u) ^ k * (1 - (q - u)) ^ (n - k - 1)) ≤
      Real.log ((q + u) ^ k * (1 - (q + u)) ^ (n - k - 1)) := by
    dsimp only [g] at hge0; linarith
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_le

/-- Case 2 of Kaas–Buhrman (`2 m > n`): complement to `k = n - m < n / 2` and apply
`antitoneOn_of_deriv_nonpos` to `H(u) = F(q - u) + F(q + u)` on `[0, q]`. -/
private lemma binom_median_ge_half_gt {n m : ℕ} (hmltn : m < n) (hgt : n < 2 * m) :
    (1 / 2 : ℝ) ≤ pbTail (fun _ : Fin n => (m : ℝ) / (n : ℝ)) m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set p : ℝ := (m : ℝ) / (n : ℝ)
  set k : ℕ := n - m
  have hk_pos : 1 ≤ k := by omega
  have h2k_lt : 2 * k < n := by omega
  set q : ℝ := (k : ℝ) / (n : ℝ)
  have hq_pos : 0 < q := by positivity
  have h2q_lt1 : 2 * q < 1 := by
    dsimp only [q]
    have : 2 * ((k : ℝ) / (n : ℝ)) = ((2 * k : ℕ) : ℝ) / (n : ℝ) := by push_cast; ring
    rw [this, div_lt_one hn_pos]
    exact_mod_cast h2k_lt
  have hp_eq : p = 1 - q := by
    dsimp only [p, q]
    have hmk : (m : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast (show m + k = n by omega)
    field_simp [hn_pos.ne']; linarith
  let F : ℝ → ℝ := fun x =>
    ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j)
  have htail_eq_F : pbTail (fun _ : Fin n => p) m = F q := by
    rw [pbTail_const]
    dsimp only [F]
    refine Finset.sum_bij (fun l _ => n - l) ?_ ?_ ?_ ?_
    · intro l hl; rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega
    · intro l₁ hl₁ l₂ hl₂ heq
      rw [Finset.mem_Icc] at hl₁ hl₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro l hl
      have hln : l ≤ n := (Finset.mem_Icc.mp hl).2
      have hsub : n - (n - l) = l := by omega
      rw [Nat.choose_symm hln, hp_eq, show 1 - (1 - q) = q by ring, hsub]
      ring
  rw [htail_eq_F]
  let f : ℝ → ℝ := fun t => t ^ k * (1 - t) ^ (n - k - 1)
  let H : ℝ → ℝ := fun u => F (q - u) + F (q + u)
  have hH_deriv : ∀ u : ℝ, HasDerivAt H
      (((n - k : ℕ) : ℝ) * (n.choose k : ℝ) * (f (q - u) - f (q + u))) u := by
    intro u
    have d1 : HasDerivAt (fun x => F (q - x))
        (((n - k : ℕ) : ℝ) * (n.choose k : ℝ) * f (q - u)) u := by
      have ha : HasDerivAt (fun x : ℝ => q - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub q
      have hcomp := (hasDerivAt_binom_lowerTail n k (by omega) (q - u)).comp u ha
      convert hcomp using 1
      · funext x; rfl
      · dsimp only [f]; ring
    have d2 : HasDerivAt (fun x => F (q + x))
        (-(((n - k : ℕ) : ℝ) * (n.choose k : ℝ) * f (q + u))) u := by
      have ha : HasDerivAt (fun x : ℝ => q + x) 1 u := by
        simpa using (hasDerivAt_id u).const_add q
      have hcomp := (hasDerivAt_binom_lowerTail n k (by omega) (q + u)).comp u ha
      convert hcomp using 1
      · funext x; rfl
      · dsimp only [f]; ring
    convert d1.add d2 using 1; ring
  have hH_anti : AntitoneOn H (Set.Icc (0 : ℝ) q) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 q) ?_ ?_ ?_
    · exact fun x _ => (hH_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hH_deriv x).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hH_deriv u).deriv]
      have hle : f (q - u) ≤ f (q + u) := binom_density_asym hk_pos h2k_lt hu.1 hu.2
      have hfac : 0 ≤ ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hfac (sub_nonpos.mpr hle)
  have hHq_le_H0 : H q ≤ H 0 := hH_anti ⟨le_rfl, hq_pos.le⟩ ⟨hq_pos.le, le_rfl⟩ hq_pos.le
  have hH0 : H 0 = 2 * F q := by dsimp only [H]; rw [sub_zero, add_zero]; ring
  have hF0 : F 0 = 1 := by
    dsimp only [F]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, sub_zero, one_pow]
    have h0 : ∑ j ∈ Finset.range k, (n.choose (j + 1) : ℝ) * (0 : ℝ) ^ (j + 1) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp
    linarith
  have hF2q_nn : 0 ≤ F (2 * q) := by
    refine Finset.sum_nonneg fun j _ => ?_
    have : 0 ≤ 1 - 2 * q := by linarith
    positivity
  have hHq : H q = 1 + F (2 * q) := by
    dsimp only [H]
    rw [sub_self, hF0, show q + q = 2 * q by ring]
  linarith

/-- Kaas–Buhrman / Neumann binomial median inequality: for all `1 ≤ m ≤ n`,
`Pr[Bin(n, m / n) ≥ m] ≥ 1 / 2`. -/
private lemma binom_median_ge_half {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (1 / 2 : ℝ) ≤ pbTail (fun _ : Fin n => (m : ℝ) / (n : ℝ)) m := by
  by_cases hmeq : m = n
  · subst hmeq
    have hnpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have h1 : (m : ℝ) / (m : ℝ) = 1 := div_self hnpos.ne'
    rw [pbTail_const, h1]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_pow,
      Nat.sub_self, sub_self, pow_zero, mul_one]
    norm_num
  have hmltn : m < n := lt_of_le_of_ne hmn hmeq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set p : ℝ := (m : ℝ) / (n : ℝ)
  have hp_pos : 0 < p := by positivity
  have hp_lt1 : p < 1 := by
    dsimp only [p]; rw [div_lt_one hn_pos]; exact_mod_cast hmltn
  by_cases hhalf : 2 * m ≤ n
  · -- Case 1: `2 m ≤ n`. Term-by-term pairing `L_j ≥ R_j` for `0 ≤ j < m`.
    set a : ℕ := m
    set b : ℕ := n - m
    have hab : a ≤ b := by omega
    have h1mp : 1 - p = (b : ℝ) / (n : ℝ) := by
      dsimp only [p, b]
      have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hmn
      rw [hcast]; field_simp [hn_pos.ne']
    have hpair : ∀ j : ℕ, j < m →
        (n.choose (m - 1 - j) : ℝ) * p ^ (m - 1 - j) * (1 - p) ^ (n - (m - 1 - j)) ≤
          (n.choose (m + j) : ℝ) * p ^ (m + j) * (1 - p) ^ (n - (m + j)) := by
      intro j
      induction j with
      | zero =>
          intro _
          simp only [Nat.sub_zero, add_zero]
          have hch : m * n.choose m = (n - m + 1) * n.choose (m - 1) := by
            cases m with
            | zero => omega
            | succ m' =>
                have h := Nat.choose_succ_right_eq n m'
                simp only [Nat.add_sub_cancel]
                have : n - (m' + 1) + 1 = n - m' := by omega
                rw [this]; linarith
          have hchr : (m : ℝ) * (n.choose m : ℝ) =
              ((b + 1 : ℕ) : ℝ) * (n.choose (m - 1) : ℝ) := by
            have : b + 1 = n - m + 1 := by omega
            rw [this]; exact_mod_cast hch
          have he1 : m = (m - 1) + 1 := by omega
          have he2 : n - (m - 1) = (n - m) + 1 := by omega
          have hp_pow : p ^ m = p ^ (m - 1) * p := by conv_lhs => rw [he1]; rw [pow_succ]
          have h1p_pow : (1 - p) ^ (n - (m - 1)) = (1 - p) ^ (n - m) * (1 - p) := by
            conv_lhs => rw [he2]; rw [pow_succ]
          rw [hp_pow, h1p_pow, h1mp]
          have hrew :
              (n.choose m : ℝ) * (p ^ (m - 1) * p) * ((b : ℝ) / (n : ℝ)) ^ (n - m) -
              (n.choose (m - 1) : ℝ) * p ^ (m - 1) * (((b : ℝ) / (n : ℝ)) ^ (n - m) *
                ((b : ℝ) / (n : ℝ))) =
              p ^ (m - 1) * ((b : ℝ) / (n : ℝ)) ^ (n - m) / (n : ℝ) *
                ((m : ℝ) * (n.choose m : ℝ) - (b : ℝ) * (n.choose (m - 1) : ℝ)) := by
            have hp_def : p = (m : ℝ) / (n : ℝ) := rfl
            rw [hp_def]; ring
          have hdiff : 0 ≤ (m : ℝ) * (n.choose m : ℝ) - (b : ℝ) * (n.choose (m - 1) : ℝ) := by
            rw [hchr]; push_cast
            have : (0 : ℝ) ≤ (n.choose (m - 1) : ℝ) := by positivity
            nlinarith
          have hfac : 0 ≤ p ^ (m - 1) * ((b : ℝ) / (n : ℝ)) ^ (n - m) / (n : ℝ) := by positivity
          nlinarith
      | succ j ih =>
          intro hjlt
          have hprev := ih (by omega)
          -- Compare ratios `L_{j+1} / L_j` vs `R_{j+1} / R_j` via cross-multiplication
          set t := j + 1
          have hL_rec :
              ((m + t : ℕ) : ℝ) * ((b : ℝ) * ((n.choose (m + t) : ℝ) * p ^ (m + t) *
                (1 - p) ^ (n - (m + t)))) =
              ((n - (m + j) : ℕ) : ℝ) * ((m : ℝ) * ((n.choose (m + j) : ℝ) * p ^ (m + j) *
                (1 - p) ^ (n - (m + j)))) := by
            have hch : (m + j + 1) * n.choose (m + j + 1) =
                (n - (m + j)) * n.choose (m + j) := by
              have := Nat.choose_succ_right_eq n (m + j); linarith
            have hchr : ((m + t : ℕ) : ℝ) * (n.choose (m + t) : ℝ) =
                ((n - (m + j) : ℕ) : ℝ) * (n.choose (m + j) : ℝ) := by
              exact_mod_cast hch
            have he1 : m + t = (m + j) + 1 := by omega
            have he2 : n - (m + j) = (n - (m + t)) + 1 := by omega
            have hp_pow : p ^ (m + t) = p ^ (m + j) * p := by
              conv_lhs => rw [he1]; rw [pow_succ]
            have h1p_pow : (1 - p) ^ (n - (m + j)) = (1 - p) ^ (n - (m + t)) * (1 - p) := by
              conv_lhs => rw [he2]; rw [pow_succ]
            rw [hp_pow, h1p_pow, h1mp]
            have hp_eq : (m : ℝ) * ((b : ℝ) / (n : ℝ)) = (b : ℝ) * p := by
              dsimp only [p]; ring
            calc ((m + t : ℕ) : ℝ) * ((b : ℝ) * ((n.choose (m + t) : ℝ) *
                    (p ^ (m + j) * p) * ((b : ℝ) / (n : ℝ)) ^ (n - (m + t))))
                = (((m + t : ℕ) : ℝ) * (n.choose (m + t) : ℝ)) * ((b : ℝ) * p) *
                    p ^ (m + j) * ((b : ℝ) / (n : ℝ)) ^ (n - (m + t)) := by ring
              _ = (((n - (m + j) : ℕ) : ℝ) * (n.choose (m + j) : ℝ)) *
                    ((m : ℝ) * ((b : ℝ) / (n : ℝ))) * p ^ (m + j) *
                    ((b : ℝ) / (n : ℝ)) ^ (n - (m + t)) := by rw [hchr, hp_eq]
              _ = ((n - (m + j) : ℕ) : ℝ) * ((m : ℝ) * ((n.choose (m + j) : ℝ) *
                    p ^ (m + j) * (((b : ℝ) / (n : ℝ)) ^ (n - (m + t)) *
                    ((b : ℝ) / (n : ℝ))))) := by ring
          have hR_rec :
              ((n - (m - 1 - t) : ℕ) : ℝ) * ((m : ℝ) * ((n.choose (m - 1 - t) : ℝ) *
                p ^ (m - 1 - t) * (1 - p) ^ (n - (m - 1 - t)))) =
              ((m - 1 - j : ℕ) : ℝ) * ((b : ℝ) * ((n.choose (m - 1 - j) : ℝ) *
                p ^ (m - 1 - j) * (1 - p) ^ (n - (m - 1 - j)))) := by
            have hch : (m - 1 - j) * n.choose (m - 1 - j) =
                (n - (m - 1 - t)) * n.choose (m - 1 - t) := by
              have h := Nat.choose_succ_right_eq n (m - 1 - t)
              have hs1 : m - 1 - t + 1 = m - 1 - j := by omega
              rw [hs1] at h; linarith
            have hchr : ((m - 1 - j : ℕ) : ℝ) * (n.choose (m - 1 - j) : ℝ) =
                ((n - (m - 1 - t) : ℕ) : ℝ) * (n.choose (m - 1 - t) : ℝ) := by
              exact_mod_cast hch
            have he1 : m - 1 - j = (m - 1 - t) + 1 := by omega
            have he2 : n - (m - 1 - t) = (n - (m - 1 - j)) + 1 := by omega
            have hp_pow : p ^ (m - 1 - j) = p ^ (m - 1 - t) * p := by
              conv_lhs => rw [he1]; rw [pow_succ]
            have h1p_pow : (1 - p) ^ (n - (m - 1 - t)) = (1 - p) ^ (n - (m - 1 - j)) * (1 - p) := by
              conv_lhs => rw [he2]; rw [pow_succ]
            rw [hp_pow, h1p_pow, h1mp]
            have hp_eq : (m : ℝ) * ((b : ℝ) / (n : ℝ)) = (b : ℝ) * p := by
              dsimp only [p]; ring
            calc ((n - (m - 1 - t) : ℕ) : ℝ) * ((m : ℝ) * ((n.choose (m - 1 - t) : ℝ) *
                    p ^ (m - 1 - t) * (((b : ℝ) / (n : ℝ)) ^ (n - (m - 1 - j)) *
                    ((b : ℝ) / (n : ℝ)))))
                = (((n - (m - 1 - t) : ℕ) : ℝ) * (n.choose (m - 1 - t) : ℝ)) *
                    ((m : ℝ) * ((b : ℝ) / (n : ℝ))) * p ^ (m - 1 - t) *
                    ((b : ℝ) / (n : ℝ)) ^ (n - (m - 1 - j)) := by ring
              _ = (((m - 1 - j : ℕ) : ℝ) * (n.choose (m - 1 - j) : ℝ)) * ((b : ℝ) * p) *
                    p ^ (m - 1 - t) * ((b : ℝ) / (n : ℝ)) ^ (n - (m - 1 - j)) := by
                  rw [← hchr, hp_eq]
              _ = ((m - 1 - j : ℕ) : ℝ) * ((b : ℝ) * ((n.choose (m - 1 - j) : ℝ) *
                    (p ^ (m - 1 - t) * p) * ((b : ℝ) / (n : ℝ)) ^ (n - (m - 1 - j)))) := by ring
          -- Key algebraic inequality: `a^2 (b - t + 1)(b + t + 1) ≥ b^2 (a - t)(a + t)`
          have hkey : ((m - 1 - j : ℕ) : ℝ) * ((b : ℝ) ^ 2) * ((m + t : ℕ) : ℝ) ≤
              ((n - (m + j) : ℕ) : ℝ) * ((m : ℝ) ^ 2) * ((n - (m - 1 - t) : ℕ) : ℝ) := by
            have h1 : ((m - 1 - j : ℕ) : ℝ) = (a : ℝ) - (t : ℝ) := by
              have : (m - 1 - j) + t = a := by omega
              have hr : ((m - 1 - j : ℕ) : ℝ) + (t : ℝ) = (a : ℝ) := by exact_mod_cast this
              linarith
            have h2 : ((m + t : ℕ) : ℝ) = (a : ℝ) + (t : ℝ) := by
              exact_mod_cast (show m + t = a + t by omega)
            have h3 : ((n - (m + j) : ℕ) : ℝ) = (b : ℝ) + 1 - (t : ℝ) := by
              have : (n - (m + j)) + t = b + 1 := by omega
              have hr : ((n - (m + j) : ℕ) : ℝ) + (t : ℝ) = (b : ℝ) + 1 := by exact_mod_cast this
              linarith
            have h4 : ((n - (m - 1 - t) : ℕ) : ℝ) = (b : ℝ) + 1 + (t : ℝ) := by
              have : n - (m - 1 - t) = b + 1 + t := by omega
              exact_mod_cast this
            rw [h1, h2, h3, h4]
            have hab_r : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
            have hdiff : ((b : ℝ) + 1 - (t : ℝ)) * (a : ℝ) ^ 2 * ((b : ℝ) + 1 + (t : ℝ)) -
                ((a : ℝ) - (t : ℝ)) * (b : ℝ) ^ 2 * ((a : ℝ) + (t : ℝ)) =
                (a : ℝ) ^ 2 * (2 * (b : ℝ) + 1) + ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) * (t : ℝ) ^ 2 := by
              ring
            have hnn1 : 0 ≤ (a : ℝ) ^ 2 * (2 * (b : ℝ) + 1) := by positivity
            have hnn2 : 0 ≤ ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) * (t : ℝ) ^ 2 := by
              have : (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := by nlinarith
              nlinarith [sq_nonneg (t : ℝ)]
            linarith
          have hpos_den : 0 < ((m + t : ℕ) : ℝ) * (b : ℝ) * ((n - (m - 1 - t) : ℕ) : ℝ) *
              (m : ℝ) := by
            have hbpos : 0 < b := by omega
            have h1 : 0 < m + t := by omega
            have h2 : 0 < n - (m - 1 - t) := by omega
            positivity
          have hL_nn : 0 ≤ (n.choose (m + j) : ℝ) * p ^ (m + j) * (1 - p) ^ (n - (m + j)) := by
            have : 0 ≤ 1 - p := by linarith
            positivity
          have hR_nn : 0 ≤ (n.choose (m - 1 - j) : ℝ) * p ^ (m - 1 - j) *
              (1 - p) ^ (n - (m - 1 - j)) := by
            have : 0 ≤ 1 - p := by linarith
            positivity
          -- Multiply `hL_rec`, `hR_rec` to conclude `R_t ≤ L_t`
          have hmul_ineq :
              (((m + t : ℕ) : ℝ) * (b : ℝ) * ((n - (m - 1 - t) : ℕ) : ℝ) * (m : ℝ)) *
                ((n.choose (m - 1 - t) : ℝ) * p ^ (m - 1 - t) * (1 - p) ^ (n - (m - 1 - t))) ≤
              (((m + t : ℕ) : ℝ) * (b : ℝ) * ((n - (m - 1 - t) : ℕ) : ℝ) * (m : ℝ)) *
                ((n.choose (m + t) : ℝ) * p ^ (m + t) * (1 - p) ^ (n - (m + t))) := by
            have hL' :
                (((m + t : ℕ) : ℝ) * (b : ℝ) * ((n - (m - 1 - t) : ℕ) : ℝ) * (m : ℝ)) *
                  ((n.choose (m + t) : ℝ) * p ^ (m + t) * (1 - p) ^ (n - (m + t))) =
                (((n - (m + j) : ℕ) : ℝ) * (m : ℝ) ^ 2 * ((n - (m - 1 - t) : ℕ) : ℝ)) *
                  ((n.choose (m + j) : ℝ) * p ^ (m + j) * (1 - p) ^ (n - (m + j))) := by
              calc _ = ((n - (m - 1 - t) : ℕ) : ℝ) * (m : ℝ) *
                      (((m + t : ℕ) : ℝ) * ((b : ℝ) * ((n.choose (m + t) : ℝ) * p ^ (m + t) *
                        (1 - p) ^ (n - (m + t))))) := by ring
                _ = ((n - (m - 1 - t) : ℕ) : ℝ) * (m : ℝ) *
                      (((n - (m + j) : ℕ) : ℝ) * ((m : ℝ) * ((n.choose (m + j) : ℝ) *
                        p ^ (m + j) * (1 - p) ^ (n - (m + j))))) := by rw [hL_rec]
                _ = _ := by ring
            have hR' :
                (((m + t : ℕ) : ℝ) * (b : ℝ) * ((n - (m - 1 - t) : ℕ) : ℝ) * (m : ℝ)) *
                  ((n.choose (m - 1 - t) : ℝ) * p ^ (m - 1 - t) *
                    (1 - p) ^ (n - (m - 1 - t))) =
                (((m - 1 - j : ℕ) : ℝ) * (b : ℝ) ^ 2 * ((m + t : ℕ) : ℝ)) *
                  ((n.choose (m - 1 - j) : ℝ) * p ^ (m - 1 - j) *
                    (1 - p) ^ (n - (m - 1 - j))) := by
              calc _ = ((m + t : ℕ) : ℝ) * (b : ℝ) *
                      (((n - (m - 1 - t) : ℕ) : ℝ) * ((m : ℝ) * ((n.choose (m - 1 - t) : ℝ) *
                        p ^ (m - 1 - t) * (1 - p) ^ (n - (m - 1 - t))))) := by ring
                _ = ((m + t : ℕ) : ℝ) * (b : ℝ) *
                      (((m - 1 - j : ℕ) : ℝ) * ((b : ℝ) * ((n.choose (m - 1 - j) : ℝ) *
                        p ^ (m - 1 - j) * (1 - p) ^ (n - (m - 1 - j))))) := by rw [hR_rec]
                _ = _ := by ring
            rw [hL', hR']
            exact mul_le_mul hkey hprev hR_nn (by positivity)
          exact le_of_mul_le_mul_left hmul_ineq hpos_den
    -- Sum `hpair` over `j ∈ range m` and combine with total sum `= 1`
    have hlow_le_high :
        (∑ k ∈ Finset.range m, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) ≤
          pbTail (fun _ : Fin n => p) m := by
      rw [pbTail_const]
      have hL :
          ∑ k ∈ Finset.range m, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) =
            ∑ j ∈ Finset.range m,
              (n.choose (m - 1 - j) : ℝ) * p ^ (m - 1 - j) * (1 - p) ^ (n - (m - 1 - j)) := by
        refine Finset.sum_bij (fun k _ => m - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_range] at hk₁ hk₂; omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [show m - 1 - (m - 1 - k) = k by omega]
      have hR :
          ∑ j ∈ Finset.range m,
            (n.choose (m + j) : ℝ) * p ^ (m + j) * (1 - p) ^ (n - (m + j)) ≤
          ∑ k ∈ Finset.Icc m n, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
        have hsum_img :
            ∑ j ∈ Finset.range m,
              (n.choose (m + j) : ℝ) * p ^ (m + j) * (1 - p) ^ (n - (m + j)) =
            ∑ k ∈ Finset.Icc m (2 * m - 1),
              (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
          refine Finset.sum_bij (fun j _ => m + j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
          · intro j₁ _ j₂ _ heq; omega
          · intro k hk; rw [Finset.mem_Icc] at hk
            exact ⟨k - m, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j _; rfl
        rw [hsum_img]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · have : 0 ≤ 1 - p := by linarith
          positivity
      rw [hL]
      exact (Finset.sum_le_sum fun j hj => hpair j (Finset.mem_range.mp hj)).trans hR
    have htot :
        (∑ k ∈ Finset.range m, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) +
          pbTail (fun _ : Fin n => p) m = 1 := by
      have h0 := pbTail_zero (fun _ : Fin n => p)
      rw [pbTail_const] at h0 ⊢
      have hunion : Finset.Icc 0 n = Finset.range m ∪ Finset.Icc m n := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_range]; omega
      have hdisj : Disjoint (Finset.range m) (Finset.Icc m n) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Icc] at hk2; omega
      rw [hunion, Finset.sum_union hdisj] at h0
      exact h0
    linarith
  · exact binom_median_ge_half_gt hmltn (by omega)

/-- **Hoeffding Poisson-Binomial Median Theorem**: for any `r : Fin n → [0, 1]` whose sum equals
an integer `m`, `pbTail r m ≥ 1 / 2`. -/
private lemma pbTail_ge_half_of_sum_eq :
    ∀ (n m : ℕ) (r : Fin n → ℝ),
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) → (∑ i : Fin n, r i) = (m : ℝ) →
      (1 / 2 : ℝ) ≤ pbTail r m := by
  intro n
  induction n with
  | zero =>
      intro m r _ hsum
      have hm0 : m = 0 := by
        have : (m : ℝ) = 0 := by simpa using hsum.symm
        exact_mod_cast this
      subst hm0
      rw [pbTail_zero]; norm_num
  | succ n ih =>
      classical
      intro m r hr hsum
      cases m with
      | zero => rw [pbTail_zero]; norm_num
      | succ m' =>
          set m := m' + 1
          have hm_le : m ≤ n + 1 := by
            have hle : (∑ i : Fin (n + 1), r i) ≤ ∑ _i : Fin (n + 1), (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => (hr i).2
            rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one] at hle
            exact_mod_cast hle
          -- Compact constraint set `K = {q ∈ [0, 1]^(n+1) : ∑ q = m}`
          let K : Set (Fin (n + 1) → ℝ) :=
            {q | (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) ∧ (∑ i : Fin (n + 1), q i) = (m : ℝ)}
          have hK_compact : IsCompact K := by
            have hcube : IsCompact (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) :=
              isCompact_univ_pi fun _ => isCompact_Icc
            have hclosed : IsClosed {q : Fin (n + 1) → ℝ | (∑ i, q i) = (m : ℝ)} :=
              isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
            have hK_eq : K = (Set.pi Set.univ fun _ : Fin (n + 1) => Set.Icc (0 : ℝ) 1) ∩
                {q : Fin (n + 1) → ℝ | (∑ i, q i) = (m : ℝ)} := by
              ext q
              simp only [K, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
                Set.mem_ofPred_eq]
            rw [hK_eq]
            exact hcube.inter_right hclosed
          have hK_ne : K.Nonempty := ⟨r, hr, hsum⟩
          have hcont : Continuous (fun q : Fin (n + 1) → ℝ => pbTail q m) := by
            dsimp only [pbTail]
            exact continuous_finsetSum _ fun S _ =>
              (continuous_finsetProd _ fun i _ => continuous_apply i).mul
                (continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_apply i))
          obtain ⟨q₀, hq₀K, hq₀min⟩ := hK_compact.exists_isMinOn hK_ne hcont.continuousOn
          -- Among global minimizers of `pbTail · m` on `K`, pick one maximizing `{0, 1}`-count
          let bdryCount : (Fin (n + 1) → ℝ) → ℕ := fun q =>
            #(Finset.univ.filter fun i : Fin (n + 1) => q i = 0 ∨ q i = 1)
          have hbdry_le : ∀ q, bdryCount q ≤ n + 1 := fun q => by
            dsimp only [bdryCount]
            calc #_ ≤ #(Finset.univ : Finset (Fin (n + 1))) := Finset.card_filter_le _ _
              _ = n + 1 := by simp
          let counts : Finset ℕ :=
            (Finset.range (n + 2)).filter fun c =>
              ∃ q ∈ K, pbTail q m = pbTail q₀ m ∧ bdryCount q = c
          have hcounts_ne : counts.Nonempty :=
            ⟨bdryCount q₀, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by have := hbdry_le q₀; omega), q₀, hq₀K, rfl, rfl⟩⟩
          set cmax := counts.max' hcounts_ne
          have hcmax_mem : cmax ∈ counts := Finset.max'_mem counts hcounts_ne
          obtain ⟨q, hqK, hq_eq, hq_cnt⟩ := (Finset.mem_filter.mp hcmax_mem).2
          have hq_min : IsMinOn (fun x => pbTail x m) K q := fun x hx => by
            change pbTail q m ≤ pbTail x m
            rw [hq_eq]
            exact hq₀min hx
          have hle_r : pbTail q m ≤ pbTail r m := hq_min ⟨hr, hsum⟩
          suffices hq_half : (1 / 2 : ℝ) ≤ pbTail q m from hq_half.trans hle_r
          -- Case split: either some coordinate of `q` is in `{0, 1}`, or all are strictly in `(0,
          -- 1)`
          by_cases hbdry : ∃ i₀ : Fin (n + 1), q i₀ = 0 ∨ q i₀ = 1
          · rcases hbdry with ⟨i₀, hi0 | hi1⟩
            · -- `q i₀ = 0`: drop coordinate `i₀`
              rw [pbTail_split_one q i₀ m, hi0, sub_zero, one_mul, zero_mul, add_zero]
              have hsum' : (∑ j : Fin n, (q ∘ i₀.succAbove) j) = (m : ℝ) := by
                have hsplit := Fin.sum_univ_succAbove q i₀
                rw [hi0, zero_add] at hsplit
                exact hsplit.symm.trans hqK.2
              exact ih m (q ∘ i₀.succAbove) (fun j => hqK.1 _) hsum'
            · -- `q i₀ = 1`: drop coordinate `i₀` and reduce `m` to `m - 1`
              rw [pbTail_split_one q i₀ m, hi1, sub_self, zero_mul, one_mul, zero_add]
              have hsum' : (∑ j : Fin n, (q ∘ i₀.succAbove) j) = ((m - 1 : ℕ) : ℝ) := by
                have hsplit := Fin.sum_univ_succAbove q i₀
                rw [hi1] at hsplit
                have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
                  exact_mod_cast (show (m - 1) + 1 = m by omega)
                simp only [Function.comp_apply]
                linarith [hqK.2]
              exact ih (m - 1) (q ∘ i₀.succAbove) (fun j => hqK.1 _) hsum'
          · -- All coordinates of `q` lie in `(0, 1)`: show they must all be equal!
            push Not at hbdry
            have hall_eq : ∀ i j : Fin (n + 1), q i = q j := by
              intro i j
              by_contra hne_val
              have hij : i ≠ j := fun h => hne_val (congrArg q h)
              obtain ⟨A, B, C, hupd⟩ := pbTail_update_two q hij m
              set s := q i + q j
              set D := A - 2 * B + C
              have hqi_upd : Function.update (Function.update q i (q i)) j (q j) = q := by
                funext k
                by_cases hkj : k = j
                · subst hkj; simp
                · by_cases hki : k = i
                  · subst hki; simp [hij]
                  · simp [hkj]
              have hq_val : pbTail q m = (1 - s) * A + s * B + (q i * q j) * D := by
                simpa [hqi_upd] using hupd (q i) (q j)
              by_cases hD : 0 ≤ D
              · -- Move `(q i, q j)` to boundary `(a, s - a)` with `a = max 0 (s - 1)`
                set a := max 0 (s - 1)
                set b := s - a
                set q' := Function.update (Function.update q i a) j b
                have ha0 : 0 ≤ a := le_max_left _ _
                have ha1 : a ≤ 1 := max_le zero_le_one (by linarith [(hqK.1 i).2, (hqK.1 j).2])
                have hb0 : 0 ≤ b := by
                  dsimp only [b, a]
                  have : max 0 (s - 1) ≤ s := max_le (by linarith [(hqK.1 i).1, (hqK.1 j).1])
                    (by linarith)
                  linarith
                have hb1 : b ≤ 1 := by
                  dsimp only [b, a]
                  have : s - 1 ≤ max 0 (s - 1) := le_max_right _ _
                  linarith
                have hq'K : q' ∈ K := by
                  refine ⟨fun k => ?_, ?_⟩
                  · by_cases hkj : k = j
                    · subst hkj; simp [q', hb0, hb1]
                    · by_cases hki : k = i
                      · subst hki; simp [q', hij, ha0, ha1]
                      · simp only [q', Function.update_of_ne hkj, Function.update_of_ne hki]
                        exact hqK.1 k
                  · have hsum_diff :
                        (∑ k : Fin (n + 1), q' k) - (∑ k : Fin (n + 1), q k) = 0 := by
                      rw [← Finset.sum_sub_distrib]
                      have hsupp : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
                          k ∉ ({i, j} : Finset (Fin (n + 1))) → q' k - q k = 0 := by
                        intro k _ hk
                        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                        simp [q', hk.1, hk.2]
                      rw [← Finset.sum_subset (Finset.subset_univ {i, j}) hsupp,
                        Finset.sum_pair hij]
                      simp only [q', Function.update_self, Function.update_of_ne hij]
                      dsimp only [b, s]; ring
                    linarith [hqK.2]
                have hprod_le : a * b ≤ q i * q j := by
                  have hqi0 : 0 < q i := lt_of_le_of_ne (hqK.1 i).1 (Ne.symm (hbdry i).1)
                  have hqj0 : 0 < q j := lt_of_le_of_ne (hqK.1 j).1 (Ne.symm (hbdry j).1)
                  have hqi1 : q i < 1 := lt_of_le_of_ne (hqK.1 i).2 (hbdry i).2
                  have hqj1 : q j < 1 := lt_of_le_of_ne (hqK.1 j).2 (hbdry j).2
                  rcases le_total 0 (s - 1) with hs1 | hs1
                  · have haeq : a = s - 1 := max_eq_right hs1
                    have hbeq : b = 1 := by dsimp only [b]; linarith
                    rw [haeq, hbeq, mul_one]
                    have : (1 - q i) * (1 - q j) > 0 := by nlinarith
                    dsimp only [s]; nlinarith
                  · have haeq : a = 0 := max_eq_left hs1
                    rw [haeq, zero_mul]
                    nlinarith
                have hpb_le : pbTail q' m ≤ pbTail q m := by
                  have hq'v := hupd a b
                  have hab_s : a + b = s := by dsimp only [b]; ring
                  rw [hab_s] at hq'v
                  dsimp only [q']
                  rw [hq'v, hq_val]
                  nlinarith
                have hpb_eq : pbTail q' m = pbTail q₀ m :=
                  le_antisymm (hpb_le.trans hq_eq.le) (hq₀min hq'K)
                -- `q'` has strictly more `{0, 1}` coordinates than `q` (`bdryCount q = 0 <
                -- bdryCount q'`)
                have hq_cnt0 : bdryCount q = 0 := by
                  dsimp only [bdryCount]
                  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro k _; rintro (h0 | h1)
                  · exact (hbdry k).1 h0
                  · exact (hbdry k).2 h1
                have hq'_cnt_pos : 0 < bdryCount q' := by
                  dsimp only [bdryCount]
                  rw [Finset.card_pos]
                  rcases le_total 0 (s - 1) with hs1 | hs1
                  · refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩⟩
                    have haeq : a = s - 1 := max_eq_right hs1
                    simp only [q', Function.update_self]
                    dsimp only [b]; linarith
                  · refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩⟩
                    have haeq : a = 0 := max_eq_left hs1
                    simp [q', hij, haeq]
                have hmem_c : bdryCount q' ∈ counts :=
                  Finset.mem_filter.mpr
                    ⟨Finset.mem_range.mpr (by have := hbdry_le q'; omega), q', hq'K, hpb_eq, rfl⟩
                have hle_max : bdryCount q' ≤ cmax := Finset.le_max' counts _ hmem_c
                omega
              · -- `D < 0`: averaging `(q i, q j)` to `(s/2, s/2)` strictly decreases `pbTail`!
                push Not at hD
                set mid := s / 2
                set q' := Function.update (Function.update q i mid) j mid
                have hmid0 : 0 ≤ mid := by
                  dsimp only [mid, s]; linarith [(hqK.1 i).1, (hqK.1 j).1]
                have hmid1 : mid ≤ 1 := by
                  dsimp only [mid, s]; linarith [(hqK.1 i).2, (hqK.1 j).2]
                have hq'K : q' ∈ K := by
                  refine ⟨fun k => ?_, ?_⟩
                  · by_cases hkj : k = j
                    · subst hkj; simp [q', hmid0, hmid1]
                    · by_cases hki : k = i
                      · subst hki; simp [q', hij, hmid0, hmid1]
                      · simp only [q', Function.update_of_ne hkj, Function.update_of_ne hki]
                        exact hqK.1 k
                  · have hsum_diff :
                        (∑ k : Fin (n + 1), q' k) - (∑ k : Fin (n + 1), q k) = 0 := by
                      rw [← Finset.sum_sub_distrib]
                      have hsupp : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
                          k ∉ ({i, j} : Finset (Fin (n + 1))) → q' k - q k = 0 := by
                        intro k _ hk
                        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
                        simp [q', hk.1, hk.2]
                      rw [← Finset.sum_subset (Finset.subset_univ {i, j}) hsupp,
                        Finset.sum_pair hij]
                      simp only [q', Function.update_self, Function.update_of_ne hij]
                      dsimp only [mid, s]; ring
                    linarith [hqK.2]
                have hprod_lt : q i * q j < mid * mid := by
                  have hsq : 0 < (q i - q j) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne_val)
                  have hrew : mid * mid - q i * q j = (q i - q j) ^ 2 / 4 := by
                    dsimp only [mid, s]; ring
                  linarith
                have hpb_lt : pbTail q' m < pbTail q m := by
                  have hq'v := hupd mid mid
                  have h2mid : mid + mid = s := by dsimp only [mid]; ring
                  rw [h2mid] at hq'v
                  dsimp only [q']
                  rw [hq'v, hq_val]
                  nlinarith
                exact not_lt_of_ge (hq_min hq'K) hpb_lt
            -- All coordinates equal `m / (n + 1)`: invoke pure binomial median!
            have hq_const : q = fun _ : Fin (n + 1) => (m : ℝ) / ((n + 1 : ℕ) : ℝ) := by
              funext i
              have hsum_eq : ∑ j : Fin (n + 1), q j = ((n + 1 : ℕ) : ℝ) * q i := by
                have : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), q j = q i :=
                  fun j _ => hall_eq j i
                rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul]
              have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
              rw [eq_div_iff hpos.ne', mul_comm]
              linarith [hqK.2]
            rw [hq_const]
            exact binom_median_ge_half (show 1 ≤ m by omega) hm_le

/-- **Hypergeometric Median Theorem (Neumann 1970 / Kaas–Buhrman 1980, `main.tex:1087`)**:
for any valid parameters `K ≤ N`, `n ≤ N` (`0 < N`), the hypergeometric law `H(N, K, n)` places
probability at least `1 / 2` on `{k | ⌊n K / N⌋ ≤ k}`. -/
theorem hypergeometric_median_ge_half {N K n : ℕ} (hK : K ≤ N) (hn : n ≤ N) (hN : 0 < N) :
    (1 / 2 : ℝ) ≤
      (hypergeometricMeasure N K n).real {k : ℕ | Nat.floor ((n * K : ℝ) / (N : ℝ)) ≤ k} := by
  let _ := isProbabilityMeasure_hypergeometricMeasure hK hn
  set μ : ℝ := (n * K : ℝ) / (N : ℝ)
  set m : ℕ := Nat.floor μ
  obtain ⟨r, hr_bounds, hpgf, hsum⟩ := hypergeometric_poissonBinomial_repr hK hn
  have hr_sum : ∑ i : Fin n, r i = μ := hsum hN
  -- Express the measure of `{k | m ≤ k}` as `pbTail r m`
  have hmeas_eq : (hypergeometricMeasure N K n).real {k : ℕ | m ≤ k} = pbTail r m := by
    classical
    rw [pbTail_eq_sum_pbWeight]
    have hset : {k : ℕ | m ≤ k} ∩ ((Finset.range (n + 1) : Finset ℕ) : Set ℕ) =
        ((Finset.Icc m n : Finset ℕ) : Set ℕ) := by
      ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range,
        Finset.mem_Icc]; omega
    have hae : (hypergeometricMeasure N K n).real {k : ℕ | m ≤ k} =
        (hypergeometricMeasure N K n).real ((Finset.Icc m n : Finset ℕ) : Set ℕ) := by
      rw [← hset]
      apply measureReal_congr
      have hsupp : ∀ᵐ k ∂hypergeometricMeasure N K n, k ∈ Finset.range (n + 1) := by
        rw [ae_iff_of_countable]
        intro k hk
        rw [hypergeometricMeasure_singleton hK] at hk
        have := (hypergeometricWeight_ne_zero_iff N K n k).mp hk
        exact Finset.mem_range.mpr (by omega)
      filter_upwards [hsupp] with k hk
      exact ⟨fun h => ⟨h, hk⟩, fun h => h.1⟩
    rw [hae, ← sum_measureReal_singleton]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    simp only [hypergeometricMeasure_real_singleton hK, hkn, ↓reduceIte]
    exact (pbWeight_eq_hypergeometric_mass hpgf hkn).symm
  rw [hmeas_eq]
  cases hm : m with
  | zero => rw [pbTail_zero]; norm_num
  | succ m' =>
      set m₁ := m' + 1
      have hm_le_μ : (m₁ : ℝ) ≤ μ := by
        rw [← hm]; exact Nat.floor_le (by positivity)
      have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by positivity
      have hμ_pos : 0 < μ := lt_of_lt_of_le hm1_pos hm_le_μ
      -- Scale `r` down monotonically by `m₁ / μ ∈ (0, 1]` so its sum equals `m₁`
      let r' : Fin n → ℝ := fun i => ((m₁ : ℝ) / μ) * r i
      have hratio_nn : 0 ≤ (m₁ : ℝ) / μ := by positivity
      have hratio_le1 : (m₁ : ℝ) / μ ≤ 1 := (div_le_one hμ_pos).mpr hm_le_μ
      have hr'_bounds : ∀ i, 0 ≤ r' i ∧ r' i ≤ 1 := fun i => by
        have ⟨h0, h1⟩ := hr_bounds i
        exact ⟨mul_nonneg hratio_nn h0, by nlinarith⟩
      have hr'_le : ∀ i, r' i ≤ r i := fun i => by
        dsimp only [r']
        have h0 := (hr_bounds i).1
        nlinarith
      have hr'_sum : ∑ i : Fin n, r' i = (m₁ : ℝ) := by
        dsimp only [r']
        rw [← Finset.mul_sum, hr_sum]
        field_simp [hμ_pos.ne']
      exact (pbTail_ge_half_of_sum_eq n m₁ r' hr'_bounds hr'_sum).trans
        (pbTail_mono_coord m₁ hr'_bounds hr_bounds hr'_le)

end HypergeometricMedian


/-! ### 2. Direct `Finset.powersetCard` Median Corollary -/

section PowersetCardMedian

variable {α : Type*} [DecidableEq α]

/-- Direct finite-set counting form of the hypergeometric median theorem (`main.tex:1087`): for
a population `U` of size `N > 0`, marked subset `A ⊆ U`, and sample size `n ≤ N`, at least half
of all `n`-subsets of `U` intersect `A` in at least `⌊n * #A / #U⌋` elements. -/
theorem powersetCard_inter_median_ge_half (U A : Finset α) {n : ℕ}
    (hAU : A ⊆ U) (hn : n ≤ #U) (hU : 0 < #U) :
    (1 / 2 : ℝ) ≤
      (#((U.powersetCard n).filter fun S =>
          Nat.floor (((n : ℝ) * (#A : ℝ)) / (#U : ℝ)) ≤ #(S ∩ A)) : ℝ) /
        ((#U).choose n : ℝ) := by
  classical
  have hK : #A ≤ #U := Finset.card_le_card hAU
  let _ : MeasurableSpace (Finset α) := ⊤
  have _ : MeasurableSingletonClass (Finset α) := ⟨fun _ => trivial⟩
  have hmap := Finset.map_card_inter_uniformOn_powersetCard U A n
  have hinter : U ∩ A = A := Finset.inter_eq_right.mpr hAU
  rw [hinter] at hmap
  set m := Nat.floor (((n : ℝ) * (#A : ℝ)) / (#U : ℝ))
  have hmeas_eq :
      (hypergeometricMeasure #U #A n).real {k : ℕ | m ≤ k} =
        (#((U.powersetCard n).filter fun S => m ≤ #(S ∩ A)) : ℝ) /
          ((#U).choose n : ℝ) := by
    rw [← hmap, measureReal_def,
      Measure.map_apply_of_aemeasurable (Finset.aemeasurable_uniformOn_finset _ _)
        MeasurableSet.of_discrete]
    have hpre : ((U.powersetCard n : Set (Finset α)) ∩
        (fun u => #(u ∩ A)) ⁻¹' {k : ℕ | m ≤ k}) =
        (((U.powersetCard n).filter fun S => m ≤ #(S ∩ A)) : Set (Finset α)) := by
      ext S; simp
    rw [← uniformOn_inter_self (U.powersetCard n).finite_toSet, hpre,
      uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
      Finset.card_powersetCard, ENNReal.toReal_div]
    norm_cast
  rw [← hmeas_eq]
  exact hypergeometric_median_ge_half hK hn hU

end PowersetCardMedian

end Papers.arxiv_2403_18777
