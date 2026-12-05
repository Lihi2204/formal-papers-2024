module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Michel, Alex Scott, "Lower bounds for
   graph reconstruction with maximal independent set queries", arXiv:2404.03472,
   https://arxiv.org/abs/2404.03472v1, DOI: https://doi.org/10.1016/j.tcs.2025.115121. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03472.YaoPrinciple

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Randomized Non-Adaptive Upper Bound for MIS Graph Reconstruction

This module formalizes the randomized non-adaptive graph-reconstruction upper bound of
Konrad, O'Sullivan, and Traistaru cited in Lukas Michel and Alex Scott, *Lower bounds for graph
reconstruction with maximal independent set queries* (`arXiv:2404.03472v1`,
`main.tex`):

- For every finite vertex type `V` with `2 ≤ Fintype.card V` and every degree bound `1 ≤ Δ`,
  sampling `t = ⌈81 Δ^2 log n⌉` independent Bernoulli vertex subsets with inclusion probability
  `p = 1 / (2Δ + 1)` yields a randomized non-adaptive strategy using at most `O(Δ^2 log n)`
  queries that reconstructs every graph of maximum degree at most `Δ` against every MIS oracle
  with probability at least `1 - 1 / n`.
- Concrete non-vacuity checks on `Fin 4` and `Fin 6` with `Δ = 1, 2`.

## Main declarations

- `randNonAdaptive_upper_bound`: $O(\Delta^2 \log n)$ randomized non-adaptive upper bound
  achieving success probability at least $1 - 1 / n$ for $2 \le n$ and $1 \le \Delta$.
- `randNonAdaptive_upper_bound_fin_four`: joint non-vacuity instantiation on `Fin 4` with
  `Δ = 1`.
- `randNonAdaptive_upper_bound_fin_six`: joint non-vacuity instantiation on `Fin 6` with
  `Δ = 2`.

## Source correspondence

From `main.tex` (`arXiv:2404.03472v1`):

- Section 1 (`\label{thm:randnonadupperbound}`, L186–190): randomized non-adaptive
  $O(\Delta^2 \log n)$ upper bound (`randNonAdaptive_upper_bound`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2404_03472

open SimpleGraph

section RandomizedUpper

private noncomputable def bernWeight (p : ℝ) (b : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (if b then p else 1 - p)

private lemma sum_bernWeight (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ b : Bool, bernWeight p b = 1 := by
  rw [Fintype.sum_bool]
  simp only [bernWeight, ↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
  simp

private noncomputable def prodBoolMatPMF (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin t → V → Bool) :=
  PMF.ofFintype (fun f : Fin t → V → Bool ↦ ∏ i : Fin t, ∏ v : V, bernWeight p (f i v)) (by
    rw [← Fintype.prod_sum (fun (_ : Fin t) (r : V → Bool) ↦ ∏ v : V, bernWeight p (r v))]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [← Fintype.prod_sum (fun (_ : V) (b : Bool) ↦ bernWeight p b)]
    refine Finset.prod_eq_one fun _ _ ↦ sum_bernWeight p hp0 hp1)

private noncomputable def randNonAdQueries (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ)
    (f : Fin t → V → Bool) : Finset (Finset V) :=
  Finset.univ.image fun i : Fin t ↦ Finset.univ.filter fun v : V ↦ f i v = true

private noncomputable def randNonAdStrategy (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ)
    (f : Fin t → V → Bool) : MisNonAdaptiveStrategy V where
  queries := randNonAdQueries V t f
  reconstruct ans := SimpleGraph.fromRel fun u v ↦
    u ≠ v ∧ ∀ Q ∈ randNonAdQueries V t f, ¬ (u ∈ ans Q ∧ v ∈ ans Q)

private lemma card_queries_randNonAdStrategy_le (V : Type*) [Fintype V] [DecidableEq V] (t : ℕ)
    (f : Fin t → V → Bool) : (randNonAdStrategy V t f).queries.card ≤ t := by
  dsimp only [randNonAdStrategy, randNonAdQueries]
  exact Finset.card_image_le.trans_eq (by simp)

private lemma mem_isMaximalIndepOn_of_disjoint_adj {V : Type*} {G : SimpleGraph V}
    {Q I : Set V} {u : V} (hmax : IsMaximalIndepOn G Q I) (huQ : u ∈ Q)
    (hno : ∀ w ∈ Q, ¬ G.Adj u w) : u ∈ I := by
  rw [isMaximalIndepOn_def] at hmax
  by_contra huI
  obtain ⟨w, hwI, hwu⟩ := hmax.2.2 u huQ huI
  exact hno w (hmax.1 hwI) hwu.symm

private lemma eval_randNonAdStrategy_eq_of_witness {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {f : Fin t → V → Bool} {G : SimpleGraph V} {oracle : Finset V → Finset V}
    (horacle : IsMisOracle G oracle)
    (hwit : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      ∃ i : Fin t, f i u = true ∧ f i v = true ∧
        ∀ w : V, G.Adj u w ∨ G.Adj v w → f i w = false) :
    (randNonAdStrategy V t f).eval oracle = G := by
  rw [MisNonAdaptiveStrategy.eval_def]
  dsimp only [randNonAdStrategy]
  ext u v
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, hrel⟩
    by_contra hG
    obtain ⟨i, hiu, hiv, hno⟩ := hwit u v hne hG
    let Qi : Finset V := Finset.univ.filter fun w : V ↦ f i w = true
    have hQi_mem : Qi ∈ randNonAdQueries V t f :=
      Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hQi_u : u ∈ Qi := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hiu⟩
    have hQi_v : v ∈ Qi := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hiv⟩
    have hno_u : ∀ w ∈ (Qi : Set V), ¬ G.Adj u w := by
      intro w hw hadj
      have hfw : f i w = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      have hfw' : f i w = false := hno w (Or.inl hadj)
      simp [hfw] at hfw'
    have hno_v : ∀ w ∈ (Qi : Set V), ¬ G.Adj v w := by
      intro w hw hadj
      have hfw : f i w = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      have hfw' : f i w = false := hno w (Or.inr hadj)
      simp [hfw] at hfw'
    have hmax := (isMisOracle_def G oracle).mp horacle Qi
    have huO : u ∈ oracle Qi := mem_isMaximalIndepOn_of_disjoint_adj hmax hQi_u hno_u
    have hvO : v ∈ oracle Qi := mem_isMaximalIndepOn_of_disjoint_adj hmax hQi_v hno_v
    rcases hrel with ⟨_, hfor⟩ | ⟨_, hfor⟩
    · exact hfor Qi hQi_mem (by simpa [hQi_mem] using ⟨huO, hvO⟩)
    · exact hfor Qi hQi_mem (by simpa [hQi_mem] using ⟨hvO, huO⟩)
  · intro hG
    refine ⟨hG.ne, Or.inl ⟨hG.ne, fun Q hQ ⟨hu, hv⟩ ↦ ?_⟩⟩
    have hu' : u ∈ oracle Q := by simpa [hQ] using hu
    have hv' : v ∈ oracle Q := by simpa [hQ] using hv
    have hInd := ((isMaximalIndepOn_def G _ _).mp ((isMisOracle_def G oracle).mp horacle Q)).2.1
    exact hInd hu' hv' hG.ne hG

private lemma sum_row_good {V : Type*} [Fintype V] [DecidableEq V] (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {A B : Finset V} (hAB : Disjoint A B) :
    (∑ r : V → Bool,
      if (∀ u ∈ A, r u = true) ∧ (∀ w ∈ B, r w = false) then
        ∏ v : V, bernWeight p (r v)
      else 0) = ENNReal.ofReal (p ^ A.card * (1 - p) ^ B.card) := by
  let mask : V → Bool → ℝ≥0∞ := fun v b ↦
    if v ∈ A then (if b = true then bernWeight p true else 0)
    else if v ∈ B then (if b = false then bernWeight p false else 0)
    else bernWeight p b
  have hterm : ∀ r : V → Bool,
      (if (∀ u ∈ A, r u = true) ∧ (∀ w ∈ B, r w = false) then
        ∏ v : V, bernWeight p (r v)
      else 0) = ∏ v : V, mask v (r v) := by
    intro r
    split_ifs with hr
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      dsimp only [mask]
      by_cases hvA : v ∈ A
      · simp [hvA, hr.1 v hvA]
      · by_cases hvB : v ∈ B
        · simp [hvA, hvB, hr.2 v hvB]
        · simp [hvA, hvB]
    · rw [not_and_or] at hr
      symm
      refine Finset.prod_eq_zero_iff.mpr ?_
      rcases hr with hA | hB
      · push Not at hA
        obtain ⟨u, huA, hru⟩ := hA
        refine ⟨u, Finset.mem_univ u, ?_⟩
        simp [mask, huA, hru]
      · push Not at hB
        obtain ⟨w, hwB, hrw⟩ := hB
        have hwA : w ∉ A := Finset.disjoint_right.mp hAB hwB
        refine ⟨w, Finset.mem_univ w, ?_⟩
        simp [mask, hwA, hwB, hrw]
  simp_rw [hterm, ← Fintype.prod_sum (fun (v : V) (b : Bool) ↦ mask v b)]
  have hcol : ∀ v : V, (∑ b : Bool, mask v b) =
      if v ∈ A then ENNReal.ofReal p else if v ∈ B then ENNReal.ofReal (1 - p) else 1 := by
    intro v
    rw [Fintype.sum_bool]
    dsimp only [mask, bernWeight]
    by_cases hvA : v ∈ A
    · simp [hvA]
    · by_cases hvB : v ∈ B
      · simp [hvA, hvB]
      · simp only [hvA, ↓reduceIte, hvB, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
        simp
  simp_rw [hcol]
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hdisj : (Finset.univ.filter (· ∉ A)).filter (· ∈ B) = B := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hvB
    exact Finset.disjoint_right.mp hAB hvB
  have hprodB : ∏ x ∈ Finset.univ.filter (· ∉ A),
      (if x ∈ B then ENNReal.ofReal (1 - p) else 1) = ENNReal.ofReal (1 - p) ^ B.card := by
    rw [Finset.prod_ite, hdisj, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [Finset.prod_const, hprodB, ← ENNReal.ofReal_pow hp0,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1),
    ← ENNReal.ofReal_mul (pow_nonneg hp0 _)]

private lemma toReal_toOuterMeasure_badEvent {V : Type*} [Fintype V] [DecidableEq V] (t : ℕ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {A B : Finset V} (hAB : Disjoint A B) :
    ((prodBoolMatPMF V t p hp0 hp1).toOuterMeasure
      {f : Fin t → V → Bool |
        ∀ i : Fin t, ¬ ((∀ u ∈ A, f i u = true) ∧ (∀ w ∈ B, f i w = false))}).toReal =
      (1 - p ^ A.card * (1 - p) ^ B.card) ^ t := by
  let μ := prodBoolMatPMF V t p hp0 hp1
  let good : (V → Bool) → Prop := fun r ↦ (∀ u ∈ A, r u = true) ∧ (∀ w ∈ B, r w = false)
  let c : ℝ≥0∞ := ∑ r : V → Bool, if ¬ good r then ∏ v : V, bernWeight p (r v) else 0
  have hmeas : μ.toOuterMeasure {f : Fin t → V → Bool | ∀ i : Fin t, ¬ good (f i)} = c ^ t := by
    rw [PMF.toOuterMeasure_apply_fintype]
    have hfac : ∀ f : Fin t → V → Bool,
        ({f : Fin t → V → Bool | ∀ i : Fin t, ¬ good (f i)}.indicator μ f) =
          ∏ i : Fin t, if ¬ good (f i) then ∏ v : V, bernWeight p (f i v) else 0 := by
      intro f
      by_cases hf : ∀ i : Fin t, ¬ good (f i)
      · rw [Set.indicator_of_mem hf]
        dsimp only [μ, prodBoolMatPMF]
        rw [PMF.ofFintype_apply]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [hf i]
      · rw [Set.indicator_of_notMem hf]
        push Not at hf
        obtain ⟨i, hi⟩ := hf
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [hi]
    have hps := (Fintype.prod_sum (fun (_ : Fin t) (r : V → Bool) ↦
      if ¬ good r then ∏ v : V, bernWeight p (r v) else 0)).symm
    simp_rw [hfac]
    rw [hps]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hc_sum : c + ∑ r : V → Bool, (if good r then ∏ v : V, bernWeight p (r v) else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hsplit : ∀ r : V → Bool,
        (if ¬ good r then ∏ v : V, bernWeight p (r v) else 0) +
          (if good r then ∏ v : V, bernWeight p (r v) else 0) = ∏ v : V, bernWeight p (r v) := by
      intro r
      by_cases hr : good r <;> simp [hr]
    simp_rw [hsplit, ← Fintype.prod_sum (fun (_ : V) (b : Bool) ↦ bernWeight p b)]
    exact Finset.prod_eq_one fun _ _ ↦ sum_bernWeight p hp0 hp1
  have hgood := sum_row_good p hp0 hp1 hAB
  have hc_ne_top : c ≠ ⊤ := by
    have hle : c ≤ 1 := by
      rw [← hc_sum]
      exact le_self_add
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hgood_ne_top :
      (∑ r : V → Bool, if good r then ∏ v : V, bernWeight p (r v) else 0) ≠ ⊤ := by
    rw [hgood]
    exact ENNReal.ofReal_ne_top
  have hreal_sum : c.toReal + p ^ A.card * (1 - p) ^ B.card = 1 := by
    have h := congr_arg ENNReal.toReal hc_sum
    rw [ENNReal.toReal_add hc_ne_top hgood_ne_top, hgood,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)),
      ENNReal.toReal_one] at h
    exact h
  have hc_real : c.toReal = 1 - p ^ A.card * (1 - p) ^ B.card := eq_sub_of_add_eq hreal_sum
  rw [hmeas, ENNReal.toReal_pow, hc_real]

private lemma toOuterMeasure_compl_real_fintype {α : Type*} [Finite α]
    (μ : PMF α) (E : Set α) :
    (μ.toOuterMeasure Eᶜ).toReal = 1 - (μ.toOuterMeasure E).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hsum : μ.toOuterMeasure E + μ.toOuterMeasure Eᶜ = 1 := by
    simp only [PMF.toOuterMeasure_apply_fintype, ← Finset.sum_add_distrib]
    have hsplit : ∀ x : α, E.indicator μ x + Eᶜ.indicator μ x = μ x := by
      intro x
      by_cases hx : x ∈ E <;> simp [hx]
    simp_rw [hsplit]
    exact (tsum_fintype (fun x ↦ μ x)).symm.trans μ.tsum_coe
  have hE_ne_top : μ.toOuterMeasure E ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_self_add)
  have hEc_ne_top : μ.toOuterMeasure Eᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_add_self)
  have h := congr_arg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hE_ne_top hEc_ne_top, ENNReal.toReal_one] at h
  linarith

private lemma toOuterMeasure_biUnion_finset_le {α ι : Type*} (μ : PMF α)
    (s : Finset ι) (E : ι → Set α) :
    μ.toOuterMeasure (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.toOuterMeasure (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (MeasureTheory.measure_union_le _ _).trans (add_le_add le_rfl ih)

private lemma prob_single_query_lower_bound {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (1 / (27 * (Δ : ℝ) ^ 2) : ℝ) ≤
      (1 / (2 * (Δ : ℝ) + 1)) ^ 2 * (1 - 1 / (2 * (Δ : ℝ) + 1)) ^ (2 * Δ) := by
  have hΔpos : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ
  have h2Δpos : (0 : ℝ) < 2 * (Δ : ℝ) := by positivity
  have h1p_eq : 1 - 1 / (2 * (Δ : ℝ) + 1) = (1 + 1 / (2 * (Δ : ℝ)))⁻¹ := by
    field_simp
    ring
  have hexp_ge : (1 + 1 / (2 * (Δ : ℝ))) ^ (2 * Δ) ≤ Real.exp 1 := by
    have h1 : 1 + 1 / (2 * (Δ : ℝ)) ≤ Real.exp (1 / (2 * (Δ : ℝ))) := by
      rw [add_comm]
      exact Real.add_one_le_exp (1 / (2 * (Δ : ℝ)))
    have hpow := pow_le_pow_left₀ (by positivity) h1 (2 * Δ)
    rw [← Real.exp_nat_mul] at hpow
    have hmul : ((2 * Δ : ℕ) : ℝ) * (1 / (2 * (Δ : ℝ))) = 1 := by
      push_cast
      field_simp
    rwa [hmul] at hpow
  have hpow_ge : (1 / 3 : ℝ) ≤ (1 - 1 / (2 * (Δ : ℝ) + 1)) ^ (2 * Δ) := by
    rw [h1p_eq, inv_pow]
    have hexp_pos : 0 < (1 + 1 / (2 * (Δ : ℝ))) ^ (2 * Δ) := by positivity
    have hlt3 : (1 + 1 / (2 * (Δ : ℝ))) ^ (2 * Δ) ≤ 3 :=
      hexp_ge.trans Real.exp_one_lt_three.le
    simpa [one_div] using inv_anti₀ hexp_pos hlt3
  have hp_ge : (1 / (3 * (Δ : ℝ)) : ℝ) ≤ 1 / (2 * (Δ : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1le : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  have hp2_ge : (1 / (9 * (Δ : ℝ) ^ 2) : ℝ) ≤ (1 / (2 * (Δ : ℝ) + 1)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hp_ge 2
    have h9 : (1 / (3 * (Δ : ℝ))) ^ 2 = 1 / (9 * (Δ : ℝ) ^ 2) := by ring
    linarith
  calc
    (1 / (27 * (Δ : ℝ) ^ 2) : ℝ) = (1 / (9 * (Δ : ℝ) ^ 2)) * (1 / 3) := by ring
    _ ≤ (1 / (2 * (Δ : ℝ) + 1)) ^ 2 * (1 - 1 / (2 * (Δ : ℝ) + 1)) ^ (2 * Δ) :=
      mul_le_mul hp2_ge hpow_ge (by positivity) (by positivity)

/-- Randomized non-adaptive graph reconstruction upper bound (`thm:randnonadupperbound`):
there exists a universal constant `C > 0` such that for every finite vertex type `V` with
`2 ≤ Fintype.card V` and every degree bound `1 ≤ Δ`, some randomized non-adaptive strategy
distribution uses at most `C * Δ ^ 2 * Real.log (Fintype.card V)` queries and reconstructs
every graph of maximum degree at most `Δ` against every MIS oracle with probability at least
`1 - 1 / Fintype.card V`. -/
theorem randNonAdaptive_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type*) [Fintype V] (Δ : ℕ),
      2 ≤ Fintype.card V → 1 ≤ Δ →
      ∃ 𝒜 : PMF (MisNonAdaptiveStrategy V),
        (∀ S ∈ 𝒜.support,
          (S.queries.card : ℝ) ≤ C * (Δ : ℝ) ^ 2 * Real.log (Fintype.card V)) ∧
        ReconstructsWithProb MisNonAdaptiveStrategy.eval 𝒜 Δ
          (1 - 1 / (Fintype.card V : ℝ)) := by
  classical
  refine ⟨162, by norm_num, fun V _ Δ hn hΔ ↦ ?_⟩
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < n := by positivity
  have h2le : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1leΔ : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogn_ge : (0.693 : ℝ) < Real.log (n : ℝ) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) h2le)
  let p : ℝ := 1 / (2 * (Δ : ℝ) + 1)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [one_div_le (by positivity) zero_lt_one]
    linarith
  let t : ℕ := Nat.ceil (81 * (Δ : ℝ) ^ 2 * Real.log (n : ℝ))
  let μ : PMF (Fin t → V → Bool) := prodBoolMatPMF V t p hp0 hp1
  let 𝒜 : PMF (MisNonAdaptiveStrategy V) := μ.map (randNonAdStrategy V t)
  refine ⟨𝒜, ?_, ?_⟩
  · intro S hS
    rw [PMF.support_map] at hS
    obtain ⟨f, _, rfl⟩ := hS
    have hcard : ((randNonAdStrategy V t f).queries.card : ℝ) ≤ t := by
      exact_mod_cast card_queries_randNonAdStrategy_le V t f
    have h1le_target : (1 : ℝ) ≤ 81 * (Δ : ℝ) ^ 2 * Real.log (n : ℝ) := by
      nlinarith [sq_nonneg ((Δ : ℝ) - 1)]
    have ht_le : (t : ℝ) < 81 * (Δ : ℝ) ^ 2 * Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    calc
      ((randNonAdStrategy V t f).queries.card : ℝ) ≤ t := hcard
      _ ≤ 81 * (Δ : ℝ) ^ 2 * Real.log (n : ℝ) + 1 := ht_le.le
      _ ≤ 162 * (Δ : ℝ) ^ 2 * Real.log (n : ℝ) := by linarith
  · rw [reconstructsWithProb_def]
    intro G hG oracle horacle
    rw [reconstructProb_def]
    have hmap : 𝒜.toOuterMeasure {S | S.eval oracle = G} =
        μ.toOuterMeasure {f | (randNonAdStrategy V t f).eval oracle = G} :=
      PMF.toOuterMeasure_map_apply (randNonAdStrategy V t) μ _
    rw [hmap]
    let E : Set (Fin t → V → Bool) := {f | (randNonAdStrategy V t f).eval oracle = G}
    have hcompl_eq : (μ.toOuterMeasure E).toReal = 1 - (μ.toOuterMeasure Eᶜ).toReal := by
      have h := toOuterMeasure_compl_real_fintype μ E
      linarith
    rw [hcompl_eq]
    refine sub_le_sub_left ?_ 1
    let badPairs : Finset (V × V) :=
      Finset.univ.filter fun uv : V × V ↦ uv.1 ≠ uv.2 ∧ ¬ G.Adj uv.1 uv.2
    let BOf : V × V → Finset V := fun uv ↦
      Finset.univ.filter fun w : V ↦ G.Adj uv.1 w ∨ G.Adj uv.2 w
    let badEvent : V × V → Set (Fin t → V → Bool) := fun uv ↦
      {f | ∀ i : Fin t, ¬ ((∀ u ∈ ({uv.1, uv.2} : Finset V), f i u = true) ∧
        (∀ w ∈ BOf uv, f i w = false))}
    have hsub : Eᶜ ⊆ ⋃ uv ∈ badPairs, badEvent uv := by
      intro f hf
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq] at hf
      by_contra hnot
      apply hf
      refine eval_randNonAdStrategy_eq_of_witness horacle fun u v hne hnotadj ↦ ?_
      have huv_mem : (u, v) ∈ badPairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hnotadj⟩
      have hfnot : f ∉ badEvent (u, v) := by
        intro hbad
        exact hnot (Set.mem_biUnion huv_mem hbad)
      simp only [badEvent, Set.mem_ofPred_eq, not_forall, not_not] at hfnot
      obtain ⟨i, htrue, hfalse⟩ := hfnot
      refine ⟨i, htrue u (Finset.mem_insert_self _ _),
        htrue v (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), fun w hw ↦ ?_⟩
      exact hfalse w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
    have hle_sum : μ.toOuterMeasure Eᶜ ≤ ∑ uv ∈ badPairs, μ.toOuterMeasure (badEvent uv) :=
      (μ.toOuterMeasure.mono hsub).trans (toOuterMeasure_biUnion_finset_le μ badPairs badEvent)
    have hterm_le : ∀ uv ∈ badPairs,
        (μ.toOuterMeasure (badEvent uv)).toReal ≤ ((n : ℝ) ^ 3)⁻¹ := by
      intro uv huv
      obtain ⟨_, hne, hnotadj⟩ := Finset.mem_filter.mp huv
      have hdisj : Disjoint ({uv.1, uv.2} : Finset V) (BOf uv) := by
        rw [Finset.disjoint_left]
        intro x hx hxB
        have hxB' := (Finset.mem_filter.mp hxB).2
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rcases hxB' with hadj | hadj
          · exact G.ne_of_adj hadj rfl
          · exact hnotadj hadj.symm
        · rw [Finset.mem_singleton.mp hx'] at hxB'
          rcases hxB' with hadj | hadj
          · exact hnotadj hadj
          · exact G.ne_of_adj hadj rfl
      have hbad_eq : (μ.toOuterMeasure (badEvent uv)).toReal =
          (1 - p ^ ({uv.1, uv.2} : Finset V).card * (1 - p) ^ (BOf uv).card) ^ t :=
        toReal_toOuterMeasure_badEvent t p hp0 hp1 hdisj
      rw [hbad_eq, Finset.card_pair hne]
      have hB_card : (BOf uv).card ≤ 2 * Δ := by
        have hBsub : BOf uv ⊆ (Finset.univ.filter (G.Adj uv.1 ·)) ∪
            (Finset.univ.filter (G.Adj uv.2 ·)) := by
          intro w hw
          rcases (Finset.mem_filter.mp hw).2 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h2⟩)
        have hnc1 : (Finset.univ.filter (G.Adj uv.1 ·)).card ≤ Δ := by
          have heq : ((Finset.univ.filter (G.Adj uv.1 ·) : Finset V) : Set V) =
              G.neighborSet uv.1 := by
            ext w; simp [SimpleGraph.mem_neighborSet]
          rw [← Set.ncard_coe_finset]
          simpa [heq] using hG uv.1
        have hnc2 : (Finset.univ.filter (G.Adj uv.2 ·)).card ≤ Δ := by
          have heq : ((Finset.univ.filter (G.Adj uv.2 ·) : Finset V) : Set V) =
              G.neighborSet uv.2 := by
            ext w; simp [SimpleGraph.mem_neighborSet]
          rw [← Set.ncard_coe_finset]
          simpa [heq] using hG uv.2
        calc
          (BOf uv).card ≤ ((Finset.univ.filter (G.Adj uv.1 ·)) ∪
              (Finset.univ.filter (G.Adj uv.2 ·))).card := Finset.card_le_card hBsub
          _ ≤ (Finset.univ.filter (G.Adj uv.1 ·)).card +
              (Finset.univ.filter (G.Adj uv.2 ·)).card := Finset.card_union_le _ _
          _ ≤ Δ + Δ := Nat.add_le_add hnc1 hnc2
          _ = 2 * Δ := (two_mul Δ).symm
      have h1p_pow : (1 - p) ^ (2 * Δ) ≤ (1 - p) ^ (BOf uv).card :=
        pow_le_pow_of_le_one (sub_nonneg.mpr hp1) (sub_le_self 1 hp0) hB_card
      let q₀ : ℝ := p ^ 2 * (1 - p) ^ (2 * Δ)
      have hq₀_le : q₀ ≤ p ^ 2 * (1 - p) ^ (BOf uv).card :=
        mul_le_mul_of_nonneg_left h1p_pow (pow_nonneg hp0 2)
      have hbase_nonneg : 0 ≤ 1 - p ^ 2 * (1 - p) ^ (BOf uv).card := by
        have hle1 : p ^ 2 * (1 - p) ^ (BOf uv).card ≤ 1 := by
          have hp2_le : p ^ 2 ≤ 1 := pow_le_one₀ hp0 hp1
          have h1p_le : (1 - p) ^ (BOf uv).card ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hp1)
            (sub_le_self 1 hp0)
          nlinarith
        linarith
      have hbase_exp : 1 - p ^ 2 * (1 - p) ^ (BOf uv).card ≤ Real.exp (-q₀) := by
        calc
          1 - p ^ 2 * (1 - p) ^ (BOf uv).card ≤ 1 - q₀ := by linarith
          _ = -q₀ + 1 := by ring
          _ ≤ Real.exp (-q₀) := Real.add_one_le_exp (-q₀)
      have hpow_exp : (1 - p ^ 2 * (1 - p) ^ (BOf uv).card) ^ t ≤
          Real.exp (-(t : ℝ) * q₀) := by
        calc
          (1 - p ^ 2 * (1 - p) ^ (BOf uv).card) ^ t ≤ (Real.exp (-q₀)) ^ t :=
            pow_le_pow_left₀ hbase_nonneg hbase_exp t
          _ = Real.exp (-(t : ℝ) * q₀) := by
            rw [← Real.exp_nat_mul]
            ring_nf
      have hq₀_lb : (1 / (27 * (Δ : ℝ) ^ 2) : ℝ) ≤ q₀ := prob_single_query_lower_bound hΔ
      have ht_ge : 81 * (Δ : ℝ) ^ 2 * Real.log (n : ℝ) ≤ t := Nat.le_ceil _
      have htq_ge : 3 * Real.log (n : ℝ) ≤ (t : ℝ) * q₀ := by
        calc
          3 * Real.log (n : ℝ) = (81 * (Δ : ℝ) ^ 2 * Real.log (n : ℝ)) *
              (1 / (27 * (Δ : ℝ) ^ 2)) := by
            field_simp
            ring
          _ ≤ (t : ℝ) * q₀ :=
            mul_le_mul ht_ge hq₀_lb (by positivity) (by positivity)
      have hexp_le : Real.exp (-(t : ℝ) * q₀) ≤ ((n : ℝ) ^ 3)⁻¹ := by
        calc
          Real.exp (-(t : ℝ) * q₀) ≤ Real.exp (-3 * Real.log (n : ℝ)) := by
            apply Real.exp_le_exp.mpr
            linarith
          _ = (Real.exp (3 * Real.log (n : ℝ)))⁻¹ := by
            rw [← Real.exp_neg]
            ring_nf
          _ = ((n : ℝ) ^ 3)⁻¹ := by
            congr 1
            rw [show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
              ← Real.log_pow, Real.exp_log (by positivity)]
      exact hpow_exp.trans hexp_le
    have hsum_ne_top : (∑ uv ∈ badPairs, μ.toOuterMeasure (badEvent uv)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun uv _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
        (by
          calc
            μ.toOuterMeasure (badEvent uv) ≤ μ.toOuterMeasure Set.univ :=
              μ.toOuterMeasure.mono (Set.subset_univ _)
            _ = 1 := (μ.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _))
    have hsum_real :
        (∑ uv ∈ badPairs, μ.toOuterMeasure (badEvent uv)).toReal =
          ∑ uv ∈ badPairs, (μ.toOuterMeasure (badEvent uv)).toReal :=
      ENNReal.toReal_sum fun uv _ ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
        ((μ.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
          ((μ.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)))
    have hreal_le : (μ.toOuterMeasure Eᶜ).toReal ≤
        ∑ uv ∈ badPairs, (μ.toOuterMeasure (badEvent uv)).toReal := by
      rw [← hsum_real]
      exact ENNReal.toReal_mono hsum_ne_top hle_sum
    have hbad_card : (badPairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hle : badPairs.card ≤ (Finset.univ : Finset (V × V)).card :=
        Finset.card_filter_le _ _
      have huniv : (Finset.univ : Finset (V × V)).card = n ^ 2 := by
        simp [n, sq]
      exact_mod_cast hle.trans_eq huniv
    calc
      (μ.toOuterMeasure Eᶜ).toReal ≤ ∑ uv ∈ badPairs, (μ.toOuterMeasure (badEvent uv)).toReal :=
        hreal_le
      _ ≤ ∑ _uv ∈ badPairs, ((n : ℝ) ^ 3)⁻¹ := Finset.sum_le_sum hterm_le
      _ = (badPairs.card : ℝ) * ((n : ℝ) ^ 3)⁻¹ := by simp
      _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_right hbad_card (by positivity)
      _ = 1 / (n : ℝ) := by
        field_simp

end RandomizedUpper

section ConcreteChecks

/-- Joint non-vacuity check for `randNonAdaptive_upper_bound` on `Fin 4` with `Δ = 1`. -/
theorem randNonAdaptive_upper_bound_fin_four :
    ∃ C : ℝ, 0 < C ∧ ∃ 𝒜 : PMF (MisNonAdaptiveStrategy (Fin 4)),
      (∀ S ∈ 𝒜.support, (S.queries.card : ℝ) ≤ C * (1 : ℝ) ^ 2 * Real.log 4) ∧
      ReconstructsWithProb MisNonAdaptiveStrategy.eval 𝒜 1 (1 - 1 / 4) := by
  obtain ⟨C, hC, hbound⟩ := randNonAdaptive_upper_bound
  obtain ⟨𝒜, hcard, hrec⟩ := hbound (Fin 4) 1 (by decide) (by decide)
  exact ⟨C, hC, 𝒜, by simpa using hcard, by simpa using hrec⟩

/-- Joint non-vacuity check for `randNonAdaptive_upper_bound` on `Fin 6` with `Δ = 2`. -/
theorem randNonAdaptive_upper_bound_fin_six :
    ∃ C : ℝ, 0 < C ∧ ∃ 𝒜 : PMF (MisNonAdaptiveStrategy (Fin 6)),
      (∀ S ∈ 𝒜.support, (S.queries.card : ℝ) ≤ C * (2 : ℝ) ^ 2 * Real.log 6) ∧
      ReconstructsWithProb MisNonAdaptiveStrategy.eval 𝒜 2 (1 - 1 / 6) := by
  obtain ⟨C, hC, hbound⟩ := randNonAdaptive_upper_bound
  obtain ⟨𝒜, hcard, hrec⟩ := hbound (Fin 6) 2 (by decide) (by decide)
  exact ⟨C, hC, 𝒜, by simpa using hcard, by simpa using hrec⟩

end ConcreteChecks

end Papers.arxiv_2404_03472
