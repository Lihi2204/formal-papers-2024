module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Vojtěch Rödl, Marcelo Sales,
   "The $k$-representation number of the random graph", arXiv:2403.01563 (v1),
   https://arxiv.org/abs/2403.01563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01563.ExtensionProperty
public import Papers.arxiv_2403_01563.Concentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Probabilistic Verification of the Extension Property for `arXiv:2403.01563v1`

This module formalizes the probabilistic verification of the extension property
$\mathscr{P}(\alpha, t)$ in $G(n, 1/2)$ (`SimpleGraph.binomialRandom (Fin n) halfProb`) from
Sections 6 and 7 of *The $k$-representation number of the random graph* (`arXiv:2403.01563v1`)
under standard Lean axioms:

- `proposition7_2_extNeighborsAdj_bad_prob` (`\label{thm: PropertyP2}`, `Section7.tex:35-62`):
  two-sided concentration for all star-extension counts $|W_{S,x}^j|$ with $(s, j)$ satisfying
  $(1')$ or $(2')$ (with $j \le s$), via `claim7_1_binomial_lower`, `binomial_chernoff_two_sided`,
  and `eventually_union_bound_exp` at $c_0 = 1/6$.
- `extNeighbors_zero_bad_prob` (`Section7.tex:80-85`, `\label{eqn: 69}`):
  two-sided concentration for $|W_S^j|$ in the boundary cases $s = 0$ or $j = 0$, where $s = j = 0$
  is deterministic and $s \ge 1, j = 0$ follows from `choose_div_two_pow_ge_of_le_constC_log`
  and `binomial_chernoff_two_sided`.
- `sublemma6_2_extensionProperty_prob` (`\label{thm: PropertyP}`, `Section6.tex:45-48`):
  $G(n, 1/2)$ satisfies `SatisfiesExtensionP G α t` with probability at least
  $1 - 2 \exp(-n^{1/5})$.

## Main declarations

- `Papers.«arxiv-2403.01563».proposition7_2_extNeighborsAdj_bad_prob`
- `Papers.«arxiv-2403.01563».extNeighbors_zero_bad_prob`
- `Papers.«arxiv-2403.01563».sublemma6_2_extensionProperty_prob`

## Source correspondence

- `Section6.tex`: `\label{thm: PropertyP}` (Sublemma 6.2).
- `Section7.tex`: `\label{thm: PropertyP2}` (Proposition 7.2) and
  `\label{eqn: 69}` (equation (7.3)).
-/

public section

namespace Papers.arxiv_2403_01563

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph

/-! ### 1. Combinatorial, Parameter, and Single-Event Chernoff Helpers -/

private lemma measurableSet_simpleGraph {n : ℕ} (A : Set (SimpleGraph (Fin n))) :
    MeasurableSet A := by
  change @MeasurableSet (SimpleGraph (Fin n)) inferInstance A
  rw [SimpleGraph.measurableSpace_simpleGraph_eq_top]
  trivial

private lemma choose_le_choose_of_le_of_two_mul_le {n s t : ℕ} (hst : s ≤ t)
    (htn : 2 * t ≤ n) : n.choose s ≤ n.choose t := by
  induction t with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0
    rfl
  | succ t ih =>
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rfl
    · have hle : n.choose s ≤ n.choose t := ih (by omega) (by omega)
      have hstep : n.choose t ≤ n.choose (t + 1) := by
        have hmul := Nat.choose_succ_right_eq n t
        have hle_diff : t + 1 ≤ n - t := by omega
        have h1 : n.choose t * (t + 1) ≤ n.choose (t + 1) * (t + 1) := by
          rw [hmul]
          exact Nat.mul_le_mul_left _ hle_diff
        exact Nat.le_of_mul_le_mul_right h1 (by omega)
      exact hle.trans hstep

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) < Real.log n := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp 1 < (n : ℝ) :=
    lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log n := Real.log_lt_log (Real.exp_pos 1) hexp

private lemma eventually_param_bounds :
    ∃ N : ℕ, ∀ ⦃n : ℕ⦄, N ≤ n →
      3 ≤ n ∧ 1 < 3 * constC * Real.log n ∧ 2 * constC * (Real.log n) ^ 2 ≤ (n : ℝ) := by
  have ho_log2 : (fun x : ℝ ↦ (Real.log x) ^ (2 : ℝ)) =o[atTop] (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num)
  have hev_log : ∀ᶠ n : ℕ in atTop, 1 < 3 * constC * Real.log n := by
    have htend : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually_gt_atTop (1 / (3 * constC))] with n hn
    have hmul := mul_lt_mul_of_pos_left hn (mul_pos (by norm_num : (0 : ℝ) < 3) constC_pos)
    have hcancel : 3 * constC * (1 / (3 * constC)) = 1 := by
      field_simp [constC_pos.ne']
    linarith
  have hev_quad : ∀ᶠ n : ℕ in atTop, 2 * constC * (Real.log n) ^ 2 ≤ (n : ℝ) := by
    have hb := ho_log2.bound (show (0 : ℝ) < 1 / (2 * constC) by
      exact div_pos zero_lt_one (mul_pos two_pos constC_pos))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
      Filter.eventually_ge_atTop 3] with n hbn hn3
    have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one (one_lt_log_of_three_le hn3)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.rpow_two, Real.rpow_one] at hbn
    have hmul := mul_le_mul_of_nonneg_left hbn (mul_nonneg zero_le_two constC_pos.le)
    have hcancel : 2 * constC * (1 / (2 * constC) * (n : ℝ)) = (n : ℝ) := by
      field_simp [constC_pos.ne']
    linarith
  have hall : ∀ᶠ n : ℕ in atTop,
      3 ≤ n ∧ 1 < 3 * constC * Real.log n ∧ 2 * constC * (Real.log n) ^ 2 ≤ (n : ℝ) :=
    (Filter.eventually_ge_atTop 3).and (hev_log.and hev_quad)
  exact Filter.eventually_atTop.mp hall

private lemma lt_t_of_le_constC_log {n t s : ℕ} {ε α : ℝ} (hn : 3 ≤ n)
    (hlog : 1 < 3 * constC * Real.log n) (hα₁ : (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ α)
    (hα₂ : α ≤ 1 / 2) (ht : t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊)
    (hs : (s : ℝ) ≤ constC * Real.log n) : s < t := by
  have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one (one_lt_log_of_three_le hn)
  have hα_pos : 0 < α :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos zero_lt_one hlog_pos) _) hα₁
  have hα_sq : α ^ 2 ≤ 1 / 4 := by nlinarith
  have hinv_sq : (4 : ℝ) ≤ α ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_two, ← sq, show (4 : ℝ) = (1 / 4 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by norm_num) (pow_pos hα_pos 2)).mpr hα_sq
  have ht_lt : constC * α ^ (-2 : ℤ) * Real.log n < (t : ℝ) + 1 := by
    rw [ht]
    exact Nat.lt_floor_add_one _
  have h4c : 4 * constC * Real.log n ≤ constC * α ^ (-2 : ℤ) * Real.log n := by
    calc 4 * constC * Real.log n
        = constC * (4 : ℝ) * Real.log n := by ring
      _ ≤ constC * α ^ (-2 : ℤ) * Real.log n := by
          gcongr
          exact constC_pos.le
  have hs_real : (s : ℝ) < (t : ℝ) := by linarith
  exact_mod_cast hs_real

private lemma two_mul_t_le_n {n t : ℕ} {ε α : ℝ} (hn : 3 ≤ n) (hε : 0 < ε)
    (hquad : 2 * constC * (Real.log n) ^ 2 ≤ (n : ℝ))
    (hα₁ : (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ α)
    (ht : t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊) : 2 * t ≤ n := by
  have hparam := (t_le_constC_log_sq hn hε hα₁ ht).2
  have hreal : (2 * t : ℝ) ≤ (n : ℝ) := by linarith
  exact_mod_cast hreal

private lemma single_binomial_bad_prob_le {n s : ℕ} (hn3 : 3 ≤ n) (h2s : 2 * s ≤ n)
    {X : SimpleGraph (Fin n) → ℕ} {p : unitInterval} {m : ℝ}
    (hlaw : HasLaw X Bin(n - s, p) (SimpleGraph.binomialRandom (Fin n) halfProb))
    (hm : (p : ℝ) * ((n - s : ℕ) : ℝ) = m) (hp : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (p : ℝ)) :
    (SimpleGraph.binomialRandom (Fin n) halfProb).real
        {G : SimpleGraph (Fin n) | ¬ InPM (X G : ℝ) m ((n : ℝ) ^ (-(1 / 5 : ℝ)) * m)} ≤
      2 * Real.exp (-(1 / 6 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let δ : ℝ := (n : ℝ) ^ (-(1 / 5 : ℝ))
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hn_pos _
  have hδ1 : δ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
  have hsub :
      {G : SimpleGraph (Fin n) | ¬ InPM (X G : ℝ) m (δ * m)} ⊆
      {G : SimpleGraph (Fin n) | δ * m ≤ |(X G : ℝ) - m|} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, inPM_iff_abs_sub_le, not_le] at hG ⊢
    exact hG.le
  have hch := binomial_chernoff_two_sided hlaw hδ0 hδ1
  rw [hm] at hch
  have hmono := (measureReal_mono hsub (measure_ne_top _ _)).trans hch.le
  have hns_ge : (n : ℝ) / 2 ≤ ((n - s : ℕ) : ℝ) := by
    have hsub_eq : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub (by omega : s ≤ n)
    have hs_half : (s : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 * s : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2s
      linarith
    linarith
  have hm_ge : ((n : ℝ) / 2) * δ ≤ m := by
    rw [← hm, mul_comm (p : ℝ) ((n - s : ℕ) : ℝ)]
    exact mul_le_mul hns_ge hp hδ0.le (by positivity)
  have hpow3 : δ ^ 2 * δ = (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
    have heq : δ ^ 2 * δ = δ ^ 3 := by ring
    rw [heq]
    dsimp [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    congr 1
    norm_num
  have hmul_exp : (1 / 6 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ) ≤ δ ^ 2 * m / 3 := by
    have h1 : δ ^ 2 * (((n : ℝ) / 2) * δ) ≤ δ ^ 2 * m :=
      mul_le_mul_of_nonneg_left hm_ge (sq_nonneg δ)
    have h2 : δ ^ 2 * (((n : ℝ) / 2) * δ) = (1 / 2 : ℝ) * ((n : ℝ) * (δ ^ 2 * δ)) := by ring
    have h3 : (n : ℝ) * (δ ^ 2 * δ) = (n : ℝ) ^ (2 / 5 : ℝ) := by
      rw [hpow3]
      nth_rw 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      congr 1
      norm_num
    rw [h2, h3] at h1
    linarith
  have hexp_le : 2 * Real.exp (-(δ ^ 2 * m / 3)) ≤
      2 * Real.exp (-(1 / 6 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ)) := by
    gcongr
    linarith
  exact hmono.trans hexp_le

private lemma inPM_extNeighbors_empty_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    InPM ((extNeighbors G ∅ 0).card : ℝ) (muExt n 0 0)
      ((n : ℝ) ^ (-(1 / 5 : ℝ)) * muExt n 0 0) := by
  classical
  have huniv : extNeighbors G ∅ 0 = Finset.univ := by
    ext v
    simp only [mem_extNeighbors_iff, Finset.notMem_empty, not_false_eq_true, Finset.mem_univ,
      iff_true, true_and]
    rw [inducedDeg_eq_card_filter, Finset.filter_empty, Finset.card_empty]
  have hcard : ((extNeighbors G ∅ 0).card : ℝ) = (n : ℝ) := by
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hmu : muExt n 0 0 = (n : ℝ) := by
    rw [muExt_def]
    simp
  rw [hcard, hmu, inPM_iff]
  have hnn : 0 ≤ (n : ℝ) ^ (-(1 / 5 : ℝ)) * (n : ℝ) := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma extNeighbors_eq_empty_of_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S : Finset V} {s j : ℕ} (hS : S.card = s) (hj : s < j) :
    extNeighbors G S j = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_extNeighbors_iff] at hv
  have hle : inducedDeg G S v ≤ s := by
    rw [inducedDeg_eq_card_filter, ← hS]
    exact Finset.card_filter_le S (G.Adj v)
  omega

/-! ### 2. Proposition 7.2, Equation (7.3), and Sublemma 6.2 -/

/-- Proposition 7.2 (`\label{thm: PropertyP2}`, `Section7.tex:35-62`): for all `(s, j)` satisfying
`(1')` or `(2')` (with `j ≤ s`), every `S` of size `s`, and every `x ∈ S`, the failure probability
of `InPM ((extNeighborsAdj G S x j).card : ℝ) (omegaExt n s j) (n ^ (-1/5) * omegaExt n s j)`
is at most `exp (-n ^ (1/5))`. -/
theorem proposition7_2_extNeighborsAdj_bad_prob (ε : ℝ) (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ ⦃n t : ℕ⦄ ⦃α : ℝ⦄,
      n₁ ≤ n → (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ α → α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊ →
      (SimpleGraph.binomialRandom (Fin n) halfProb).real
          {G : SimpleGraph (Fin n) | ∃ s j : ℕ,
            ((1 ≤ s ∧ (s : ℝ) ≤ constC * Real.log n ∧ 1 ≤ j ∧ j ≤ s) ∨
              (constC * Real.log n ≤ (s : ℝ) ∧ s + 1 ≤ t ∧
                (s : ℝ) / 2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 / 2 + 2 * α) * (s : ℝ) ∧ j ≤ s)) ∧
            ∃ S : Finset (Fin n), S.card = s ∧ ∃ x ∈ S,
              ¬ InPM ((extNeighborsAdj G S x j).card : ℝ) (omegaExt n s j)
                ((n : ℝ) ^ (-(1 / 5 : ℝ)) * omegaExt n s j)} ≤
        Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) := by
  obtain ⟨N₀, hN₀⟩ := claim7_1_binomial_lower
  obtain ⟨N₁, hN₁⟩ := eventually_union_bound_exp (c₀ := 1 / 6) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := eventually_param_bounds
  refine ⟨max (max N₀ N₁) N₂, fun n t α hn hα₁ hα₂ ht ↦ ?_⟩
  have hn0 : N₀ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn1 : N₁ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hn3, hlog, hquad⟩ := hN₂ hn2
  have h2t : 2 * t ≤ n := two_mul_t_le_n hn3 hε hquad hα₁ ht
  have ht_bound : (t : ℝ) ≤ constC * (Real.log n) ^ 2 := (t_le_constC_log_sq hn3 hε hα₁ ht).2
  let Pcond : ℕ → ℕ → Prop := fun s j ↦
    (1 ≤ s ∧ (s : ℝ) ≤ constC * Real.log n ∧ 1 ≤ j ∧ j ≤ s) ∨
      (constC * Real.log n ≤ (s : ℝ) ∧ s + 1 ≤ t ∧
        (s : ℝ) / 2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 / 2 + 2 * α) * (s : ℝ) ∧ j ≤ s)
  let bad : ℕ → ℕ → Finset (Fin n) → Fin n → Set (SimpleGraph (Fin n)) := fun s j S x ↦
    {G : SimpleGraph (Fin n) | Pcond s j ∧
      ¬ InPM ((extNeighborsAdj G S x j).card : ℝ) (omegaExt n s j)
        ((n : ℝ) ^ (-(1 / 5 : ℝ)) * omegaExt n s j)}
  let P := SimpleGraph.binomialRandom (Fin n) halfProb
  have hsub :
      {G : SimpleGraph (Fin n) | ∃ s j : ℕ, Pcond s j ∧
        ∃ S : Finset (Fin n), S.card = s ∧ ∃ x ∈ S,
          ¬ InPM ((extNeighborsAdj G S x j).card : ℝ) (omegaExt n s j)
            ((n : ℝ) ^ (-(1 / 5 : ℝ)) * omegaExt n s j)} ⊆
      ⋃ s ∈ Finset.range t, ⋃ j ∈ Finset.range t,
        ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ⋃ x ∈ S, bad s j S x := by
    intro G hG
    rcases hG with ⟨s, j, hP, S, hS, x, hx, hbad⟩
    have hst : s < t := by
      rcases hP with ⟨_, hs_le, _, _⟩ | ⟨_, hst', _, _, _⟩
      · exact lt_t_of_le_constC_log hn3 hlog hα₁ hα₂ ht hs_le
      · exact hst'
    have hj_le : j ≤ s := by
      rcases hP with ⟨_, _, _, hjs⟩ | ⟨_, _, _, _, hjs⟩ <;> exact hjs
    refine Set.mem_biUnion (Finset.mem_range.mpr hst) ?_
    refine Set.mem_biUnion (Finset.mem_range.mpr (lt_of_le_of_lt hj_le hst)) ?_
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩) ?_
    exact Set.mem_biUnion hx ⟨hP, hbad⟩
  let B : ℝ := 2 * Real.exp (-(1 / 6 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ))
  have hB_nn : 0 ≤ B := by positivity
  have hterm : ∀ s ∈ Finset.range t, ∀ j ∈ Finset.range t,
      ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ∀ x ∈ S,
        P.real (bad s j S x) ≤ B := by
    intro s hs j _ S hS x hx
    by_cases hP : Pcond s j
    · have hS_card : S.card = s := (Finset.mem_powersetCard.mp hS).2
      have hs_lt : s < t := Finset.mem_range.mp hs
      have hs1 : 1 ≤ s := by
        rcases hP with ⟨hs1, _, _, _⟩ | ⟨hs_ge, _, _, _, _⟩
        · exact hs1
        · have hlog_pos : 0 < constC * Real.log n :=
            mul_pos constC_pos (lt_trans zero_lt_one (one_lt_log_of_three_le hn3))
          by_contra hs0
          have hs_eq : s = 0 := by omega
          subst hs_eq
          simp only [Nat.cast_zero] at hs_ge
          linarith
      have hj1 : 1 ≤ j := by
        rcases hP with ⟨_, _, hj1, _⟩ | ⟨_, _, hj_lo, _, _⟩
        · exact hj1
        · have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
          have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
          exact_mod_cast hj_pos
      have hlow := hN₀ hε hn0 hα₁ hα₂ ht hP
      have hlaw := hasLaw_card_extNeighborsAdj_binomialRandom n S hx hj1
      rw [hS_card] at hlaw
      have hm : (extNeighborAdjProb s j : ℝ) * ((n - s : ℕ) : ℝ) = omegaExt n s j := by
        rw [mul_comm]
        exact sub_mul_coe_extNeighborAdjProb (by omega : s ≤ n) hs1 hj1
      have hp : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (extNeighborAdjProb s j : ℝ) := by
        rw [coe_extNeighborAdjProb]
        exact hlow
      have hsingle := single_binomial_bad_prob_le hn3 (by omega : 2 * s ≤ n) hlaw hm hp
      have hsub_term : bad s j S x ⊆
          {G : SimpleGraph (Fin n) | ¬ InPM ((extNeighborsAdj G S x j).card : ℝ) (omegaExt n s j)
            ((n : ℝ) ^ (-(1 / 5 : ℝ)) * omegaExt n s j)} :=
        fun G hG ↦ hG.2
      exact (measureReal_mono hsub_term (measure_ne_top _ _)).trans hsingle
    · have hemp : bad s j S x = ∅ := by
        ext G
        simp [bad, hP]
      rw [hemp, measureReal_empty]
      exact hB_nn
  have hunion : P.real
      {G : SimpleGraph (Fin n) | ∃ s j : ℕ, Pcond s j ∧
        ∃ S : Finset (Fin n), S.card = s ∧ ∃ x ∈ S,
          ¬ InPM ((extNeighborsAdj G S x j).card : ℝ) (omegaExt n s j)
            ((n : ℝ) ^ (-(1 / 5 : ℝ)) * omegaExt n s j)} ≤
      (t : ℝ) ^ 3 * (n.choose t : ℝ) * 2 * Real.exp (-(1 / 6 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ)) := by
    calc
      P.real {G : SimpleGraph (Fin n) | ∃ s j : ℕ, Pcond s j ∧
          ∃ S : Finset (Fin n), S.card = s ∧ ∃ x ∈ S,
            ¬ InPM ((extNeighborsAdj G S x j).card : ℝ) (omegaExt n s j)
              ((n : ℝ) ^ (-(1 / 5 : ℝ)) * omegaExt n s j)}
        ≤ P.real (⋃ s ∈ Finset.range t, ⋃ j ∈ Finset.range t,
            ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ⋃ x ∈ S, bad s j S x) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ s ∈ Finset.range t, P.real (⋃ j ∈ Finset.range t,
          ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ⋃ x ∈ S, bad s j S x) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.range t, ∑ j ∈ Finset.range t, P.real
          (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ⋃ x ∈ S, bad s j S x) :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.range t, ∑ j ∈ Finset.range t,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, P.real (⋃ x ∈ S, bad s j S x) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.range t, ∑ j ∈ Finset.range t,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ∑ x ∈ S, P.real (bad s j S x) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          measureReal_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.range t, ∑ _j ∈ Finset.range t,
          ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ∑ _x ∈ _S, B :=
        Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun S hS ↦
          Finset.sum_le_sum fun x hx ↦ hterm s hs j hj S hS x hx
    _ = ∑ s ∈ Finset.range t, ∑ _j ∈ Finset.range t,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (S.card : ℝ) * B := by
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ Finset.range t, ∑ _j ∈ Finset.range t,
          ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (t : ℝ) * B := by
        refine Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun S hS ↦ ?_
        have hs_lt : s < t := Finset.mem_range.mp hs
        have hS_card : S.card = s := (Finset.mem_powersetCard.mp hS).2
        have hst_r : (S.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : S.card ≤ t)
        exact mul_le_mul_of_nonneg_right hst_r hB_nn
    _ = ∑ s ∈ Finset.range t, ∑ _j ∈ Finset.range t, (n.choose s : ℝ) * ((t : ℝ) * B) := by
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ ∑ _s ∈ Finset.range t, ∑ _j ∈ Finset.range t, (n.choose t : ℝ) * ((t : ℝ) * B) := by
        refine Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun _ _ ↦ ?_
        have hch : n.choose s ≤ n.choose t :=
          choose_le_choose_of_le_of_two_mul_le (Finset.mem_range.mp hs).le h2t
        have hch_r : (n.choose s : ℝ) ≤ (n.choose t : ℝ) := by exact_mod_cast hch
        exact mul_le_mul_of_nonneg_right hch_r (by positivity)
    _ = (t : ℝ) ^ 3 * (n.choose t : ℝ) * 2 * Real.exp (-(1 / 6 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, B]
        ring
  have hexp := hN₁ hn1 ht_bound
  have hhalf : (1 / 2 : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) ≤
      Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) := by
    have hp : 0 < Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) := Real.exp_pos _
    linarith
  exact hunion.trans (hexp.trans hhalf)

/-- Equation (7.3) (`\label{eqn: 69}`, `Section7.tex:80-85`): for all `(s, j)` in
`InExtensionRange n t α s j` with `s = 0 ∨ j = 0`, and every `S` of size `s`, the failure
probability of `InPM ((extNeighbors G S j).card : ℝ) (muExt n s j) (n ^ (-1/5) * muExt n s j)`
is at most `exp (-n ^ (1/5))`. -/
theorem extNeighbors_zero_bad_prob (ε : ℝ) (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ ⦃n t : ℕ⦄ ⦃α : ℝ⦄,
      n₁ ≤ n → (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ α → α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊ →
      (SimpleGraph.binomialRandom (Fin n) halfProb).real
          {G : SimpleGraph (Fin n) | ∃ s j : ℕ,
            InExtensionRange n t α s j ∧ (s = 0 ∨ j = 0) ∧
            ∃ S : Finset (Fin n), S.card = s ∧
              ¬ InPM ((extNeighbors G S j).card : ℝ) (muExt n s j)
                ((n : ℝ) ^ (-(1 / 5 : ℝ)) * muExt n s j)} ≤
        Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := eventually_union_bound_exp (c₀ := 1 / 6) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := eventually_param_bounds
  refine ⟨max N₁ N₂, fun n t α hn hα₁ hα₂ ht ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  obtain ⟨hn3, hlog, hquad⟩ := hN₂ hn2
  have h2t : 2 * t ≤ n := two_mul_t_le_n hn3 hε hquad hα₁ ht
  have ht_bound : (t : ℝ) ≤ constC * (Real.log n) ^ 2 := (t_le_constC_log_sq hn3 hε hα₁ ht).2
  let bad : ℕ → Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun s S ↦
    {G : SimpleGraph (Fin n) | 1 ≤ s ∧ (s : ℝ) ≤ constC * Real.log n ∧
      ¬ InPM ((extNeighbors G S 0).card : ℝ) (muExt n s 0)
        ((n : ℝ) ^ (-(1 / 5 : ℝ)) * muExt n s 0)}
  let P := SimpleGraph.binomialRandom (Fin n) halfProb
  have hsub :
      {G : SimpleGraph (Fin n) | ∃ s j : ℕ,
        InExtensionRange n t α s j ∧ (s = 0 ∨ j = 0) ∧
        ∃ S : Finset (Fin n), S.card = s ∧
          ¬ InPM ((extNeighbors G S j).card : ℝ) (muExt n s j)
            ((n : ℝ) ^ (-(1 / 5 : ℝ)) * muExt n s j)} ⊆
      ⋃ s ∈ Finset.range t, ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, bad s S := by
    intro G hG
    rcases hG with ⟨s, j, hrange, hzero, S, hS, hbad⟩
    have hj0 : j = 0 := by
      rcases hzero with rfl | rfl
      · rcases inExtensionRange_iff.mp hrange with ⟨_, hjs⟩ | ⟨hs_ge, _, _, _⟩
        · omega
        · have hlog_pos : 0 < constC * Real.log n :=
            mul_pos constC_pos (lt_trans zero_lt_one (one_lt_log_of_three_le hn3))
          simp only [Nat.cast_zero] at hs_ge
          linarith
      · rfl
    subst hj0
    have hs1 : 1 ≤ s := by
      by_contra hs0
      have hs_eq : s = 0 := by omega
      subst hs_eq
      have hS_empty : S = ∅ := Finset.card_eq_zero.mp hS
      subst hS_empty
      exact hbad (inPM_extNeighbors_empty_zero G)
    have hs_le : (s : ℝ) ≤ constC * Real.log n := by
      rcases inExtensionRange_iff.mp hrange with ⟨hs_le, _⟩ | ⟨_, _, hj_lo, _⟩
      · exact hs_le
      · simp only [Nat.cast_zero] at hj_lo
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
        linarith
    have hst : s < t := lt_t_of_le_constC_log hn3 hlog hα₁ hα₂ ht hs_le
    refine Set.mem_biUnion (Finset.mem_range.mpr hst) ?_
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩) ?_
    exact ⟨hs1, hs_le, hbad⟩
  let B : ℝ := 2 * Real.exp (-(1 / 6 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ))
  have hB_nn : 0 ≤ B := by positivity
  have hterm : ∀ s ∈ Finset.range t, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      P.real (bad s S) ≤ B := by
    intro s hs S hS
    by_cases hcond : 1 ≤ s ∧ (s : ℝ) ≤ constC * Real.log n
    · have hS_card : S.card = s := (Finset.mem_powersetCard.mp hS).2
      have hs_lt : s < t := Finset.mem_range.mp hs
      have hlaw := hasLaw_card_extNeighbors_binomialRandom n S 0
      rw [hS_card] at hlaw
      have hm : (extNeighborProb s 0 : ℝ) * ((n - s : ℕ) : ℝ) = muExt n s 0 := by
        rw [mul_comm]
        exact sub_mul_coe_extNeighborProb (by omega : s ≤ n)
      have hp : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (extNeighborProb s 0 : ℝ) := by
        rw [coe_extNeighborProb]
        exact choose_div_two_pow_ge_of_le_constC_log (by omega : 1 ≤ n) hcond.2 (Nat.zero_le s)
      have hsingle := single_binomial_bad_prob_le hn3 (by omega : 2 * s ≤ n) hlaw hm hp
      have hsub_term : bad s S ⊆
          {G : SimpleGraph (Fin n) | ¬ InPM ((extNeighbors G S 0).card : ℝ) (muExt n s 0)
            ((n : ℝ) ^ (-(1 / 5 : ℝ)) * muExt n s 0)} :=
        fun G hG ↦ hG.2.2
      exact (measureReal_mono hsub_term (measure_ne_top _ _)).trans hsingle
    · have hemp : bad s S = ∅ := by
        ext G
        simp only [bad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hG
        exact hcond ⟨hG.1, hG.2.1⟩
      rw [hemp, measureReal_empty]
      exact hB_nn
  have hunion : P.real
      {G : SimpleGraph (Fin n) | ∃ s j : ℕ, InExtensionRange n t α s j ∧ (s = 0 ∨ j = 0) ∧
        ∃ S : Finset (Fin n), S.card = s ∧
          ¬ InPM ((extNeighbors G S j).card : ℝ) (muExt n s j)
            ((n : ℝ) ^ (-(1 / 5 : ℝ)) * muExt n s j)} ≤
      (t : ℝ) ^ 3 * (n.choose t : ℝ) * 2 * Real.exp (-(1 / 6 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ)) := by
    calc
      P.real {G : SimpleGraph (Fin n) | ∃ s j : ℕ, InExtensionRange n t α s j ∧
          (s = 0 ∨ j = 0) ∧ ∃ S : Finset (Fin n), S.card = s ∧
            ¬ InPM ((extNeighbors G S j).card : ℝ) (muExt n s j)
              ((n : ℝ) ^ (-(1 / 5 : ℝ)) * muExt n s j)}
        ≤ P.real (⋃ s ∈ Finset.range t,
            ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, bad s S) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ s ∈ Finset.range t, P.real
          (⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, bad s S) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.range t,
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, P.real (bad s S) :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.range t,
          ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, B :=
        Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun S hS ↦ hterm s hs S hS
    _ = ∑ s ∈ Finset.range t, (n.choose s : ℝ) * B := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ ∑ _s ∈ Finset.range t, (n.choose t : ℝ) * B := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hch : n.choose s ≤ n.choose t :=
          choose_le_choose_of_le_of_two_mul_le (Finset.mem_range.mp hs).le h2t
        have hch_r : (n.choose s : ℝ) ≤ (n.choose t : ℝ) := by exact_mod_cast hch
        exact mul_le_mul_of_nonneg_right hch_r hB_nn
    _ = (t : ℝ) * (n.choose t : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    _ ≤ (t : ℝ) ^ 3 * (n.choose t : ℝ) * B := by
        have ht_le : (t : ℝ) ≤ (t : ℝ) ^ 3 := by
          have hnat : t ≤ t ^ 3 := by
            rcases Nat.eq_zero_or_pos t with rfl | ht_pos
            · simp
            · calc t = t * 1 := (mul_one t).symm
                _ ≤ t * (t * t) := Nat.mul_le_mul_left t (Nat.mul_pos ht_pos ht_pos)
                _ = t ^ 3 := by ring
          exact_mod_cast hnat
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ht_le (Nat.cast_nonneg _)) hB_nn
    _ = (t : ℝ) ^ 3 * (n.choose t : ℝ) * 2 * Real.exp (-(1 / 6 : ℝ) * (n : ℝ) ^ (2 / 5 : ℝ)) := by
        dsimp [B]
        ring
  have hexp := hN₁ hn1 ht_bound
  have hhalf : (1 / 2 : ℝ) * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) ≤
      Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) := by
    have hp : 0 < Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) := Real.exp_pos _
    linarith
  exact hunion.trans (hexp.trans hhalf)

/-- Sublemma 6.2 (`\label{thm: PropertyP}`, `Section6.tex:45-48`): for every `ε > 0`, there
exists `n₁ : ℕ` such that under `n ≥ n₁`, `(1 / Real.log n) ^ (1 / 2 - ε) ≤ α`, `α ≤ 1 / 2`, and
`t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊`, `G(n, 1/2)` satisfies Property
$\mathscr{P}(\alpha, t)$ with probability at least `1 - 2 * exp (-n ^ (1/5))`. -/
theorem sublemma6_2_extensionProperty_prob (ε : ℝ) (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ ⦃n t : ℕ⦄ ⦃α : ℝ⦄,
      n₁ ≤ n → (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ α → α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊ →
      1 - 2 * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) ≤
        (SimpleGraph.binomialRandom (Fin n) halfProb).real
          {G : SimpleGraph (Fin n) | SatisfiesExtensionP G α t} := by
  obtain ⟨N₁, hN₁⟩ := proposition7_2_extNeighborsAdj_bad_prob ε hε
  obtain ⟨N₂, hN₂⟩ := extNeighbors_zero_bad_prob ε hε
  refine ⟨max N₁ N₂, fun n t α hn hα₁ hα₂ ht ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  let P := SimpleGraph.binomialRandom (Fin n) halfProb
  let badAdj : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) | ∃ s j : ℕ,
      ((1 ≤ s ∧ (s : ℝ) ≤ constC * Real.log n ∧ 1 ≤ j ∧ j ≤ s) ∨
        (constC * Real.log n ≤ (s : ℝ) ∧ s + 1 ≤ t ∧
          (s : ℝ) / 2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 / 2 + 2 * α) * (s : ℝ) ∧ j ≤ s)) ∧
      ∃ S : Finset (Fin n), S.card = s ∧ ∃ x ∈ S,
        ¬ InPM ((extNeighborsAdj G S x j).card : ℝ) (omegaExt n s j)
          ((n : ℝ) ^ (-(1 / 5 : ℝ)) * omegaExt n s j)}
  let badZero : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) | ∃ s j : ℕ, InExtensionRange n t α s j ∧ (s = 0 ∨ j = 0) ∧
      ∃ S : Finset (Fin n), S.card = s ∧
        ¬ InPM ((extNeighbors G S j).card : ℝ) (muExt n s j)
          ((n : ℝ) ^ (-(1 / 5 : ℝ)) * muExt n s j)}
  have hsub : {G : SimpleGraph (Fin n) | ¬ SatisfiesExtensionP G α t} ⊆ badAdj ∪ badZero := by
    intro G hG
    by_contra hnot
    have hnot_adj : G ∉ badAdj := fun h ↦ hnot (Or.inl h)
    have hnot_zero : G ∉ badZero := fun h ↦ hnot (Or.inr h)
    apply hG
    rw [satisfiesExtensionP_iff, Fintype.card_fin]
    intro s j hrange S hS
    by_cases hjs : s < j
    · have hemp_W : extNeighbors G S j = ∅ := extNeighbors_eq_empty_of_lt G hS hjs
      have hemp_Wx : ∀ x : Fin n, extNeighborsAdj G S x j = ∅ := fun x ↦ by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        rw [mem_extNeighborsAdj_iff, hemp_W] at hv
        exact Finset.notMem_empty v hv.1
      have hmu0 : muExt n s j = 0 := by
        rw [muExt_def]
        simp [Nat.choose_eq_zero_of_lt hjs]
      have homega0 : omegaExt n s j = 0 := by
        rw [omegaExt_def]
        split_ifs with h0
        · rfl
        · push Not at h0
          have hchoose : (s - 1).choose (j - 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega : s - 1 < j - 1)
          simp [hchoose]
      constructor
      · rw [hemp_W, hmu0, Finset.card_empty, Nat.cast_zero, mul_zero, inPM_iff]
        norm_num
      · intro x _
        rw [hemp_Wx x, homega0, Finset.card_empty, Nat.cast_zero, mul_zero, inPM_iff]
        norm_num
    · have hj_le : j ≤ s := not_lt.mp hjs
      by_cases h0 : s = 0 ∨ j = 0
      · constructor
        · by_contra hbad
          exact hnot_zero ⟨s, j, hrange, h0, S, hS, hbad⟩
        · intro x hx
          have hemp_Wx := extNeighborsAdj_eq_empty_of_zero G hS hx h0
          have homega0 : omegaExt n s j = 0 := by
            rw [omegaExt_def, ite_eq_left_iff.mpr (fun h ↦ (h (Or.inr h0)).elim)]
          rw [hemp_Wx, homega0, Finset.card_empty, Nat.cast_zero, mul_zero, inPM_iff]
          norm_num
      · push Not at h0
        have hs1 : 1 ≤ s := Nat.pos_of_ne_zero h0.1
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero h0.2
        have hP : (1 ≤ s ∧ (s : ℝ) ≤ constC * Real.log n ∧ 1 ≤ j ∧ j ≤ s) ∨
            (constC * Real.log n ≤ (s : ℝ) ∧ s + 1 ≤ t ∧
              (s : ℝ) / 2 ≤ (j : ℝ) ∧ (j : ℝ) ≤ (1 / 2 + 2 * α) * (s : ℝ) ∧ j ≤ s) := by
          rcases inExtensionRange_iff.mp hrange with ⟨hs_le, hjs'⟩ | ⟨hs_ge, hst, hj_lo, hj_hi⟩
          · exact Or.inl ⟨hs1, hs_le, hj1, hjs'⟩
          · exact Or.inr ⟨hs_ge, hst, hj_lo, hj_hi, hj_le⟩
        have hadj_ok : ∀ x ∈ S, InPM ((extNeighborsAdj G S x j).card : ℝ) (omegaExt n s j)
            ((n : ℝ) ^ (-(1 / 5 : ℝ)) * omegaExt n s j) := by
          intro x hx
          by_contra hbad
          exact hnot_adj ⟨s, j, hP, S, hS, x, hx, hbad⟩
        exact ⟨inPM_extNeighbors_of_extNeighborsAdj G hS hs1 hj1 hadj_ok, hadj_ok⟩
  have hbad_le : P.real {G : SimpleGraph (Fin n) | ¬ SatisfiesExtensionP G α t} ≤
      2 * Real.exp (-(n : ℝ) ^ (1 / 5 : ℝ)) := by
    have h1 := (measureReal_mono hsub (measure_ne_top P _)).trans
      (measureReal_union_le badAdj badZero)
    have h2 := hN₁ hn1 hα₁ hα₂ ht
    have h3 := hN₂ hn2 hα₁ hα₂ ht
    linarith
  have hcompl : {G : SimpleGraph (Fin n) | SatisfiesExtensionP G α t} =
      ({G : SimpleGraph (Fin n) | ¬ SatisfiesExtensionP G α t})ᶜ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_not]
  rw [hcompl, measureReal_compl (measurableSet_simpleGraph _), probReal_univ]
  linarith

end Papers.arxiv_2403_01563
