module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Girão, Eoin Hurley, "Embedding
   induced trees in sparse expanding graphs", arXiv:2406.04260,
   https://arxiv.org/abs/2406.04260. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04260.Defs
public import Papers.arxiv_2406_04260.MainEmbedding
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Graphs, Induced Size Ramsey Numbers, and Linear Induced Tree Universality

This module establishes the random-graph sparsity and degree-pruning lemmas and the qualitative
induced Ramsey, induced size Ramsey, density-universality, and random-graph universality
applications of `MainEmbedding` for Girão and Hurley (`arXiv:2406.04260`), proved entirely under
standard Lean axioms:

1. `binomialRandom_real_exists_good_subgraph_tendsto` and
   `exists_sparse_expander_graph_from_gnp`: in $G(N, d/N)$ for $d \ge 1000$, with probability
   tending to $1$ as $N \to \infty$ (hence positively for all large $N$), a random graph satisfies
   edge-count concentration, the first-moment density bound on subsets of size in $[s_0, 2 s_0]$,
   and the high-degree edge-sum bound, and deterministically prunes to a nonempty induced subgraph
   of minimum degree at least $d/32$, maximum degree at most $100 d$, and bounded subgraph average
   degree at most $12/5$ on all sets of size at most $s_0 = \lfloor N / (10^5 d^6) \rfloor$.
2. `thm_sizeramsey_qualitative`: qualitative density-universality for bounded-degree trees.
3. `thm_2coloursizeramsey_qualitative`: linear $2$-colour induced size Ramsey and induced Ramsey
   bounds for bounded-degree trees.
4. `thm_sizeramseyqcolours_qualitative`: linear $q$-colour induced size Ramsey bound.
5. `thm_random_trees_linear`: with probability tending to $1$ as $n \to \infty$, $G(n, d/n)$ with
   $d > 2^{20 \Delta}$ contains every tree of maximum degree at most $\Delta$ on at most $c n$
   vertices as an induced subgraph.
-/

public section

namespace Papers.arxiv_2406_04260

open SimpleGraph Finset MeasureTheory ProbabilityTheory Filter
open scoped ProbabilityTheory unitInterval

/-! ### 1. Elementary Combinatorial and Analytic Helpers -/

section AnalyticHelpers

private lemma choose_le_exp_pow (a b : ℕ) (hb : 0 < b) :
    (a.choose b : ℝ) ≤ (Real.exp 1 * (a : ℝ) / (b : ℝ)) ^ b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hfac_pos : (0 : ℝ) < (b.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos b)
  have hdesc : (a.choose b : ℝ) * (b.factorial : ℝ) ≤ (a : ℝ) ^ b := by
    exact_mod_cast (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
                       exact Nat.descFactorial_le_pow a b : a.choose b * b.factorial ≤ a ^ b)
  have hexp_mul : (b : ℝ) ^ b ≤ (Real.exp 1) ^ b * (b.factorial : ℝ) := by
    have h1 := (div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp (b : ℝ) (by positivity) b)
    rwa [show Real.exp (b : ℝ) = (Real.exp 1) ^ b by rw [← Real.exp_nat_mul, mul_one]] at h1
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hb_pos b)]
  calc (a.choose b : ℝ) * (b : ℝ) ^ b
      ≤ (a.choose b : ℝ) * ((Real.exp 1) ^ b * (b.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_mul (Nat.cast_nonneg _)
    _ = ((a.choose b : ℝ) * (b.factorial : ℝ)) * (Real.exp 1) ^ b := by ring
    _ ≤ (a : ℝ) ^ b * (Real.exp 1) ^ b := mul_le_mul_of_nonneg_right hdesc (by positivity)
    _ = (Real.exp 1) ^ b * (a : ℝ) ^ b := mul_comm _ _

private lemma dense_subset_term_le {N s : ℕ} {d : ℝ}
    (hd : 1000 ≤ d) (hs1 : 1 ≤ s) (hN : 1 ≤ N)
    (hs_upper : (s : ℝ) ≤ 2 * (N : ℝ) / (10 ^ 5 * d ^ 6)) :
    (N.choose s : ℝ) * (((s.choose 2).choose ((6 * s + 5) / 5) : ℕ) : ℝ) *
      (d / (N : ℝ)) ^ ((6 * s + 5) / 5) ≤ (1 / 2 : ℝ) ^ s := by
  set m : ℕ := (6 * s + 5) / 5
  have hm_pos : 0 < m := by omega
  have h5m : 6 * s ≤ 5 * m := by omega
  have hm_real : (6 / 5 : ℝ) * (s : ℝ) ≤ (m : ℝ) := by
    have h : (6 * s : ℝ) ≤ (5 * m : ℝ) := by exact_mod_cast h5m
    linarith
  have hd_pos : (0 : ℝ) < d := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hchoose2 : (s.choose 2 : ℝ) ≤ (s : ℝ) ^ 2 / 2 := by
    have hnat : 2 * s.choose 2 ≤ s * s := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd]
      exact Nat.mul_le_mul_left s (Nat.sub_le s 1)
    have hreal : (2 : ℝ) * (s.choose 2 : ℝ) ≤ (s : ℝ) * (s : ℝ) := by exact_mod_cast hnat
    nlinarith
  set base : ℝ := 5 * Real.exp 1 / 12 * ((s : ℝ) * d / (N : ℝ))
  have hs_div_N : (s : ℝ) / (N : ℝ) ≤ 2 / (10 ^ 5 * d ^ 6) := by
    rw [div_le_iff₀ hN_pos]; linarith [show 2 * (N : ℝ) / (10 ^ 5 * d ^ 6) =
      2 / (10 ^ 5 * d ^ 6) * (N : ℝ) by ring]
  have hbase_le_one : base ≤ 1 := by
    have hsd : (s : ℝ) * d / (N : ℝ) ≤ 2 / (10 ^ 5 * d ^ 5) := by
      calc (s : ℝ) * d / (N : ℝ) = ((s : ℝ) / (N : ℝ)) * d := by ring
        _ ≤ (2 / (10 ^ 5 * d ^ 6)) * d := mul_le_mul_of_nonneg_right hs_div_N hd_pos.le
        _ = 2 / (10 ^ 5 * d ^ 5) := by field_simp
    have hd5 : (1 : ℝ) ≤ d ^ 5 := one_le_pow₀ (by linarith)
    have hsd1 : (s : ℝ) * d / (N : ℝ) ≤ 2 / 10 ^ 5 :=
      hsd.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith))
    calc base = (5 * Real.exp 1 / 12) * ((s : ℝ) * d / (N : ℝ)) := rfl
      _ ≤ (5 / 4) * (2 / 10 ^ 5) := mul_le_mul (by linarith) hsd1 (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  have hterm_le : Real.exp 1 * (s.choose 2 : ℝ) / (m : ℝ) * (d / (N : ℝ)) ≤ base := by
    have hdiv : (s.choose 2 : ℝ) / (m : ℝ) ≤ 5 * (s : ℝ) / 12 := by
      rw [div_le_iff₀ hm_rpos]
      calc (s.choose 2 : ℝ) ≤ (s : ℝ) ^ 2 / 2 := hchoose2
        _ = 5 * (s : ℝ) / 12 * ((6 / 5 : ℝ) * (s : ℝ)) := by ring
        _ ≤ 5 * (s : ℝ) / 12 * (m : ℝ) := mul_le_mul_of_nonneg_left hm_real (by positivity)
    have h1' : Real.exp 1 * (s.choose 2 : ℝ) / (m : ℝ) ≤ 5 * Real.exp 1 / 12 * (s : ℝ) := by
      calc Real.exp 1 * (s.choose 2 : ℝ) / (m : ℝ) = Real.exp 1 * ((s.choose 2 : ℝ) / (m : ℝ)) := by
            ring
        _ ≤ Real.exp 1 * (5 * (s : ℝ) / 12) := mul_le_mul_of_nonneg_left hdiv he_pos.le
        _ = 5 * Real.exp 1 / 12 * (s : ℝ) := by ring
    exact (mul_le_mul_of_nonneg_right h1' (by positivity)).trans_eq (by simp only [base]; ring)
  have hmain_le : (N.choose s : ℝ) * ((s.choose 2).choose m : ℝ) * (d / (N : ℝ)) ^ m ≤
      (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s * base ^ m := by
    calc (N.choose s : ℝ) * ((s.choose 2).choose m : ℝ) * (d / (N : ℝ)) ^ m
        ≤ (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s *
            ((Real.exp 1 * (s.choose 2 : ℝ) / (m : ℝ)) ^ m * (d / (N : ℝ)) ^ m) := by
          rw [mul_assoc]
          exact mul_le_mul (choose_le_exp_pow N s hs1)
            (mul_le_mul_of_nonneg_right (choose_le_exp_pow (s.choose 2) m hm_pos) (by positivity))
            (by positivity) (by positivity)
      _ = (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s *
            (Real.exp 1 * (s.choose 2 : ℝ) / (m : ℝ) * (d / (N : ℝ))) ^ m := by rw [← mul_pow]
      _ ≤ (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s * base ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hterm_le m) (by positivity)
  suffices hpow5 : ((Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s * base ^ m) ^ 5 ≤
      ((1 / 2 : ℝ) ^ s) ^ 5 from
    hmain_le.trans (le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hpow5)
  have hinner : (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ 5 * base ^ 6 ≤ (1 / 2 : ℝ) ^ 5 := by
    have hident : (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ 5 * base ^ 6 =
        (Real.exp 1) ^ 11 * (5 / 12 : ℝ) ^ 6 * ((s : ℝ) / (N : ℝ) * d ^ 6) := by
      simp only [base]; field_simp
    rw [hident]
    have hsd6 : (s : ℝ) / (N : ℝ) * d ^ 6 ≤ 2 / 10 ^ 5 :=
      (mul_le_mul_of_nonneg_right hs_div_N (by positivity)).trans_eq (by field_simp)
    calc (Real.exp 1) ^ 11 * (5 / 12 : ℝ) ^ 6 * ((s : ℝ) / (N : ℝ) * d ^ 6)
        ≤ (3 : ℝ) ^ 11 * (5 / 12 : ℝ) ^ 6 * (2 / 10 ^ 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he_pos.le he_lt.le 11)
            (by positivity)) hsd6 (by positivity) (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ 5 := by norm_num
  calc ((Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s * base ^ m) ^ 5
      = (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ (5 * s) * base ^ (5 * m) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm s 5, mul_comm m 5]
    _ ≤ (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ (5 * s) * base ^ (6 * s) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hbase_le_one h5m)
          (by positivity)
    _ = ((Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ 5 * base ^ 6) ^ s := by
        rw [pow_mul, pow_mul, ← mul_pow]
    _ ≤ ((1 / 2 : ℝ) ^ 5) ^ s := pow_le_pow_left₀ (by positivity) hinner s
    _ = ((1 / 2 : ℝ) ^ s) ^ 5 := by rw [← pow_mul, ← pow_mul, mul_comm]

private lemma sum_half_pow_Icc_le (a b : ℕ) :
    ∑ s ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ s ≤ 2 * (1 / 2 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · have hsum : ∑ k ∈ Finset.range (b + 1 - a), (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (b + 1 - a) := by positivity
      have heq : ((1 / 2 : ℝ) ^ (b + 1 - a) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (b + 1 - a) := by ring
      linarith
    have hreidx : ∑ s ∈ Finset.Icc a b, (1 / 2 : ℝ) ^ s =
        (1 / 2 : ℝ) ^ a * ∑ k ∈ Finset.range (b + 1 - a), (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun s _ ↦ s - a) (fun s hs ↦ by rw [Finset.mem_Icc] at hs; simp; omega)
        (fun s₁ hs₁ s₂ hs₂ h ↦ by rw [Finset.mem_Icc] at hs₁ hs₂; omega)
        (fun k hk ↦ ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩,
          by omega⟩)
        (fun s hs ↦ by rw [Finset.mem_Icc] at hs; rw [← pow_add, Nat.add_sub_cancel' hs.1])
    rw [hreidx]; linarith [mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (1 / 2) ^ a)]
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]; positivity

end AnalyticHelpers

/-! ### 2. Random Graph Sparsity and Concentration Estimates -/

section RandomEstimates

private lemma integral_finset_sum_simple {V ι : Type*} [Finite V] {p : unitInterval}
    (s : Finset ι) {f : ι → SimpleGraph V → ℝ} :
    ∫ G, (∑ i ∈ s, f i G) ∂G(V, p) = ∑ i ∈ s, ∫ G, f i G ∂G(V, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (SimpleGraph.integrable_binomialRandom_of_finite _ _)
      (SimpleGraph.integrable_binomialRandom_of_finite _ _), ih]

private lemma hasLaw_edgeSet_ncard_binomialRandom {V : Type*} [Fintype V] (p : unitInterval) :
    HasLaw (fun G : SimpleGraph V ↦ G.edgeSet.ncard) Bin((Fintype.card V).choose 2, p) G(V, p) := by
  refine ⟨(SimpleGraph.measurable_of_fintype_simpleGraph _).aemeasurable,
    Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  rw [map_measureReal_apply (SimpleGraph.measurable_of_fintype_simpleGraph _)
      (measurableSet_singleton k), ProbabilityTheory.binomial_real_singleton]
  change (G(V, p)).real {G : SimpleGraph V | G.edgeSet.ncard = k} = _
  rw [SimpleGraph.binomialRandom_real_edgeSet_ncard_eq (V := V) p k]
  split_ifs with hle
  · rfl
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle)]

private lemma edge_count_bad_prob_le {N : ℕ} {d : ℝ} {p : unitInterval}
    (hd : 1000 ≤ d) (hN : 4 ≤ N) (hp : (p : ℝ) = d / (N : ℝ)) :
    (G(Fin N, p)).real {G : SimpleGraph (Fin N) |
        (G.edgeSet.ncard : ℝ) < d * (N : ℝ) / 4 ∨ d * (N : ℝ) < (G.edgeSet.ncard : ℝ)} ≤
      Real.exp (-((N : ℝ) - 1) * d / 36) + Real.exp (-((N : ℝ) - 1) * d / 6) := by
  have hlaw := hasLaw_edgeSet_ncard_binomialRandom (V := Fin N) p
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hmu : (p : ℝ) * (((Fintype.card (Fin N)).choose 2 : ℕ) : ℝ) = ((N : ℝ) - 1) * d / 2 := by
    rw [Fintype.card_fin, hp]
    have hch : (N.choose 2 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      have hnat : 2 * N.choose 2 = N * (N - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]
      have hcast : (2 : ℝ) * (N.choose 2 : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hcast; linarith
    rw [hch]; field_simp
  have hlow := (measureReal_mono (h₂ := measure_ne_top _ _) (fun G hG ↦ by
      simp only [Set.mem_ofPred_eq] at hG ⊢; rw [hmu]
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith : {G : SimpleGraph (Fin N) | (G.edgeSet.ncard : ℝ) < d * (N : ℝ) / 4} ⊆
        {G | (G.edgeSet.ncard : ℝ) ≤ (1 - (1 / 3 : ℝ)) *
          ((p : ℝ) * (((Fintype.card (Fin N)).choose 2 : ℕ) : ℝ))})).trans
    (ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hlaw
      (δ := 1 / 3) (by norm_num))
  have hhigh := (measureReal_mono (h₂ := measure_ne_top _ _) (fun G hG ↦ by
      simp only [Set.mem_ofPred_eq] at hG ⊢; rw [hmu]; nlinarith :
      {G : SimpleGraph (Fin N) | d * (N : ℝ) < (G.edgeSet.ncard : ℝ)} ⊆
        {G | (1 + (1 : ℝ)) * ((p : ℝ) * (((Fintype.card (Fin N)).choose 2 : ℕ) : ℝ)) ≤
          (G.edgeSet.ncard : ℝ)})).trans
    (ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial hlaw
      (δ := 1) (by norm_num) (by norm_num))
  rw [hmu] at hlow hhigh
  have hlow' : (G(Fin N, p)).real {G : SimpleGraph (Fin N) |
      (G.edgeSet.ncard : ℝ) < d * (N : ℝ) / 4} ≤ Real.exp (-((N : ℝ) - 1) * d / 36) := by
    convert hlow using 2; ring
  have hhigh' : (G(Fin N, p)).real {G : SimpleGraph (Fin N) |
      d * (N : ℝ) < (G.edgeSet.ncard : ℝ)} ≤ Real.exp (-((N : ℝ) - 1) * d / 6) := by
    convert hhigh using 2; ring
  exact (measureReal_union_le _ _).trans (add_le_add hlow' hhigh')

private lemma dense_subgraph_bad_prob_le {N s₀ : ℕ} {d : ℝ} {p : unitInterval}
    (hd : 1000 ≤ d) (hs₀ : 1 ≤ s₀) (hN : 1 ≤ N)
    (hs₀_le : (s₀ : ℝ) ≤ (N : ℝ) / (10 ^ 5 * d ^ 6)) (hp : (p : ℝ) = d / (N : ℝ)) :
    (G(Fin N, p)).real {G : SimpleGraph (Fin N) |
        ∃ S : Finset (Fin N), s₀ ≤ S.card ∧ S.card ≤ 2 * s₀ ∧
          (6 / 5 : ℝ) * (S.card : ℝ) < ((G.induce (S : Set (Fin N))).edgeSet.ncard : ℝ)} ≤
      2 * (1 / 2 : ℝ) ^ s₀ := by
  classical
  let E_S (S : Finset (Fin N)) : Finset (Sym2 (Fin N)) :=
    (⊤ : SimpleGraph (S : Set (Fin N))).edgeFinset.image (Sym2.map Subtype.val)
  have hE_S_card : ∀ S : Finset (Fin N), (E_S S).card = S.card.choose 2 := fun S ↦ by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    simp
  have hsub_union : {G : SimpleGraph (Fin N) |
      ∃ S : Finset (Fin N), s₀ ≤ S.card ∧ S.card ≤ 2 * s₀ ∧
        (6 / 5 : ℝ) * (S.card : ℝ) < ((G.induce (S : Set (Fin N))).edgeSet.ncard : ℝ)} ⊆
      ⋃ s ∈ Finset.Icc s₀ (2 * s₀),
      ⋃ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
      ⋃ F ∈ (E_S S).powersetCard ((6 * s + 5) / 5),
        {G : SimpleGraph (Fin N) | SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin N))) ≤ G} := by
    rintro G ⟨S, hs1, hs2, hdense⟩
    set s := S.card
    have hm_le : (6 * s + 5) / 5 ≤ (G.induce (S : Set (Fin N))).edgeSet.ncard := by
      have hreal : ((6 * s : ℕ) : ℝ) <
          ((5 * (G.induce (S : Set (Fin N))).edgeSet.ncard : ℕ) : ℝ) := by
        push_cast
        calc (6 : ℝ) * (s : ℝ) = 5 * ((6 / 5 : ℝ) * (s : ℝ)) := by ring
          _ < 5 * ((G.induce (S : Set (Fin N))).edgeSet.ncard : ℝ) :=
              mul_lt_mul_of_pos_left hdense (by norm_num)
      have hgt : 6 * s < 5 * (G.induce (S : Set (Fin N))).edgeSet.ncard := by exact_mod_cast hreal
      omega
    let G_S_edges : Finset (Sym2 (Fin N)) :=
      (G.induce (S : Set (Fin N))).edgeFinset.image (Sym2.map Subtype.val)
    have hGS_card : G_S_edges.card = (G.induce (S : Set (Fin N))).edgeSet.ncard := by
      rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    have hGS_sub : G_S_edges ⊆ E_S S :=
      Finset.image_subset_image (SimpleGraph.edgeFinset_mono le_top)
    obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq (hGS_card ▸ hm_le)
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hs1, hs2⟩)
      (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩)
        (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨hFsub.trans hGS_sub, hFcard⟩) ?_))
    intro u v ⟨huvF, _⟩
    rcases Finset.mem_image.mp (hFsub huvF) with ⟨e', he', heq⟩
    induction e' using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he'
      change s(a.1, b.1) = s(u, v) at heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he'
      · exact he'.symm
  calc (G(Fin N, p)).real {G : SimpleGraph (Fin N) |
        ∃ S : Finset (Fin N), s₀ ≤ S.card ∧ S.card ≤ 2 * s₀ ∧
          (6 / 5 : ℝ) * (S.card : ℝ) < ((G.induce (S : Set (Fin N))).edgeSet.ncard : ℝ)}
      ≤ (G(Fin N, p)).real (⋃ s ∈ Finset.Icc s₀ (2 * s₀),
          ⋃ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
          ⋃ F ∈ (E_S S).powersetCard ((6 * s + 5) / 5),
            {G : SimpleGraph (Fin N) | SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin N))) ≤ G}) :=
        measureReal_mono (h₂ := measure_ne_top _ _) hsub_union
    _ ≤ ∑ s ∈ Finset.Icc s₀ (2 * s₀),
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
            ∑ F ∈ (E_S S).powersetCard ((6 * s + 5) / 5),
              (G(Fin N, p)).real {G : SimpleGraph (Fin N) |
                SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin N))) ≤ G} :=
        (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
            measureReal_biUnion_finset_le _ _))
    _ = ∑ s ∈ Finset.Icc s₀ (2 * s₀),
          (N.choose s : ℝ) * (((s.choose 2).choose ((6 * s + 5) / 5) : ℕ) : ℝ) *
            (d / (N : ℝ)) ^ ((6 * s + 5) / 5) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hS_term : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard s,
            ∑ F ∈ (E_S S).powersetCard ((6 * s + 5) / 5),
              (G(Fin N, p)).real {G : SimpleGraph (Fin N) |
                SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin N))) ≤ G} =
            (((s.choose 2).choose ((6 * s + 5) / 5) : ℕ) : ℝ) *
              (d / (N : ℝ)) ^ ((6 * s + 5) / 5) := fun S hS ↦ by
          have hF_term : ∀ F ∈ (E_S S).powersetCard ((6 * s + 5) / 5),
              (G(Fin N, p)).real {G : SimpleGraph (Fin N) |
                SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin N))) ≤ G} =
              (d / (N : ℝ)) ^ ((6 * s + 5) / 5) := fun F hF ↦ by
            rcases Finset.mem_powersetCard.mp hF with ⟨hFsub, hFcard⟩
            rw [SimpleGraph.binomialRandom_real_le p (Set.toFinite _), hp]
            have hdisj : Disjoint (F : Set (Sym2 (Fin N))) Sym2.diagSet :=
              Set.disjoint_left.mpr fun e he hdiag ↦ by
                rcases Finset.mem_image.mp (hFsub he) with ⟨e', he', rfl⟩
                induction e' using Sym2.ind with
                | _ u v =>
                  exact (SimpleGraph.mem_edgeFinset.mp he')
                    (Subtype.ext (Sym2.mk_isDiag_iff.mp hdiag))
            rw [SimpleGraph.edgeSet_fromEdgeSet, hdisj.sdiff_eq_left, Set.ncard_coe_finset, hFcard]
          rw [Finset.sum_congr rfl hF_term, Finset.sum_const, Finset.card_powersetCard,
            hE_S_card S, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hS_term, Finset.sum_const, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ s ∈ Finset.Icc s₀ (2 * s₀), (1 / 2 : ℝ) ^ s := Finset.sum_le_sum fun s hs ↦ by
        rcases Finset.mem_Icc.mp hs with ⟨hs1, hs2⟩
        have h1 : (s : ℝ) ≤ 2 * (s₀ : ℝ) := by exact_mod_cast hs2
        exact dense_subset_term_le hd (hs₀.trans hs1) hN (by rw [mul_div_assoc]; linarith)
    _ ≤ 2 * (1 / 2 : ℝ) ^ s₀ := sum_half_pow_Icc_le s₀ (2 * s₀)

private lemma high_degree_sum_bad_prob_le {N : ℕ} {d : ℝ} {p : unitInterval}
    [∀ G : SimpleGraph (Fin N), DecidableRel G.Adj]
    (hd : 1000 ≤ d) (hN : 4 ≤ N) (hp : (p : ℝ) = d / (N : ℝ)) :
    (G(Fin N, p)).real {G : SimpleGraph (Fin N) |
        d * (N : ℝ) / 6 <
          ∑ v : Fin N, if 100 * d < (G.degree v : ℝ) then (G.degree v : ℝ) else 0} ≤
      256 * d / (N : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < d := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let f : ℕ → ℝ := fun k ↦ if 100 * d < (k : ℝ) then (k : ℝ) else 0
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by simp only [f]; split_ifs <;> positivity
  have hf_le_self : ∀ k, f k ≤ (k : ℝ) := fun k ↦ by
    simp only [f]; split_ifs; exacts [le_rfl, Nat.cast_nonneg k]
  have hf_mono : Monotone f := fun a b hab ↦ by
    have hab_r : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    simp only [f]; split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) b]
  let X : SimpleGraph (Fin N) → ℝ := fun G ↦ ∑ v : Fin N, f (G.degree v)
  let μ : ℝ := ∫ G, X G ∂G(Fin N, p)
  have hsub_d : ∀ k : ℕ, ((N - k : ℕ) : ℝ) * (d / (N : ℝ)) ≤ d := fun k ↦
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N k)) (by positivity)).trans_eq
      (by field_simp)
  have hsum_deg_sq :
      ∫ G, (∑ v : Fin N, (G.degree v : ℝ) ^ 2) ∂G(Fin N, p) ≤ 2 * d ^ 2 * (N : ℝ) := by
    rw [SimpleGraph.integral_sum_degree_sq_binomialRandom (V := Fin N) p, Fintype.card_fin, hp]
    have h3 : ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) * (d / (N : ℝ)) ^ 2 ≤ d ^ 2 := by
      have : ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) * (d / (N : ℝ)) ^ 2 =
          (((N - 1 : ℕ) : ℝ) * (d / (N : ℝ))) * (((N - 2 : ℕ) : ℝ) * (d / (N : ℝ))) := by ring
      rw [this]; nlinarith [mul_le_mul (hsub_d 1) (hsub_d 2) (by positivity) hd_pos.le]
    have hinner : ((N - 1 : ℕ) : ℝ) * (d / (N : ℝ)) +
        ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) * (d / (N : ℝ)) ^ 2 ≤ 2 * d ^ 2 := by
      nlinarith [hsub_d 1]
    exact (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg N)).trans_eq (by ring)
  have hμ_le : μ ≤ d * (N : ℝ) / 50 := by
    have hpt : ∀ G, X G ≤ (∑ v : Fin N, (G.degree v : ℝ) ^ 2) / (100 * d) := fun G ↦ by
      rw [Finset.sum_div]; refine Finset.sum_le_sum fun v _ ↦ ?_
      simp only [f]; split_ifs with hk
      · rw [le_div_iff₀ (by positivity)]; nlinarith
      · positivity
    calc μ ≤ ∫ G, (∑ v : Fin N, (G.degree v : ℝ) ^ 2) / (100 * d) ∂G(Fin N, p) :=
          integral_mono (SimpleGraph.integrable_binomialRandom_of_finite _ _)
            (SimpleGraph.integrable_binomialRandom_of_finite _ _) hpt
      _ = (∫ G, (∑ v : Fin N, (G.degree v : ℝ) ^ 2) ∂G(Fin N, p)) / (100 * d) := integral_div _ _
      _ ≤ (2 * d ^ 2 * (N : ℝ)) / (100 * d) :=
          div_le_div_of_nonneg_right hsum_deg_sq (by positivity)
      _ = d * (N : ℝ) / 50 := by field_simp; ring
  have hoff : ∀ u v : Fin N, u ≠ v →
      ∫ G, f (G.degree u) * f (G.degree v) ∂G(Fin N, p) ≤
        (∫ G, f (G.degree u) ∂G(Fin N, p)) * (∫ G, f (G.degree v) ∂G(Fin N, p)) +
          (p : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * (p : ℝ)) ^ 2 := by
    intro u v huv
    let R : Finset (Fin N) := (Finset.univ.erase u).erase v
    let deg' : Fin N → SimpleGraph (Fin N) → ℕ := fun x G ↦ (R.filter fun w ↦ G.Adj x w).card
    have hdeg'_le : ∀ x G, deg' x G ≤ G.degree x := fun x G ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw ↦
        (SimpleGraph.mem_neighborFinset G x w).mpr (Finset.mem_filter.mp hw).2
    have hpt_uv : ∀ G, f (G.degree u) * f (G.degree v) ≤ f (deg' u G) * f (deg' v G) +
        (if G.Adj u v then (G.degree u : ℝ) * (G.degree v : ℝ) else 0) := fun G ↦ by
      by_cases hadj : G.Adj u v
      · simp only [hadj, ↓reduceIte]
        linarith [mul_le_mul (hf_le_self (G.degree u)) (hf_le_self (G.degree v)) (hf_nn _)
          (Nat.cast_nonneg _), mul_nonneg (hf_nn (deg' u G)) (hf_nn (deg' v G))]
      · simp only [hadj, ↓reduceIte, add_zero]
        have hdu : G.degree u = deg' u G := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, R, Finset.mem_erase,
            Finset.mem_univ, and_true]
          exact ⟨fun hw ↦ ⟨⟨fun h ↦ hadj (h ▸ hw), (G.ne_of_adj hw).symm⟩, hw⟩, fun h ↦ h.2⟩
        have hdv : G.degree v = deg' v G := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, R, Finset.mem_erase,
            Finset.mem_univ, and_true]
          exact ⟨fun hw ↦ ⟨⟨(G.ne_of_adj hw).symm, fun h ↦ hadj (h ▸ hw).symm⟩, hw⟩, fun h ↦ h.2⟩
        rw [hdu, hdv]
    let Eu : Set (Sym2 (Fin N)) := {e | ∃ w ∈ R, e = s(u, w)}
    let Ev : Set (Sym2 (Fin N)) := {e | ∃ w ∈ R, e = s(v, w)}
    have hdisj : Disjoint Eu Ev := Set.disjoint_left.mpr fun e ⟨w₁, _, h1⟩ ⟨w₂, hw₂, h2⟩ ↦ by
      rcases Sym2.eq_iff.mp (h1.symm.trans h2) with ⟨huv', _⟩ | ⟨huw, _⟩
      · exact huv huv'
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hw₂).2).1 huw.symm
    let gu : Set (Sym2 (Fin N)) → ℝ := fun S ↦ f (R.filter fun w ↦ s(u, w) ∈ S).card
    let gv : Set (Sym2 (Fin N)) → ℝ := fun S ↦ f (R.filter fun w ↦ s(v, w) ∈ S).card
    have hcomp_u : ∀ S, f (deg' u (SimpleGraph.fromEdgeSet S)) = gu (S ∩ Eu) := fun S ↦ by
      simp only [gu, deg']; congr 2; ext w
      simp only [Finset.mem_filter, SimpleGraph.fromEdgeSet_adj, Set.mem_inter_iff, Eu,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨hwR, hS, _⟩ ↦ ⟨hwR, hS, w, hwR, rfl⟩,
        fun ⟨hwR, hS, _⟩ ↦ ⟨hwR, hS, (Finset.mem_erase.mp (Finset.mem_erase.mp hwR).2).1.symm⟩⟩
    have hcomp_v : ∀ S, f (deg' v (SimpleGraph.fromEdgeSet S)) = gv (S ∩ Ev) := fun S ↦ by
      simp only [gv, deg']; congr 2; ext w
      simp only [Finset.mem_filter, SimpleGraph.fromEdgeSet_adj, Set.mem_inter_iff, Ev,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨hwR, hS, _⟩ ↦ ⟨hwR, hS, w, hwR, rfl⟩,
        fun ⟨hwR, hS, _⟩ ↦ ⟨hwR, hS, (Finset.mem_erase.mp hwR).1.symm⟩⟩
    have hindep := (ProbabilityTheory.indepFun_inter_setBernoulli
      (Sym2.diagSetᶜ : Set (Sym2 (Fin N))) p hdisj).comp
      (Measurable.of_discrete (f := gu)) (Measurable.of_discrete (f := gv))
    have hprod_eq : ∫ G, f (deg' u G) * f (deg' v G) ∂G(Fin N, p) =
        (∫ G, f (deg' u G) ∂G(Fin N, p)) * (∫ G, f (deg' v G) ∂G(Fin N, p)) := by
      rw [SimpleGraph.binomialRandom_eq_map]
      have hfm : AEMeasurable (SimpleGraph.fromEdgeSet (V := Fin N))
          setBer((Sym2.diagSetᶜ : Set (Sym2 (Fin N))), p) :=
        SimpleGraph.measurable_fromEdgeSet.aemeasurable
      rw [integral_map hfm (SimpleGraph.measurable_of_fintype_simpleGraph _).aestronglyMeasurable,
        integral_map hfm (SimpleGraph.measurable_of_fintype_simpleGraph _).aestronglyMeasurable,
        integral_map hfm (SimpleGraph.measurable_of_fintype_simpleGraph _).aestronglyMeasurable]
      simp_rw [hcomp_u, hcomp_v]
      exact ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hindep
        ((Measurable.of_discrete (f := gu)).comp
          (ProbabilityTheory.measurable_inter_const Eu)).aestronglyMeasurable
        ((Measurable.of_discrete (f := gv)).comp
          (ProbabilityTheory.measurable_inter_const Ev)).aestronglyMeasurable
    have hle_u := integral_mono (SimpleGraph.integrable_binomialRandom_of_finite _ p)
      (SimpleGraph.integrable_binomialRandom_of_finite _ p) (fun G ↦ hf_mono (hdeg'_le u G))
    have hle_v := integral_mono (SimpleGraph.integrable_binomialRandom_of_finite _ p)
      (SimpleGraph.integrable_binomialRandom_of_finite _ p) (fun G ↦ hf_mono (hdeg'_le v G))
    have hint_adj := SimpleGraph.integral_adj_degree_mul_binomialRandom (V := Fin N) huv p
    rw [Fintype.card_fin] at hint_adj
    calc ∫ G, f (G.degree u) * f (G.degree v) ∂G(Fin N, p)
        ≤ (∫ G, f (deg' u G) * f (deg' v G) ∂G(Fin N, p)) +
            ∫ G, (if G.Adj u v then (G.degree u : ℝ) * (G.degree v : ℝ) else 0) ∂G(Fin N, p) := by
          rw [← integral_add (SimpleGraph.integrable_binomialRandom_of_finite _ _)
            (SimpleGraph.integrable_binomialRandom_of_finite _ _)]
          exact integral_mono (SimpleGraph.integrable_binomialRandom_of_finite _ _)
            (SimpleGraph.integrable_binomialRandom_of_finite _ _) hpt_uv
      _ = (∫ G, f (deg' u G) ∂G(Fin N, p)) * (∫ G, f (deg' v G) ∂G(Fin N, p)) +
            (p : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * (p : ℝ)) ^ 2 := by rw [hprod_eq, hint_adj]
      _ ≤ (∫ G, f (G.degree u) ∂G(Fin N, p)) * (∫ G, f (G.degree v) ∂G(Fin N, p)) +
            (p : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * (p : ℝ)) ^ 2 :=
          add_le_add (mul_le_mul hle_u hle_v (integral_nonneg fun _ ↦ hf_nn _)
            ((integral_nonneg fun _ ↦ hf_nn _).trans hle_u)) le_rfl
  have hEX2 : ∫ G, (X G) ^ 2 ∂G(Fin N, p) ≤ μ ^ 2 + 4 * d ^ 3 * (N : ℝ) := by
    have hsq_eq : ∀ G, (X G) ^ 2 = (∑ u : Fin N, f (G.degree u) ^ 2) +
        ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u, f (G.degree u) * f (G.degree v) := fun G ↦ by
      simp only [X, sq, Finset.sum_mul_sum]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦
        (Finset.add_sum_erase _ (fun v ↦ f (G.degree u) * f (G.degree v)) (Finset.mem_univ u)).symm
    have hμ_eq : μ = ∑ u : Fin N, ∫ G, f (G.degree u) ∂G(Fin N, p) := integral_finset_sum_simple _
    have hdiag : ∫ G, (∑ u : Fin N, f (G.degree u) ^ 2) ∂G(Fin N, p) ≤ 2 * d ^ 2 * (N : ℝ) :=
      (integral_mono (SimpleGraph.integrable_binomialRandom_of_finite _ _)
        (SimpleGraph.integrable_binomialRandom_of_finite _ _) fun G ↦
          Finset.sum_le_sum fun u _ ↦ pow_le_pow_left₀ (hf_nn _) (hf_le_self _) 2).trans hsum_deg_sq
    have hoff_sum : ∫ G, (∑ u : Fin N, ∑ v ∈ Finset.univ.erase u,
          f (G.degree u) * f (G.degree v)) ∂G(Fin N, p) ≤
        μ ^ 2 + (N : ℝ) * (N : ℝ) * ((p : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * (p : ℝ)) ^ 2) := by
      rw [integral_finset_sum_simple]
      calc ∑ u : Fin N, ∫ G, (∑ v ∈ Finset.univ.erase u,
              f (G.degree u) * f (G.degree v)) ∂G(Fin N, p)
          = ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u,
              ∫ G, f (G.degree u) * f (G.degree v) ∂G(Fin N, p) :=
            Finset.sum_congr rfl fun _ _ ↦ integral_finset_sum_simple _
        _ ≤ ∑ u : Fin N, ∑ v ∈ Finset.univ.erase u,
              ((∫ G, f (G.degree u) ∂G(Fin N, p)) * (∫ G, f (G.degree v) ∂G(Fin N, p)) +
                (p : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * (p : ℝ)) ^ 2) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦
              hoff u v (Finset.mem_erase.mp hv).1.symm
        _ = (∑ u : Fin N, ∑ v ∈ Finset.univ.erase u,
              (∫ G, f (G.degree u) ∂G(Fin N, p)) * (∫ G, f (G.degree v) ∂G(Fin N, p))) +
            ∑ u : Fin N, ∑ _v ∈ Finset.univ.erase u,
              (p : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * (p : ℝ)) ^ 2 := by simp_rw [Finset.sum_add_distrib]
        _ ≤ μ ^ 2 + (N : ℝ) * (N : ℝ) * ((p : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * (p : ℝ)) ^ 2) := by
            refine add_le_add ?_ ?_
            · rw [hμ_eq, sq, Finset.sum_mul_sum]
              exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.erase_subset u _) fun _ _ _ ↦
                  mul_nonneg (integral_nonneg fun _ ↦ hf_nn _) (integral_nonneg fun _ ↦ hf_nn _)
            · simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (Nat.cast_le.mpr (Nat.sub_le N 1)) (Nat.cast_nonneg N))
                (mul_nonneg p.2.1 (sq_nonneg _))
    have hconst : (N : ℝ) * (N : ℝ) * ((p : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * (p : ℝ)) ^ 2) ≤
        2 * d ^ 3 * (N : ℝ) := by
      rw [hp]
      have h1d : (1 + ((N - 2 : ℕ) : ℝ) * (d / (N : ℝ))) ^ 2 ≤ (1 + d) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith [hsub_d 2]) 2
      have hNNp : (N : ℝ) * (N : ℝ) * (d / (N : ℝ)) = d * (N : ℝ) := by field_simp
      calc (N : ℝ) * (N : ℝ) * (d / (N : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * (d / (N : ℝ))) ^ 2)
          = d * (N : ℝ) * (1 + ((N - 2 : ℕ) : ℝ) * (d / (N : ℝ))) ^ 2 := by rw [← hNNp]; ring
        _ ≤ d * (N : ℝ) * (1 + d) ^ 2 := mul_le_mul_of_nonneg_left h1d (by positivity)
        _ ≤ d * (N : ℝ) * (2 * d ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = 2 * d ^ 3 * (N : ℝ) := by ring
    have hsplit : ∫ G, (X G) ^ 2 ∂G(Fin N, p) =
        (∫ G, (∑ u : Fin N, f (G.degree u) ^ 2) ∂G(Fin N, p)) +
        ∫ G, (∑ u : Fin N, ∑ v ∈ Finset.univ.erase u,
          f (G.degree u) * f (G.degree v)) ∂G(Fin N, p) := by
      rw [← integral_add (SimpleGraph.integrable_binomialRandom_of_finite _ _)
        (SimpleGraph.integrable_binomialRandom_of_finite _ _)]
      exact integral_congr_ae (Filter.Eventually.of_forall hsq_eq)
    have hd23 : d ^ 2 * (N : ℝ) ≤ d ^ 3 * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg N)
    rw [hsplit]; linarith
  have hvar : ∫ G, (X G - μ) ^ 2 ∂G(Fin N, p) ≤ 4 * d ^ 3 * (N : ℝ) := by
    have hexp : ∫ G, (X G - μ) ^ 2 ∂G(Fin N, p) = (∫ G, (X G) ^ 2 ∂G(Fin N, p)) - μ ^ 2 := by
      have hsq : ∀ G, (X G - μ) ^ 2 = (X G) ^ 2 - 2 * μ * X G + μ ^ 2 := fun _ ↦ by ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hsq),
        integral_add (SimpleGraph.integrable_binomialRandom_of_finite _ _) (integrable_const _),
        integral_sub (SimpleGraph.integrable_binomialRandom_of_finite _ _)
          (SimpleGraph.integrable_binomialRandom_of_finite _ _),
        integral_const_mul, integral_const, probReal_univ, one_smul]
      change (∫ G, (X G) ^ 2 ∂G(Fin N, p)) - 2 * μ * μ + μ ^ 2 = _; ring
    linarith
  set c : ℝ := (d * (N : ℝ) / 8) ^ 2
  have hc_pos : 0 < c := by positivity
  have hsub_ev : {G : SimpleGraph (Fin N) | d * (N : ℝ) / 6 < X G} ⊆
      {G : SimpleGraph (Fin N) | c ≤ (X G - μ) ^ 2} := fun G hG ↦ by
    simp only [Set.mem_ofPred_eq] at hG ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith [mul_pos hd_pos hN_pos]) 2
  have hmarkov : c * (G(Fin N, p)).real {G : SimpleGraph (Fin N) | c ≤ (X G - μ) ^ 2} ≤
      ∫ G, (X G - μ) ^ 2 ∂G(Fin N, p) := by
    simpa [Measure.real] using mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun G ↦ sq_nonneg (X G - μ))
      (SimpleGraph.integrable_binomialRandom_of_finite _ _) c
  have hle_c := (mul_le_mul_of_nonneg_left (measureReal_mono (h₂ := measure_ne_top _ _) hsub_ev)
    hc_pos.le).trans (hmarkov.trans hvar)
  rw [← le_div_iff₀' hc_pos] at hle_c
  exact hle_c.trans_eq (by simp only [c]; field_simp; ring)

end RandomEstimates

/-! ### 3. Deterministic Pruning and Sparse Expander Extraction from $G(N, d/N)$ -/

section DeterministicPruning

private lemma probReal_le_one' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (h₂ := measure_ne_top _ _) (Set.subset_univ s)).trans_eq probReal_univ

private lemma ncard_edgeSet_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  have him : Sym2.map e '' G.edgeSet = H.edgeSet := by
    ext x
    induction x using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨y, hy, hyx⟩
        induction y using Sym2.ind with
        | _ u v =>
          change s(e u, e v) = s(a, b) at hyx; rw [Sym2.eq_iff] at hyx
          rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact e.map_rel_iff.mpr hy
          · exact (e.map_rel_iff.mpr hy).symm
      · intro hab
        exact ⟨s(e.symm a, e.symm b), e.symm.map_rel_iff.mpr hab, by
          change s(e (e.symm a), e (e.symm b)) = s(a, b); simp⟩
  rw [← him, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

private lemma hasBoundedSubgraphAvgDeg_of_embedding {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} {M : ℝ} (f : G ↪g H)
    (havg : HasBoundedSubgraphAvgDeg H k M) : HasBoundedSubgraphAvgDeg G k M := by
  classical
  rw [hasBoundedSubgraphAvgDeg_def] at havg ⊢
  intro S hS _
  rw [← SimpleGraph.inducedAverageDegree_map_embedding f S]
  exact havg (S.map f.toEmbedding) (by simpa using hS)

private lemma degree_induce_le_of_subset {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B : Finset V} (hAB : A ⊆ B) (v : (A : Set V)) :
    (G.induce (A : Set V)).degree v ≤ (G.induce (B : Set V)).degree ⟨v.1, hAB v.2⟩ := by
  classical
  let emb : (A : Set V) ↪ (B : Set V) :=
    ⟨fun x ↦ ⟨x.1, hAB x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hsub : ((G.induce (A : Set V)).neighborFinset v).map emb ⊆
      (G.induce (B : Set V)).neighborFinset ⟨v.1, hAB v.2⟩ := by
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
    exact (SimpleGraph.mem_neighborFinset (G.induce (B : Set V)) _ _).mpr
      ((SimpleGraph.mem_neighborFinset (G.induce (A : Set V)) _ _).mp hu)
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using
    (Finset.card_map emb).symm.le.trans (Finset.card_le_card hsub)

private lemma card_edgeFinset_induce_le_sdiff_add_sum_degree {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (G.induce (A : Set V)).edgeFinset.card ≤
      (G.induce ((A \ B : Finset V) : Set V)).edgeFinset.card +
        ∑ v ∈ (A ∩ B).attach, (G.induce (A : Set V)).degree ⟨v.1, (Finset.mem_inter.mp v.2).1⟩ := by
  classical
  let E := (G.induce (A : Set V)).edgeFinset
  let E₁ := E.filter fun e ↦ ∀ x ∈ e, x.1 ∉ B
  let E₂ := E.filter fun e ↦ ∃ x ∈ e, x.1 ∈ B
  have hpart : E.card ≤ E₁.card + E₂.card := by
    refine (Finset.card_le_card fun e he ↦ ?_).trans (Finset.card_union_le E₁ E₂)
    rw [Finset.mem_union]
    by_cases h : ∃ x ∈ e, x.1 ∈ B
    · exact Or.inr (Finset.mem_filter.mpr ⟨he, h⟩)
    · push Not at h; exact Or.inl (Finset.mem_filter.mpr ⟨he, h⟩)
  have hE₁ : E₁.card ≤ (G.induce ((A \ B : Finset V) : Set V)).edgeFinset.card := by
    let f : Sym2 ((A \ B : Finset V) : Set V) → Sym2 (A : Set V) :=
      Sym2.map fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
    have hf : Function.Injective f :=
      Sym2.map.injective fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hsub : E₁ ⊆ (G.induce ((A \ B : Finset V) : Set V)).edgeFinset.image f := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hnoB⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at heE
        exact Finset.mem_image.mpr
          ⟨s(⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hnoB u (Sym2.mem_mk_left u v)⟩⟩,
             ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hnoB v (Sym2.mem_mk_right u v)⟩⟩),
           SimpleGraph.mem_edgeFinset.mpr heE, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_of_injective _ hf).le
  have hE₂ : E₂.card ≤
      ∑ v ∈ (A ∩ B).attach, (G.induce (A : Set V)).degree ⟨v.1, (Finset.mem_inter.mp v.2).1⟩ := by
    let star (v : {x // x ∈ A ∩ B}) : Finset (Sym2 (A : Set V)) :=
      ((G.induce (A : Set V)).neighborFinset ⟨v.1, (Finset.mem_inter.mp v.2).1⟩).image
        fun w ↦ s(⟨v.1, (Finset.mem_inter.mp v.2).1⟩, w)
    have hsub : E₂ ⊆ (A ∩ B).attach.biUnion star := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, x, hx_mem, hxB⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset] at heE; rw [Sym2.mem_iff] at hx_mem
        rcases hx_mem with hxu | hxv
        · subst hxu
          exact Finset.mem_biUnion.mpr ⟨⟨x.1, Finset.mem_inter.mpr ⟨x.2, hxB⟩⟩,
            Finset.mem_attach _ _, Finset.mem_image.mpr
              ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr heE, rfl⟩⟩
        · subst hxv
          exact Finset.mem_biUnion.mpr ⟨⟨x.1, Finset.mem_inter.mpr ⟨x.2, hxB⟩⟩,
            Finset.mem_attach _ _, Finset.mem_image.mpr
              ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr heE.symm, Sym2.eq_swap⟩⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
  exact hpart.trans (add_le_add hE₁ hE₂)

private lemma card_edgeFinset_induce_union_ge_add {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (hdisj : Disjoint S T) :
    (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card ≤
      (G.induce ((S ∪ T : Finset V) : Set V)).edgeFinset.card := by
  classical
  let fS : Sym2 (S : Set V) → Sym2 ((S ∪ T : Finset V) : Set V) :=
    Sym2.map fun x ↦ ⟨x.1, Finset.mem_union_left T x.2⟩
  let fT : Sym2 (T : Set V) → Sym2 ((S ∪ T : Finset V) : Set V) :=
    Sym2.map fun x ↦ ⟨x.1, Finset.mem_union_right S x.2⟩
  have hfS : Function.Injective fS := Sym2.map.injective fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hfT : Function.Injective fT := Sym2.map.injective fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  let imS := (G.induce (S : Set V)).edgeFinset.image fS
  let imT := (G.induce (T : Set V)).edgeFinset.image fT
  have him_disj : Disjoint imS imT := by
    rw [Finset.disjoint_left]
    intro e heS heT
    rcases Finset.mem_image.mp heS with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp heT with ⟨e₂, _, heq⟩
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        have heq' : s((⟨c.1, Finset.mem_union_right S c.2⟩ : ((S ∪ T : Finset V) : Set V)),
            ⟨d.1, Finset.mem_union_right S d.2⟩) =
            s(⟨a.1, Finset.mem_union_left T a.2⟩, ⟨b.1, Finset.mem_union_left T b.2⟩) := heq
        rw [Sym2.eq_iff] at heq'
        rcases heq' with ⟨hca, _⟩ | ⟨hcb, _⟩
        · exact Finset.disjoint_left.mp hdisj a.2 (Subtype.mk.inj hca ▸ c.2)
        · exact Finset.disjoint_left.mp hdisj b.2 (Subtype.mk.inj hcb ▸ c.2)
  have him_sub : imS ∪ imT ⊆ (G.induce ((S ∪ T : Finset V) : Set V)).edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with heS | heT
    · rcases Finset.mem_image.mp heS with ⟨e₁, he₁, rfl⟩
      induction e₁ using Sym2.ind with
      | _ a b => rw [SimpleGraph.mem_edgeFinset] at he₁ ⊢; exact he₁
    · rcases Finset.mem_image.mp heT with ⟨e₂, he₂, rfl⟩
      induction e₂ using Sym2.ind with
      | _ c d => rw [SimpleGraph.mem_edgeFinset] at he₂ ⊢; exact he₂
  rw [← Finset.card_image_of_injective _ hfS, ← Finset.card_image_of_injective _ hfT,
    ← Finset.card_union_of_disjoint him_disj]
  exact Finset.card_le_card him_sub

private lemma exists_nonempty_minDegree_induced_subgraph {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} {α : ℝ}
    (hdense : α * (U.card : ℝ) < ((G.induce (U : Set V)).edgeFinset.card : ℝ)) :
    ∃ A : Finset V, A ⊆ U ∧ A.Nonempty ∧
      ∀ v : (A : Set V), α ≤ ((G.induce (A : Set V)).degree v : ℝ) := by
  classical
  let good : Finset (Finset V) :=
    U.powerset.filter fun A ↦ α * (A.card : ℝ) < ((G.induce (A : Set V)).edgeFinset.card : ℝ)
  have hU_mem : U ∈ good :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hdense⟩
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image good Finset.card ⟨U, hU_mem⟩
  rcases Finset.mem_filter.mp hA_mem with ⟨hA_pow, hA_dense⟩
  have hAU : A ⊆ U := Finset.mem_powerset.mp hA_pow
  have hAne : A.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    have h0 : (G.induce ((∅ : Finset V) : Set V)).edgeFinset = ∅ := by
      ext e; rcases e with ⟨⟨x, hx⟩, _⟩; simp at hx
    simp [h0] at hA_dense
  refine ⟨A, hAU, hAne, fun v ↦ ?_⟩
  by_contra hlt; push Not at hlt
  let A' := A.erase v.1
  have hA'_card : A'.card < A.card := Finset.card_erase_lt_of_mem v.2
  have hstep := card_edgeFinset_induce_le_sdiff_add_sum_degree G A {v.1}
  have hsdiff_eq : A \ {v.1} = A' := by ext x; simp [A', and_comm]
  have hsum_eq : ∑ x ∈ (A ∩ {v.1}).attach,
      (G.induce (A : Set V)).degree ⟨x.1, (Finset.mem_inter.mp x.2).1⟩ =
      (G.induce (A : Set V)).degree v := by
    have hcard1 : (A ∩ {v.1}).attach = {⟨v.1, by simp⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      exact Finset.mem_singleton.mp (Finset.mem_inter.mp hx).2
    rw [hcard1, Finset.sum_singleton]
  rw [hsdiff_eq, hsum_eq] at hstep
  have hstep_r : ((G.induce (A : Set V)).edgeFinset.card : ℝ) ≤
      ((G.induce (A' : Set V)).edgeFinset.card : ℝ) + ((G.induce (A : Set V)).degree v : ℝ) := by
    exact_mod_cast hstep
  have hcard_r : (A'.card : ℝ) + 1 = (A.card : ℝ) := by exact_mod_cast Finset.card_erase_add_one v.2
  have hA'_mem : A' ∈ good := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset v.1 A).trans hAU), by nlinarith⟩
  have hle := hA_min A' hA'_mem
  omega

private lemma exists_good_induced_subgraph_of_properties {N s₀ : ℕ} {d : ℝ}
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hd : 1000 ≤ d) (hs₀ : 1 ≤ s₀) (hs₀_le : (s₀ : ℝ) ≤ (N : ℝ) / (10 ^ 5 * d ^ 6))
    (he_low : d * (N : ℝ) / 4 ≤ (G.edgeSet.ncard : ℝ))
    (he_high : (G.edgeSet.ncard : ℝ) ≤ d * (N : ℝ))
    (hdense : ∀ S : Finset (Fin N), s₀ ≤ S.card → S.card ≤ 2 * s₀ →
      ((G.induce (S : Set (Fin N))).edgeSet.ncard : ℝ) ≤ (6 / 5 : ℝ) * (S.card : ℝ))
    (hhigh : (∑ v : Fin N, if 100 * d < (G.degree v : ℝ) then (G.degree v : ℝ) else 0) ≤
      d * (N : ℝ) / 6) :
    ∃ A : Finset (Fin N),
      A.Nonempty ∧
      (∀ v : (A : Set (Fin N)),
        d / 32 ≤ ((G.induce (A : Set (Fin N))).degree v : ℝ) ∧
        ((G.induce (A : Set (Fin N))).degree v : ℝ) ≤ 100 * d) ∧
      HasBoundedSubgraphAvgDeg (G.induce (A : Set (Fin N))) s₀ (12 / 5) ∧
      ((G.induce (A : Set (Fin N))).edgeSet.ncard : ℝ) ≤ d * (N : ℝ) := by
  classical
  have hd_pos : 0 < d := by linarith
  let eUniv : G ≃g G.induce ((Finset.univ : Finset (Fin N)) : Set (Fin N)) :=
    { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  let high : Finset (Fin N) := Finset.univ.filter fun v ↦ 100 * d < (G.degree v : ℝ)
  let U₁ : Finset (Fin N) := Finset.univ \ high
  have hU₁_deg : ∀ v : (U₁ : Set (Fin N)),
      ((G.induce (U₁ : Set (Fin N))).degree v : ℝ) ≤ 100 * d := fun v ↦
    (Nat.cast_le.mpr ((degree_induce_le_of_subset G (Finset.subset_univ U₁) v).trans
      (eUniv.degree_eq v.1).le)).trans (by simpa [high] using (Finset.mem_sdiff.mp v.2).2)
  have hU₁_edges : d * (N : ℝ) / 12 ≤ ((G.induce (U₁ : Set (Fin N))).edgeFinset.card : ℝ) := by
    have hstep1 := card_edgeFinset_induce_le_sdiff_add_sum_degree G Finset.univ high
    have he_univ : (G.induce ((Finset.univ : Finset (Fin N)) : Set (Fin N))).edgeFinset.card =
        G.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, ← ncard_edgeSet_iso eUniv]
    have hsum_eq : (∑ v ∈ (Finset.univ ∩ high).attach,
        (G.induce ((Finset.univ : Finset (Fin N)) : Set (Fin N))).degree
          ⟨v.1, (Finset.mem_inter.mp v.2).1⟩) = ∑ v ∈ high, G.degree v := by
      simp_rw [show ∀ v : {x // x ∈ Finset.univ ∩ high},
        (G.induce ((Finset.univ : Finset (Fin N)) : Set (Fin N))).degree
          ⟨v.1, (Finset.mem_inter.mp v.2).1⟩ = G.degree v.1 from fun v ↦ eUniv.degree_eq v.1]
      rw [Finset.univ_inter]; exact Finset.sum_attach high (fun v ↦ G.degree v)
    rw [he_univ, hsum_eq] at hstep1
    have hstep1_r : (G.edgeSet.ncard : ℝ) ≤
        ((G.induce (U₁ : Set (Fin N))).edgeFinset.card : ℝ) + ∑ v ∈ high, (G.degree v : ℝ) := by
      exact_mod_cast hstep1
    have hfilt : (∑ v ∈ high, (G.degree v : ℝ)) =
        ∑ v : Fin N, if 100 * d < (G.degree v : ℝ) then (G.degree v : ℝ) else 0 :=
      Finset.sum_filter _ _
    linarith
  let denseCands : Finset (Finset (Fin N)) :=
    U₁.powerset.filter fun S ↦ S.card ≤ s₀ ∧
      (6 / 5 : ℝ) * (S.card : ℝ) < ((G.induce (S : Set (Fin N))).edgeFinset.card : ℝ)
  have ⟨S, hS_sub, hS_card, hS_ge, hS_max⟩ :
      ∃ S : Finset (Fin N), S ⊆ U₁ ∧ S.card ≤ s₀ ∧
        (6 / 5 : ℝ) * (S.card : ℝ) ≤ ((G.induce (S : Set (Fin N))).edgeFinset.card : ℝ) ∧
        ∀ T ∈ denseCands, T.card ≤ S.card := by
    by_cases hne : denseCands.Nonempty
    · obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image denseCands Finset.card hne
      rcases Finset.mem_filter.mp hS_mem with ⟨hS_pow, hS_c, hS_d⟩
      exact ⟨S, Finset.mem_powerset.mp hS_pow, hS_c, hS_d.le, hS_max⟩
    · exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, by simp, fun T hT ↦ (hne ⟨T, hT⟩).elim⟩
  let U₂ : Finset (Fin N) := U₁ \ S
  have hU₂_avg : HasBoundedSubgraphAvgDeg (G.induce (U₂ : Set (Fin N))) s₀ (12 / 5) := by
    rw [hasBoundedSubgraphAvgDeg_iff_edgeCount (by norm_num)]
    intro T₀ hT₀_card _
    let T : Finset (Fin N) := T₀.image Subtype.val
    have hT_card : T.card = T₀.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hT_sub_U₂ : T ⊆ U₂ := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩; exact x'.2
    have hT_edges :
        ((G.induce (U₂ : Set (Fin N))).induce (T₀ : Set (U₂ : Set (Fin N)))).edgeFinset.card =
        (G.induce (T : Set (Fin N))).edgeFinset.card := by
      let g : ↥(T₀ : Set (U₂ : Set (Fin N))) → ↥(T : Set (Fin N)) :=
        fun x ↦ ⟨x.1.1, Finset.mem_image_of_mem Subtype.val x.2⟩
      have hg_inj : Function.Injective g := fun _ _ h ↦
        Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      refine Finset.card_bij (fun e _ ↦ Sym2.map g e)
        (fun e he ↦ by induction e using Sym2.ind with
          | _ a b => rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact he)
        (fun _ _ _ _ h ↦ Sym2.map.injective hg_inj h) ?_
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he
        rcases Finset.mem_image.mp a.2 with ⟨a', ha', ha_eq⟩
        rcases Finset.mem_image.mp b.2 with ⟨b', hb', hb_eq⟩
        refine ⟨s(⟨a', ha'⟩, ⟨b', hb'⟩), SimpleGraph.mem_edgeFinset.mpr (by
          change G.Adj a'.1 b'.1; rw [ha_eq, hb_eq]; exact he), ?_⟩
        change s(g ⟨a', ha'⟩, g ⟨b', hb'⟩) = s(a, b)
        rw [show g ⟨a', ha'⟩ = a from Subtype.ext ha_eq,
          show g ⟨b', hb'⟩ = b from Subtype.ext hb_eq]
    rw [hT_edges, ← hT_card]
    by_contra hgt; push Not at hgt
    have hT_dense : (6 / 5 : ℝ) * (T.card : ℝ) <
        ((G.induce (T : Set (Fin N))).edgeFinset.card : ℝ) := by linarith
    have hT_ne : T.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : (G.induce (T : Set (Fin N))).edgeFinset = ∅ := by
        ext e; rcases e with ⟨⟨x, hx⟩, _⟩; rw [hemp] at hx; simp at hx
      simp [hemp, h0] at hT_dense
    have hdisj : Disjoint S T :=
      Finset.disjoint_left.mpr fun x hxS hxT ↦ (Finset.mem_sdiff.mp (hT_sub_U₂ hxT)).2 hxS
    have hST_edges : ((G.induce (S : Set (Fin N))).edgeFinset.card : ℝ) +
        ((G.induce (T : Set (Fin N))).edgeFinset.card : ℝ) ≤
        ((G.induce ((S ∪ T : Finset (Fin N)) : Set (Fin N))).edgeFinset.card : ℝ) := by
      exact_mod_cast card_edgeFinset_induce_union_ge_add G hdisj
    have hST_dense : (6 / 5 : ℝ) * ((S ∪ T).card : ℝ) <
        ((G.induce ((S ∪ T : Finset (Fin N)) : Set (Fin N))).edgeFinset.card : ℝ) := by
      rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add]; linarith
    by_cases hle : (S ∪ T).card ≤ s₀
    · have hmax := hS_max (S ∪ T) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hS_sub (hT_sub_U₂.trans Finset.sdiff_subset)), hle, hST_dense⟩)
      have := Finset.card_union_of_disjoint hdisj; have := hT_ne.card_pos; omega
    · have hbound := hdense (S ∪ T) (by omega)
        (by rw [Finset.card_union_of_disjoint hdisj]; omega)
      have hnc : (G.induce ((S ∪ T : Finset (Fin N)) : Set (Fin N))).edgeFinset.card =
          (G.induce ((S ∪ T : Finset (Fin N)) : Set (Fin N))).edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      rw [hnc] at hST_dense; linarith
  have hU₂_dense : (d / 32) * (U₂.card : ℝ) <
      ((G.induce (U₂ : Set (Fin N))).edgeFinset.card : ℝ) := by
    have hstep2_r : ((G.induce (U₁ : Set (Fin N))).edgeFinset.card : ℝ) ≤
        ((G.induce (U₂ : Set (Fin N))).edgeFinset.card : ℝ) +
          ∑ v ∈ (U₁ ∩ S).attach,
            ((G.induce (U₁ : Set (Fin N))).degree ⟨v.1, (Finset.mem_inter.mp v.2).1⟩ : ℝ) := by
      exact_mod_cast card_edgeFinset_induce_le_sdiff_add_sum_degree G U₁ S
    have hsum_S : (∑ v ∈ (U₁ ∩ S).attach,
        ((G.induce (U₁ : Set (Fin N))).degree ⟨v.1, (Finset.mem_inter.mp v.2).1⟩ : ℝ)) ≤
        100 * d * (s₀ : ℝ) := by
      calc _ ≤ ∑ _v ∈ (U₁ ∩ S).attach, (100 * d) :=
            Finset.sum_le_sum fun v _ ↦ hU₁_deg ⟨v.1, (Finset.mem_inter.mp v.2).1⟩
        _ = ((U₁ ∩ S).card : ℝ) * (100 * d) := by simp
        _ ≤ (s₀ : ℝ) * (100 * d) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
            ((Finset.card_le_card Finset.inter_subset_right).trans hS_card)) (by positivity)
        _ = 100 * d * (s₀ : ℝ) := mul_comm _ _
    have hs₀_small : 100 * d * (s₀ : ℝ) ≤ d * (N : ℝ) / 100 := by
      have hd6 : (1 : ℝ) ≤ d ^ 6 := one_le_pow₀ (by linarith)
      have h1 : (s₀ : ℝ) ≤ (N : ℝ) / 10 ^ 5 :=
        hs₀_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) (by nlinarith))
      linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 100 * d)]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀
      exact (div_pos_iff_of_pos_right (by positivity)).mp
        (lt_of_lt_of_le zero_lt_one (h1.trans hs₀_le))
    have hdN_pos : 0 < d * (N : ℝ) := mul_pos hd_pos hN_pos
    have hU₂_le : (U₂.card : ℝ) ≤ (N : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ U₂)
    linarith [mul_le_mul_of_nonneg_left hU₂_le (by positivity : (0 : ℝ) ≤ d / 32)]
  obtain ⟨A, hAU₂, hAne, hAmin⟩ := exists_nonempty_minDegree_induced_subgraph G hU₂_dense
  have hAU₁ : A ⊆ U₁ := hAU₂.trans Finset.sdiff_subset
  refine ⟨A, hAne, fun v ↦ ⟨hAmin v, (Nat.cast_le.mpr (degree_induce_le_of_subset G hAU₁ v)).trans
    (hU₁_deg ⟨v.1, hAU₁ v.2⟩)⟩,
    hasBoundedSubgraphAvgDeg_of_embedding
      ⟨⟨fun x ↦ ⟨x.1, hAU₂ x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩ hU₂_avg, ?_⟩
  have him : Sym2.map (Subtype.val : ↥(A : Set (Fin N)) → Fin N) ''
      (G.induce (A : Set (Fin N))).edgeSet ⊆ G.edgeSet := by
    rintro _ ⟨e, he, rfl⟩; induction e using Sym2.ind with | _ a b => exact he
  have hle : (G.induce (A : Set (Fin N))).edgeSet.ncard ≤ G.edgeSet.ncard := by
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    exact Set.ncard_le_ncard him (Set.toFinite _)
  exact (Nat.cast_le.mpr hle).trans he_high

/-- In $G(N, d/N)$ with $d \ge 1000$, the probability that the random graph contains a nonempty
induced subgraph of minimum degree at least $d/32$, maximum degree at most $100 d$, at most $d N$
edges, and bounded subgraph average degree at most $12/5$ on all sets of size at most
$\lfloor N / (10^5 d^6) \rfloor$ tends to $1$ as $N \to \infty$. -/
theorem binomialRandom_real_exists_good_subgraph_tendsto {d : ℝ} (hd : 1000 ≤ d)
    (p : ℕ → unitInterval) (hp : ∀ᶠ N : ℕ in Filter.atTop, (p N : ℝ) = d / (N : ℝ)) :
    Filter.Tendsto (fun N : ℕ ↦
      (SimpleGraph.binomialRandomMeasure (Fin N) (p N)).real
        {G : SimpleGraph (Fin N) |
          ∃ A : Finset (Fin N),
            A.Nonempty ∧
            (∀ [DecidableRel G.Adj] (v : (A : Set (Fin N))),
              d / 32 ≤ ((G.induce (A : Set (Fin N))).degree v : ℝ) ∧
              ((G.induce (A : Set (Fin N))).degree v : ℝ) ≤ 100 * d) ∧
            HasBoundedSubgraphAvgDeg (G.induce (A : Set (Fin N)))
              (Nat.floor ((N : ℝ) / (10 ^ 5 * d ^ 6))) (12 / 5) ∧
            ((G.induce (A : Set (Fin N))).edgeSet.ncard : ℝ) ≤ d * (N : ℝ)})
      Filter.atTop (nhds 1) := by
  classical
  have hd_pos : (0 : ℝ) < d := by linarith
  let err (N : ℕ) : ℝ :=
    Real.exp (-((N : ℝ) - 1) * d / 36) + Real.exp (-((N : ℝ) - 1) * d / 6) +
      2 * (1 / 2 : ℝ) ^ (Nat.floor ((N : ℝ) / (10 ^ 5 * d ^ 6))) + 256 * d / (N : ℝ)
  have herr_tendsto : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have hexp_lin : ∀ c : ℝ, 0 < c →
        Filter.Tendsto (fun N : ℕ ↦ Real.exp (-((N : ℝ) - 1) * c)) Filter.atTop (nhds 0) :=
      fun c hc ↦ Real.tendsto_exp_atBot.comp <|
        (Filter.tendsto_neg_atTop_atBot.comp
          ((tendsto_natCast_atTop_atTop.atTop_add
            (tendsto_const_nhds (x := (-1 : ℝ)))).atTop_mul_const hc)).congr
          fun N ↦ by simp only [Function.comp_apply]; ring
    have hs₀_atTop : Filter.Tendsto (fun N : ℕ ↦ Nat.floor ((N : ℝ) / (10 ^ 5 * d ^ 6)))
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil ((b : ℝ) * (10 ^ 5 * d ^ 6)), fun N hN ↦
        Nat.le_floor ((le_div_iff₀ (by positivity)).mpr
          ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN)))⟩
    have h1 : Filter.Tendsto (fun N : ℕ ↦ Real.exp (-((N : ℝ) - 1) * d / 36))
        Filter.atTop (nhds 0) :=
      (hexp_lin (d / 36) (by positivity)).congr fun N ↦ by congr 1; ring
    have h2 : Filter.Tendsto (fun N : ℕ ↦ Real.exp (-((N : ℝ) - 1) * d / 6))
        Filter.atTop (nhds 0) :=
      (hexp_lin (d / 6) (by positivity)).congr fun N ↦ by congr 1; ring
    have h3 : Filter.Tendsto (fun N : ℕ ↦
        2 * (1 / 2 : ℝ) ^ (Nat.floor ((N : ℝ) / (10 ^ 5 * d ^ 6)))) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).comp hs₀_atTop).const_mul 2
    have h4 : Filter.Tendsto (fun N : ℕ ↦ 256 * d / (N : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (256 * d)
    simpa [err] using ((h1.add h2).add h3).add h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub herr_tendsto) tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ probReal_le_one' _)
  filter_upwards [hp, Filter.eventually_ge_atTop (max 4 (Nat.ceil (10 ^ 5 * d ^ 6)))] with N hpN hN
  rw [SimpleGraph.binomialRandomMeasure_eq_binomialRandom]
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hs₀_pos : 1 ≤ Nat.floor ((N : ℝ) / (10 ^ 5 * d ^ 6)) := Nat.le_floor <|
    (le_div_iff₀ (by positivity)).mpr <| by
      rw [Nat.cast_one, one_mul]
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
  have hs₀_le : ((Nat.floor ((N : ℝ) / (10 ^ 5 * d ^ 6)) : ℕ) : ℝ) ≤
      (N : ℝ) / (10 ^ 5 * d ^ 6) := Nat.floor_le (by positivity)
  set Good : Set (SimpleGraph (Fin N)) :=
    {G : SimpleGraph (Fin N) |
      ∃ A : Finset (Fin N), A.Nonempty ∧
        (∀ [DecidableRel G.Adj] (v : (A : Set (Fin N))),
          d / 32 ≤ ((G.induce (A : Set (Fin N))).degree v : ℝ) ∧
          ((G.induce (A : Set (Fin N))).degree v : ℝ) ≤ 100 * d) ∧
        HasBoundedSubgraphAvgDeg (G.induce (A : Set (Fin N)))
          (Nat.floor ((N : ℝ) / (10 ^ 5 * d ^ 6))) (12 / 5) ∧
        ((G.induce (A : Set (Fin N))).edgeSet.ncard : ℝ) ≤ d * (N : ℝ)}
  set B₁ : Set (SimpleGraph (Fin N)) :=
    {G : SimpleGraph (Fin N) |
      (G.edgeSet.ncard : ℝ) < d * (N : ℝ) / 4 ∨ d * (N : ℝ) < (G.edgeSet.ncard : ℝ)}
  set B₂ : Set (SimpleGraph (Fin N)) :=
    {G : SimpleGraph (Fin N) |
      ∃ S : Finset (Fin N), Nat.floor ((N : ℝ) / (10 ^ 5 * d ^ 6)) ≤ S.card ∧
        S.card ≤ 2 * Nat.floor ((N : ℝ) / (10 ^ 5 * d ^ 6)) ∧
        (6 / 5 : ℝ) * (S.card : ℝ) < ((G.induce (S : Set (Fin N))).edgeSet.ncard : ℝ)}
  set B₃ : Set (SimpleGraph (Fin N)) :=
    {G : SimpleGraph (Fin N) | d * (N : ℝ) / 6 <
      ∑ v : Fin N, if 100 * d < (G.degree v : ℝ) then (G.degree v : ℝ) else 0}
  have hcompl_sub : Goodᶜ ⊆ B₁ ∪ B₂ ∪ B₃ := by
    intro G hG; by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨h1, h2⟩, h3⟩
    simp only [B₁, B₂, B₃, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_and] at h1 h2 h3
    obtain ⟨A, hAne, hAdeg, hAavg, hAedges⟩ :=
      exists_good_induced_subgraph_of_properties hd hs₀_pos hs₀_le h1.1 h1.2 h2 h3
    refine hG ⟨A, hAne, ?_, hAavg, hAedges⟩
    intro _ v; convert hAdeg v
  have hcompl_le : (G(Fin N, p N)).real Goodᶜ ≤ err N := by
    have h1 : (G(Fin N, p N)).real B₁ ≤ _ := edge_count_bad_prob_le hd hN4 hpN
    have h2 : (G(Fin N, p N)).real B₂ ≤ _ :=
      dense_subgraph_bad_prob_le hd hs₀_pos (by omega) hs₀_le hpN
    have h3 : (G(Fin N, p N)).real B₃ ≤ _ := high_degree_sum_bad_prob_le hd hN4 hpN
    calc (G(Fin N, p N)).real Goodᶜ
        ≤ (G(Fin N, p N)).real (B₁ ∪ B₂ ∪ B₃) :=
          measureReal_mono (h₂ := measure_ne_top _ _) hcompl_sub
      _ ≤ (G(Fin N, p N)).real (B₁ ∪ B₂) + (G(Fin N, p N)).real B₃ := measureReal_union_le _ _
      _ ≤ (G(Fin N, p N)).real B₁ + (G(Fin N, p N)).real B₂ + (G(Fin N, p N)).real B₃ :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ err N := by simp only [err]; linarith
  have hcompl_eq : (G(Fin N, p N)).real Goodᶜ = 1 - (G(Fin N, p N)).real Good :=
    probReal_compl_eq_one_sub (Set.toFinite _).measurableSet
  linarith

/-- Deterministic existence of sparse bounded-degree expander graphs extracted from $G(N, d/N)$:
for every $d \ge 1000$ there exists $N_0$ such that for all $N \ge N_0$ there is a graph $H$ on
$1 \le M \le N$ vertices with minimum degree at least $d/32$, maximum degree at most $100 d$, at
most $d N$ edges, and subgraph average degree at most $12/5$ on all subsets of size at most
$\lfloor N / (10^5 d^6) \rfloor$. -/
theorem exists_sparse_expander_graph_from_gnp {d : ℝ} (hd : 1000 ≤ d) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (M : ℕ) (H : SimpleGraph (Fin M)) (_ : DecidableRel H.Adj),
        1 ≤ M ∧ M ≤ N ∧
        (∀ v : Fin M, d / 32 ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ 100 * d) ∧
        HasBoundedSubgraphAvgDeg H (Nat.floor ((N : ℝ) / (10 ^ 5 * d ^ 6))) (12 / 5) ∧
        (H.edgeFinset.card : ℝ) ≤ d * (N : ℝ) := by
  classical
  let p : ℕ → unitInterval := fun N ↦
    ⟨min (d / (N : ℝ)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hp : ∀ᶠ N : ℕ in Filter.atTop, (p N : ℝ) = d / (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (max 1 (Nat.ceil d))] with N hN
    exact min_eq_left ((div_le_one (Nat.cast_pos.mpr (by omega))).mpr
      ((Nat.le_ceil d).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))))
  have hev := (binomialRandom_real_exists_good_subgraph_tendsto hd p hp).eventually
    (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun N hN ↦ ?_⟩
  set Good : Set (SimpleGraph (Fin N)) :=
    {G : SimpleGraph (Fin N) |
      ∃ A : Finset (Fin N), A.Nonempty ∧
        (∀ [DecidableRel G.Adj] (v : (A : Set (Fin N))),
          d / 32 ≤ ((G.induce (A : Set (Fin N))).degree v : ℝ) ∧
          ((G.induce (A : Set (Fin N))).degree v : ℝ) ≤ 100 * d) ∧
        HasBoundedSubgraphAvgDeg (G.induce (A : Set (Fin N)))
          (Nat.floor ((N : ℝ) / (10 ^ 5 * d ^ 6))) (12 / 5) ∧
        ((G.induce (A : Set (Fin N))).edgeSet.ncard : ℝ) ≤ d * (N : ℝ)}
  have hpos : 0 < (SimpleGraph.binomialRandomMeasure (Fin N) (p N)).real Good :=
    lt_trans (by norm_num) (hN₀ N hN)
  have hne : Good.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨G, A, hAne, hAdeg, hAavg, hAedges⟩ := hne
  let M : ℕ := A.card
  let e : Fin M ≃ (A : Set (Fin N)) := (Fintype.equivFinOfCardEq (by simp [M])).symm
  let H : SimpleGraph (Fin M) := (G.induce (A : Set (Fin N))).comap e
  let iso : H ≃g G.induce (A : Set (Fin N)) := ⟨e, Iff.rfl⟩
  refine ⟨M, H, inferInstance, hAne.card_pos, (Finset.card_le_univ A).trans (by simp),
    fun v ↦ ?_, hasBoundedSubgraphAvgDeg_of_embedding iso.toEmbedding hAavg, ?_⟩
  · rw [(iso.degree_eq v).symm]; exact hAdeg (iso v)
  · rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, ncard_edgeSet_iso iso]; exact hAedges

end DeterministicPruning

/-! ### 4. Qualitative Density-Universality, Induced (Size) Ramsey, and Random Graph Universality -/

section QualitativeApplications

private lemma thm_sizeramsey_qualitative_strong (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
          (G.edgeFinset.card : ℝ) < C * (n : ℝ) ∧ (N : ℝ) < C * (n : ℝ) ∧
          ∀ (J : SimpleGraph (Fin N)) [DecidableRel J.Adj],
            J ≤ G → ε * (G.edgeFinset.card : ℝ) ≤ (J.edgeFinset.card : ℝ) →
            ∀ {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
              T.IsTree → Fintype.card W ≤ n → (∀ w : W, T.degree w ≤ Δ) →
              ContainsInducedIn J G T := by
  classical
  let R : ℝ := max (10 ^ 13 / ε) (10 ^ 4 * (Δ : ℝ) + 10 ^ 4)
  have hR_ge1 : 10 ^ 13 / ε ≤ R := le_max_left _ _
  have hR_ge2 : 10 ^ 4 * (Δ : ℝ) + 10 ^ 4 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_ge2
  let d : ℝ := R ^ 2
  have hd_ge : 1000 ≤ d := by
    have : (10 ^ 4 : ℝ) ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) Δ]
    nlinarith
  have hlog_bound : Real.log (100 * d) ≤ 20 * R := by
    rw [show 100 * d = (10 * R) ^ 2 by simp only [d]; ring, Real.log_pow]
    have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < 10 * R)
    push_cast; linarith
  let d_pick : ℕ := max (100 * Δ) (Nat.ceil ((5 * 10 ^ 7 : ℝ) * Real.log (100 * d) + 100))
  have hpick_min : d_pick + 103 ≤ Nat.floor (ε * d / 128) := by
    refine Nat.le_floor ?_
    have hεd : 10 ^ 10 * R ≤ ε * d / 128 := by
      have h1 : 10 ^ 13 ≤ ε * R := by rw [mul_comm]; exact (div_le_iff₀ hε).mp hR_ge1
      have h2 : 10 ^ 13 * R ≤ ε * R ^ 2 := by nlinarith
      simp only [d]; linarith
    have hnn : 0 ≤ (5 * 10 ^ 7 : ℝ) * Real.log (100 * d) + 100 := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 100 * d); positivity
    have hpick_le : (d_pick : ℝ) + 103 ≤ 10 ^ 10 * R := by
      have hceil := Nat.ceil_lt_add_one hnn
      simp only [d_pick, Nat.cast_max]
      have hmax : max ((100 * Δ : ℕ) : ℝ)
          ((Nat.ceil ((5 * 10 ^ 7 : ℝ) * Real.log (100 * d) + 100) : ℕ) : ℝ) ≤
          10 ^ 10 * R - 103 := max_le (by push_cast; linarith) (by linarith)
      linarith
    push_cast; linarith
  obtain ⟨N₀, hN₀⟩ := exists_sparse_expander_graph_from_gnp hd_ge
  let K : ℕ := Nat.ceil (((2 * (d_pick + 2) : ℕ) : ℝ) * (10 ^ 5 * d ^ 6)) + 1
  let C : ℝ := (d + 1) * ((N₀ + K : ℕ) : ℝ) + 1
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  let N : ℕ := (N₀ + K) * n
  have hN_ge : N₀ ≤ N := (Nat.le_add_right N₀ K).trans (Nat.le_mul_of_pos_right _ hn)
  obtain ⟨M, G, _, hM1, hMN, hGdeg, hGavg, hGedges⟩ := hN₀ N hN_ge
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN_r : (N : ℝ) = ((N₀ + K : ℕ) : ℝ) * (n : ℝ) := by push_cast [N]; ring
  have hC_edges : (G.edgeFinset.card : ℝ) < C * (n : ℝ) := by
    have : d * (N : ℝ) < C * (n : ℝ) := by simp only [C]; rw [hN_r]; nlinarith
    linarith
  have hC_verts : (M : ℝ) < C * (n : ℝ) := by
    have hM_r : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
    have : (N : ℝ) < C * (n : ℝ) := by simp only [C]; rw [hN_r]; nlinarith
    linarith
  refine ⟨M, G, inferInstance, hC_edges, hC_verts,
    fun J _ hJG hJedges W _ T _ hTree hWcard hTΔ ↦ ?_⟩
  have hG_edges_lb : (d / 64) * (M : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    have hhand : ∑ v : Fin M, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G
    have hsum_lb : (M : ℝ) * (d / 32) ≤ ∑ v : Fin M, (G.degree v : ℝ) := by
      simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ (hGdeg v).1
    linarith
  have hJ_dense : (ε * d / 128) * ((Finset.univ : Finset (Fin M)).card : ℝ) <
      ((J.induce ((Finset.univ : Finset (Fin M)) : Set (Fin M))).edgeFinset.card : ℝ) := by
    let eU : J ≃g J.induce ((Finset.univ : Finset (Fin M)) : Set (Fin M)) :=
      ⟨⟨fun v ↦ ⟨v, Finset.mem_univ v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    have heq : (J.induce ((Finset.univ : Finset (Fin M)) : Set (Fin M))).edgeFinset.card =
        J.edgeFinset.card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, ← ncard_edgeSet_iso eU,
        ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [heq, Finset.card_univ, Fintype.card_fin]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hd_pos : 0 < d := by linarith
    have : (ε * d / 64) * (M : ℝ) ≤ (J.edgeFinset.card : ℝ) :=
      ((mul_le_mul_of_nonneg_left hG_edges_lb hε.le).trans hJedges).trans_eq' (by ring)
    linarith [show 0 < ε * d * (M : ℝ) by positivity]
  obtain ⟨A, _, hAne, hAmin⟩ := exists_nonempty_minDegree_induced_subgraph J hJ_dense
  have : Nonempty (A : Set (Fin M)) := ⟨⟨hAne.choose, hAne.choose_spec⟩⟩
  have hG_A_max : ∀ v : (A : Set (Fin M)),
      (G.induce (A : Set (Fin M))).degree v ≤ Nat.floor (100 * d) := fun v ↦ Nat.le_floor <| by
    let eU : G ≃g G.induce ((Finset.univ : Finset (Fin M)) : Set (Fin M)) :=
      ⟨⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    have hle : (G.induce (A : Set (Fin M))).degree v ≤ G.degree v.1 :=
      (degree_induce_le_of_subset G (Finset.subset_univ A) v).trans (eU.degree_eq v.1).le
    exact (Nat.cast_le.mpr hle).trans (hGdeg v.1).2
  have hJ_A_min : ∀ v : (A : Set (Fin M)),
      Nat.floor (ε * d / 128) ≤ (J.induce (A : Set (Fin M))).degree v := fun v ↦ by
    exact_mod_cast (Nat.floor_le (by positivity)).trans (hAmin v)
  have hG_A_avg : HasBoundedSubgraphAvgDeg (G.induce (A : Set (Fin M)))
      (Nat.floor ((N : ℝ) / (10 ^ 5 * d ^ 6))) (12 / 5) :=
    hasBoundedSubgraphAvgDeg_of_embedding (SimpleGraph.Embedding.induce (A : Set (Fin M))) hGavg
  have hpick_log : (5 * 10 ^ 7 : ℝ) * Real.log (max ((Nat.floor (100 * d) : ℕ) : ℝ) 1) + 100 ≤
      (d_pick : ℝ) := by
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (max_le (Nat.floor_le (by positivity)) (by linarith : (1 : ℝ) ≤ 100 * d))
    have hceil : (5 * 10 ^ 7 : ℝ) * Real.log (100 * d) + 100 ≤ (d_pick : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    linarith
  have hk_bound : 2 * (d_pick + 2) * Fintype.card W ≤ Nat.floor ((N : ℝ) / (10 ^ 5 * d ^ 6)) := by
    refine Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)
    have h1 : ((2 * (d_pick + 2) : ℕ) : ℝ) * (10 ^ 5 * d ^ 6) ≤ (K : ℝ) := by
      have := Nat.le_ceil (((2 * (d_pick + 2) : ℕ) : ℝ) * (10 ^ 5 * d ^ 6))
      simp only [K, Nat.cast_add, Nat.cast_one]; linarith
    have hKN : (K : ℝ) * (n : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right n (Nat.le_add_left K N₀)
    calc ((2 * (d_pick + 2) * Fintype.card W : ℕ) : ℝ) * (10 ^ 5 * d ^ 6)
        = (((2 * (d_pick + 2) : ℕ) : ℝ) * (10 ^ 5 * d ^ 6)) * (Fintype.card W : ℝ) := by
          push_cast; ring
      _ ≤ (K : ℝ) * (n : ℝ) :=
          mul_le_mul h1 (Nat.cast_le.mpr hWcard) (Nat.cast_nonneg _) (by positivity)
      _ ≤ (N : ℝ) := hKN
  have hcont := exists_induced_tree_of_minDegree_maxDegree_avgDegree
    (G := G.induce (A : Set (Fin M))) (J := J.induce (A : Set (Fin M)))
    (fun _ _ h ↦ hJG h) hG_A_max hJ_A_min hG_A_avg (le_max_left _ _) hpick_min hpick_log
    hk_bound T hTree rfl hTΔ
  rw [containsInducedIn_def] at hcont ⊢
  rcases hcont with ⟨f, hf⟩
  exact ⟨(SimpleGraph.Embedding.induce (A : Set (Fin M))).comp f, fun _ _ huv ↦ hf huv⟩

/-- Qualitative density-universality theorem for bounded-degree trees: for every
$\Delta \in \mathbb{N}$ and $\varepsilon > 0$ there is $C > 0$ such that for every $n \ge 1$ there
exists a graph $G$ with fewer than $C n$ edges in which every spanning subgraph $J \le G$ with at
least $\varepsilon e(G)$ edges contains every tree of maximum degree at most $\Delta$ on at most
$n$ vertices as an induced subgraph of $G$. -/
theorem thm_sizeramsey_qualitative (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
          (G.edgeFinset.card : ℝ) < C * (n : ℝ) ∧
          ∀ (J : SimpleGraph (Fin N)) [DecidableRel J.Adj],
            J ≤ G → ε * (G.edgeFinset.card : ℝ) ≤ (J.edgeFinset.card : ℝ) →
            ∀ {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
              T.IsTree → Fintype.card W ≤ n → (∀ w : W, T.degree w ≤ Δ) →
              ContainsInducedIn J G T := by
  obtain ⟨C, hC, h⟩ := thm_sizeramsey_qualitative_strong Δ hε
  exact ⟨C, hC, fun n hn ↦ let ⟨N, G, inst, hE, _, hU⟩ := h n hn; ⟨N, G, inst, hE, hU⟩⟩

private lemma exists_colorClass_dense {N q : ℕ} (hq : 1 ≤ q)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (c : G.edgeSet → Fin q) :
    ∃ col : Fin q,
      let J : SimpleGraph (Fin N) :=
        SimpleGraph.fromEdgeSet {e : Sym2 (Fin N) | ∃ he : e ∈ G.edgeSet, c ⟨e, he⟩ = col}
      J ≤ G ∧ ∀ (hF : Fintype J.edgeSet),
        (1 / (q : ℝ)) * (G.edgeFinset.card : ℝ) ≤ ((@SimpleGraph.edgeFinset _ J hF).card : ℝ) := by
  classical
  let J (col : Fin q) : SimpleGraph (Fin N) :=
    SimpleGraph.fromEdgeSet {e : Sym2 (Fin N) | ∃ he : e ∈ G.edgeSet, c ⟨e, he⟩ = col}
  have hJ_le : ∀ col : Fin q, J col ≤ G := fun col _ _ ⟨⟨he, _⟩, _⟩ ↦ he
  have hJ_card : ∀ col : Fin q, (J col).edgeFinset.card =
      (G.edgeFinset.attach.filter
        fun e ↦ c ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩ = col).card := fun col ↦
    Finset.card_bij (fun e he ↦ ⟨e, SimpleGraph.mem_edgeFinset.mpr
        (SimpleGraph.edgeSet_mono (hJ_le col) (SimpleGraph.mem_edgeFinset.mp he))⟩)
      (fun e he ↦ by
        have he' := SimpleGraph.mem_edgeFinset.mp he
        rw [SimpleGraph.edgeSet_fromEdgeSet] at he'
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, he'.1.2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun e he ↦ ⟨e.1, SimpleGraph.mem_edgeFinset.mpr (by
        rw [SimpleGraph.edgeSet_fromEdgeSet]
        exact ⟨⟨SimpleGraph.mem_edgeFinset.mp e.2, (Finset.mem_filter.mp he).2⟩,
          G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp e.2)⟩), rfl⟩)
  have hsum : ∑ col : Fin q, (J col).edgeFinset.card = G.edgeFinset.card := by
    simp_rw [hJ_card]
    rw [← Finset.card_eq_sum_card_fiberwise
      (f := fun e : {x // x ∈ G.edgeFinset} ↦ c ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.card_attach]
  have hex : ∃ col : Fin q,
      (1 / (q : ℝ)) * (G.edgeFinset.card : ℝ) ≤ ((J col).edgeFinset.card : ℝ) := by
    by_contra hall; push Not at hall
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun col _ ↦ hall col)
    rw [show ∑ col : Fin q, ((J col).edgeFinset.card : ℝ) = (G.edgeFinset.card : ℝ) by
      exact_mod_cast hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (q : ℝ) * ((1 / (q : ℝ)) * (G.edgeFinset.card : ℝ)) = (G.edgeFinset.card : ℝ) by
        field_simp] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨col, hcol⟩ := hex
  exact ⟨col, hJ_le col, fun hF ↦ by rw [Subsingleton.elim hF _]; exact hcol⟩

/-- Qualitative $q$-colour induced size Ramsey (partition-universality) theorem for bounded-degree
trees: for all $q \ge 1$ and $\Delta \in \mathbb{N}$ there is $C > 0$ such that for every $n \ge 1$
there exists a graph $G$ with at most $C n$ edges such that in every $q$-edge-colouring of $G$,
some single colour class spans every tree of maximum degree at most $\Delta$ on at most $n$
vertices as an induced subgraph of $G$. -/
theorem thm_sizeramseyqcolours_qualitative (q Δ : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
          (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ∧
          ∀ c : G.edgeSet → Fin q, ∃ col : Fin q,
            ∀ {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
              T.IsTree → Fintype.card W ≤ n → (∀ w : W, T.degree w ≤ Δ) →
              ContainsInducedIn
                (SimpleGraph.fromEdgeSet
                  {e : Sym2 (Fin N) | ∃ he : e ∈ G.edgeSet, c ⟨e, he⟩ = col}) G T := by
  classical
  obtain ⟨C, hC, h⟩ := thm_sizeramsey_qualitative_strong Δ (ε := 1 / (q : ℝ)) (by positivity)
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  obtain ⟨N, G, inst, hE, _, hU⟩ := h n hn
  refine ⟨N, G, inst, hE.le, fun c ↦ ?_⟩
  obtain ⟨col, hJle, hJcard⟩ := exists_colorClass_dense hq c
  exact ⟨col, fun T _ hTree hW hTΔ ↦ hU _ hJle (hJcard _) T hTree hW hTΔ⟩

/-- Qualitative $2$-colour induced size Ramsey and induced Ramsey theorem for bounded-degree trees:
for every $\Delta \in \mathbb{N}$ there is $C > 0$ such that every tree $T$ on $n$ vertices of
maximum degree at most $\Delta$ satisfies both $\hat{r}_{\mathrm{ind}}(T) < C n$ and
$r_{\mathrm{ind}}(T) < C n$. -/
theorem thm_2coloursizeramsey_qualitative (Δ : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
        T.IsTree → Fintype.card W = n → (∀ w : W, T.degree w ≤ Δ) →
        (inducedSizeRamseyNumber T : ℝ) < C * (n : ℝ) ∧
          (inducedRamseyNumber T : ℝ) < C * (n : ℝ) := by
  classical
  obtain ⟨C, hC, h⟩ := thm_sizeramsey_qualitative_strong Δ (ε := 1 / 2) (by norm_num)
  refine ⟨C, hC, fun {n W} _ T _ hTree hW hTΔ ↦ ?_⟩
  have hn : 1 ≤ n := by rw [← hW]; exact Fintype.card_pos_iff.mpr hTree.1.nonempty
  obtain ⟨N, G, _, hE, hN, hU⟩ := h n hn
  have hRam : IsInducedEdgeRamsey 2 G T := by
    rw [isInducedEdgeRamsey_def]; intro c
    obtain ⟨col, hJle, hJcard⟩ := exists_colorClass_dense (q := 2) (by omega) c
    exact ⟨col, hU _ hJle (by simpa using hJcard _) T hTree hW.le hTΔ⟩
  have hr1 : (inducedSizeRamseyNumber T : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    exact_mod_cast inducedSizeRamseyNumber_le_of_isInducedEdgeRamsey hRam
  exact ⟨lt_of_le_of_lt hr1 hE, lt_of_le_of_lt
    (by exact_mod_cast inducedRamseyNumber_le_of_isInducedEdgeRamsey hRam) hN⟩

/-- Any tree $T$ on a finite vertex type $W$ of cardinality $m$ is isomorphic to a tree $T'$ on
`Fin m` with the same maximum degree bound. -/
theorem exists_iso_fin_of_isTree {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    {m Δ : ℕ} (hTree : T.IsTree) (hm : Fintype.card W = m) (hΔ : ∀ w : W, T.degree w ≤ Δ) :
    ∃ (T' : SimpleGraph (Fin m)) (_ : DecidableRel T'.Adj),
      Nonempty (T ≃g T') ∧ T'.IsTree ∧ (∀ w : Fin m, T'.degree w ≤ Δ) := by
  classical
  let e : W ≃ Fin m := Fintype.equivFinOfCardEq hm
  let T' : SimpleGraph (Fin m) := T.comap e.symm
  let iso : T ≃g T' := ⟨e, fun {a b} ↦ by simp [T']⟩
  refine ⟨T', inferInstance, ⟨iso⟩, ⟨iso.connected_iff.mp hTree.1, fun v c hc ↦
      hTree.2 (c.map iso.symm.toHom) (hc.map iso.symm.injective)⟩, fun w ↦ ?_⟩
  rw [← iso.apply_symm_apply w, iso.degree_eq]; exact hΔ (iso.symm w)

private lemma linear_le_pow_twenty (Δ : ℕ) : (10 ^ 4 : ℝ) * (Δ : ℝ) ≤ (2 : ℝ) ^ (20 * Δ) := by
  induction Δ with
  | zero => norm_num
  | succ k ih =>
    have h1 : (2 : ℝ) ^ (20 * (k + 1)) = (2 : ℝ) ^ (20 * k) * (2 : ℝ) ^ 20 := by
      rw [← pow_add]; ring_nf
    rw [h1, Nat.cast_add, Nat.cast_one]
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := 20 * k),
      show (10 ^ 6 : ℝ) ≤ (2 : ℝ) ^ 20 by norm_num]

/-- Random graph linear induced tree universality: for every $\Delta \in \mathbb{N}$ and
$d > 2^{20 \Delta}$, there exists $c > 0$ such that in $G(n, p_n)$ with $p_n = d / n$ eventually,
the probability that $G(n, p_n)$ contains every tree of maximum degree at most $\Delta$ on at most
$c n$ vertices as an induced subgraph tends to $1$ as $n \to \infty$. -/
theorem thm_random_trees_linear (Δ : ℕ) {d : ℝ} (hd : (2 : ℝ) ^ (20 * Δ) < d)
    (p : ℕ → unitInterval) (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = d / (n : ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun n : ℕ ↦
        (SimpleGraph.binomialRandomMeasure (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            ∀ (m : ℕ), (m : ℝ) ≤ c * (n : ℝ) →
              ∀ (T : SimpleGraph (Fin m)) [DecidableRel T.Adj],
                T.IsTree → (∀ w : Fin m, T.degree w ≤ Δ) → Nonempty (T ↪g G)})
        Filter.atTop (nhds 1) := by
  classical
  by_cases hΔ0 : Δ = 0
  · subst hΔ0
    refine ⟨1, zero_lt_one, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have huniv : {G : SimpleGraph (Fin n) |
        ∀ (m : ℕ), (m : ℝ) ≤ 1 * (n : ℝ) →
          ∀ (T : SimpleGraph (Fin m)) [DecidableRel T.Adj],
            T.IsTree → (∀ w : Fin m, T.degree w ≤ 0) → Nonempty (T ↪g G)} = Set.univ := by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro m _ T _ hTree hT0
      have hno : ∀ u v : Fin m, ¬ T.Adj u v := fun u v huv ↦ by
        have hpos : 0 < T.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset T u v).mpr huv⟩
        have := hT0 u; omega
      have hsub : Subsingleton (Fin m) := ⟨fun u v ↦ by
        obtain ⟨q⟩ := hTree.1 u v
        cases q with | nil => rfl | cons h _ => exact (hno _ _ h).elim⟩
      exact ⟨⟨⟨fun _ ↦ ⟨0, hn⟩, fun u v _ ↦ hsub.elim u v⟩,
        fun {u v} ↦ ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ (hno u v h).elim⟩⟩⟩
    rw [huniv, probReal_univ]
  by_cases hΔ1 : Δ = 1
  · subst hΔ1
    have hd1000 : 1000 ≤ d := by norm_num at hd; linarith
    refine ⟨1, zero_lt_one, tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (binomialRandom_real_exists_good_subgraph_tendsto hd1000 p hp) tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun _ ↦ probReal_le_one' _)⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    refine measureReal_mono (h₂ := measure_ne_top _ _) ?_
    rintro G ⟨A, hAne, hAdeg, _, _⟩ m _ T _ hTree hT1
    have hm_le2 : m ≤ 2 := by
      have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges T
      have htree_e := hTree.card_edgeFinset
      have hle : ∑ w : Fin m, T.degree w ≤ m := by
        simpa using Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hT1 w
      simp only [Fintype.card_fin] at htree_e; omega
    have hm_pos : 0 < m := by simpa using Fintype.card_pos_iff.mpr hTree.1.nonempty
    obtain ⟨a₀, ha₀⟩ := hAne
    have hdeg_pos : 0 < (G.induce (A : Set (Fin n))).degree ⟨a₀, ha₀⟩ := by
      exact_mod_cast (by linarith [(hAdeg ⟨a₀, ha₀⟩).1] :
        (1 : ℝ) ≤ ((G.induce (A : Set (Fin n))).degree ⟨a₀, ha₀⟩ : ℝ))
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg_pos
    obtain ⟨b₀, hb₀⟩ := hdeg_pos
    have hGab : G.Adj a₀ b₀.1 :=
      (SimpleGraph.mem_neighborFinset (G.induce (A : Set (Fin n))) ⟨a₀, ha₀⟩ b₀).mp hb₀
    have hab_ne : a₀ ≠ b₀.1 := G.ne_of_adj hGab
    rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · exact ⟨⟨⟨fun _ ↦ a₀, fun u v _ ↦ Subsingleton.elim u v⟩,
        fun {u v} ↦ ⟨fun h ↦ (G.loopless.irrefl a₀ h).elim,
          fun h ↦ (T.loopless.irrefl u (Subsingleton.elim u v ▸ h)).elim⟩⟩⟩
    · have hT01 : T.Adj 0 1 := by
        obtain ⟨q⟩ := hTree.1 0 1
        cases q with
        | @cons _ w _ h0w _ =>
          fin_cases w
          · exact (T.loopless.irrefl 0 h0w).elim
          · exact h0w
      let emb : Fin 2 ↪ Fin n := ⟨fun i ↦ if i = 0 then a₀ else b₀.1, fun u v h ↦ by
        fin_cases u <;> fin_cases v <;> simp_all⟩
      refine ⟨⟨emb, fun {u v} ↦ ?_⟩⟩
      fin_cases u <;> fin_cases v
      · exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)
      · exact iff_of_true hGab hT01
      · exact iff_of_true hGab.symm hT01.symm
      · exact iff_of_false (G.loopless.irrefl _) (T.loopless.irrefl _)
  -- General case: 2 ≤ Δ
  have hΔ2 : 2 ≤ Δ := by omega
  have hd_big : (2 : ℝ) ^ 40 < d :=
    lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) (by omega : 40 ≤ 20 * Δ)) hd
  have hd1000 : 1000 ≤ d := by norm_num at hd_big; linarith
  have hlog_le : (5 * 10 ^ 7 : ℝ) * Real.log (100 * d) + 100 ≤ d / 100 := by
    have hexp40 : (10 ^ 17 : ℝ) ≤ Real.exp 40 := by
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7)
        (Real.exp_one_gt_d9.le.trans' (by norm_num)) 40
      rw [show Real.exp 40 = (Real.exp 1) ^ 40 by rw [← Real.exp_nat_mul]; norm_num]
      exact le_trans (by norm_num) hpow
    have hlog_sub : Real.log (100 * d) ≤ 100 * d / Real.exp 40 + 39 := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 100 * d / Real.exp 40)
      rw [Real.log_div (by positivity) (Real.exp_pos 40).ne', Real.log_exp] at h1; linarith
    have hdiv : 100 * d / Real.exp 40 ≤ 100 * d / 10 ^ 17 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hexp40
    norm_num at hd_big; linarith
  let d_pick : ℕ := Nat.ceil (d / 100)
  have hpick_Δ : 100 * Δ ≤ d_pick := by
    exact_mod_cast (by linarith [linear_le_pow_twenty Δ] : 100 * (Δ : ℝ) ≤ d / 100).trans
      (Nat.le_ceil _)
  have hpick_min : d_pick + 103 ≤ Nat.floor (d / 32) := Nat.le_floor <| by
    have hceil : (d_pick : ℝ) < d / 100 + 1 := Nat.ceil_lt_add_one (by positivity)
    norm_num at hd_big; push_cast; linarith
  let c : ℝ := 1 / (4 * 10 ^ 5 * d ^ 6 * ((d_pick + 2 : ℕ) : ℝ))
  refine ⟨c, by positivity, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (binomialRandom_real_exists_good_subgraph_tendsto hd1000 p hp) tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦ probReal_le_one' _)⟩
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (2 * 10 ^ 5 * d ^ 6))] with n _
  refine measureReal_mono (h₂ := measure_ne_top _ _) ?_
  rintro G ⟨A, hAne, hAdeg, hAavg, _⟩ m hm T _ hTree hTΔ
  have : Nonempty (A : Set (Fin n)) := ⟨⟨hAne.choose, hAne.choose_spec⟩⟩
  have hpick_log : (5 * 10 ^ 7 : ℝ) * Real.log (max ((Nat.floor (100 * d) : ℕ) : ℝ) 1) + 100 ≤
      (d_pick : ℝ) := by
    have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (max_le (Nat.floor_le (by positivity)) (by linarith : (1 : ℝ) ≤ 100 * d))
    linarith [Nat.le_ceil (d / 100)]
  have hk_bound : 2 * (d_pick + 2) * m ≤ Nat.floor ((n : ℝ) / (10 ^ 5 * d ^ 6)) := Nat.le_floor <|
    (calc ((2 * (d_pick + 2) * m : ℕ) : ℝ)
        = 2 * ((d_pick + 2 : ℕ) : ℝ) * (m : ℝ) := by push_cast; ring
      _ ≤ 2 * ((d_pick + 2 : ℕ) : ℝ) * (c * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (n : ℝ) / (2 * 10 ^ 5 * d ^ 6) := by simp only [c]; field_simp; ring).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
        (by linarith [show (0 : ℝ) ≤ 10 ^ 5 * d ^ 6 by positivity]))
  obtain ⟨f⟩ := containsInducedIn_self_iff.mp <|
    exists_induced_tree_of_minDegree_maxDegree_avgDegree
      (G := G.induce (A : Set (Fin n))) (J := G.induce (A : Set (Fin n)))
      le_rfl (fun v ↦ Nat.le_floor (hAdeg v).2)
      (fun v ↦ by exact_mod_cast (Nat.floor_le (by positivity)).trans (hAdeg v).1)
      hAavg hpick_Δ hpick_min hpick_log hk_bound T hTree (Fintype.card_fin m) hTΔ
  exact ⟨(SimpleGraph.Embedding.induce (A : Set (Fin n))).comp f⟩

end QualitativeApplications

end Papers.arxiv_2406_04260
