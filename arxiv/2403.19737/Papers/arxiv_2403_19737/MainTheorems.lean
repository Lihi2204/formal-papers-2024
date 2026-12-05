module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Hong Liu, Zixiang Xu, Qiang
   Zhou, "Piercing Independent Sets in Graphs without Large Induced Matching", arXiv:2403.19737,
   https://arxiv.org/abs/2403.19737, DOI: https://doi.org/10.37236/13469. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.WagonMatching
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Papers.arxiv_2403_19737.Defs

import PaperLib.Combinatorics.SetFamily.Trace
import Mathlib.Tactic.Positivity
import Papers.arxiv_2403_19737.VCBound

/-!
# Piercing Maximum Independent Sets in Induced-Matching-Free Graphs

This module completes the formalization of `main.tex` (Ai, Liu, Xu,
and Zhou, *Piercing independent sets in graphs without large induced matching*):

1. **Explicit quasi-polynomial piercing bound**: proves that every finite
   simple graph `G` with `2 ≤ G.cliqueNum` and no induced matching of size `t` satisfies
   `(maxIndepPiercingNum G : ℝ) ≤ 10 * t ^ t * G.cliqueNum ^ (3 * t - 3) * Real.log G.cliqueNum`,
   along with the extended `ℕ∞`-piercing attainment form
   `Papers.arxiv_2403_19737.maxIndepPiercingENum_le_ten_mul_pow_mul_log` and the
   induced-`starForest t 1`-free corollary
   `Papers.arxiv_2403_19737.maxIndepPiercingNum_le_ten_mul_pow_mul_log_of_isInducedSubgraphFree`.
2. **Resolution of the Hajebi–Li–Spirkl polynomial piercing conjecture**:
   deduces that for every `t : ℕ`, there exists `c : ℕ` (`c = 10 * t ^ t + 3 * t`) such that every
   nonempty finite graph `G` without an induced matching of size `t` satisfies
   `maxIndepPiercingNum G ≤ G.cliqueNum ^ c` and
   `maxIndepPiercingENum G ≤ (G.cliqueNum ^ c : ℕ∞)`.
3. **Polynomial piercing implies the Erdős–Hajnal property (Introduction Observation (3))**:
   proves that any hereditary graph class on `Fin n` whose nonempty members satisfy
   `maxIndepPiercingNum G ≤ G.cliqueNum ^ c` has `SimpleGraph.HasErdosHajnalProperty`, and deduces
   `SimpleGraph.HasErdosHajnalGraph (starForest t 1)` for every `t : ℕ`.
4. **Intended-domain joint non-vacuity witness**: verifies on `cycleGraph 5` at `t = 2` that all
   hypotheses and invariants take nontrivial values simultaneously (`ω = 2`, `α = 2`, `2K₂`-free,
   `vcDim = 2`, `maxIndepPiercingNum = 3`).

## Main declarations

- `Papers.arxiv_2403_19737.maxIndepPiercingNum_le_ten_mul_pow_mul_log`,
  `Papers.arxiv_2403_19737.maxIndepPiercingENum_le_ten_mul_pow_mul_log`,
  `Papers.arxiv_2403_19737.maxIndepPiercingNum_le_ten_mul_pow_mul_log_of_isInducedSubgraphFree`.
- `Papers.arxiv_2403_19737.exists_pow_maxIndepPiercingNum_le_cliqueNum_pow`,
  `Papers.arxiv_2403_19737.exists_pow_maxIndepPiercingENum_le_cliqueNum_pow`.
- `Papers.arxiv_2403_19737.hasErdosHajnalProperty_of_maxIndepPiercingNum_le_pow`,
  `Papers.arxiv_2403_19737.hasErdosHajnalGraph_starForest_one`.
- `Papers.arxiv_2403_19737.exists_cycleGraph_five_maxIndepPiercingNum_witness`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{theorem1}` and Section 2 conclusion (lines 138–140, 155–156):
  `Papers.arxiv_2403_19737.maxIndepPiercingNum_le_ten_mul_pow_mul_log`,
  `Papers.arxiv_2403_19737.maxIndepPiercingENum_le_ten_mul_pow_mul_log`,
  `Papers.arxiv_2403_19737.maxIndepPiercingNum_le_ten_mul_pow_mul_log_of_isInducedSubgraphFree`.
- `\label{conj:Matching}` (lines 130–132):
  `Papers.arxiv_2403_19737.exists_pow_maxIndepPiercingNum_le_cliqueNum_pow`,
  `Papers.arxiv_2403_19737.exists_pow_maxIndepPiercingENum_le_cliqueNum_pow`.
- Introduction Observation (3) (lines 125–126):
  `Papers.arxiv_2403_19737.hasErdosHajnalProperty_of_maxIndepPiercingNum_le_pow`,
  `Papers.arxiv_2403_19737.hasErdosHajnalGraph_starForest_one`.
- Intended-domain joint non-vacuity witness:
  `Papers.arxiv_2403_19737.exists_cycleGraph_five_maxIndepPiercingNum_witness`.

## Formalization Notes

See `README.md#formalization-notes`: in `\label{theorem1}` (`main.tex`, lines 138–140 and 155),
the inequality $h(G) \le 10 t^t \omega(G)^{3t - 3} \log \omega(G)$ requires $\omega(G) \ge 2$;
when $\omega(G) = 1$ (for instance on the two-vertex edgeless graph $G = \bot$ with $t = 2$),
$\log 1 = 0$ makes the right-hand side $0$ while $h(G) = 1$, because the step
$\log 11 \le 4 \log \omega(G)$ requires $\omega(G) \ge 2$. Requiring `2 ≤ G.cliqueNum` repairs the
bound sharply.
-/

public section

namespace Papers.arxiv_2403_19737

open SimpleGraph

/-! ### 1. Explicit Quasi-Polynomial Piercing Bound -/

section Theorem1

private lemma choose_add_le_mul_pow {ω : ℕ} (hω : 1 ≤ ω) :
    ∀ k : ℕ, (ω + k).choose k ≤ (k + 1) * ω ^ k
  | 0 => by simp
  | k + 1 => by
    have hrec := choose_add_le_mul_pow hω k
    have hid : (k + 1) * (ω + (k + 1)).choose (k + 1) = (ω + k + 1) * (ω + k).choose k := by
      rw [← add_assoc]
      linarith [Nat.add_one_mul_choose_eq (ω + k) k]
    have hlin : ω + k + 1 ≤ (k + 2) * ω := by
      have hmul : k + 1 ≤ (k + 1) * ω := by simpa using Nat.mul_le_mul_left (k + 1) hω
      calc ω + k + 1 = ω + (k + 1) := by ring
        _ ≤ ω + (k + 1) * ω := Nat.add_le_add_left hmul ω
        _ = (k + 2) * ω := by ring
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos k)
    rw [hid]
    calc (ω + k + 1) * (ω + k).choose k
        ≤ ((k + 2) * ω) * ((k + 1) * ω ^ k) := Nat.mul_le_mul hlin hrec
      _ = (k + 1) * ((k + 2) * ω ^ (k + 1)) := by ring

private lemma choose_cliqueNum_add_sub_one_le {ω t : ℕ} (hω : 1 ≤ ω) (ht : 1 ≤ t) :
    (ω + t - 1).choose (t - 1) ≤ t * ω ^ (t - 1) := by
  have h := choose_add_le_mul_pow hω (t - 1)
  have h1 : ω + (t - 1) = ω + t - 1 := by omega
  have h2 : t - 1 + 1 = t := by omega
  rwa [h1, h2] at h

private lemma log_eleven_mul_pow_le {ω t : ℕ} (hω : 2 ≤ ω) (ht : 1 ≤ t) :
    Real.log (11 * (ω : ℝ) ^ (2 * t - 2)) ≤ (2 * (t : ℝ) + 2) * Real.log (ω : ℝ) := by
  have h11_le : (11 : ℝ) ≤ (ω : ℝ) ^ 4 := by
    calc (11 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (ω : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hω) 4
  have hlog11 : Real.log 11 ≤ 4 * Real.log (ω : ℝ) := by
    calc Real.log 11 ≤ Real.log ((ω : ℝ) ^ 4) := Real.log_le_log (by norm_num) h11_le
      _ = 4 * Real.log (ω : ℝ) := by rw [Real.log_pow]; norm_num
  have hω_pos : (0 : ℝ) < (ω : ℝ) := by
    exact_mod_cast (by omega : 0 < ω)
  rw [Real.log_mul (by norm_num) (pow_pos hω_pos _).ne', Real.log_pow]
  have hsub : ((2 * t - 2 : ℕ) : ℝ) = 2 * (t : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hsub]
  linarith

/-- Every finite simple graph `G` with `2 ≤ G.cliqueNum` and no induced matching of `ncard` equal
to `t` satisfies
`(maxIndepPiercingNum G : ℝ) ≤ 10 * t ^ t * G.cliqueNum ^ (3 * t - 3) * Real.log G.cliqueNum`. -/
theorem maxIndepPiercingNum_le_ten_mul_pow_mul_log {V : Type*} [Finite V]
    {G : SimpleGraph V} (t : ℕ) (hω : 2 ≤ G.cliqueNum)
    (hM : ¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M) :
    (maxIndepPiercingNum G : ℝ) ≤
      10 * (t : ℝ) ^ t * (G.cliqueNum : ℝ) ^ (3 * t - 3) * Real.log (G.cliqueNum : ℝ) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact absurd ⟨∅, Set.ncard_empty _, G.isInducedMatching_empty⟩ hM
  rcases eq_or_ne t 1 with rfl | ht1
  · classical
    obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
    have hK2 : 2 ≤ K.card := hK.card_eq ▸ hω
    obtain ⟨K', hK'sub, hK'card⟩ := Finset.exists_subset_card_eq hK2
    obtain ⟨a, b, hab_ne, hK'eq⟩ := Finset.card_eq_two.mp hK'card
    have haK : a ∈ K := hK'sub (hK'eq ▸ Finset.mem_insert_self a {b})
    have hbK : b ∈ K := hK'sub (hK'eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hadj : G.Adj a b := hK.isClique haK hbK hab_ne
    exact absurd ⟨{s(a, b)}, Set.ncard_singleton _, isInducedMatching_singleton_iff.mpr hadj⟩ hM
  have ht2 : 2 ≤ t := by omega
  have ht : 1 ≤ t := by omega
  have hω1 : 1 ≤ G.cliqueNum := by omega
  have hhw := maxIndepPiercingNum_le_two_mul_choose_mul_pow_log ht hω1 hM
  set ω : ℕ := G.cliqueNum
  have hω_one : (1 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω1
  have hch : (((ω + t - 1).choose (t - 1) : ℕ) : ℝ) ≤ (t : ℝ) * (ω : ℝ) ^ (t - 1) := by
    exact_mod_cast choose_cliqueNum_add_sub_one_le hω1 ht
  have hlog := log_eleven_mul_pow_le hω ht
  have hpow_one : (1 : ℝ) ≤ (ω : ℝ) ^ (2 * t - 2) := one_le_pow₀ hω_one
  have hlog_nn : 0 ≤ Real.log (11 * (ω : ℝ) ^ (2 * t - 2)) := Real.log_nonneg (by linarith)
  have hlogω_nn : 0 ≤ Real.log (ω : ℝ) := Real.log_nonneg hω_one
  have hfac1 : 2 * (((ω + t - 1).choose (t - 1) : ℕ) : ℝ) * (ω : ℝ) ^ (2 * t - 2) ≤
      2 * ((t : ℝ) * (ω : ℝ) ^ (t - 1)) * (ω : ℝ) ^ (2 * t - 2) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left hch (by norm_num)
  have hstep1 :
      2 * (((ω + t - 1).choose (t - 1) : ℕ) : ℝ) * (ω : ℝ) ^ (2 * t - 2) *
          Real.log (11 * (ω : ℝ) ^ (2 * t - 2)) ≤
        2 * ((t : ℝ) * (ω : ℝ) ^ (t - 1)) * (ω : ℝ) ^ (2 * t - 2) *
          ((2 * (t : ℝ) + 2) * Real.log (ω : ℝ)) :=
    mul_le_mul hfac1 hlog hlog_nn (by positivity)
  have hexp : (t - 1) + (2 * t - 2) = 3 * t - 3 := by omega
  have hrew :
      2 * ((t : ℝ) * (ω : ℝ) ^ (t - 1)) * (ω : ℝ) ^ (2 * t - 2) *
          ((2 * (t : ℝ) + 2) * Real.log (ω : ℝ)) =
        (2 * (t : ℝ) * (2 * (t : ℝ) + 2)) * (ω : ℝ) ^ (3 * t - 3) * Real.log (ω : ℝ) := by
    calc 2 * ((t : ℝ) * (ω : ℝ) ^ (t - 1)) * (ω : ℝ) ^ (2 * t - 2) *
            ((2 * (t : ℝ) + 2) * Real.log (ω : ℝ))
        = (2 * (t : ℝ) * (2 * (t : ℝ) + 2)) *
            ((ω : ℝ) ^ (t - 1) * (ω : ℝ) ^ (2 * t - 2)) * Real.log (ω : ℝ) := by ring
      _ = (2 * (t : ℝ) * (2 * (t : ℝ) + 2)) * (ω : ℝ) ^ (3 * t - 3) * Real.log (ω : ℝ) := by
          rw [← pow_add, hexp]
  have ht_coeff : 2 * (t : ℝ) * (2 * (t : ℝ) + 2) ≤ 10 * (t : ℝ) ^ t := by
    have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    have hsq : 2 * (t : ℝ) * (2 * (t : ℝ) + 2) ≤ 10 * (t : ℝ) ^ 2 := by nlinarith
    have hpow : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ t := pow_le_pow_right₀ (by linarith) ht2
    exact hsq.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hstep2 :
      (2 * (t : ℝ) * (2 * (t : ℝ) + 2)) * (ω : ℝ) ^ (3 * t - 3) * Real.log (ω : ℝ) ≤
        10 * (t : ℝ) ^ t * (ω : ℝ) ^ (3 * t - 3) * Real.log (ω : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hlogω_nn
    exact mul_le_mul_of_nonneg_right ht_coeff (by positivity)
  exact hhw.trans ((hstep1.trans_eq hrew).trans hstep2)

/-- Extended piercing-number attainment form of
`Papers.arxiv_2403_19737.maxIndepPiercingNum_le_ten_mul_pow_mul_log`: every finite simple graph
`G` with `2 ≤ G.cliqueNum` and no induced matching of `ncard` equal to `t` admits a
maximum-independent-set piercing set `T` attaining `maxIndepPiercingENum G` with
`(T.card : ℝ) ≤ 10 * t ^ t * G.cliqueNum ^ (3 * t - 3) * Real.log G.cliqueNum`. -/
theorem maxIndepPiercingENum_le_ten_mul_pow_mul_log {V : Type*} [Finite V]
    {G : SimpleGraph V} (t : ℕ) (hω : 2 ≤ G.cliqueNum)
    (hM : ¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M) :
    ∃ T : Finset V, IsMaxIndepPiercingSet G T ∧
      maxIndepPiercingENum G = (T.card : ℕ∞) ∧
      (T.card : ℝ) ≤
        10 * (t : ℝ) ^ t * (G.cliqueNum : ℝ) ^ (3 * t - 3) * Real.log (G.cliqueNum : ℝ) := by
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
  have : Nonempty V := ⟨hKne.choose⟩
  obtain ⟨T, hT, hcard⟩ := exists_isMaxIndepPiercingSet_card_eq G
  refine ⟨T, hT, ?_, ?_⟩
  · rw [maxIndepPiercingENum_eq_coe_maxIndepPiercingNum G, hcard]
  · rw [hcard]
    exact maxIndepPiercingNum_le_ten_mul_pow_mul_log t hω hM

/-- Induced-`starForest t 1`-free (`t K₂`-free) corollary of
`Papers.arxiv_2403_19737.maxIndepPiercingNum_le_ten_mul_pow_mul_log`. -/
theorem maxIndepPiercingNum_le_ten_mul_pow_mul_log_of_isInducedSubgraphFree {V : Type*} [Finite V]
    {G : SimpleGraph V} (t : ℕ) (hω : 2 ≤ G.cliqueNum)
    (hF : G.IsInducedSubgraphFree (starForest t 1)) :
    (maxIndepPiercingNum G : ℝ) ≤
      10 * (t : ℝ) ^ t * (G.cliqueNum : ℝ) ^ (3 * t - 3) * Real.log (G.cliqueNum : ℝ) := by
  exact maxIndepPiercingNum_le_ten_mul_pow_mul_log t hω
    ((G.isInducedSubgraphFree_starForest_one_iff_not_exists_set_isInducedMatching t).mp hF)

end Theorem1

/-! ### 2. Polynomial Piercing Bound in Clique Number -/

section MatchingConjecture

private lemma isClique_pair_of_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (hadj : G.Adj a b) : G.IsClique (({a, b} : Finset V) : Set V) := by
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact hadj
  · exact hadj.symm
  · exact absurd rfl hxy

/-- Resolution of the Hajebi–Li–Spirkl conjecture: for every `t : ℕ`, there exists `c : ℕ` such
that every nonempty finite simple graph `G` without an induced matching of `ncard` equal to `t`
satisfies `maxIndepPiercingNum G ≤ G.cliqueNum ^ c`. -/
theorem exists_pow_maxIndepPiercingNum_le_cliqueNum_pow.{u} (t : ℕ) :
    ∃ c : ℕ, ∀ (V : Type u) [Finite V] [Nonempty V] (G : SimpleGraph V),
      (¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M) →
        maxIndepPiercingNum G ≤ G.cliqueNum ^ c := by
  refine ⟨10 * t ^ t + 3 * t, fun V _ _ G hM ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · exact absurd ⟨∅, Set.ncard_empty _, G.isInducedMatching_empty⟩ hM
  have hω1 : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  rcases lt_or_ge G.cliqueNum 2 with hlt2 | hω2
  · have hω_eq : G.cliqueNum = 1 := by omega
    have hbot : G = ⊥ := by
      rw [eq_bot_iff_forall_not_adj]
      intro u v hadj
      classical
      have hle := (isClique_pair_of_adj hadj).card_le_cliqueNum
      rw [Finset.card_pair (G.ne_of_adj hadj), hω_eq] at hle
      omega
    rw [hω_eq, one_pow, hbot, maxIndepPiercingNum_bot]
  · have ht1 : 1 ≤ t := by omega
    have hmain := maxIndepPiercingNum_le_ten_mul_pow_mul_log t hω2 hM
    set ω : ℕ := G.cliqueNum
    have hcoeff_nat : 10 * t ^ t ≤ ω ^ (10 * t ^ t) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hω2 (10 * t ^ t))
    have hcoeff : 10 * (t : ℝ) ^ t ≤ (ω : ℝ) ^ (10 * t ^ t) := by
      exact_mod_cast hcoeff_nat
    have hω_pos : (0 : ℝ) < (ω : ℝ) := by exact_mod_cast (by omega : 0 < ω)
    have hω_one : (1 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω1
    have hlog_nn : 0 ≤ Real.log (ω : ℝ) := Real.log_nonneg hω_one
    have hlog_le : Real.log (ω : ℝ) ≤ (ω : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hω_pos]
    have hmul1 : 10 * (t : ℝ) ^ t * (ω : ℝ) ^ (3 * t - 3) ≤
        (ω : ℝ) ^ (10 * t ^ t) * (ω : ℝ) ^ (3 * t - 3) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have hmul2 :
        10 * (t : ℝ) ^ t * (ω : ℝ) ^ (3 * t - 3) * Real.log (ω : ℝ) ≤
          (ω : ℝ) ^ (10 * t ^ t) * (ω : ℝ) ^ (3 * t - 3) * (ω : ℝ) :=
      mul_le_mul hmul1 hlog_le hlog_nn (by positivity)
    have hpow_combine :
        (ω : ℝ) ^ (10 * t ^ t) * (ω : ℝ) ^ (3 * t - 3) * (ω : ℝ) ≤
          (ω : ℝ) ^ (10 * t ^ t + 3 * t) := by
      calc (ω : ℝ) ^ (10 * t ^ t) * (ω : ℝ) ^ (3 * t - 3) * (ω : ℝ)
          = (ω : ℝ) ^ (10 * t ^ t + (3 * t - 3) + 1) := by
            rw [← pow_add, ← pow_succ]
        _ ≤ (ω : ℝ) ^ (10 * t ^ t + 3 * t) :=
            pow_le_pow_right₀ hω_one (by omega)
    have hreal : (maxIndepPiercingNum G : ℝ) ≤ ((ω ^ (10 * t ^ t + 3 * t) : ℕ) : ℝ) := by
      simpa using hmain.trans (hmul2.trans hpow_combine)
    exact_mod_cast hreal

/-- Extended piercing-number (`ℕ∞`) form of
`Papers.arxiv_2403_19737.exists_pow_maxIndepPiercingNum_le_cliqueNum_pow`: for every `t : ℕ`,
there exists `c : ℕ` such that every nonempty finite simple graph `G` without an induced matching
of `ncard` equal to `t` satisfies `maxIndepPiercingENum G ≤ (G.cliqueNum ^ c : ℕ∞)`. -/
theorem exists_pow_maxIndepPiercingENum_le_cliqueNum_pow.{u} (t : ℕ) :
    ∃ c : ℕ, ∀ (V : Type u) [Finite V] [Nonempty V] (G : SimpleGraph V),
      (¬ ∃ M : Set (Sym2 V), M.ncard = t ∧ G.IsInducedMatching M) →
        maxIndepPiercingENum G ≤ (G.cliqueNum ^ c : ℕ∞) := by
  obtain ⟨c, hc⟩ := exists_pow_maxIndepPiercingNum_le_cliqueNum_pow.{u} t
  refine ⟨c, fun V _ _ G hM ↦ ?_⟩
  rw [maxIndepPiercingENum_eq_coe_maxIndepPiercingNum G]
  exact Nat.cast_le.mpr (hc V G hM)

end MatchingConjecture

/-! ### 3. Polynomial Piercing Bound Implies the Erdős–Hajnal Property -/

section ErdosHajnalFromPiercing

private lemma card_le_indepNum_mul_homogNum_pow
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hhered : ∀ {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)},
      H ⊴ G → P G → P H)
    {c : ℕ}
    (hpierce : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      1 ≤ n → P G → maxIndepPiercingNum G ≤ G.cliqueNum ^ c) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), P G → n ≤ G.indepNum * G.homogNum ^ c := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hPG
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact Nat.zero_le _
    · classical
      have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      obtain ⟨T, hT, hTcard⟩ := exists_isMaxIndepPiercingSet_card_eq G
      have hT_pos : 1 ≤ T.card := hTcard ▸ one_le_maxIndepPiercingNum G
      have hT_le : T.card ≤ G.homogNum ^ c :=
        (hTcard.trans_le (hpierce n G hn_pos hPG)).trans
          (Nat.pow_le_pow_left G.cliqueNum_le_homogNum c)
      let S : Finset (Fin n) := Finset.univ \ T
      let m : ℕ := S.card
      have hm_add : m + T.card = n := by
        simpa [S, m] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
      have hm_lt : m < n := by omega
      obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (by simp [m] : Fintype.card S = m)
      let f : Fin m ↪ Fin n := ⟨fun i ↦ (e.symm i).1, Subtype.val_injective.comp e.symm.injective⟩
      let H : SimpleGraph (Fin m) := G.comap f
      let emb : H ↪g G := ⟨f, Iff.rfl⟩
      have hPH : P H := hhered emb.isIndContained hPG
      have hrec : m ≤ H.indepNum * H.homogNum ^ c := ih m hm_lt H hPH
      have hhom_le : H.homogNum ^ c ≤ G.homogNum ^ c :=
        Nat.pow_le_pow_left emb.homogNum_le c
      have hind_succ : H.indepNum + 1 ≤ G.indepNum := by
        by_contra hnot
        obtain ⟨J, hJ⟩ := H.exists_isNIndepSet_indepNum
        let I : Finset (Fin n) := J.map f
        have hI_indep : G.IsIndepSet (I : Set (Fin n)) := by
          intro u hu v hv huv hadj
          simp only [I, Finset.coe_map, Set.mem_image, Finset.mem_coe] at hu hv
          obtain ⟨i, hi, rfl⟩ := hu
          obtain ⟨j, hj, rfl⟩ := hv
          have hij : i ≠ j := fun h ↦ huv (congrArg f h)
          exact hJ.isIndepSet hi hj hij hadj
        have hI_max : G.IsMaximumIndepSet I := by
          refine ⟨hI_indep, fun K hK ↦ ?_⟩
          have hI_card : I.card = H.indepNum := by simp [I, hJ.card_eq]
          have hK_le : K.card ≤ G.indepNum := hK.card_le_indepNum
          omega
        obtain ⟨v, hvT, hvI⟩ := isMaxIndepPiercingSet_iff.mp hT I hI_max
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hvI
        have hfS : f i ∈ S := (e.symm i).2
        exact (Finset.mem_sdiff.mp hfS).2 hvT
      calc n = m + T.card := hm_add.symm
        _ ≤ H.indepNum * H.homogNum ^ c + G.homogNum ^ c := Nat.add_le_add hrec hT_le
        _ ≤ H.indepNum * G.homogNum ^ c + G.homogNum ^ c :=
            Nat.add_le_add_right (Nat.mul_le_mul_left H.indepNum hhom_le) _
        _ = (H.indepNum + 1) * G.homogNum ^ c := by ring
        _ ≤ G.indepNum * G.homogNum ^ c := Nat.mul_le_mul_right _ hind_succ

/-- If `P` is a hereditary property of finite graphs on `Fin n` and every nonempty graph `G` in `P`
satisfies `maxIndepPiercingNum G ≤ G.cliqueNum ^ c` for a uniform exponent `c : ℕ`, then `P`
satisfies `SimpleGraph.HasErdosHajnalProperty`. -/
theorem hasErdosHajnalProperty_of_maxIndepPiercingNum_le_pow
    {P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hhered : ∀ {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)},
      H ⊴ G → P G → P H)
    {c : ℕ}
    (hpierce : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      1 ≤ n → P G → maxIndepPiercingNum G ≤ G.cliqueNum ^ c) :
    HasErdosHajnalProperty P := by
  rw [hasErdosHajnalProperty_iff_exists_pow_bound]
  refine ⟨c + 1, fun n G _ hPG ↦ ?_⟩
  rw [← G.homogNum_def]
  calc n ≤ G.indepNum * G.homogNum ^ c :=
        card_le_indepNum_mul_homogNum_pow hhered hpierce n G hPG
    _ ≤ G.homogNum * G.homogNum ^ c := Nat.mul_le_mul_right _ G.indepNum_le_homogNum
    _ = G.homogNum ^ (c + 1) := by ring

/-- For every `t : ℕ`, the `t`-edge matching graph `starForest t 1` satisfies the Erdős–Hajnal
property `SimpleGraph.HasErdosHajnalGraph`. -/
theorem hasErdosHajnalGraph_starForest_one (t : ℕ) :
    HasErdosHajnalGraph (starForest t 1) := by
  rw [hasErdosHajnalGraph_def]
  obtain ⟨c, hc⟩ := exists_pow_maxIndepPiercingNum_le_cliqueNum_pow.{0} t
  refine hasErdosHajnalProperty_of_maxIndepPiercingNum_le_pow
    (fun hHG hPG hF ↦ hPG (hF.trans hHG)) (c := c) fun n G hn hPG ↦ ?_
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfree : G.IsInducedSubgraphFree (starForest t 1) :=
    (G.isInducedSubgraphFree_def (starForest t 1)).mpr hPG
  exact hc (Fin n) G
    ((G.isInducedSubgraphFree_starForest_one_iff_not_exists_set_isInducedMatching t).mp hfree)

end ErdosHajnalFromPiercing

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness (`cycleGraph 5`, `t = 2`) -/

section CycleGraphFiveWitness

private lemma isIndepSet_pair_of_not_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (hna : ¬ G.Adj a b) : G.IsIndepSet (({a, b} : Finset V) : Set V) := by
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact hna
  · exact fun h ↦ hna h.symm
  · exact absurd rfl hxy

private lemma isMaximumIndepSet_cycleGraph_five_pair {a b : Fin 5}
    (hab : a ≠ b) (hna : ¬ (cycleGraph 5).Adj a b)
    (hind : (cycleGraph 5).indepNum = 2) :
    (cycleGraph 5).IsMaximumIndepSet {a, b} := by
  refine ⟨isIndepSet_pair_of_not_adj hna, fun t ht ↦ ?_⟩
  rw [Finset.card_pair hab, ← hind]
  exact ht.card_le_indepNum

private lemma indepNum_cycleGraph_five : (cycleGraph 5).indepNum = 2 := by
  refine le_antisymm ((cycleGraph 5).indepNum_le_homogNum.trans_eq homogNum_cycleGraph_five) ?_
  have hind02 : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) :=
    isIndepSet_pair_of_not_adj (by decide)
  simpa using hind02.card_le_indepNum

private lemma vcDim_maxIndepFinsets_cycleGraph_five :
    (maxIndepFinsets (cycleGraph 5)).vcDim = 2 := by
  let G := cycleGraph 5
  have hind : G.indepNum = 2 := indepNum_cycleGraph_five
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hScard, hS⟩ := Finset.exists_shatters_card_eq_vcDim (maxIndepFinsets_nonempty G)
    obtain ⟨I, hI_mem, hSI⟩ := hS Finset.Subset.rfl
    have hsub : S ⊆ I := fun x hx ↦ (Finset.mem_inter.mp (hSI.symm ▸ hx)).2
    have hIcard : I.card = 2 := (card_eq_indepNum_of_mem_maxIndepFinsets hI_mem).trans hind
    exact hScard ▸ (Finset.card_le_card hsub).trans_eq hIcard
  · have hsh : (maxIndepFinsets G).Shatters ({0, 2} : Finset (Fin 5)) := by
      intro S' hS'
      have hpow : ({0, 2} : Finset (Fin 5)).powerset = {∅, {0}, {2}, {0, 2}} := by decide
      have hmem : S' ∈ ({∅, {0}, {2}, {0, 2}} : Finset (Finset (Fin 5))) :=
        hpow ▸ Finset.mem_powerset.mpr hS'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · exact ⟨{1, 3}, mem_maxIndepFinsets_iff.mpr
          (isMaximumIndepSet_cycleGraph_five_pair (by decide) (by decide) hind), by decide⟩
      · exact ⟨{0, 3}, mem_maxIndepFinsets_iff.mpr
          (isMaximumIndepSet_cycleGraph_five_pair (by decide) (by decide) hind), by decide⟩
      · exact ⟨{2, 4}, mem_maxIndepFinsets_iff.mpr
          (isMaximumIndepSet_cycleGraph_five_pair (by decide) (by decide) hind), by decide⟩
      · exact ⟨{0, 2}, mem_maxIndepFinsets_iff.mpr
          (isMaximumIndepSet_cycleGraph_five_pair (by decide) (by decide) hind), by decide⟩
    simpa using hsh.card_le_vcDim

private lemma maxIndepPiercingNum_cycleGraph_five :
    maxIndepPiercingNum (cycleGraph 5) = 3 := by
  let G := cycleGraph 5
  have hind : G.indepNum = 2 := indepNum_cycleGraph_five
  refine le_antisymm ?_ ?_
  · have hp012 : IsMaxIndepPiercingSet G {0, 1, 2} := by
      rw [isMaxIndepPiercingSet_iff]
      intro I hI
      by_contra hdisj
      push Not at hdisj
      have hsub34 : I ⊆ {3, 4} := by
        intro x hxI
        have hx012 : x ∉ ({0, 1, 2} : Finset (Fin 5)) := fun hx ↦ hdisj x hx hxI
        fin_cases x <;> simp_all
      have hIcard : I.card = 2 := (G.maximumIndepSet_card_eq_indepNum I hI).trans hind
      have hIeq : I = {3, 4} :=
        Finset.eq_of_subset_of_card_le hsub34 (by rw [hIcard]; decide)
      have h3I : (3 : Fin 5) ∈ I := hIeq ▸ (by simp)
      have h4I : (4 : Fin 5) ∈ I := hIeq ▸ (by simp)
      exact hI.isIndepSet h3I h4I (by decide) (by decide)
    exact hp012.maxIndepPiercingNum_le_card.trans_eq (by decide)
  · obtain ⟨T, hT, hTcard⟩ := exists_isMaxIndepPiercingSet_card_eq G
    rw [← hTcard]
    by_contra hlt
    have hT_pos : 1 ≤ T.card := hTcard ▸ one_le_maxIndepPiercingNum G
    have hex_ab : ∃ a b : Fin 5, ∀ x ∈ T, x = a ∨ x = b := by
      have h12 : T.card = 1 ∨ T.card = 2 := by omega
      rcases h12 with h1 | h2
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨a, a, fun x hx ↦ Or.inl (Finset.mem_singleton.mp hx)⟩
      · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
        exact ⟨a, b, fun x hx ↦ by simpa using hx⟩
    obtain ⟨a, b, hab⟩ := hex_ab
    have hmiss : ∀ x y : Fin 5,
        (x ∉ ({0, 2} : Finset (Fin 5)) ∧ y ∉ ({0, 2} : Finset (Fin 5))) ∨
        (x ∉ ({1, 3} : Finset (Fin 5)) ∧ y ∉ ({1, 3} : Finset (Fin 5))) ∨
        (x ∉ ({2, 4} : Finset (Fin 5)) ∧ y ∉ ({2, 4} : Finset (Fin 5))) ∨
        (x ∉ ({0, 3} : Finset (Fin 5)) ∧ y ∉ ({0, 3} : Finset (Fin 5))) ∨
        (x ∉ ({1, 4} : Finset (Fin 5)) ∧ y ∉ ({1, 4} : Finset (Fin 5))) := by
      decide
    have hno_hit : ∀ {J : Finset (Fin 5)}, G.IsMaximumIndepSet J → a ∉ J → b ∉ J → False := by
      intro J hJ haJ hbJ
      obtain ⟨v, hvT, hvJ⟩ := isMaxIndepPiercingSet_iff.mp hT J hJ
      rcases hab v hvT with rfl | rfl
      · exact haJ hvJ
      · exact hbJ hvJ
    rcases hmiss a b with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hno_hit (isMaximumIndepSet_cycleGraph_five_pair (by decide) (by decide) hind) ha hb
    · exact hno_hit (isMaximumIndepSet_cycleGraph_five_pair (by decide) (by decide) hind) ha hb
    · exact hno_hit (isMaximumIndepSet_cycleGraph_five_pair (by decide) (by decide) hind) ha hb
    · exact hno_hit (isMaximumIndepSet_cycleGraph_five_pair (by decide) (by decide) hind) ha hb
    · exact hno_hit (isMaximumIndepSet_cycleGraph_five_pair (by decide) (by decide) hind) ha hb

/-- Joint intended-domain non-vacuity witness on `G := cycleGraph 5` at `t = 2`: `C₅` has
`G.cliqueNum = 2`, `G.indepNum = 2`, no `2`-edge induced matching, `(maxIndepFinsets G).vcDim = 2`,
and `maxIndepPiercingNum G = 3`, satisfying
`Papers.arxiv_2403_19737.maxIndepPiercingNum_le_ten_mul_pow_mul_log` with nontrivial values of
every invariant. -/
theorem exists_cycleGraph_five_maxIndepPiercingNum_witness :
    let G := cycleGraph 5
    G.cliqueNum = 2 ∧
    G.indepNum = 2 ∧
    (¬ ∃ M : Set (Sym2 (Fin 5)), M.ncard = 2 ∧ G.IsInducedMatching M) ∧
    (maxIndepFinsets G).vcDim = 2 ∧
    maxIndepPiercingNum G = 3 ∧
    (maxIndepPiercingNum G : ℝ) ≤
      10 * (2 : ℝ) ^ 2 * (G.cliqueNum : ℝ) ^ (3 * 2 - 3) * Real.log (G.cliqueNum : ℝ) := by
  dsimp only
  have hM : ¬ ∃ M : Set (Sym2 (Fin 5)), M.ncard = 2 ∧ (cycleGraph 5).IsInducedMatching M :=
    ((cycleGraph 5).isInducedSubgraphFree_starForest_one_iff_not_exists_set_isInducedMatching 2).mp
      isInducedSubgraphFree_starForest_two_cycleGraph_five
  exact ⟨cliqueNum_cycleGraph_five, indepNum_cycleGraph_five, hM,
    vcDim_maxIndepFinsets_cycleGraph_five, maxIndepPiercingNum_cycleGraph_five,
    maxIndepPiercingNum_le_ten_mul_pow_mul_log 2 cliqueNum_cycleGraph_five.ge hM⟩

end CycleGraphFiveWitness

end Papers.arxiv_2403_19737
