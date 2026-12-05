module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Calvillo, Luc Devroye, Gábor
   Lugosi, "Subtractive random forests with two choices", arXiv:2405.10455,
   https://arxiv.org/abs/2405.10455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10455.OneChoice
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Renewal.Countdown.Mass

import TauCeti.Probability.Renewal.Countdown.Convergence
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Erdős–Feller–Pollard renewal convergence and second-moment analysis

Renewal-limit convergence for `rProb` and `vProb`, the longest-edge chain count `kJCount` /
`jCount` and leaf-hit set `kLSetStar` / `kDCount`, divergence of `E[J_n]`, and the second-moment
concentration lemma (`Var(J_n) / (E J_n)^2 → 0`) for `c`-choice (`c ≥ 2`) and two-choice
models (`Surf2arXiv.tex:436-446, 705-873, 1043-1064`).

## Main declarations

* `rProb_eq_renewalMeasure`, `rProb_tendsto_inv_mean`, `rProb_tendsto_zero`, `vProb_tendsto`:
  Erdős–Feller–Pollard renewal convergence (`Surf2arXiv.tex:436-446, 755-768`).
* `kJCount`, `jCount`, `kLSetStar`, `kDCount`, `kLSetStar_subset_kLeafSet`,
  `kJCount_le_sum_kDCount`: combinatorial leaf-opportunity counts and bounds.
* `integral_kJCount_eq`, `k_lemma_Divergence`, `lemma_Divergence`, `k_lemma_second_moment`,
  `lemma_second_moment`: divergence of `E[J_n]` and second-moment concentration.
-/

public section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2405_10455

/-! ### Erdős–Feller–Pollard renewal convergence -/

private lemma map_pred_apply_singleton (ν : Measure ℕ) (h0 : ν {0} = 0) (j : ℕ) :
    (ν.map Nat.pred) {j} = ν {j + 1} := by
  rw [Measure.map_apply (measurable_of_countable Nat.pred) (measurableSet_singleton j)]
  have hu : Nat.pred ⁻¹' {j} ⊆ ({0} : Set ℕ) ∪ {j + 1} := fun k hk => by cases k <;> simp_all
  refine le_antisymm ((measure_mono hu).trans ((measure_union_le _ _).trans_eq
    (by rw [h0, zero_add]))) (measure_mono fun k hk => by simp_all)

private lemma renewalMeasure_singleton_ne_top_and_eq (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h0 : ν {0} = 0) (n : ℕ) :
    ν.renewalMeasure {n} ≠ ⊤ ∧ ν.renewalMeasure.real {n} = rProb ν n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hmap : (ν.map Nat.pred).map Nat.succ = ν := Measure.map_succ_map_pred h0
    cases n with
    | zero =>
      have hz : ν.renewalMeasure {0} = 1 := by
        simpa [hmap] using Measure.renewalMeasure_map_succ_apply_zero (ν.map Nat.pred)
      exact ⟨by simp [hz], by rw [measureReal_def, hz, ENNReal.toReal_one, rProb_zero]⟩
    | succ m =>
      have hs : ν.renewalMeasure {m + 1} =
          ∑ j ∈ Finset.range (m + 1), (ν.map Nat.pred) {j} * ν.renewalMeasure {m - j} := by
        simpa [hmap] using Measure.renewalMeasure_map_succ_apply_succ (ν.map Nat.pred) m
      have hne : ∀ j ∈ Finset.range (m + 1),
          (ν.map Nat.pred) {j} * ν.renewalMeasure {m - j} ≠ ⊤ := fun j hj =>
        ENNReal.mul_ne_top (measure_ne_top _ _)
          (ih (m - j) (by rw [Finset.mem_range] at hj; omega)).1
      refine ⟨by rw [hs]; exact ENNReal.sum_ne_top.2 hne, ?_⟩
      rw [measureReal_def, hs, ENNReal.toReal_sum hne, rProb_succ_eq_sum_range ν h0 m]
      refine Finset.sum_congr rfl fun j hj => ?_; rw [Finset.mem_range] at hj
      rw [ENNReal.toReal_mul, map_pred_apply_singleton ν h0 j, qProb_def, measureReal_def,
        ← measureReal_def (μ := ν.renewalMeasure), (ih (m - j) (by omega)).2]

lemma rProb_eq_renewalMeasure (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h0 : ν {0} = 0) (n : ℕ) : rProb ν n = ν.renewalMeasure.real {n} :=
  (renewalMeasure_singleton_ne_top_and_eq ν h0 n).2.symm

lemma rProb_tendsto_of_isAperiodicDist (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h0 : ν {0} = 0) (haper : IsAperiodicDist ν) :
    Tendsto (rProb ν) atTop (𝓝 ((∫⁻ j : ℕ, (j : ℝ≥0∞) ∂ν)⁻¹).toReal) := by
  rw [show rProb ν = fun n : ℕ => (((ν.map Nat.pred).countdownKernel ^ n) 0).real {0} from
    funext fun n => by rw [rProb_eq_renewalMeasure ν h0 n, measureReal_def, measureReal_def,
      Measure.renewalMeasure_apply_singleton_eq_countdownKernel_pow ν h0 n]]
  exact Measure.tendsto_countdownKernel_map_pred_pow_apply_zero ν h0
    (isAperiodicDist_def ν ▸ haper)

private lemma integral_natCast_pos (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    (hint : Integrable (fun n : ℕ => (n : ℝ)) μ) : 0 < ∫ n : ℕ, (n : ℝ) ∂μ := by
  have hge : (Set.Ici (1 : ℕ)).indicator (fun _ => (1 : ℝ)) ≤ fun n : ℕ => (n : ℝ) := fun n => by
    rw [Set.indicator_apply]; split_ifs with hn
    exacts [Nat.one_le_cast.2 (Set.mem_Ici.1 hn), Nat.cast_nonneg n]
  have hle := integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ici) hint hge
  rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one,
    measureReal_def, show Set.Ici (1 : ℕ) = ({0} : Set ℕ)ᶜ by ext k; simp; omega,
    measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), h0, measure_univ] at hle
  simp only [tsub_zero, ENNReal.toReal_one] at hle; linarith

lemma rProb_tendsto_inv_mean (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    (haper : IsAperiodicDist μ) (hint : Integrable (fun n : ℕ => (n : ℝ)) μ) :
    Tendsto (rProb μ) atTop (𝓝 (∫ n : ℕ, (n : ℝ) ∂μ)⁻¹) ∧ 0 < (∫ n : ℕ, (n : ℝ) ∂μ)⁻¹ := by
  have hpos := integral_natCast_pos μ h0 hint
  have hlim := rProb_tendsto_of_isAperiodicDist μ h0 haper
  have hl : (∫⁻ j : ℕ, (j : ℝ≥0∞) ∂μ) = ENNReal.ofReal (∫ n : ℕ, (n : ℝ) ∂μ) :=
    ((ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => Nat.cast_nonneg _)).trans
      (lintegral_congr fun n => ENNReal.ofReal_natCast n)).symm
  rw [hl, ← ENNReal.ofReal_inv_of_pos hpos, ENNReal.toReal_ofReal (inv_pos.2 hpos).le] at hlim
  exact ⟨hlim, inv_pos.2 hpos⟩

lemma rProb_tendsto_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    (haper : IsAperiodicDist μ) (hinf : ¬Integrable (fun n : ℕ => (n : ℝ)) μ) :
    Tendsto (rProb μ) atTop (𝓝 0) := by
  have hlim := rProb_tendsto_of_isAperiodicDist μ h0 haper
  have htop : (∫⁻ j : ℕ, (j : ℝ≥0∞) ∂μ) = ⊤ := by
    by_contra hne
    exact hinf ⟨(measurable_of_countable _).aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, Real.eNorm_of_nonneg (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, lt_top_iff_ne_top] using hne⟩
  rwa [htop, ENNReal.inv_top, ENNReal.toReal_zero] at hlim

lemma vProb_tendsto {c : ℕ} (hc : 1 ≤ c) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (haper : IsAperiodicDist μ)
    (hint : Integrable (fun n : ℕ => (n : ℝ)) (minLaw c μ)) :
    Tendsto (vProb c μ) atTop (𝓝 (∫ n : ℕ, (n : ℝ) ∂(minLaw c μ))⁻¹) ∧
      0 < (∫ n : ℕ, (n : ℝ) ∂(minLaw c μ))⁻¹ := by
  have : NeZero c := ⟨by omega⟩
  rw [show vProb c μ = rProb (minLaw c μ) from funext fun n => vProb_def c μ n]
  exact rProb_tendsto_inv_mean (minLaw c μ) (minLaw_zero_eq_zero h0)
    (isAperiodicDist_minLaw_iff.2 haper) hint

lemma vProb_nonneg (c : ℕ) (μ : Measure ℕ) (n : ℕ) : 0 ≤ vProb c μ n :=
  vProb_def c μ n ▸ rProb_nonneg _ _

lemma vProb_le_one (c : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) : vProb c μ n ≤ 1 :=
  vProb_def c μ n ▸ rProb_le_one _ _

lemma tendsto_pProb_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Tendsto (pProb μ) atTop (𝓝 0) := by
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := fun n : ℕ => Set.Ici n)
    (fun _ => measurableSet_Ici.nullMeasurableSet) (fun _ _ h => Set.Ici_subset_Ici.2 h)
    ⟨0, measure_ne_top _ _⟩
  rw [show (⋂ n : ℕ, Set.Ici n) = ∅ by ext k; simpa using ⟨k + 1, Nat.lt_succ_self k⟩,
    measure_empty] at hlim
  rw [show pProb μ = fun n : ℕ => (μ (Set.Ici n)).toReal from
    funext fun n => by rw [pProb_def, measureReal_def]]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

/-! ### Combinatorial and measurable definitions (`kJCount`, `jCount`, `kLSetStar`, `kDCount`) -/

/-- Number of vertices `m ∈ [1, n]` on the shortest-edge chain `kSChain z n` whose longest
outgoing step reaches a leaf (`m ≤ max_i z i m`). -/
def kJCount {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 n,
    if (m : ℤ) ∈ kSChain z n ∧ m ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => z i m)
    then 1 else 0

lemma kJCount_def {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℕ) :
    kJCount z n = ∑ m ∈ Finset.Icc 1 n,
      if (m : ℤ) ∈ kSChain z n ∧ m ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => z i m)
      then 1 else 0 := by unfold kJCount; rfl

/-- Two-choice specialization `J_n` (`Surf2arXiv.tex:730`). -/
def jCount (z w : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 n, if (m : ℤ) ∈ sChain z w n ∧ m ≤ max (z m) (w m) then 1 else 0

lemma jCount_def (z w : ℕ → ℕ) (n : ℕ) :
    jCount z w n = ∑ m ∈ Finset.Icc 1 n,
      if (m : ℤ) ∈ sChain z w n ∧ m ≤ max (z m) (w m) then 1 else 0 := by unfold jCount; rfl

/-- Leaves reached from positive vertices on `kSChain z n` via their longest outgoing edge
(`Lset_n^*` in `Surf2arXiv.tex:879`). -/
def kLSetStar {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℕ) : Finset ℤ :=
  ((Finset.Icc (1 : ℕ) n).filter fun m : ℕ => (m : ℤ) ∈ kSChain z n ∧
    m ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => z i m)).image fun m : ℕ =>
      (m : ℤ) - ((Finset.univ.sup' Finset.univ_nonempty (fun i => z i m) : ℕ) : ℤ)

lemma kLSetStar_def {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℕ) :
    kLSetStar z n = ((Finset.Icc (1 : ℕ) n).filter fun m : ℕ => (m : ℤ) ∈ kSChain z n ∧
        m ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => z i m)).image fun m : ℕ =>
      (m : ℤ) - ((Finset.univ.sup' Finset.univ_nonempty (fun i => z i m) : ℕ) : ℤ) := by
  unfold kLSetStar; rfl

lemma mem_kLSetStar_iff {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℕ) (k : ℤ) :
    k ∈ kLSetStar z n ↔ ∃ m ∈ Finset.Icc (1 : ℕ) n, (m : ℤ) ∈ kSChain z n ∧
      m ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => z i m) ∧
      (m : ℤ) - ((Finset.univ.sup' Finset.univ_nonempty (fun i => z i m) : ℕ) : ℤ) = k := by
  simp only [kLSetStar_def, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- Number of positive vertices `m ∈ [1, n]` whose longest outgoing edge lands on `k`
(`D_{n,k}` in `Surf2arXiv.tex:882`). -/
def kDCount {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℕ) (k : ℤ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 n,
    if ((Finset.univ.sup' Finset.univ_nonempty (fun i => z i m) : ℕ) : ℤ) = (m : ℤ) - k
    then 1 else 0

lemma kDCount_def {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℕ) (k : ℤ) :
    kDCount z n k = ∑ m ∈ Finset.Icc 1 n,
      if ((Finset.univ.sup' Finset.univ_nonempty (fun i => z i m) : ℕ) : ℤ) = (m : ℤ) - k
      then 1 else 0 := by unfold kDCount; rfl

lemma kLSetStar_subset_kLeafSet {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℕ) :
    kLSetStar z n ⊆ kLeafSet z n := by
  intro k hk; rcases (mem_kLSetStar_iff z n k).1 hk with ⟨m, hm_icc, hm_c, _, hk_eq⟩
  have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm_icc).1
  refine mem_kLeafSet_iff.2 ⟨kReachSet_subset_of_mem (kSChain_subset_kReachSet z n hm_c)
    ?_, by omega⟩
  rw [kReachSet_pos z (by omega), Finset.mem_insert]; right
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin c => z i m)
  refine Finset.mem_biUnion.2 ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rw [show (max 1 (z i₀ (m : ℤ).toNat) : ℤ) = ((Finset.univ.sup' Finset.univ_nonempty
    (fun i => z i m) : ℕ) : ℤ) by rw [Int.toNat_natCast, ← hi₀]; omega, hk_eq]
  exact self_mem_kReachSet z k

lemma kLSetStar_card_le_card_kLeafSet {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℕ) :
    (kLSetStar z n).card ≤ (kLeafSet z n).card :=
  Finset.card_le_card (kLSetStar_subset_kLeafSet z n)

lemma kJCount_le_sum_kDCount {c : ℕ} [NeZero c] (z : Fin c → ℕ → ℕ) (n : ℕ) :
    kJCount z n ≤ ∑ k ∈ kLSetStar z n, kDCount z n k := by
  rw [kJCount_def]; simp_rw [kDCount_def]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m hm => ?_; split_ifs with h
  · let k₀ : ℤ :=
      (m : ℤ) - ((Finset.univ.sup' Finset.univ_nonempty (fun i => z i m) : ℕ) : ℤ)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      ((mem_kLSetStar_iff z n k₀).2 ⟨m, hm, h.1, h.2, rfl⟩))
    simp [show ((Finset.univ.sup' Finset.univ_nonempty (fun i => z i m) : ℕ) : ℤ) =
      (m : ℤ) - k₀ by dsimp [k₀]; ring]
  · exact Nat.zero_le _

/-- Embedding a pair of step sequences `(z, w)` into `Fin 2 → ℕ → ℕ`. -/
def pairFinTwo (z w : ℕ → ℕ) (i : Fin 2) (k : ℕ) : ℕ := if i = 0 then z k else w k

@[simp] lemma pairFinTwo_zero (z w : ℕ → ℕ) (k : ℕ) :
    pairFinTwo z w 0 k = z k := by unfold pairFinTwo; rfl

@[simp] lemma pairFinTwo_one (z w : ℕ → ℕ) (k : ℕ) : pairFinTwo z w 1 k = w k := by
  simp [pairFinTwo]

@[simp] lemma inf'_pairFinTwo (z w : ℕ → ℕ) (k : ℕ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 => pairFinTwo z w i k) =
      min (z k) (w k) :=
  le_antisymm (le_min (Finset.inf'_le _ (Finset.mem_univ 0))
    (Finset.inf'_le _ (Finset.mem_univ 1))) (Finset.le_inf' _ _ fun i _ => by
      fin_cases i; exacts [min_le_left _ _, min_le_right _ _])

@[simp] lemma sup'_pairFinTwo (z w : ℕ → ℕ) (k : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 => pairFinTwo z w i k) =
      max (z k) (w k) :=
  le_antisymm (Finset.sup'_le _ _ fun i _ => by
      fin_cases i; exacts [le_max_left _ _, le_max_right _ _])
    (max_le (Finset.le_sup' (f := fun i : Fin 2 => pairFinTwo z w i k) (Finset.mem_univ 0))
      (Finset.le_sup' (f := fun i : Fin 2 => pairFinTwo z w i k) (Finset.mem_univ 1)))

lemma kSChain_pairFinTwo (z w : ℕ → ℕ) (n : ℤ) : kSChain (pairFinTwo z w) n = sChain z w n := by
  rw [kSChain_def, sChain_def]; simp_rw [inf'_pairFinTwo]

lemma kReachSet_pairFinTwo (z w : ℕ → ℕ) (n : ℤ) :
    kReachSet (pairFinTwo z w) n = reachSet z w n := by
  induction hn : n.toNat using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    by_cases hle : n ≤ 0
    · simp [hle]
    · rw [kReachSet_pos _ (by omega), reachSet_pos _ _ (by omega)]; congr 1; ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two,
        pairFinTwo_zero, pairFinTwo_one, Finset.mem_union]
      rw [ih _ (by have := le_max_left (1 : ℤ) (z n.toNat : ℤ); omega) _ rfl,
        ih _ (by have := le_max_left (1 : ℤ) (w n.toNat : ℤ); omega) _ rfl]

lemma kLeafSet_pairFinTwo (z w : ℕ → ℕ) (n : ℤ) :
    kLeafSet (pairFinTwo z w) n = leafSet z w n := by
  ext x; simp [mem_kLeafSet_iff, mem_leafSet_iff, kReachSet_pairFinTwo]

lemma kLSetStar_pairFinTwo_card_le_numLeaves (z w : ℕ → ℕ) (n : ℕ) :
    (kLSetStar (pairFinTwo z w) n).card ≤ numLeaves z w n := by
  rw [numLeaves_def, ← kLeafSet_pairFinTwo]; exact kLSetStar_card_le_card_kLeafSet _ _

lemma kJCount_pairFinTwo (z w : ℕ → ℕ) (n : ℕ) : kJCount (pairFinTwo z w) n = jCount z w n := by
  simp [kJCount_def, jCount_def, kSChain_pairFinTwo]

private lemma kSChain_congr_nat {c : ℕ} [NeZero c] {x y : Fin c → ℕ → ℕ} {n : ℕ}
    (hxy : ∀ i k, k ≤ n → x i k = y i k) : kSChain x n = kSChain y n := by
  rw [kSChain_def, kSChain_def]; refine zChain_congr fun k _ hk2 => ?_
  rw [Int.toNat_natCast] at hk2; congr 1; ext i; exact hxy i k hk2

lemma measurable_kSChain_mem {Ω : Type*} [MeasurableSpace Ω] {c : ℕ} [NeZero c]
    {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k)) (m : ℤ) (n : ℕ) :
    Measurable fun ω => decide (m ∈ kSChain (fun i k => Z i k ω) n) :=
  measurable_of_prefix_k (c := c) (N := n) (Z := Z) (f := fun x => decide (m ∈ kSChain x n))
    (fun _ _ hxy => by rw [kSChain_congr_nat hxy]) hZ

private lemma measurableSet_kSChain_mem {Ω : Type*} [MeasurableSpace Ω] {c : ℕ} [NeZero c]
    {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k)) (m : ℤ) (n : ℕ) :
    MeasurableSet {ω | m ∈ kSChain (fun i k => Z i k ω) n} := by
  convert (measurable_kSChain_mem hZ m n) (measurableSet_singleton true) using 1; ext ω; simp

private lemma measurable_kMin {Ω : Type*} [MeasurableSpace Ω] {c : ℕ} [NeZero c]
    {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k)) (m : ℕ) :
    Measurable fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i m ω) :=
  (measurable_of_countable (f := fun x : Fin c → ℕ =>
    Finset.univ.inf' Finset.univ_nonempty x)).comp (measurable_pi_iff.2 fun i => hZ i m)

private lemma measurableSet_kMax_ge {Ω : Type*} [MeasurableSpace Ω] {c : ℕ} [NeZero c]
    {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k)) (m k : ℕ) :
    MeasurableSet {ω | k ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω)} :=
  ((measurable_of_countable (f := fun x : Fin c → ℕ =>
    Finset.univ.sup' Finset.univ_nonempty x)).comp (measurable_pi_iff.2 fun i => hZ i m))
    measurableSet_Ici

lemma measurable_kJCount {Ω : Type*} [MeasurableSpace Ω] {c : ℕ} [NeZero c]
    {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k)) (n : ℕ) :
    Measurable fun ω => kJCount (fun i k => Z i k ω) n :=
  measurable_of_prefix_k (c := c) (N := n) (Z := Z) (f := fun x => kJCount x n) (fun x y hxy => by
    rw [kJCount_def, kJCount_def, kSChain_congr_nat hxy]
    exact Finset.sum_congr rfl fun m hm => by simp_rw [show (fun i => x i m) = fun i => y i m from
      funext fun i => hxy i m (Finset.mem_Icc.1 hm).2]) hZ

lemma measurable_jCount {Ω : Type*} [MeasurableSpace Ω] {Z W : ℕ → Ω → ℕ}
    (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k)) (n : ℕ) :
    Measurable fun ω => jCount (fun k => Z k ω) (fun k => W k ω) n := by
  rw [show (fun ω => jCount (fun k => Z k ω) (fun k => W k ω) n) = fun ω => kJCount
    (fun i k => pairFinTwo (fun r => Z r ω) (fun r => W r ω) i k) n from
    funext fun ω => (kJCount_pairFinTwo _ _ n).symm]
  exact measurable_kJCount (fun i k => by fin_cases i; exacts [hZ k, hW k]) n

lemma measurable_kDCount {Ω : Type*} [MeasurableSpace Ω] {c : ℕ} [NeZero c]
    {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k)) (n : ℕ) (k : ℤ) :
    Measurable fun ω => kDCount (fun i r => Z i r ω) n k :=
  measurable_of_prefix_k (c := c) (N := n) (Z := Z) (f := fun x => kDCount x n k)
    (fun x y hxy => by
      rw [kDCount_def, kDCount_def]
      exact Finset.sum_congr rfl fun m hm => by
        simp_rw [show (fun i => x i m) = fun i => y i m from
          funext fun i => hxy i m (Finset.mem_Icc.1 hm).2]) hZ

lemma measurable_kLSetStar_card {Ω : Type*} [MeasurableSpace Ω] {c : ℕ} [NeZero c]
    {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k)) (n : ℕ) :
    Measurable fun ω => (kLSetStar (fun i k => Z i k ω) n).card := by
  refine measurable_of_prefix_k (c := c) (N := n) (Z := Z)
    (f := fun x => (kLSetStar x n).card) (fun x y hxy => ?_) hZ
  congr 1; ext k; simp only [mem_kLSetStar_iff]; constructor <;>
    rintro ⟨m, hm, h1, h2, h3⟩ <;> have hfun : (fun i => x i m) = fun i => y i m :=
      funext fun i => hxy i m (Finset.mem_Icc.1 hm).2
  exacts [⟨m, hm, kSChain_congr_nat hxy ▸ h1, hfun ▸ h2, hfun ▸ h3⟩,
    ⟨m, hm, (kSChain_congr_nat hxy).symm ▸ h1, hfun ▸ h2, hfun ▸ h3⟩]

/-! ### Block-independence, `E[kJCount]`, and `Lemma Divergence` -/

private lemma measurable_blockSigma_finset {Ω α : Type*} [MeasurableSpace α]
    {c : ℕ} {F : Fin c × ℕ → Ω → ℕ} {T : Set ℕ} (hT : T.Finite) {f : (Fin c → ℕ → ℕ) → α}
    (hf : ∀ x y : Fin c → ℕ → ℕ, (∀ i, ∀ t ∈ T, x i t = y i t) → f x = f y) :
    Measurable[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ T)]
      fun ω => f (fun i t => F (i, t) ω) := by
  classical
  let mask : ((Set.univ : Set (Fin c)) ×ˢ T → ℕ) → Fin c → ℕ → ℕ :=
    fun u i t => if ht : t ∈ T then u ⟨(i, t), Set.mem_univ i, ht⟩ else 0
  rw [show (fun ω => f (fun i t => F (i, t) ω)) = (f ∘ mask) ∘ (fun ω p => F p ω) from
    funext fun ω => hf _ _ fun i t ht => by simp [mask, ht], blockSigma_eq_comap_restrict]
  have : Finite ((Set.univ : Set (Fin c)) ×ˢ T) := Set.finite_univ.prod hT
  exact (measurable_of_countable (f ∘ mask)).comp (comap_measurable _)

private lemma measurableSet_blockSigma_finset {Ω : Type*}
    {c : ℕ} {F : Fin c × ℕ → Ω → ℕ} {T : Set ℕ} (hT : T.Finite) {s : Set (Fin c → ℕ → ℕ)}
    (hs : ∀ x y : Fin c → ℕ → ℕ, (∀ i, ∀ t ∈ T, x i t = y i t) → (x ∈ s ↔ y ∈ s)) :
    MeasurableSet[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ T)]
      {ω | (fun i t => F (i, t) ω) ∈ s} := by
  classical
  convert (measurable_blockSigma_finset hT (F := F) (f := fun x => decide (x ∈ s))
    fun x y hxy => by simp [hs x y hxy]) (measurableSet_singleton true) using 1; ext ω; simp

private lemma measurableSet_blockSigma_at {Ω : Type*} {c : ℕ}
    (F : Fin c × ℕ → Ω → ℕ) (m : ℕ) (P : (Fin c → ℕ) → Prop) :
    MeasurableSet[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ ({m} : Set ℕ))]
      {ω | P (fun i => F (i, m) ω)} :=
  measurableSet_blockSigma_finset (Set.finite_singleton m) (F := F) (s := {x | P fun i => x i m})
    fun x y hxy => by simp [show (fun i => x i m) = fun i => y i m from funext fun i => hxy i m rfl]

private lemma measurableSet_blockSigma_kSChain {Ω : Type*}
    {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ} {a b : ℕ} (hab : a ≤ b)
    {T : Set ℕ} (hT : T.Finite) (hsub : (Finset.Ioc a b : Set ℕ) ⊆ T) :
    MeasurableSet[blockSigma (fun p : Fin c × ℕ => Z p.1 p.2) ((Set.univ : Set (Fin c)) ×ˢ T)]
      {ω | (a : ℤ) ∈ kSChain (fun i k => Z i k ω) b} := by
  refine measurableSet_blockSigma_finset hT (s := {x | (a : ℤ) ∈ kSChain x b}) fun x y hxy => ?_
  change (a : ℤ) ∈ kSChain x b ↔ (a : ℤ) ∈ kSChain y b
  rw [kSChain_def, kSChain_def, nat_mem_zChain_iff_zero_mem_shift hab,
    nat_mem_zChain_iff_zero_mem_shift hab, zChain_congr]
  intro t _ ht2; rw [Int.toNat_natCast] at ht2
  congr 1; ext i; exact hxy i (a + t) (hsub (Finset.mem_Ioc.2 ⟨by omega, by omega⟩))

private lemma measureReal_inter_blockSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ} {F : Fin c × ℕ → Ω → ℕ} (hF : ∀ p, Measurable (F p)) (hindep : iIndepFun F P)
    {A B : Set ℕ} (hAB : Disjoint A B) {E₁ E₂ : Set Ω}
    (hE₁ : MeasurableSet[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ A)] E₁)
    (hE₂ : MeasurableSet[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ B)] E₂) :
    P.real (E₁ ∩ E₂) = P.real E₁ * P.real E₂ := by
  have hdisj : Disjoint ((Set.univ : Set (Fin c)) ×ˢ A) ((Set.univ : Set (Fin c)) ×ˢ B) :=
    Set.disjoint_left.2 fun ⟨_, r⟩ h1 h2 => Set.disjoint_left.1 hAB h1.2 h2.2
  rw [measureReal_def,
    ((indep_blockSigma_of_disjoint hindep hF hdisj).indepSet_of_measurableSet
      hE₁ hE₂).measure_inter_eq_mul,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma measureReal_inter4_blockSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ} {F : Fin c × ℕ → Ω → ℕ} (hF : ∀ p, Measurable (F p)) (hindep : iIndepFun F P)
    {T₁ T₂ T₃ T₄ : Set ℕ} (h12 : Disjoint T₁ T₂) (h13 : Disjoint T₁ T₃)
    (h14 : Disjoint T₁ T₄) (h23 : Disjoint T₂ T₃) (h24 : Disjoint T₂ T₄)
    (h34 : Disjoint T₃ T₄) {E₁ E₂ E₃ E₄ : Set Ω}
    (hE₁ : MeasurableSet[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ T₁)] E₁)
    (hE₂ : MeasurableSet[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ T₂)] E₂)
    (hE₃ : MeasurableSet[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ T₃)] E₃)
    (hE₄ : MeasurableSet[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ T₄)] E₄) :
    P.real (E₁ ∩ E₂ ∩ E₃ ∩ E₄) = P.real E₁ * P.real E₂ * P.real E₃ * P.real E₄ := by
  have hm : ∀ {A B : Set ℕ}, A ⊆ B → ∀ {E : Set Ω},
      MeasurableSet[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ A)] E →
      MeasurableSet[blockSigma F ((Set.univ : Set (Fin c)) ×ˢ B)] E :=
    fun hAB _ => (blockSigma_mono (Set.prod_mono_right hAB)) _
  have h34m := (hm Set.subset_union_left hE₃).inter (hm Set.subset_union_right hE₄)
  have h234m := (hm Set.subset_union_left hE₂).inter (hm Set.subset_union_right h34m)
  rw [show E₁ ∩ E₂ ∩ E₃ ∩ E₄ = E₁ ∩ (E₂ ∩ (E₃ ∩ E₄)) by simp [Set.inter_assoc],
    measureReal_inter_blockSigma hF hindep (h12.union_right (h13.union_right h14)) hE₁ h234m,
    measureReal_inter_blockSigma hF hindep (h23.union_right h24) hE₂ h34m,
    measureReal_inter_blockSigma hF hindep h34 hE₃ hE₄]; ring

private lemma iIndepFun_kMin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P) :
    iIndepFun (fun k ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω)) P := by
  let F : Fin c × ℕ → Ω → ℕ := fun p => Z p.1 p.2
  let B : ℕ → Set (Fin c × ℕ) := fun k => (Set.univ : Set (Fin c)) ×ˢ ({k} : Set ℕ)
  have hm : ∀ k, Measurable[blockSigma F (B k)]
      (fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω)) := fun k =>
    measurable_blockSigma_finset (Set.finite_singleton k) (F := F)
      (f := fun x => Finset.univ.inf' Finset.univ_nonempty (fun i => x i k))
      fun _ _ h => by congr 1; ext i; exact h i k rfl
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets hsets
  induction s using Finset.induction_on with
  | empty => simp [hindep.isProbabilityMeasure.measure_univ]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, MeasurableSet (sets i) := fun i hi => hsets i (Finset.mem_insert_of_mem hi)
    have h2 : MeasurableSet[blockSigma F (⋃ i ∈ s, B i)] (⋂ i ∈ s,
        (fun ω => Finset.univ.inf' Finset.univ_nonempty (fun r => Z r i ω)) ⁻¹' sets i) :=
      MeasurableSet.biInter s.countable_toSet fun i hi =>
        ((hm i).mono (blockSigma_mono (Set.subset_biUnion_of_mem hi)) le_rfl) (hs i hi)
    have hdisj : Disjoint (B a) (⋃ i ∈ s, B i) := Set.disjoint_left.2 fun ⟨_, k⟩ hka hks => by
      simp only [B, Set.mem_iUnion, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and,
        exists_prop] at hka hks; rcases hks with ⟨j, hjs, hj⟩; exact ha (hka ▸ hj ▸ hjs)
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      ((indep_blockSigma_of_disjoint hindep (fun p => hZ p.1 p.2) hdisj).indepSet_of_measurableSet
        ((hm a) (hsets a (Finset.mem_insert_self a s))) h2).measure_inter_eq_mul, ih hs]

private lemma measureReal_kSChain_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) {a b : ℕ} (hab : a ≤ b) :
    P.real {ω | (a : ℤ) ∈ kSChain (fun i k => Z i k ω) b} =
      vProb c (P.map (Z 0 0)) (b - a) := by
  let Zmin : ℕ → Ω → ℕ := fun k ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i k ω)
  have hZmin_map : ∀ k, P.map (Zmin k) = minLaw c (P.map (Z 0 0)) := fun k => by
    have hk := hindep.precomp (g := fun i : Fin c => (i, k)) fun i j h => (Prod.mk.inj h).1
    rw [minLaw_eq_map_of_iid (fun i => hZ i k) hk (fun i => (hid i k).trans (hid 0 k).symm),
      (hid 0 k).map_eq]
  have hset : {ω | (a : ℤ) ∈ kSChain (fun i k => Z i k ω) b} =
      {ω | (0 : ℤ) ∈ zChain (fun r => Zmin (a + r) ω) (b - a : ℕ)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [kSChain_def]
    exact nat_mem_zChain_iff_zero_mem_shift hab
  have hshift_ind : iIndepFun (fun r ω => Zmin (a + r) ω) P := by
    convert (iIndepFun_kMin hZ hindep).precomp (add_left_injective a) using 2 with r ω
    rw [Nat.add_comm]
  rw [hset, vProb_def, ← hZmin_map (a + 0)]
  exact rProb_eq_measureReal (fun r => measurable_kMin hZ (a + r)) hshift_ind
    (fun r => ⟨(measurable_kMin hZ _).aemeasurable, (measurable_kMin hZ _).aemeasurable, by
      rw [hZmin_map, hZmin_map]⟩) (b - a)

private lemma measureReal_kMax_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k)) (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) (m k : ℕ) :
    P.real {ω | k ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω)} =
      pStarProb c (P.map (Z 0 0)) k := by
  let Zmax : Ω → ℕ := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω)
  have hm_indep := hindep.precomp (g := fun i : Fin c => (i, m)) fun i j h => (Prod.mk.inj h).1
  have hcompl_eq : {ω | k ≤ Zmax ω}ᶜ = ⋂ i : Fin c, (Z i m) ⁻¹' Set.Iio k := by ext ω; simp [Zmax]
  have hmeas_lt := (hm_indep.iIndep.meas_iInter
    fun i => ⟨Set.Iio k, measurableSet_Iio, rfl⟩).symm.trans (congrArg P hcompl_eq.symm)
  have hcoord : ∀ i : Fin c, P.real ((Z i m) ⁻¹' Set.Iio k) = 1 - pProb (P.map (Z 0 0)) k := by
    intro i; rw [show (Z i m) ⁻¹' Set.Iio k = ((Z i m) ⁻¹' Set.Ici k)ᶜ by ext ω; simp,
      measureReal_compl ((hZ i m) measurableSet_Ici), measureReal_def, measure_univ,
      ENNReal.toReal_one, measureReal_def, ← Measure.map_apply (hZ i m) measurableSet_Ici,
      (hid i m).map_eq, pProb_def, measureReal_def]
  have hcompl_real : P.real {ω | k ≤ Zmax ω}ᶜ = (1 - pProb (P.map (Z 0 0)) k) ^ c := by
    rw [measureReal_def, ← hmeas_lt, ENNReal.toReal_prod]
    simp_rw [← measureReal_def, hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change P.real {ω | k ≤ Zmax ω} = _
  rw [← compl_compl {ω | k ≤ Zmax ω}, measureReal_compl (measurableSet_kMax_ge hZ m k).compl,
    hcompl_real, measureReal_def, measure_univ, ENNReal.toReal_one, pStarProb_def]

private lemma integrable_minLaw_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ} (hZ : ∀ i k, Measurable (Z i k))
    (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) :
    Integrable (fun n : ℕ => (n : ℝ)) (minLaw c (P.map (Z 0 0))) ↔
      Integrable (fun ω => ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) : ℕ) : ℝ))
        P := by
  have h0 := hindep.precomp (g := fun i : Fin c => (i, 0)) fun i j h => (Prod.mk.inj h).1
  rw [← minLaw_eq_map_of_iid (fun i => hZ i 0) h0 (fun i => hid i 0)]
  exact integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_kMin hZ 0).aemeasurable

private lemma pairFinTwo_iid_setup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z W : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => cond p.1 (Z p.2) (W p.2)) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P) :
    let ZW : Fin 2 → ℕ → Ω → ℕ := fun i k ω => pairFinTwo (fun r => Z r ω) (fun r => W r ω) i k
    (∀ i k, Measurable (ZW i k)) ∧ iIndepFun (fun p : Fin 2 × ℕ => ZW p.1 p.2) P ∧
      (∀ i k, IdentDistrib (ZW i k) (ZW 0 0) P P) := by
  refine ⟨fun i k => by fin_cases i; exacts [hZ k, hW k], ?_, fun i k => by
    fin_cases i; exacts [hidZ k, hidW k]⟩
  let e : Fin 2 × ℕ → Bool × ℕ := fun p => (p.1 == 0, p.2)
  have he : Function.Injective e := fun ⟨i₁, _⟩ ⟨i₂, _⟩ h => by
    simp only [e, Prod.mk.injEq] at h; fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  convert hindep.precomp he with ⟨i, k⟩ ω; fin_cases i <;> simp [e]

lemma integral_kJCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k)) (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) (n : ℕ) :
    ∫ ω, (kJCount (fun i k => Z i k ω) n : ℝ) ∂P =
      ∑ m ∈ Finset.Icc 1 n, pStarProb c (P.map (Z 0 0)) m * vProb c (P.map (Z 0 0)) (n - m) := by
  let A : ℕ → Set Ω := fun m => {ω | m ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω)}
  let B : ℕ → Set Ω := fun m => {ω | (m : ℤ) ∈ kSChain (fun i k => Z i k ω) n}
  have hmeas : ∀ m, MeasurableSet (B m ∩ A m) := fun m =>
    (measurableSet_kSChain_mem hZ m n).inter (measurableSet_kMax_ge hZ m m)
  rw [show (fun ω => (kJCount (fun i k => Z i k ω) n : ℝ)) =
      fun ω => ∑ m ∈ Finset.Icc 1 n, (B m ∩ A m).indicator (fun _ => (1 : ℝ)) ω from
    funext fun ω => by simp [kJCount_def, A, B, Set.indicator, and_comm],
    integral_finsetSum _ fun m _ => (integrable_const (1 : ℝ)).indicator (hmeas m)]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := (Finset.mem_Icc.1 hm).2
  rw [integral_indicator (hmeas m), setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm,
    measureReal_inter_blockSigma (fun p => hZ p.1 p.2) hindep
      (Set.disjoint_left.2 fun k hk1 hk2 => by simp_all :
        Disjoint ({m} : Set ℕ) (Finset.Ioc m n : Set ℕ))
      (measurableSet_blockSigma_at _ m fun x => m ≤ Finset.univ.sup' Finset.univ_nonempty x)
      (measurableSet_blockSigma_kSChain hmn (Finset.Ioc m n).finite_toSet Set.Subset.rfl),
    measureReal_kMax_ge hZ hindep hid m m, measureReal_kSChain_mem hZ hindep hid hmn]

lemma integral_jCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z W : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => cond p.1 (Z p.2) (W p.2)) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    (n : ℕ) :
    ∫ ω, (jCount (fun k => Z k ω) (fun k => W k ω) n : ℝ) ∂P =
      ∑ m ∈ Finset.Icc 1 n, pStarProb 2 (P.map (Z 0)) m * vProb 2 (P.map (Z 0)) (n - m) := by
  obtain ⟨hZW, hindep', hid'⟩ := pairFinTwo_iid_setup hZ hW hindep hidZ hidW
  simpa [kJCount_pairFinTwo] using integral_kJCount_eq hZW hindep' hid' n

theorem k_lemma_Divergence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] (hc : 2 ≤ c) {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k)) (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) (hpos : P.map (Z 0 0) {0} = 0)
    (haper : IsAperiodicDist (P.map (Z 0 0))) (hinf : ¬Integrable (fun ω => (Z 0 0 ω : ℝ)) P)
    (hint : Integrable (fun ω => ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) :
      ℕ) : ℝ)) P) :
    Tendsto (fun n : ℕ => ∫ ω, (kJCount (fun i k => Z i k ω) n : ℝ) ∂P) atTop atTop := by
  let μ := P.map (Z 0 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0 0).aemeasurable).2 ‹_›
  have hc1 : 1 ≤ c := by omega
  obtain ⟨hv_lim, hv_pos⟩ :=
    vProb_tendsto hc1 μ hpos haper ((integrable_minLaw_iff hZ hindep hid).2 hint)
  let lam := (∫ n : ℕ, (n : ℝ) ∂(minLaw c μ))⁻¹
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((tendsto_order.1 (hv_lim : Tendsto (vProb c μ) atTop (𝓝 lam))).1 (lam / 2) (by linarith))
  have hnot : ¬Summable (fun k : ℕ => pProb μ (k + 1)) := by
    rw [show (fun k : ℕ => pProb μ (k + 1)) = fun k : ℕ => P.real {ω | k + 1 ≤ Z 0 0 ω} from
      funext fun k => by rw [pProb_def, measureReal_def, measureReal_def,
        Measure.map_apply (hZ 0 0) measurableSet_Ici]; rfl,
      ← integrable_natCast_iff_summable_tail (hZ 0 0)]; exact hinf
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ => pProb_nonneg μ _).1 hnot
  refine tendsto_atTop_mono (fun n => ?_)
    ((hdiv.comp (tendsto_sub_atTop_nat N₀)).const_mul_atTop (by linarith : 0 < lam / 2))
  dsimp only [Function.comp_def]; rw [integral_kJCount_eq hZ hindep hid n]
  rw [show ∑ k ∈ Finset.range (n - N₀), pProb μ (k + 1) = ∑ m ∈ Finset.Icc 1 (n - N₀), pProb μ m
    from Finset.sum_bij (fun k _ => k + 1) (fun _ hk => Finset.mem_Icc.2
      ⟨by omega, by have := Finset.mem_range.1 hk; omega⟩) (fun _ _ _ _ h => by omega)
      (fun m hm => ⟨m - 1, Finset.mem_range.2 (by have := Finset.mem_Icc.1 hm; omega),
        by have := Finset.mem_Icc.1 hm; omega⟩) (fun _ _ => rfl), Finset.mul_sum]
  refine (Finset.sum_le_sum fun m hm => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hm => Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hm).1,
      by have := (Finset.mem_Icc.1 hm).2; omega⟩)
    fun _ _ _ => mul_nonneg (pStarProb_nonneg c μ _) (vProb_nonneg c μ _))
  rw [Finset.mem_Icc] at hm
  exact (mul_le_mul (hN₀ (n - m) (by omega)).le (pProb_le_pStarProb hc1 μ m)
    (pProb_nonneg μ m) (vProb_nonneg c μ _)).trans_eq (mul_comm _ _)

theorem lemma_Divergence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z W : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => cond p.1 (Z p.2) (W p.2)) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    (hpos : P.map (Z 0) {0} = 0) (haper : IsAperiodicDist (P.map (Z 0)))
    (hinf : ¬Integrable (fun ω => (Z 0 ω : ℝ)) P)
    (hint : Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P) :
    Tendsto (fun n : ℕ => ∫ ω, (jCount (fun k => Z k ω) (fun k => W k ω) n : ℝ) ∂P)
      atTop atTop := by
  obtain ⟨hZW, hindep', hid'⟩ := pairFinTwo_iid_setup hZ hW hindep hidZ hidW
  simpa [kJCount_pairFinTwo] using
    k_lemma_Divergence le_rfl hZW hindep' hid' hpos haper hinf
      (by convert hint using 2 with ω; simp)

/-! ### Algebraic tail inequalities and `Lemma second moment` -/

private lemma sub_pow_le_mul_pow_pred {p b : ℝ} (hp : 0 ≤ p) (hpb : p ≤ b) :
    ∀ {c : ℕ}, 1 ≤ c → b ^ c - (b - p) ^ c ≤ (c : ℝ) * p * b ^ (c - 1)
  | 0, hc => by omega
  | 1, _ => by simp
  | d + 2, _ => by
    have hpow := pow_le_pow_left₀ (sub_nonneg.2 hpb) (by linarith : b - p ≤ b) (d + 1)
    have hih' : b ^ (d + 1) - (b - p) ^ (d + 1) ≤ ((d : ℝ) + 1) * p * b ^ d := by
      simpa using sub_pow_le_mul_pow_pred hp hpb (c := d + 1) (by omega)
    rw [show b ^ (d + 2) - (b - p) ^ (d + 2) =
      b * (b ^ (d + 1) - (b - p) ^ (d + 1)) + p * (b - p) ^ (d + 1) by ring]; push_cast
    exact (add_le_add (mul_le_mul_of_nonneg_left hih' (hp.trans hpb))
      (mul_le_mul_of_nonneg_left hpow hp)).trans_eq (by rw [pow_succ]; ring)

private lemma diff_sub_diff_nonneg {p b a : ℝ} (hp : 0 ≤ p) (hpb : p ≤ b) (hba : b ≤ a) :
    ∀ c : ℕ, 0 ≤ (a ^ c - b ^ c) - ((a - p) ^ c - (b - p) ^ c)
  | 0 => by simp
  | d + 1 => by
    have hbp : 0 ≤ b - p := sub_nonneg.2 hpb
    rw [show (a ^ (d + 1) - b ^ (d + 1)) - ((a - p) ^ (d + 1) - (b - p) ^ (d + 1)) =
      a * ((a ^ d - b ^ d) - ((a - p) ^ d - (b - p) ^ d)) +
        (a - b) * (b ^ d - (b - p) ^ d) + p * ((a - p) ^ d - (b - p) ^ d) by ring]
    exact add_nonneg (add_nonneg (mul_nonneg (hp.trans (hpb.trans hba))
      (diff_sub_diff_nonneg hp hpb hba d)) (mul_nonneg (sub_nonneg.2 hba)
        (sub_nonneg.2 (pow_le_pow_left₀ hbp (by linarith) d))))
      (mul_nonneg hp (sub_nonneg.2 (pow_le_pow_left₀ hbp (by linarith) d)))

private lemma diff_sub_diff_le {p b a : ℝ} (hp : 0 ≤ p) (hpb : p ≤ b) (hba : b ≤ a) :
    ∀ c : ℕ, (a ^ c - b ^ c) - ((a - p) ^ c - (b - p) ^ c) ≤
      (c : ℝ) * p * (a ^ (c - 1) - b ^ (c - 1))
  | 0 | 1 => by simp
  | d + 2 => by
    have hih' : (a ^ (d + 1) - b ^ (d + 1)) - ((a - p) ^ (d + 1) - (b - p) ^ (d + 1)) ≤
        ((d : ℝ) + 1) * p * (a ^ d - b ^ d) := by simpa using diff_sub_diff_le hp hpb hba (d + 1)
    have hb' : b ^ (d + 1) - (b - p) ^ (d + 1) ≤ ((d : ℝ) + 1) * p * b ^ d := by
      simpa using sub_pow_le_mul_pow_pred hp hpb (c := d + 1) (by omega)
    rw [show (a ^ (d + 2) - b ^ (d + 2)) - ((a - p) ^ (d + 2) - (b - p) ^ (d + 2)) =
      a * ((a ^ (d + 1) - b ^ (d + 1)) - ((a - p) ^ (d + 1) - (b - p) ^ (d + 1))) +
        (a - b) * (b ^ (d + 1) - (b - p) ^ (d + 1)) +
        p * ((a - p) ^ (d + 1) - (b - p) ^ (d + 1)) by ring]; push_cast
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hih' (hp.trans (hpb.trans hba)))
      (mul_le_mul_of_nonneg_left hb' (sub_nonneg.2 hba))) (mul_le_mul_of_nonneg_left
        (by linarith [diff_sub_diff_nonneg hp hpb hba (d + 1)] :
          (a - p) ^ (d + 1) - (b - p) ^ (d + 1) ≤ a ^ (d + 1) - b ^ (d + 1)) hp)).trans_eq
      (by rw [pow_succ a d, pow_succ b d]; ring)

private lemma pow_one_sub_le_quad {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ c : ℕ, (1 - p) ^ c ≤ 1 - (c : ℝ) * p + (c : ℝ) ^ 2 * p ^ 2
  | 0 => by simp
  | c + 1 => by
    have hmul := mul_le_mul_of_nonneg_left (pow_one_sub_le_quad hp0 hp1 c) (sub_nonneg.2 hp1)
    rw [← pow_succ'] at hmul; push_cast
    nlinarith [mul_nonneg (sq_nonneg (c : ℝ)) (mul_nonneg (sq_nonneg p) hp0), sq_nonneg p,
      Nat.cast_nonneg (α := ℝ) c]

private lemma mul_le_pStarProb_of_small {c : ℕ} {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε : 0 < ε) (hsmall : (c : ℝ) * p ≤ ε / (1 + ε)) :
    (c : ℝ) * p ≤ (1 + ε) * (1 - (1 - p) ^ c) := by
  have h1p : 0 < 1 + ε := by linarith
  have h1c : (1 + ε)⁻¹ ≤ 1 - (c : ℝ) * p := by
    linarith [show (1 + ε)⁻¹ = 1 - ε / (1 + ε) by field_simp; ring]
  have hquad := pow_one_sub_le_quad hp0 hp1 c
  exact ((show (c : ℝ) * p = (1 + ε) * ((1 + ε)⁻¹ * ((c : ℝ) * p)) by field_simp).trans_le
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1c
      (mul_nonneg (Nat.cast_nonneg _) hp0)) h1p.le)).trans (mul_le_mul_of_nonneg_left
        (by linarith [show (1 - (c : ℝ) * p) * ((c : ℝ) * p) =
          (c : ℝ) * p - (c : ℝ) ^ 2 * p ^ 2 by ring]) h1p.le)

private lemma measureReal_kMin_eq_and_kMax_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k)) (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) {m j : ℕ} (hjm : j < m) :
    P.real {ω | Finset.univ.inf' Finset.univ_nonempty (fun i => Z i m ω) = j ∧
        m ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω)} ≤
      (c : ℝ) * pProb (P.map (Z 0 0)) m *
        (pProb (P.map (Z 0 0)) j ^ (c - 1) - pProb (P.map (Z 0 0)) (j + 1) ^ (c - 1)) := by
  let μ := P.map (Z 0 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0 0).aemeasurable).2 ‹_›
  let Zmin : Ω → ℕ := fun ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i m ω)
  let Zmax : Ω → ℕ := fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω)
  let A : ℕ → Set Ω := fun t => {ω | t ≤ Zmin ω}
  let M : Set Ω := {ω | m ≤ Zmax ω}
  have hm_indep := hindep.precomp (g := fun i : Fin c => (i, m)) fun i j h => (Prod.mk.inj h).1
  have hAM : ∀ t ≤ m, P.real (A t ∩ M) =
      pProb μ t ^ c - (pProb μ t - pProb μ m) ^ c := fun t htm => by
    have hA_val : P.real (A t) = pProb μ t ^ c := by
      rw [measureReal_min_ge_eq_pow (fun i => hZ i m) hm_indep
        (fun i => (hid i m).trans (hid 0 m).symm) t]
      congr 1; simp only [μ, pProb_def, measureReal_def, ← (hid 0 m).map_eq,
        Measure.map_apply (hZ 0 m) measurableSet_Ici]; rfl
    have hMc_val : P.real (A t ∩ Mᶜ) = (pProb μ t - pProb μ m) ^ c := by
      have hset : A t ∩ Mᶜ = ⋂ i : Fin c, (Z i m) ⁻¹' (Set.Ici t \ Set.Ici m) := by
        ext ω; simp only [A, M, Zmin, Zmax, Set.mem_inter_iff, Set.mem_compl_iff,
          Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_sdiff, Set.mem_Ici,
          not_le, Finset.le_inf'_iff, Finset.sup'_lt_iff, Finset.mem_univ, true_implies]
        exact forall_and.symm
      have hinter := hm_indep.iIndep.meas_iInter (s := fun i => (Z i m) ⁻¹' (Set.Ici t \ Set.Ici m))
        fun i => ⟨Set.Ici t \ Set.Ici m, measurableSet_Ici.diff measurableSet_Ici, rfl⟩
      have hcoord : ∀ i : Fin c, P.real ((Z i m) ⁻¹' (Set.Ici t \ Set.Ici m)) =
          pProb μ t - pProb μ m := fun i => by
        rw [measureReal_def,
          ← Measure.map_apply (hZ i m) (measurableSet_Ici.diff measurableSet_Ici),
          (hid i m).map_eq, measure_sdiff (Set.Ici_subset_Ici.2 htm)
          measurableSet_Ici.nullMeasurableSet (measure_ne_top _ _),
          ENNReal.toReal_sub_of_le (measure_mono (Set.Ici_subset_Ici.2 htm)) (measure_ne_top _ _)]
        simp only [μ, pProb_def, measureReal_def]
      rw [hset, measureReal_def, hinter, ENNReal.toReal_prod]
      simp_rw [← measureReal_def, hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdisj : Disjoint (A t ∩ M) (A t ∩ Mᶜ) := Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2
    have hadd := measureReal_union hdisj
      (((measurable_kMin hZ m) measurableSet_Ici).inter (measurableSet_kMax_ge hZ m m).compl)
      (measure_ne_top P _)
    rw [Set.inter_union_compl (A t) M] at hadd; linarith
  have hevent : {ω | Zmin ω = j ∧ m ≤ Zmax ω} = (A j ∩ M) \ (A (j + 1) ∩ M) := by
    ext ω; simp only [A, M, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff]; omega
  have hsub : A (j + 1) ∩ M ⊆ A j ∩ M := fun ω ⟨h1, h2⟩ => ⟨by dsimp [A] at h1 ⊢; omega, h2⟩
  rw [hevent, measureReal_sdiff hsub (((measurable_kMin hZ m) measurableSet_Ici).inter
    (measurableSet_kMax_ge hZ m m)) (measure_ne_top _ _), hAM j hjm.le, hAM (j + 1) hjm,
    show (pProb μ j ^ c - (pProb μ j - pProb μ m) ^ c) -
      (pProb μ (j + 1) ^ c - (pProb μ (j + 1) - pProb μ m) ^ c) =
      (pProb μ j ^ c - pProb μ (j + 1) ^ c) -
        ((pProb μ j - pProb μ m) ^ c - (pProb μ (j + 1) - pProb μ m) ^ c) by ring]
  exact diff_sub_diff_le (pProb_nonneg μ m) (pProb_anti μ hjm)
    (pProb_anti μ (Nat.le_add_right j 1)) c

private lemma pair_indicator_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k)) (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) (hpos : P.map (Z 0 0) {0} = 0)
    {k m n : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n) :
    P.real {ω | (m : ℤ) ∈ kSChain (fun i r => Z i r ω) n ∧
        m ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω) ∧
        (k : ℤ) ∈ kSChain (fun i r => Z i r ω) n ∧
        k ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Z i k ω)} ≤
      pStarProb c (P.map (Z 0 0)) k * ((c : ℝ) * pProb (P.map (Z 0 0)) m) *
        vProb c (P.map (Z 0 0)) (n - m) *
        ∑ j ∈ Finset.Icc 1 (m - k),
          (pProb (P.map (Z 0 0)) j ^ (c - 1) - pProb (P.map (Z 0 0)) (j + 1) ^ (c - 1)) *
            vProb c (P.map (Z 0 0)) (m - k - j) := by
  let μ := P.map (Z 0 0); let F : Fin c × ℕ → Ω → ℕ := fun p => Z p.1 p.2
  let Zmin : ℕ → Ω → ℕ := fun r ω => Finset.univ.inf' Finset.univ_nonempty (fun i => Z i r ω)
  let Zmax : ℕ → Ω → ℕ := fun r ω => Finset.univ.sup' Finset.univ_nonempty (fun i => Z i r ω)
  let E : Set Ω := {ω | (m : ℤ) ∈ kSChain (fun i r => Z i r ω) n ∧ m ≤ Zmax m ω ∧
    (k : ℤ) ∈ kSChain (fun i r => Z i r ω) n ∧ k ≤ Zmax k ω}
  let A₁ : Set Ω := {ω | k ≤ Zmax k ω}
  let A₂ : ℕ → Set Ω := fun j => {ω | (k : ℤ) ∈ kSChain (fun i r => Z i r ω) ((m - j : ℕ) : ℤ)}
  let A₃ : ℕ → Set Ω := fun j => {ω | Zmin m ω = j ∧ m ≤ Zmax m ω}
  let A₄ : Set Ω := {ω | (m : ℤ) ∈ kSChain (fun i r => Z i r ω) n}
  let E_j : ℕ → Set Ω := fun j => A₁ ∩ A₂ j ∩ A₃ j ∩ A₄
  have hgood : ∀ᵐ ω ∂P, 1 ≤ Zmin m ω := by
    rw [ae_iff, show {ω | ¬1 ≤ Zmin m ω} = {ω | Zmin m ω = 0} by ext; simp [Nat.one_le_iff_ne_zero]]
    refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null fun i : Fin c => by
      rw [← Measure.map_apply (hZ i m) (measurableSet_singleton 0), (hid i m).map_eq, hpos])
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin c => Z i m ω)
    exact Set.mem_iUnion.2 ⟨i, hi.symm.trans hω⟩
  have hE_ae : E =ᵐ[P] ⋃ j ∈ Finset.Icc 1 (m - k), E_j j := by
    filter_upwards [hgood] with ω hω
    have hz : max (1 : ℤ) ((Zmin (m : ℤ).toNat ω : ℕ) : ℤ) = (Zmin m ω : ℤ) := by
      rw [Int.toNat_natCast]; omega
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop, E, E_j,
      A₁, A₂, A₃, A₄]
    constructor
    · rintro ⟨hm_c, hm_max, hk_c, hk_max⟩; rw [kSChain_def] at hm_c hk_c
      have hk_in := (mem_zChain_iff_of_mem_of_le hm_c (by omega : (k : ℤ) ≤ m)).1 hk_c
      rw [zChain_pos _ (by omega : (1 : ℤ) ≤ m), Finset.mem_insert] at hk_in
      rcases hk_in with heq | hk_tail
      · omega
      · rw [hz] at hk_tail; have hle := le_of_mem_zChain hk_tail
        exact ⟨Zmin m ω, Finset.mem_Icc.2 ⟨hω, by omega⟩, ⟨⟨hk_max, by rwa [kSChain_def,
          ← show (m : ℤ) - (Zmin m ω : ℤ) = ((m - Zmin m ω : ℕ) : ℤ) by omega]⟩,
          ⟨rfl, hm_max⟩⟩, by rwa [kSChain_def]⟩
    · rintro ⟨j, hj, ⟨⟨hk_max, hk_tail⟩, ⟨hj_eq, hm_max⟩⟩, hm_c⟩
      rw [Finset.mem_Icc] at hj; rw [kSChain_def] at hm_c hk_tail
      refine ⟨by rwa [kSChain_def], hm_max, ?_, hk_max⟩
      rw [kSChain_def, mem_zChain_iff_of_mem_of_le hm_c (by omega : (k : ℤ) ≤ m),
        zChain_pos _ (by omega : (1 : ℤ) ≤ m), Finset.mem_insert]; right
      rw [hz, hj_eq, show (m : ℤ) - (j : ℤ) = ((m - j : ℕ) : ℤ) by omega]; exact hk_tail
  have hmeas_Ej : ∀ j, MeasurableSet (E_j j) := fun j =>
    (((measurableSet_kMax_ge hZ k k).inter (measurableSet_kSChain_mem hZ k (m - j))).inter
      (((measurable_kMin hZ m) (measurableSet_singleton j)).inter
        (measurableSet_kMax_ge hZ m m))).inter (measurableSet_kSChain_mem hZ m n)
  have hdisj_Ej : (Finset.Icc 1 (m - k) : Set ℕ).PairwiseDisjoint E_j := fun _ _ _ _ hne =>
    Set.disjoint_left.2 fun _ h1 h2 => hne (h1.1.2.1.symm.trans h2.1.2.1)
  have hP_Ej : ∀ j ∈ Finset.Icc 1 (m - k),
      P.real (E_j j) = P.real A₁ * P.real (A₂ j) * P.real (A₃ j) * P.real A₄ := fun j hj => by
    rw [Finset.mem_Icc] at hj
    exact measureReal_inter4_blockSigma (fun p => hZ p.1 p.2) hindep
      (Set.disjoint_left.2 fun _ _ _ => by simp_all)
      (Set.disjoint_left.2 fun _ _ _ => by simp_all)
      (Set.disjoint_left.2 fun _ _ _ => by simp_all; omega)
      (Set.disjoint_left.2 fun _ _ _ => by simp_all)
      (Set.disjoint_left.2 fun _ _ _ => by simp_all; omega)
      (Set.disjoint_left.2 fun _ _ _ => by simp_all)
      (measurableSet_blockSigma_at F k fun x => k ≤ Finset.univ.sup' Finset.univ_nonempty x)
      (measurableSet_blockSigma_kSChain (by omega : k ≤ m - j) (Finset.Ioo k m).finite_toSet
        fun r hr => by
          simp only [Finset.mem_coe, Finset.mem_Ioc] at hr
          exact Finset.mem_Ioo.2 ⟨hr.1, by omega⟩)
      (measurableSet_blockSigma_at F m fun x =>
        Finset.univ.inf' Finset.univ_nonempty x = j ∧ m ≤ Finset.univ.sup' Finset.univ_nonempty x)
      (measurableSet_blockSigma_kSChain hmn (Finset.Ioc m n).finite_toSet Set.Subset.rfl)
  change P.real E ≤ _
  rw [measureReal_congr hE_ae, measureReal_def,
    measure_biUnion_finset hdisj_Ej (fun j _ => hmeas_Ej j),
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), Finset.mul_sum]
  simp_rw [← measureReal_def]
  refine (Finset.sum_congr rfl hP_Ej).trans_le (Finset.sum_le_sum fun j hj => ?_)
  rw [Finset.mem_Icc] at hj
  have h2 : P.real (A₂ j) = vProb c μ (m - k - j) := by
    dsimp only [A₂, μ]; rw [← show m - j - k = m - k - j by omega]
    exact measureReal_kSChain_mem hZ hindep hid (by omega : k ≤ m - j)
  rw [measureReal_kMax_ge hZ hindep hid k k, h2, measureReal_kSChain_mem hZ hindep hid hmn]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (measureReal_kMin_eq_and_kMax_ge hZ hindep hid (by omega : j < m))
    (mul_nonneg (pStarProb_nonneg c μ k) (vProb_nonneg c μ _)))
    (vProb_nonneg c μ _)).trans_eq (by ring)

private lemma sum_Icc_pProb_pow_sub (μ : Measure ℕ) (c a b : ℕ) (hab : a ≤ b + 1) :
    ∑ j ∈ Finset.Icc a b, (pProb μ j ^ (c - 1) - pProb μ (j + 1) ^ (c - 1)) =
      pProb μ a ^ (c - 1) - pProb μ (b + 1) ^ (c - 1) := by
  induction b with
  | zero =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have ha1 : a = 1 := by omega
      subst ha1; simp
  | succ b ih =>
    by_cases hgt : b + 1 < a
    · have ha2 : a = b + 2 := by omega
      subst ha2; simp
    · rw [show Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih (by omega)]; ring

private lemma pProb_one_eq_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0) :
    pProb μ 1 = 1 := by
  rw [pProb_def, measureReal_def, show Set.Ici (1 : ℕ) = ({0} : Set ℕ)ᶜ by ext k; simp; omega,
    measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), h0, measure_univ]; simp

private lemma pProb_pow_sub_nonneg (μ : Measure ℕ) [IsProbabilityMeasure μ] (c j : ℕ) :
    0 ≤ pProb μ j ^ (c - 1) - pProb μ (j + 1) ^ (c - 1) :=
  sub_nonneg.2 (pow_le_pow_left₀ (pProb_nonneg μ _) (pProb_anti μ (Nat.le_add_right j 1)) _)

private lemma sum_Icc_one_pProb_pow_sub_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (c b : ℕ) :
    ∑ j ∈ Finset.Icc 1 b, (pProb μ j ^ (c - 1) - pProb μ (j + 1) ^ (c - 1)) ≤ 1 := by
  rw [sum_Icc_pProb_pow_sub μ c 1 b (by omega), pProb_one_eq_one μ h0, one_pow]
  exact sub_le_self 1 (pow_nonneg (pProb_nonneg μ _) _)

private lemma sum_tail_diff_le_one {c : ℕ} (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (r : ℕ) :
    ∑ j ∈ Finset.Icc 1 r, (pProb μ j ^ (c - 1) - pProb μ (j + 1) ^ (c - 1)) * vProb c μ (r - j) ≤
      1 :=
  (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (pProb_pow_sub_nonneg μ c j)
    (vProb_le_one c μ _)).trans (sum_Icc_one_pProb_pow_sub_le_one μ h0 c r)

private lemma exists_bound_sum_tail_diff {c : ℕ} (hc : 2 ≤ c) (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (h0 : μ {0} = 0) {lam ε : ℝ} (hε : 0 < ε) {x : ℕ}
    (hv : ∀ s ≥ x, |vProb c μ s - lam| < ε) :
    ∃ y : ℕ, max 1 x ≤ y ∧ ∀ r ≥ y,
      ∑ j ∈ Finset.Icc 1 r, (pProb μ j ^ (c - 1) - pProb μ (j + 1) ^ (c - 1)) *
        vProb c μ (r - j) ≤ lam + 2 * ε := by
  have hp_pow_lim : Tendsto (fun t : ℕ => pProb μ t ^ (c - 1)) atTop (𝓝 0) := by
    simpa [zero_pow (by omega : c - 1 ≠ 0)] using (tendsto_pProb_zero μ).pow (c - 1)
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 hp_pow_lim).2 ε hε)
  refine ⟨max 1 (x + M), by omega, fun r hr => ?_⟩
  rw [show Finset.Icc 1 r = Finset.Icc 1 (r - x) ∪ Finset.Icc (r - x + 1) r by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.2 fun _ h1 h2 => by rw [Finset.mem_Icc] at h1 h2; omega)]
  have hlam : 0 ≤ lam + ε := by have := (abs_lt.1 (hv x le_rfl)).2; linarith [vProb_nonneg c μ x]
  have hleft : ∑ j ∈ Finset.Icc 1 (r - x),
      (pProb μ j ^ (c - 1) - pProb μ (j + 1) ^ (c - 1)) * vProb c μ (r - j) ≤ lam + ε :=
    ((Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (by have := (abs_lt.1 (hv (r - j) (by have := (Finset.mem_Icc.1 hj).2; omega))).2; linarith)
      (pProb_pow_sub_nonneg μ c j)).trans_eq (Finset.sum_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right
        (sum_Icc_one_pProb_pow_sub_le_one μ h0 c (r - x)) hlam).trans_eq (one_mul _))
  have hright : ∑ j ∈ Finset.Icc (r - x + 1) r,
      (pProb μ j ^ (c - 1) - pProb μ (j + 1) ^ (c - 1)) * vProb c μ (r - j) ≤ ε := by
    refine (Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_right (pProb_pow_sub_nonneg μ c j) (vProb_le_one c μ _)).trans ?_
    rw [sum_Icc_pProb_pow_sub μ c (r - x + 1) r (by omega)]
    linarith [hM (r - x + 1) (by omega), pow_nonneg (pProb_nonneg μ (r + 1)) (c - 1)]
  linarith

private lemma sum_sq_eq_diag_add_two_sum_lt (f : ℕ → ℝ) (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, f m) ^ 2 =
      ∑ m ∈ Finset.Icc 1 n, f m * f m +
        2 * ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m, f k * f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), add_sq, ih, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), show Finset.Ico 1 (n + 1) = Finset.Icc 1 n by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega, ← Finset.sum_mul]; ring

private lemma memLp_kJCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k)) (n : ℕ) :
    MemLp (fun ω => (kJCount (fun i r => Z i r ω) n : ℝ)) 2 P :=
  MemLp.of_bound (measurable_from_top.comp (measurable_kJCount hZ n)).aestronglyMeasurable
    n (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), kJCount_def]
      exact_mod_cast (Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num :
        ∑ m ∈ Finset.Icc 1 n, (if _ then 1 else 0) ≤ ∑ _m ∈ Finset.Icc 1 n, 1).trans_eq
        (by simp [Nat.card_Icc]))

private lemma integral_kJCount_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k)) (n : ℕ) :
    ∫ ω, (kJCount (fun i k => Z i k ω) n : ℝ) ^ 2 ∂P =
      ∫ ω, (kJCount (fun i k => Z i k ω) n : ℝ) ∂P +
        2 * ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m,
          P.real {ω | (m : ℤ) ∈ kSChain (fun i r => Z i r ω) n ∧
            m ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω) ∧
            (k : ℤ) ∈ kSChain (fun i r => Z i r ω) n ∧
            k ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Z i k ω)} := by
  let E : ℕ → Set Ω := fun m => {ω | (m : ℤ) ∈ kSChain (fun i r => Z i r ω) n ∧
    m ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω)}
  let I : ℕ → Ω → ℝ := fun m ω => (E m).indicator (fun _ => (1 : ℝ)) ω
  have hE : ∀ m, MeasurableSet (E m) := fun m =>
    (measurableSet_kSChain_mem hZ m n).inter (measurableSet_kMax_ge hZ m m)
  have hII : ∀ k m, (fun ω => I k ω * I m ω) = (E m ∩ E k).indicator (fun _ => (1 : ℝ)) := by
    intro k m; ext ω; simp only [I, Set.indicator_apply, Set.mem_inter_iff]; split_ifs <;> simp_all
  have hInt : ∀ k m, Integrable (fun ω => I k ω * I m ω) P := fun k m =>
    (hII k m).symm ▸ (integrable_const (1 : ℝ)).indicator ((hE m).inter (hE k))
  have hpt : ∀ ω, (kJCount (fun i r => Z i r ω) n : ℝ) ^ 2 = (kJCount (fun i r => Z i r ω) n : ℝ) +
      2 * ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m, I k ω * I m ω := fun ω => by
    have hsum : (kJCount (fun i r => Z i r ω) n : ℝ) = ∑ m ∈ Finset.Icc 1 n, I m ω := by
      simp only [kJCount_def, I, E, Set.indicator_apply, Set.mem_ofPred_eq, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hsum, sum_sq_eq_diag_add_two_sum_lt (fun m => I m ω) n]
    simp_rw [show ∀ m, I m ω * I m ω = I m ω from fun m => by
      simp only [I, Set.indicator_apply]; split_ifs <;> norm_num]
  simp_rw [hpt]
  rw [integral_add ((memLp_kJCount hZ n).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      ((integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hInt _ _).const_mul 2),
    integral_const_mul, integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => hInt _ _]
  congr 1; congr 1; refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun k _ => hInt k m]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [hII, integral_indicator ((hE m).inter (hE k)), setIntegral_const, smul_eq_mul, mul_one]
  congr 1; ext ω; simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

private lemma card_filter_sub_lt {a b y : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.Icc a b) :
    (s.filter (fun t => b - t < y)).card ≤ y := by
  have hsub : s.filter (fun t => b - t < y) ⊆ Finset.Icc (b + 1 - y) b := fun t ht => by
    have := Finset.mem_Icc.1 (hs (Finset.mem_filter.1 ht).1)
    have := (Finset.mem_filter.1 ht).2; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

private lemma sum_pStarProb_le_linear_EJ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k)) (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) {lam : ℝ} (hlam : 0 < lam) {x : ℕ}
    (hv : ∀ s ≥ x, lam / 2 ≤ vProb c (P.map (Z 0 0)) s) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, pStarProb c (P.map (Z 0 0)) k ≤
      (2 / lam) * (∫ ω, (kJCount (fun i r => Z i r ω) n : ℝ) ∂P) + (x : ℝ) := by
  let μ := P.map (Z 0 0)
  rw [integral_kJCount_eq hZ hindep hid n,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => x ≤ n - k)]
  simp only [not_le]
  have h1 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => x ≤ n - k), pStarProb c μ k ≤
      (2 / lam) * ∑ m ∈ Finset.Icc 1 n, pStarProb c μ m * vProb c μ (n - m) :=
    (Finset.sum_le_sum fun k hk =>
      (show pStarProb c μ k = (2 / lam) * (pStarProb c μ k * (lam / 2)) by field_simp).trans_le
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hv (n - k) (Finset.mem_filter.1 hk).2) (pStarProb_nonneg c μ k)) (by positivity))).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        mul_nonneg (by positivity)
          (mul_nonneg (pStarProb_nonneg c μ _) (vProb_nonneg c μ _))).trans_eq
        (Finset.mul_sum _ _ _).symm)
  have h2 : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => n - k < x), pStarProb c μ k ≤ (x : ℝ) :=
    (Finset.sum_le_sum fun k _ => pStarProb_le_one c μ k).trans (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact Nat.cast_le.2 (card_filter_sub_lt (Finset.Icc 1 n) Finset.Subset.rfl))
  exact add_le_add h1 h2

private lemma ratio_kJCount_sq_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] (hc : 2 ≤ c) {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k)) (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) (hpos : P.map (Z 0 0) {0} = 0)
    (haper : IsAperiodicDist (P.map (Z 0 0)))
    (hint : Integrable (fun ω => ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) :
      ℕ) : ℝ)) P)
    {ε : ℝ} (hε : 0 < ε) (hε_half : ε < (∫ n : ℕ, (n : ℝ) ∂(minLaw c (P.map (Z 0 0))))⁻¹ / 2) :
    ∃ A B : ℝ, ∀ n : ℕ,
      ∫ ω, (kJCount (fun i r => Z i r ω) n : ℝ) ^ 2 ∂P ≤
        ((1 + ε) * ((∫ n : ℕ, (n : ℝ) ∂(minLaw c (P.map (Z 0 0))))⁻¹ + ε) *
          ((∫ n : ℕ, (n : ℝ) ∂(minLaw c (P.map (Z 0 0))))⁻¹ + 2 * ε) /
          ((∫ n : ℕ, (n : ℝ) ∂(minLaw c (P.map (Z 0 0))))⁻¹ - ε) ^ 2) *
          (∫ ω, (kJCount (fun i r => Z i r ω) n : ℝ) ∂P) ^ 2 +
        A * (∫ ω, (kJCount (fun i r => Z i r ω) n : ℝ) ∂P) + B := by
  let μ := P.map (Z 0 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0 0).aemeasurable).2 ‹_›
  let lam := (∫ n : ℕ, (n : ℝ) ∂(minLaw c μ))⁻¹
  obtain ⟨hv_lim, hv_pos⟩ :=
    vProb_tendsto (by omega) μ hpos haper ((integrable_minLaw_iff hZ hindep hid).2 hint)
  change Tendsto (vProb c μ) atTop (𝓝 lam) at hv_lim; change 0 < lam at hv_pos
  obtain ⟨x₀, hx₀⟩ := Metric.tendsto_atTop.1 hv_lim ε hε
  have hv_abs : ∀ s ≥ x₀, |vProb c μ s - lam| < ε := fun s hs => Real.dist_eq _ _ ▸ hx₀ s hs
  obtain ⟨y, hy_ge, hy_tail⟩ := exists_bound_sum_tail_diff hc μ hpos hε hv_abs
  have hx₀_y : x₀ ≤ y := (le_max_right 1 x₀).trans hy_ge
  have hp_lim : Tendsto (fun m : ℕ => (c : ℝ) * pProb μ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pProb_zero μ).const_mul (c : ℝ)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((tendsto_order.1 hp_lim).2 (ε / (1 + ε)) (div_pos hε (by linarith)))
  refine ⟨1 + 2 * ((1 + ε) * (y : ℝ) + (1 + ε) * (y : ℝ) * (2 / lam)),
    2 * ((M₀ : ℝ) ^ 2 + (1 + ε) * (y : ℝ) * (y : ℝ)), fun n => ?_⟩
  let EJ := ∫ ω, (kJCount (fun i r => Z i r ω) n : ℝ) ∂P
  have hEJ_eq : EJ = ∑ m ∈ Finset.Icc 1 n, pStarProb c μ m * vProb c μ (n - m) :=
    integral_kJCount_eq hZ hindep hid n
  let pairP : ℕ → ℕ → ℝ := fun k m =>
    P.real {ω | (m : ℤ) ∈ kSChain (fun i r => Z i r ω) n ∧
      m ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Z i m ω) ∧
      (k : ℤ) ∈ kSChain (fun i r => Z i r ω) n ∧
      k ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => Z i k ω)}
  let Tsum : ℕ → ℕ → ℝ := fun k m => ∑ j ∈ Finset.Icc 1 (m - k),
    (pProb μ j ^ (c - 1) - pProb μ (j + 1) ^ (c - 1)) * vProb c μ (m - k - j)
  have hp_nn := pStarProb_nonneg c μ; have hv_nn := vProb_nonneg c μ
  have h1e : 0 ≤ 1 + ε := by linarith
  have hT_nn : ∀ k m, 0 ≤ Tsum k m := fun k m =>
    Finset.sum_nonneg fun j _ => mul_nonneg (pProb_pow_sub_nonneg μ c j) (hv_nn _)
  have hpair_gen : ∀ m ∈ Finset.Icc 1 n, ∀ k ∈ Finset.Ico 1 m, M₀ ≤ m →
      pairP k m ≤ (1 + ε) * pStarProb c μ k * pStarProb c μ m *
        vProb c μ (n - m) * Tsum k m := fun m hm k hk hM => by
    have hcp : (c : ℝ) * pProb μ m ≤ (1 + ε) * pStarProb c μ m := pStarProb_def c μ m ▸
      mul_le_pStarProb_of_small (pProb_nonneg μ m) (pProb_le_one μ m) hε (hM₀ m hM).le
    exact (pair_indicator_integral_le hZ hindep hid hpos (Finset.mem_Ico.1 hk).1
      (Finset.mem_Ico.1 hk).2 (Finset.mem_Icc.1 hm).2).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcp (hp_nn k)) (hv_nn _))
      (hT_nn k m)).trans_eq (by ring))
  have hpair_one : ∀ m ∈ Finset.Icc 1 n, ∀ k ∈ Finset.Ico 1 m, M₀ ≤ m →
      pairP k m ≤ (1 + ε) * pStarProb c μ k * pStarProb c μ m * vProb c μ (n - m) :=
    fun m hm k hk hM => (hpair_gen m hm k hk hM).trans (mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (mul_nonneg h1e (hp_nn k)) (hp_nn m)) (hv_nn _))
      (sum_tail_diff_le_one μ hpos (m - k)))
  have hB1 : ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m,
      (if m < M₀ then pairP k m else 0) ≤ (M₀ : ℝ) ^ 2 :=
    (Finset.sum_le_sum (g := fun m => if m < M₀ then (M₀ : ℝ) else 0) fun m _ => by
      split_ifs with hM
      · exact (Finset.sum_le_sum fun _ _ => measureReal_le_one).trans (by
          simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          exact_mod_cast (by omega : m - 1 ≤ M₀))
      · simp).trans (by rw [← Finset.sum_filter]; exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hm => Finset.mem_range.2 (Finset.mem_filter.1 hm).2)
      fun _ _ _ => Nat.cast_nonneg _).trans (by simp [sq]))
  have hB2 : ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m,
      (if M₀ ≤ m ∧ m - k < y then pairP k m else 0) ≤ (1 + ε) * (y : ℝ) * EJ := by
    refine (Finset.sum_le_sum (g := fun m => (1 + ε) * (y : ℝ) *
        (pStarProb c μ m * vProb c μ (n - m))) fun m hm => ?_).trans
      (by rw [← Finset.mul_sum, hEJ_eq])
    refine (Finset.sum_le_sum (g := fun k => if m - k < y then
        (1 + ε) * (pStarProb c μ m * vProb c μ (n - m)) else 0) fun k hk => ?_).trans ?_
    · split_ifs with h1 h2
      · exact (hpair_one m hm k hk h1.1).trans ((show (1 + ε) * pStarProb c μ k * pStarProb c μ m *
          vProb c μ (n - m) = pStarProb c μ k * ((1 + ε) * (pStarProb c μ m * vProb c μ (n - m)))
          by ring) ▸ mul_le_of_le_one_left (mul_nonneg h1e (mul_nonneg (hp_nn m) (hv_nn _)))
          (pStarProb_le_one c μ k))
      · exact (h2 h1.2).elim
      · exact mul_nonneg h1e (mul_nonneg (hp_nn m) (hv_nn _))
      · rfl
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_filter_sub_lt (Finset.Ico 1 m)
        fun _ hk => by rw [Finset.mem_Ico] at hk; exact Finset.mem_Icc.2 ⟨hk.1, hk.2.le⟩))
        (mul_nonneg h1e (mul_nonneg (hp_nn m) (hv_nn _)))).trans_eq (by ring)
  have hB3 : ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m,
      (if M₀ ≤ m ∧ n - m < y then pairP k m else 0) ≤
      (1 + ε) * (y : ℝ) * ((2 / lam) * EJ + (y : ℝ)) := by
    have hpS := sum_pStarProb_le_linear_EJ hZ hindep hid hv_pos (fun s hs => by
      have := (abs_lt.1 (hv_abs s (hx₀_y.trans hs))).1; linarith) n
    have hC : 0 ≤ (1 + ε) * ((2 / lam) * EJ + (y : ℝ)) := mul_nonneg h1e (add_nonneg
      (mul_nonneg (by positivity) (integral_nonneg fun _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    refine (Finset.sum_le_sum (g := fun m =>
        if n - m < y then (1 + ε) * ((2 / lam) * EJ + (y : ℝ)) else 0) fun m hm => ?_).trans
      (by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; exact
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_filter_sub_lt (Finset.Icc 1 n)
          Finset.Subset.rfl (y := y))) hC).trans_eq (by ring))
    by_cases hcnd : M₀ ≤ m ∧ n - m < y
    · simp only [hcnd, ↓reduceIte]
      have hsub : Finset.Ico 1 m ⊆ Finset.Icc 1 n := fun k hk => by
        rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc] at hm ⊢; omega
      exact ((Finset.sum_le_sum fun k hk => (hpair_one m hm k hk hcnd.1).trans
        ((mul_le_of_le_one_right (mul_nonneg (mul_nonneg h1e (hp_nn k)) (hp_nn m))
          (vProb_le_one c μ _)).trans (mul_le_of_le_one_right (mul_nonneg h1e (hp_nn k))
          (pStarProb_le_one c μ m)))).trans (Finset.sum_le_sum_of_subset_of_nonneg
        hsub fun _ _ _ => mul_nonneg h1e (hp_nn _))).trans
        (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hpS h1e)
    · simp only [hcnd, ↓reduceIte, Finset.sum_const_zero]
      split_ifs <;> first | exact le_rfl | exact hC
  let S : ℝ := ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m,
    if M₀ ≤ m ∧ y ≤ m - k ∧ y ≤ n - m then pStarProb c μ k * pStarProb c μ m else 0
  have hB4 : ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m,
      (if M₀ ≤ m ∧ y ≤ m - k ∧ y ≤ n - m then pairP k m else 0) ≤
      (1 + ε) * (lam + ε) * (lam + 2 * ε) * S := by
    rw [show S = _ from rfl, Finset.mul_sum]; refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk => ?_
    split_ifs with h
    · have hv_nm : vProb c μ (n - m) ≤ lam + ε := by
        have := (abs_lt.1 (hv_abs (n - m) (hx₀_y.trans h.2.2))).2; linarith
      have hleft : 0 ≤ (1 + ε) * pStarProb c μ k * pStarProb c μ m :=
        mul_nonneg (mul_nonneg h1e (hp_nn k)) (hp_nn m)
      exact (hpair_gen m hm k hk h.1).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hv_nm hleft)
        (hy_tail (m - k) h.2.1) (hT_nn k m) (mul_nonneg hleft (by linarith))).trans_eq (by ring))
    · simp
  have hEJ_sq_ge : 2 * (lam - ε) ^ 2 * S ≤ EJ ^ 2 := by
    let f : ℕ → ℝ := fun m => pStarProb c μ m * vProb c μ (n - m)
    have hS_le : (lam - ε) ^ 2 * S ≤ ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m, f k * f m := by
      rw [show S = _ from rfl, Finset.mul_sum]; refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk => ?_
      split_ifs with h
      · rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico] at hk
        have hv1 : lam - ε ≤ vProb c μ (n - m) := by
          have := (abs_lt.1 (hv_abs (n - m) (hx₀_y.trans h.2.2))).1; linarith
        have hv2 : lam - ε ≤ vProb c μ (n - k) := by
          have := (abs_lt.1 (hv_abs (n - k) (by omega))).1; linarith
        exact (mul_le_mul_of_nonneg_right (sq (lam - ε) ▸ mul_le_mul hv1 hv2 (by linarith)
          (hv_nn _)) (mul_nonneg (hp_nn k) (hp_nn m))).trans_eq (by dsimp [f]; ring)
      · rw [mul_zero]; exact mul_nonneg (mul_nonneg (hp_nn k) (hv_nn _))
          (mul_nonneg (hp_nn m) (hv_nn _))
    rw [show EJ ^ 2 = (∑ m ∈ Finset.Icc 1 n, f m) ^ 2 from congrArg (· ^ 2) hEJ_eq]
    linarith [mul_le_mul_of_nonneg_left hS_le zero_le_two, sum_sq_eq_diag_add_two_sum_lt f n,
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _ : 0 ≤ ∑ m ∈ Finset.Icc 1 n, f m * f m)]
  have hS_bound : 2 * (1 + ε) * (lam + ε) * (lam + 2 * ε) * S ≤
      ((1 + ε) * (lam + ε) * (lam + 2 * ε) / (lam - ε) ^ 2) * EJ ^ 2 :=
    (show 2 * (1 + ε) * (lam + ε) * (lam + 2 * ε) * S = ((1 + ε) * (lam + ε) * (lam + 2 * ε) /
      (lam - ε) ^ 2) * (2 * (lam - ε) ^ 2 * S) by
      rw [div_mul_eq_mul_div, eq_div_iff (sq_pos_of_pos (by linarith)).ne']; ring).trans_le
      (mul_le_mul_of_nonneg_left hEJ_sq_ge (by positivity))
  have hsplit : ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m, pairP k m ≤
      (∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m, if m < M₀ then pairP k m else 0) +
      (∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m,
        if M₀ ≤ m ∧ m - k < y then pairP k m else 0) +
      (∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m,
        if M₀ ≤ m ∧ n - m < y then pairP k m else 0) +
      (∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m,
        if M₀ ≤ m ∧ y ≤ m - k ∧ y ≤ n - m then pairP k m else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun k _ => ?_
    have hnn : 0 ≤ pairP k m := measureReal_nonneg; split_ifs <;> first | linarith | omega
  rw [integral_kJCount_sq_eq hZ n]
  change EJ + 2 * ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 m, pairP k m ≤ _
  linarith [hsplit, hB1, hB2, hB3, hB4, hS_bound]

theorem k_lemma_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : ℕ} [NeZero c] (hc : 2 ≤ c) {Z : Fin c → ℕ → Ω → ℕ}
    (hZ : ∀ i k, Measurable (Z i k)) (hindep : iIndepFun (fun p : Fin c × ℕ => Z p.1 p.2) P)
    (hid : ∀ i k, IdentDistrib (Z i k) (Z 0 0) P P) (hpos : P.map (Z 0 0) {0} = 0)
    (haper : IsAperiodicDist (P.map (Z 0 0))) (hinf : ¬Integrable (fun ω => (Z 0 0 ω : ℝ)) P)
    (hint : Integrable (fun ω => ((Finset.univ.inf' Finset.univ_nonempty (fun i => Z i 0 ω) :
      ℕ) : ℝ)) P) :
    Tendsto (fun n : ℕ =>
      variance (fun ω => (kJCount (fun i k => Z i k ω) n : ℝ)) P /
        (∫ ω, (kJCount (fun i k => Z i k ω) n : ℝ) ∂P) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => P.real {ω | (kJCount (fun i k => Z i k ω) n : ℝ) ≤
      (∫ ω, (kJCount (fun i k => Z i k ω) n : ℝ) ∂P) / 2}) atTop (𝓝 0) := by
  let μ := P.map (Z 0 0)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0 0).aemeasurable).2 ‹_›
  let lam := (∫ n : ℕ, (n : ℝ) ∂(minLaw c μ))⁻¹
  have hv_pos : 0 < lam :=
    (vProb_tendsto (by omega) μ hpos haper ((integrable_minLaw_iff hZ hindep hid).2 hint)).2
  have hEJ_div := k_lemma_Divergence hc hZ hindep hid hpos haper hinf hint
  have hvar_tend : Tendsto (fun n : ℕ =>
      variance (fun ω => (kJCount (fun i k => Z i k ω) n : ℝ)) P /
        (∫ ω, (kJCount (fun i k => Z i k ω) n : ℝ) ∂P) ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    let f : ℝ → ℝ := fun e => (1 + e) * (lam + e) * (lam + 2 * e) / (lam - e) ^ 2
    have hf_cont : ContinuousAt f 0 := by fun_prop (disch := simp [hv_pos.ne'])
    have hf0 : f 0 = 1 := by have hne : lam ≠ 0 := hv_pos.ne'; simp [f]; field_simp
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.1 hf_cont (δ / 2) (by linarith)
    let ε : ℝ := min (lam / 4) (r / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hfe : f ε < 1 + δ / 2 := by
      have h := hr (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact
        (min_le_right _ _).trans_lt (by linarith))
      rw [hf0, Real.dist_eq] at h; linarith [(abs_lt.1 h).2]
    obtain ⟨A, B, hbound⟩ := ratio_kJCount_sq_bound hc hZ hindep hid hpos haper hint hε_pos
      ((min_le_left _ _).trans_lt (by linarith))
    have hadd : Tendsto (fun n : ℕ => A / (∫ ω, (kJCount (fun i k => Z i k ω) n : ℝ) ∂P) +
        B / (∫ ω, (kJCount (fun i k => Z i k ω) n : ℝ) ∂P) ^ 2) atTop (𝓝 0) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := A).div_atTop hEJ_div).add
        (tendsto_const_nhds (x := B).div_atTop
          ((hEJ_div.atTop_mul_atTop₀ hEJ_div).congr fun n => (sq _).symm))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_atTop.1 hEJ_div) 1 |>.mono fun _ hn =>
      ((zero_lt_one : (0 : ℝ) < 1).trans_le hn)).and ((tendsto_order.1 hadd).2 (δ / 2) (by
        linarith)))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hEJ_pos, hrem⟩ := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (variance_nonneg _ _) (sq_nonneg _)),
      variance_eq_sub (memLp_kJCount hZ n), sub_div, div_self (sq_pos_of_pos hEJ_pos).ne']
    have hle := div_le_div_of_nonneg_right (hbound n) (sq_pos_of_pos hEJ_pos).le
    rw [add_div, add_div, mul_div_cancel_right₀ _ (sq_pos_of_pos hEJ_pos).ne', sq,
      mul_div_mul_right _ _ hEJ_pos.ne', ← sq] at hle
    simp only [Pi.pow_apply]; linarith
  refine ⟨hvar_tend, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hvar_tend.const_mul 4) (Eventually.of_forall fun _ => measureReal_nonneg)
    (((tendsto_atTop.1 hEJ_div) 1).mono fun n hn => ?_)⟩
  let J : Ω → ℝ := fun ω => (kJCount (fun i k => Z i k ω) n : ℝ)
  let EJ : ℝ := ∫ ω, J ω ∂P
  have hsub : {ω | J ω ≤ EJ / 2} ⊆ {ω | EJ / 2 ≤ |J ω - EJ|} := fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact (le_abs_self (EJ - J ω)).trans' (by linarith) |>.trans_eq (abs_sub_comm EJ (J ω))
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq (μ := P) (memLp_kJCount hZ n) (c := EJ / 2) (by linarith))
  rw [← measureReal_def,
    ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at h2
  exact ((measureReal_mono (μ := P) hsub (measure_ne_top _ _)).trans h2).trans_eq (by ring)

theorem lemma_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k))
    (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => cond p.1 (Z p.2) (W p.2)) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    (hpos : P.map (Z 0) {0} = 0) (haper : IsAperiodicDist (P.map (Z 0)))
    (hinf : ¬Integrable (fun ω => (Z 0 ω : ℝ)) P)
    (hint : Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P) :
    Tendsto (fun n : ℕ =>
      variance (fun ω => (jCount (fun k => Z k ω) (fun k => W k ω) n : ℝ)) P /
        (∫ ω, (jCount (fun k => Z k ω) (fun k => W k ω) n : ℝ) ∂P) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => P.real {ω | (jCount (fun k => Z k ω) (fun k => W k ω) n : ℝ) ≤
      (∫ ω, (jCount (fun k => Z k ω) (fun k => W k ω) n : ℝ) ∂P) / 2}) atTop (𝓝 0) := by
  obtain ⟨hZW, hindep', hid'⟩ := pairFinTwo_iid_setup hZ hW hindep hidZ hidW
  simp_rw [show ∀ n ω, (jCount (fun k => Z k ω) (fun k => W k ω) n : ℝ) =
    (kJCount (fun i k => pairFinTwo (fun r => Z r ω) (fun r => W r ω) i k) n : ℝ) from
    fun n ω => congrArg Nat.cast (kJCount_pairFinTwo _ _ n).symm]
  exact k_lemma_second_moment (c := 2) (by norm_num) hZW hindep' hid' hpos haper hinf
    (by convert hint using 2 with ω; simp)

end Papers.arxiv_2405_10455
