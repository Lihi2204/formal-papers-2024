module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Calbet, Andrea Freschi, "The
   Asymptotic Behaviour of $sat(n,\mathcal{F})$", arXiv:2401.10847,
   https://arxiv.org/abs/2401.10847, DOI: https://doi.org/10.37236/13055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.GraphSaturation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2401_10847.ArbitraryFamilies

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Bases
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Corollaries for Arbitrary Families and Accumulation Points of $\mathrm{sat}(n, \mathcal{F}) / n$

This module deduces the three main corollaries of the arbitrary-family saturation characterization,
together with the Arbitrarily-Slow Growth observation, the necessity of nonemptiness, compactness,
and nonnegativity for accumulation-point sets of $(\mathrm{sat}(n, \mathcal{F}) / n)_{n \ge 1}$,
and the equivalence between Tuza's saturation conjecture and uniqueness of accumulation points for
singleton families, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_10847.exists_family_eventually_eq_of_eventually_mono`: every integer
  sequence `s : ℕ → ℤ` with `s n = O(n)`, `s n ≤ s (n + 1)` eventually, and `s n → ∞` is
  eventually realized as `familySat n ℱ`.
- `Papers.arxiv_2401_10847.exists_family_tendsto_atTop_eventually_le`: `familySat n ℱ` can tend
  to infinity arbitrarily slowly beneath any prescribed divergent sequence `g : ℕ → ℕ`.
- `Papers.arxiv_2401_10847.tendsto_sub_div_log_iff_forall_eventually_le`: equivalence between the
  `Tendsto ... atTop atTop` (`ω(...)`) formulation and the universal-constant lower-bound
  formulation of the iterated-logarithm threshold.
- `Papers.arxiv_2401_10847.exists_family_eventually_eq_of_log_lower_bound`,
  `Papers.arxiv_2401_10847.exists_family_eventually_eq_of_forall_log_lower_bound`: every integer
  sequence `s : ℕ → ℤ` with `s n = O(n)` and
  $s_n \ge \frac{\log n}{\log \log n} +
    \omega(\log n \log \log \log n / (\log \log n)^2)$
  is eventually realized as `familySat n ℱ`.
- `Papers.arxiv_2401_10847.seqAccumulationPoints`,
  `Papers.arxiv_2401_10847.seqAccumulationPoints_eq_mapClusterPt`: sequential accumulation points
  of `(u n)_{n ≥ 1}` as limits of convergent subsequences and equivalence with `MapClusterPt`.
- `Papers.arxiv_2401_10847.exists_family_accumulationPoints_eq`,
  `Papers.arxiv_2401_10847.familySat_accumulationPoints_nonempty_compact_nonneg`,
  `Papers.arxiv_2401_10847.exists_family_accumulationPoints_eq_iff`: exact characterization of
  the sets of accumulation points of `(familySat n ℱ / n)_{n ≥ 1}` as the nonempty compact subsets
  of `[0, ∞)`.
- `Papers.arxiv_2401_10847.tuzaSaturationConjecture_iff_existsUnique_accumulationPoint`:
  equivalence between `SimpleGraph.TuzaSaturationConjecture` and every nonempty graph `F` having a
  unique accumulation point of `(graphSat n F / n)_{n ≥ 1}`.

## Source correspondence

- `main.tex`, lines 139–151 and 547–564 (`\label{incrcor}`,
  `arXiv:2401.10847`):
  `Papers.arxiv_2401_10847.exists_family_eventually_eq_of_eventually_mono` and
  `Papers.arxiv_2401_10847.exists_family_tendsto_atTop_eventually_le`.
- `main.tex`, lines 153–161 and 567–590 (`\label{sizecor}`,
  `arXiv:2401.10847`):
  `Papers.arxiv_2401_10847.tendsto_sub_div_log_iff_forall_eventually_le`,
  `Papers.arxiv_2401_10847.exists_family_eventually_eq_of_forall_log_lower_bound`, and
  `Papers.arxiv_2401_10847.exists_family_eventually_eq_of_log_lower_bound`.
- `main.tex`, lines 167–175 and 592–605 (`\label{AP}`,
  `arXiv:2401.10847`):
  `Papers.arxiv_2401_10847.seqAccumulationPoints`,
  `Papers.arxiv_2401_10847.seqAccumulationPoints_eq_mapClusterPt`,
  `Papers.arxiv_2401_10847.familySat_accumulationPoints_nonempty_compact_nonneg`,
  `Papers.arxiv_2401_10847.exists_family_accumulationPoints_eq`,
  `Papers.arxiv_2401_10847.exists_family_accumulationPoints_eq_iff`, and
  `Papers.arxiv_2401_10847.tuzaSaturationConjecture_iff_existsUnique_accumulationPoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10847

open SimpleGraph Filter Asymptotics
open scoped Finset Topology

/-! ### Eventually monotone sequences and arbitrarily slow divergence -/

section EventuallyMonotone

private lemma mono_from_threshold {s : ℕ → ℤ} {C₀ : ℕ}
    (hstep : ∀ n ≥ C₀, s n ≤ s (n + 1)) {x y : ℕ} (hx : C₀ ≤ x) (hxy : x ≤ y) :
    s x ≤ s y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy
  clear hxy
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact ih.trans (hstep (x + k) (by omega))

/-- Every integer sequence `s : ℕ → ℤ` satisfying `s n = O(n)`, `s n ≤ s (n + 1)` eventually, and
`s n → ∞` is eventually realized as `familySat n ℱ` for some nonempty family `ℱ` of nonempty
finite simple graphs. -/
theorem exists_family_eventually_eq_of_eventually_mono (s : ℕ → ℤ)
    (hs_bigO : (fun n : ℕ ↦ (s n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hs_mono : ∀ᶠ n : ℕ in atTop, s n ≤ s (n + 1))
    (hs_inf : Tendsto s atTop atTop) :
    ∃ ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k)),
      ℱ.Nonempty ∧ (∀ F ∈ ℱ, F.2 ≠ ⊥) ∧
        ∀ᶠ n : ℕ in atTop, (familySat n ℱ : ℤ) = s n := by
  obtain ⟨_, b, hb_pos, _, _, _, _, hPart2, _⟩ := arbitrary_family_saturation_dichotomy
  obtain ⟨C₀, hC₀⟩ := eventually_atTop.mp hs_mono
  let initVals : Finset ℤ := (Finset.range (C₀ + 1)).image s
  have hinit_ne : initVals.Nonempty := ⟨s 0, Finset.mem_image_of_mem s (by simp)⟩
  let M₀ : ℤ := initVals.sup' hinit_ne id
  have hle_M₀ : ∀ n ≤ C₀, s n ≤ M₀ := fun n hn ↦
    Finset.le_sup' id (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)
  refine hPart2 s hs_bigO ?_ hs_inf
  filter_upwards [eventually_ge_atTop ((max M₀ 0).toNat + 1)] with m hm
  have hm_gt : M₀ < (m : ℤ) := by omega
  have hord : ({n : ℕ | s n = (m : ℤ)} : Set ℕ).OrdConnected := by
    rw [Set.ordConnected_iff]
    intro x hx z hz _ y hy
    simp only [Set.mem_ofPred_eq] at hx hz ⊢
    have hx_gt : C₀ < x := by
      by_contra hle
      have h1 := hle_M₀ x (Nat.le_of_not_gt hle)
      omega
    have hxy_le : x ≤ y := hy.1
    have hxy : s x ≤ s y := mono_from_threshold hC₀ (by omega) hxy_le
    have hyz : s y ≤ s z := mono_from_threshold hC₀ (by omega) hy.2
    omega
  exact (isUnionOfAtMostIntervals_of_ordConnected hord).mono (hb_pos m)

/-- Saturation numbers `familySat n ℱ` can tend to infinity arbitrarily slowly: for any sequence
`g : ℕ → ℕ` with `g n → ∞`, there exists a nonempty family `ℱ` of nonempty finite simple graphs
such that `familySat n ℱ → ∞` and eventually `familySat n ℱ ≤ g n`. -/
theorem exists_family_tendsto_atTop_eventually_le (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    ∃ ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k)),
      ℱ.Nonempty ∧ (∀ F ∈ ℱ, F.2 ≠ ⊥) ∧
        Tendsto (fun n : ℕ ↦ familySat n ℱ) atTop atTop ∧
        ∀ᶠ n : ℕ in atTop, familySat n ℱ ≤ g n := by
  let S : ℕ → Set ℕ := fun n ↦ (fun k : ℕ ↦ min k (g k)) '' Set.Ici n
  have hSne : ∀ n : ℕ, (S n).Nonempty := fun n ↦ ⟨min n (g n), n, Set.mem_Ici.mpr le_rfl, rfl⟩
  let u : ℕ → ℕ := fun n ↦ sInf (S n)
  have hu_le : ∀ n : ℕ, u n ≤ min n (g n) := fun n ↦
    Nat.sInf_le ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hu_mono : ∀ n : ℕ, u n ≤ u (n + 1) := fun n ↦
    csInf_le_csInf (OrderBot.bddBelow (S n)) (hSne (n + 1))
      (Set.image_mono fun k (hk : n + 1 ≤ k) ↦ (Nat.le_succ n).trans hk)
  have hu_inf : Tendsto (fun n : ℕ ↦ (u n : ℤ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    let B₀ : ℕ := B.toNat
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.eventually_ge_atTop B₀)
    refine ⟨max N B₀, fun n hn ↦ ?_⟩
    have hB_le : B₀ ≤ u n := by
      refine le_csInf (hSne n) ?_
      rintro _ ⟨k, hk, rfl⟩
      have hgk : B₀ ≤ g k := hN k ((le_max_left N B₀).trans (hn.trans hk))
      have hkB : B₀ ≤ k := (le_max_right N B₀).trans (hn.trans hk)
      exact le_min hkB hgk
    omega
  have hu_bigO : (fun n : ℕ ↦ ((u n : ℤ) : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    have hun : u n ≤ n := (hu_le n).trans (min_le_left _ _)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hun
  obtain ⟨ℱ, hne, hpos, heq⟩ := exists_family_eventually_eq_of_eventually_mono
    (fun n ↦ (u n : ℤ)) hu_bigO (Eventually.of_forall fun n ↦ by exact_mod_cast hu_mono n) hu_inf
  have heq_nat : ∀ᶠ n : ℕ in atTop, familySat n ℱ = u n := by
    filter_upwards [heq] with n hn
    exact_mod_cast hn
  refine ⟨ℱ, hne, hpos, ?_, ?_⟩
  · refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hu_inf.eventually_ge_atTop (B : ℤ))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp heq_nat
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [hN₂ n ((le_max_right _ _).trans hn)]
    exact_mod_cast hN₁ n ((le_max_left _ _).trans hn)
  · filter_upwards [heq_nat] with n hn
    rw [hn]
    exact (hu_le n).trans (min_le_right _ _)

end EventuallyMonotone

/-! ### Sequences exceeding the iterated-logarithm threshold -/

section LogLowerBound

private noncomputable def phiLog (x : ℝ) : ℝ :=
  Real.log x / Real.log (Real.log x)

private noncomputable def psiLog (x : ℝ) : ℝ :=
  Real.log x * Real.log (Real.log (Real.log x)) / (Real.log (Real.log x)) ^ 2

private lemma eventually_psiLog_pos : ∀ᶠ n : ℕ in atTop, 0 < psiLog n := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlllog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hllog
  filter_upwards [hlog.eventually_gt_atTop 0, hllog.eventually_gt_atTop 0,
    hlllog.eventually_gt_atTop 0] with n h1 h2 h3
  dsimp only [psiLog]
  positivity

/-- Equivalence between the `Tendsto ... atTop atTop` (`ω(...)`) formulation and the universal
constant-multiple lower bound for the iterated-logarithm threshold. -/
theorem tendsto_sub_div_log_iff_forall_eventually_le (s : ℕ → ℤ) :
    Tendsto (fun n : ℕ ↦
        ((s n : ℝ) - Real.log n / Real.log (Real.log n)) /
          (Real.log n * Real.log (Real.log (Real.log n)) / (Real.log (Real.log n)) ^ 2))
      atTop atTop ↔
      ∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
        Real.log n / Real.log (Real.log n) +
          C * (Real.log n * Real.log (Real.log (Real.log n)) / (Real.log (Real.log n)) ^ 2) ≤
          (s n : ℝ) := by
  rw [tendsto_atTop]
  refine forall_congr' fun C ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, eventually_psiLog_pos] with n hn hpsi
    have hdiv : C ≤ ((s n : ℝ) - phiLog n) / psiLog n := hn
    have hmul := (le_div_iff₀ hpsi).mp hdiv
    dsimp only [phiLog, psiLog] at hmul ⊢
    linarith only [hmul]
  · filter_upwards [h, eventually_psiLog_pos] with n hn hpsi
    change C ≤ ((s n : ℝ) - phiLog n) / psiLog n
    rw [le_div_iff₀ hpsi]
    dsimp only [phiLog, psiLog] at hn ⊢
    linarith only [hn]

private lemma exp_div_mono_ge_one {w₁ w₂ : ℝ} (hw₁ : 1 ≤ w₁) (hw : w₁ ≤ w₂) :
    Real.exp w₁ / w₁ ≤ Real.exp w₂ / w₂ := by
  have hw₁_pos : 0 < w₁ := by linarith only [hw₁]
  have hw₂_pos : 0 < w₂ := by linarith only [hw₁, hw]
  rw [div_le_div_iff₀ hw₁_pos hw₂_pos]
  have h1 : 1 + (w₂ - w₁) / w₁ ≤ Real.exp (w₂ - w₁) := by
    have hle : (w₂ - w₁) / w₁ ≤ w₂ - w₁ := div_le_self (by linarith only [hw]) hw₁
    linarith only [hle, Real.add_one_le_exp (w₂ - w₁)]
  have h2 : w₂ ≤ w₁ * Real.exp (w₂ - w₁) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hw₁_pos.le
    have hEq : w₁ * (1 + (w₂ - w₁) / w₁) = w₂ := by field_simp; ring
    linarith only [hmul, hEq]
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos w₁).le
  calc
    Real.exp w₁ * w₂ ≤ Real.exp w₁ * (w₁ * Real.exp (w₂ - w₁)) := h3
    _ = w₁ * (Real.exp w₁ * Real.exp (w₂ - w₁)) := by ring
    _ = w₁ * Real.exp w₂ := by rw [← Real.exp_add, add_sub_cancel]
    _ = Real.exp w₂ * w₁ := mul_comm _ _

private lemma exp_mul_log_div_sq_mono_ge_two {w₁ w₂ : ℝ} (hw₁ : 2 ≤ w₁) (hw : w₁ ≤ w₂) :
    Real.exp w₁ * Real.log w₁ / w₁ ^ 2 ≤ Real.exp w₂ * Real.log w₂ / w₂ ^ 2 := by
  have hw₁_pos : 0 < w₁ := by linarith only [hw₁]
  have hw₂_pos : 0 < w₂ := by linarith only [hw₁, hw]
  have h1 : 1 + (w₂ - w₁) / w₁ ≤ Real.exp ((w₂ - w₁) / 2) := by
    have hdiv : (w₂ - w₁) / w₁ ≤ (w₂ - w₁) / 2 :=
      div_le_div_of_nonneg_left (by linarith only [hw]) (by norm_num) hw₁
    linarith only [hdiv, Real.add_one_le_exp ((w₂ - w₁) / 2)]
  have hsq : (w₂ / w₁) ^ 2 ≤ Real.exp (w₂ - w₁) := by
    have heq : w₂ / w₁ = 1 + (w₂ - w₁) / w₁ := by field_simp; ring
    rw [heq]
    calc
      (1 + (w₂ - w₁) / w₁) ^ 2 ≤ (Real.exp ((w₂ - w₁) / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (w₂ - w₁) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_sq : Real.exp w₁ / w₁ ^ 2 ≤ Real.exp w₂ / w₂ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq' : w₂ ^ 2 / w₁ ^ 2 ≤ Real.exp (w₂ - w₁) := by rwa [div_pow] at hsq
    have hmul := (div_le_iff₀ (show (0 : ℝ) < w₁ ^ 2 by positivity)).mp hsq'
    calc
      Real.exp w₁ * w₂ ^ 2 ≤ Real.exp w₁ * (Real.exp (w₂ - w₁) * w₁ ^ 2) :=
        mul_le_mul_of_nonneg_left hmul (Real.exp_pos w₁).le
      _ = (Real.exp w₁ * Real.exp (w₂ - w₁)) * w₁ ^ 2 := by ring
      _ = Real.exp w₂ * w₁ ^ 2 := by rw [← Real.exp_add, add_sub_cancel]
  have hlog_le : Real.log w₁ ≤ Real.log w₂ := Real.log_le_log hw₁_pos hw
  have hlog_nonneg : 0 ≤ Real.log w₁ := Real.log_nonneg (by linarith only [hw₁])
  calc
    Real.exp w₁ * Real.log w₁ / w₁ ^ 2 = (Real.exp w₁ / w₁ ^ 2) * Real.log w₁ := by ring
    _ ≤ (Real.exp w₂ / w₂ ^ 2) * Real.log w₂ :=
      mul_le_mul hexp_sq hlog_le hlog_nonneg (by positivity)
    _ = Real.exp w₂ * Real.log w₂ / w₂ ^ 2 := by ring

private lemma phiLog_mono {x₁ x₂ : ℝ} (hx₁ : Real.exp (Real.exp 2) ≤ x₁) (hx : x₁ ≤ x₂) :
    phiLog x₁ ≤ phiLog x₂ := by
  have he2 : 2 < Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le (Real.exp_pos _) hx₁
  have hx₂_pos : 0 < x₂ := hx₁_pos.trans_le hx
  have hlog₁ : Real.exp 2 ≤ Real.log x₁ := (Real.le_log_iff_exp_le hx₁_pos).mpr hx₁
  have hlog₂ : Real.exp 2 ≤ Real.log x₂ := hlog₁.trans (Real.log_le_log hx₁_pos hx)
  have hw₁ : 2 ≤ Real.log (Real.log x₁) :=
    (Real.le_log_iff_exp_le (by linarith only [he2, hlog₁])).mpr hlog₁
  have hw : Real.log (Real.log x₁) ≤ Real.log (Real.log x₂) :=
    Real.log_le_log (by linarith only [he2, hlog₁]) (Real.log_le_log hx₁_pos hx)
  have hstep := exp_div_mono_ge_one (by linarith only [hw₁]) hw
  rwa [Real.exp_log (by linarith only [he2, hlog₁]),
    Real.exp_log (by linarith only [he2, hlog₂])] at hstep

private lemma psiLog_mono {x₁ x₂ : ℝ} (hx₁ : Real.exp (Real.exp 2) ≤ x₁) (hx : x₁ ≤ x₂) :
    psiLog x₁ ≤ psiLog x₂ := by
  have he2 : 2 < Real.exp 2 := by linarith only [Real.add_one_le_exp (2 : ℝ)]
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le (Real.exp_pos _) hx₁
  have hx₂_pos : 0 < x₂ := hx₁_pos.trans_le hx
  have hlog₁ : Real.exp 2 ≤ Real.log x₁ := (Real.le_log_iff_exp_le hx₁_pos).mpr hx₁
  have hlog₂ : Real.exp 2 ≤ Real.log x₂ := hlog₁.trans (Real.log_le_log hx₁_pos hx)
  have hw₁ : 2 ≤ Real.log (Real.log x₁) :=
    (Real.le_log_iff_exp_le (by linarith only [he2, hlog₁])).mpr hlog₁
  have hw : Real.log (Real.log x₁) ≤ Real.log (Real.log x₂) :=
    Real.log_le_log (by linarith only [he2, hlog₁]) (Real.log_le_log hx₁_pos hx)
  have hstep := exp_mul_log_div_sq_mono_ge_two hw₁ hw
  rwa [Real.exp_log (by linarith only [he2, hlog₁]),
    Real.exp_log (by linarith only [he2, hlog₂])] at hstep

/-- Every integer sequence `s : ℕ → ℤ` satisfying `s n = O(n)` and, for every constant `C : ℝ`,
`log n / log(log n) + C * (log n * log(log(log n)) / (log(log n))^2) ≤ s n` eventually, is
eventually realized as `familySat n ℱ` for some nonempty family `ℱ` of nonempty finite simple
graphs. -/
theorem exists_family_eventually_eq_of_forall_log_lower_bound (s : ℕ → ℤ)
    (hs_bigO : (fun n : ℕ ↦ (s n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hs_lb : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log n / Real.log (Real.log n) +
        C * (Real.log n * Real.log (Real.log (Real.log n)) / (Real.log (Real.log n)) ^ 2) ≤
        (s n : ℝ)) :
    ∃ ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k)),
      ℱ.Nonempty ∧ (∀ F ∈ ℱ, F.2 ≠ ⊥) ∧
        ∀ᶠ n : ℕ in atTop, (familySat n ℱ : ℤ) = s n := by
  obtain ⟨_, b, _, _, _, ⟨_, C₂, _, hb_lb⟩, _, hPart2, _⟩ := arbitrary_family_saturation_dichotomy
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hllog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  -- First deduce `Tendsto s atTop atTop` from `C = 0`.
  have hphi_tendsto : Tendsto (fun n : ℕ ↦ phiLog n) atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    have h_o := hlog.eventually
      ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
        (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hlog.eventually_ge_atTop (max 4 ((max B 1) ^ 2)),
      hllog.eventually_gt_atTop 0, h_o] with n hlogB hllog_pos hbound
    have hlog_pos : (0 : ℝ) < Real.log n := by
      have : (4 : ℝ) ≤ Real.log n := (le_max_left _ _).trans hlogB
      linarith only [this]
    have hll_le : Real.log (Real.log n) ≤ (Real.log n) ^ (1 / 2 : ℝ) := by
      simpa [Real.norm_eq_abs, abs_of_pos hllog_pos,
        abs_of_nonneg (Real.rpow_nonneg hlog_pos.le _)] using hbound
    have hdiv : (Real.log n) ^ (1 / 2 : ℝ) ≤ phiLog n := by
      dsimp only [phiLog]
      rw [le_div_iff₀ hllog_pos]
      calc
        (Real.log n) ^ (1 / 2 : ℝ) * Real.log (Real.log n)
          ≤ (Real.log n) ^ (1 / 2 : ℝ) * (Real.log n) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hll_le (Real.rpow_nonneg hlog_pos.le _)
        _ = Real.log n := by
          rw [← Real.rpow_add hlog_pos]; norm_num
    have hB1 : max B 1 ≤ (Real.log n) ^ (1 / 2 : ℝ) := by
      have hsq : (max B 1) ^ 2 ≤ Real.log n := (le_max_right _ _).trans hlogB
      calc
        max B 1 = ((max B 1) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (max B 1) 2, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (Real.log n) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hsq (by norm_num)
    exact (le_max_left B 1).trans (hB1.trans hdiv)
  have hs_inf : Tendsto s atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B ↦ ?_
    have h0 := hs_lb 0
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (h0.and (hphi_tendsto.eventually_ge_atTop (B : ℝ)))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    simp only [zero_mul, add_zero] at h1
    have hR : (B : ℝ) ≤ (s n : ℝ) := h2.trans h1
    exact_mod_cast hR
  -- Now verify condition 2(b) via `(∀ n ≥ b m, m < s n)` for large `m`.
  set K : ℝ := max C₂ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_choice : ℝ := 8 * (K + 2)
  have hC_pos : 0 < C_choice := by dsimp only [C_choice]; positivity
  obtain ⟨N_C, hN_C⟩ := eventually_atTop.mp (hs_lb C_choice)
  have h_o_K := hlog.eventually
    ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
      (show (0 : ℝ) < 1 / (2 * K) by positivity))
  refine hPart2 s hs_bigO ?_ hs_inf
  filter_upwards [hb_lb, eventually_ge_atTop 16,
    hlog.eventually_ge_atTop (max 16 (Real.exp 2 + N_C)),
    hllog.eventually_ge_atTop 4, h_o_K] with m hbm_lb hm16 hlog_m hllog_m hratio
  suffices hall_gt : ∀ n ≥ b m, (m : ℤ) < s n by
    have hsub : ({n : ℕ | s n = (m : ℤ)} : Set ℕ) ⊆ ↑(Finset.range (b m)) := by
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      have hlt := hall_gt n (Nat.le_of_not_lt hge)
      omega
    have hfinS : ({n : ℕ | s n = (m : ℤ)} : Set ℕ).Finite :=
      (Finset.finite_toSet (Finset.range (b m))).subset hsub
    have hcard : ({n : ℕ | s n = (m : ℤ)} : Set ℕ).ncard ≤ b m :=
      (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
        (by rw [Set.ncard_coe_finset, Finset.card_range])
    exact isUnionOfAtMostIntervals_of_ncard_le hfinS hcard
  intro n hnb
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog16 : (16 : ℝ) ≤ Real.log m := (le_max_left _ _).trans hlog_m
  have hlog_e2N : Real.exp 2 + (N_C : ℝ) ≤ Real.log m := (le_max_right _ _).trans hlog_m
  have hlog_pos : (0 : ℝ) < Real.log m := by linarith only [hlog16]
  have hllog_pos : (0 : ℝ) < Real.log (Real.log m) := by linarith only [hllog_m]
  have hnorm : Real.log (Real.log m) ≤ (1 / (2 * K)) * Real.log m := by
    simpa [Real.norm_eq_abs, Real.rpow_one, abs_of_pos hllog_pos, abs_of_pos hlog_pos] using hratio
  have hKll : K * Real.log (Real.log m) ≤ Real.log m / 2 :=
    (mul_le_mul_of_nonneg_left hnorm hK_pos.le).trans_eq (by field_simp)
  set t : ℝ := (m : ℝ) * Real.log m - K * (m : ℝ) * Real.log (Real.log m)
  have ht_lb : (m : ℝ) * Real.log m / 2 ≤ t := by
    have h1 := mul_le_mul_of_nonneg_left hKll hm_pos.le
    dsimp only [t]
    nlinarith only [h1]
  have ht_ub : t ≤ (m : ℝ) * Real.log m := by
    dsimp only [t]
    have : 0 ≤ K * (m : ℝ) * Real.log (Real.log m) := by positivity
    linarith only [this]
  have hm16R : (16 : ℝ) ≤ m := by exact_mod_cast hm16
  have ht_ge_log : Real.log m ≤ t := by nlinarith only [ht_lb, hm16R, hlog_pos]
  have ht_ge_m : (m : ℝ) ≤ t := by nlinarith only [ht_lb, hlog16, hm_pos]
  have ht_ge_e2 : Real.exp 2 ≤ t := by linarith only [ht_ge_log, hlog_e2N]
  set y : ℝ := Real.exp t
  have hy_le_bm : y ≤ (b m : ℝ) := by
    have hC₂_le_K : C₂ ≤ K := le_max_left _ _
    have hexp_le : Real.exp t ≤
        Real.exp ((m : ℝ) * Real.log m - C₂ * (m : ℝ) * Real.log (Real.log m)) := by
      apply Real.exp_le_exp.mpr
      dsimp only [t]
      have hmul : C₂ * ((m : ℝ) * Real.log (Real.log m)) ≤
          K * ((m : ℝ) * Real.log (Real.log m)) :=
        mul_le_mul_of_nonneg_right hC₂_le_K (by positivity)
      linarith only [hmul]
    exact hexp_le.trans hbm_lb
  have hy_le_n : y ≤ (n : ℝ) := hy_le_bm.trans (by exact_mod_cast hnb)
  have hn_ge_NC : N_C ≤ n := by
    have he2_pos : 0 < Real.exp 2 := Real.exp_pos 2
    have hNC_le_t : (N_C : ℝ) ≤ t := by linarith only [ht_ge_log, hlog_e2N, he2_pos]
    have hNC_le_y : (N_C : ℝ) ≤ y := by
      dsimp only [y]
      linarith only [hNC_le_t, Real.add_one_le_exp t]
    exact_mod_cast hNC_le_y.trans hy_le_n
  have hy_ge_ee2 : Real.exp (Real.exp 2) ≤ y := Real.exp_le_exp.mpr ht_ge_e2
  have hs_n_lb : phiLog y + C_choice * psiLog y ≤ (s n : ℝ) := by
    have h1 := hN_C n hn_ge_NC
    have hphi := phiLog_mono hy_ge_ee2 hy_le_n
    have hpsi := mul_le_mul_of_nonneg_left (psiLog_mono hy_ge_ee2 hy_le_n) hC_pos.le
    dsimp only [phiLog, psiLog] at hphi hpsi ⊢
    linarith only [h1, hphi, hpsi]
  -- Evaluate `phiLog y` and `psiLog y` using `Real.log y = t`.
  have hlogy : Real.log y = t := Real.log_exp t
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos 2) ht_ge_e2
  have hlogt_ub1 : Real.log t ≤ Real.log m + Real.log (Real.log m) := by
    calc
      Real.log t ≤ Real.log ((m : ℝ) * Real.log m) := Real.log_le_log ht_pos ht_ub
      _ = Real.log m + Real.log (Real.log m) := Real.log_mul hm_pos.ne' hlog_pos.ne'
  have hlogt_ub2 : Real.log t ≤ 2 * Real.log m := by
    have hll_le_l : Real.log (Real.log m) ≤ Real.log m := by
      linarith only [Real.add_one_le_exp (Real.log (Real.log m)),
        Real.exp_log hlog_pos]
    linarith only [hlogt_ub1, hll_le_l]
  have hlogt_lb : Real.log m ≤ Real.log t := Real.log_le_log hm_pos ht_ge_m
  have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlog_pos hlogt_lb
  have hllogt_lb : Real.log (Real.log m) ≤ Real.log (Real.log t) :=
    Real.log_le_log hlog_pos hlogt_lb
  have hphi_y_lb : (m : ℝ) - (K + 1) * ((m : ℝ) * Real.log (Real.log m) / Real.log m) ≤
      phiLog y := by
    dsimp only [phiLog]
    rw [hlogy]
    have hden_pos : 0 < Real.log m + Real.log (Real.log m) := by positivity
    have hdiv1 : t / (Real.log m + Real.log (Real.log m)) ≤ t / Real.log t :=
      div_le_div_of_nonneg_left ht_pos.le hlogt_pos hlogt_ub1
    suffices halg : (m : ℝ) - (K + 1) * ((m : ℝ) * Real.log (Real.log m) / Real.log m) ≤
        t / (Real.log m + Real.log (Real.log m)) from halg.trans hdiv1
    rw [le_div_iff₀ hden_pos]
    have hnonneg : 0 ≤ (K + 1) * ((m : ℝ) * (Real.log (Real.log m)) ^ 2 / Real.log m) := by
      positivity
    have hid : ((m : ℝ) - (K + 1) * ((m : ℝ) * Real.log (Real.log m) / Real.log m)) *
        (Real.log m + Real.log (Real.log m)) =
        t - (K + 1) * ((m : ℝ) * (Real.log (Real.log m)) ^ 2 / Real.log m) := by
      dsimp only [t]
      field_simp
      ring
    linarith only [hid, hnonneg]
  have hpsi_y_lb : (1 / 8 : ℝ) * ((m : ℝ) * Real.log (Real.log m) / Real.log m) ≤ psiLog y := by
    dsimp only [psiLog]
    rw [hlogy]
    have hnum : ((m : ℝ) * Real.log m / 2) * Real.log (Real.log m) ≤ t * Real.log (Real.log t) :=
      mul_le_mul ht_lb hllogt_lb hllog_pos.le ht_pos.le
    have hsq : (Real.log t) ^ 2 ≤ 4 * (Real.log m) ^ 2 := by
      calc
        (Real.log t) ^ 2 ≤ (2 * Real.log m) ^ 2 := pow_le_pow_left₀ hlogt_pos.le hlogt_ub2 2
        _ = 4 * (Real.log m) ^ 2 := by ring
    have hllt_nonneg : 0 ≤ Real.log (Real.log t) := hllog_pos.le.trans hllogt_lb
    calc
      (1 / 8 : ℝ) * ((m : ℝ) * Real.log (Real.log m) / Real.log m)
        = (((m : ℝ) * Real.log m / 2) * Real.log (Real.log m)) / (4 * (Real.log m) ^ 2) := by
          field_simp; ring
      _ ≤ (t * Real.log (Real.log t)) / (4 * (Real.log m) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ t * Real.log (Real.log t) / (Real.log t) ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg ht_pos.le hllt_nonneg)
            (sq_pos_of_pos hlogt_pos) hsq
  have hm_gt_log : Real.log m < (m : ℝ) := by
    have h := Real.add_one_le_exp (Real.log m)
    rw [Real.exp_log hm_pos] at h
    linarith only [h]
  have hterm_gt_one : 1 < (m : ℝ) * Real.log (Real.log m) / Real.log m := by
    rw [one_lt_div hlog_pos]
    nlinarith only [hm_gt_log, hllog_m, hlog_pos]
  have hsum_gt : (m : ℝ) < phiLog y + C_choice * psiLog y := by
    have hmul := mul_le_mul_of_nonneg_left hpsi_y_lb hC_pos.le
    dsimp only [C_choice] at hmul
    nlinarith only [hphi_y_lb, hmul, hterm_gt_one]
  have hsn_gt : (m : ℝ) < (s n : ℝ) := hsum_gt.trans_le hs_n_lb
  exact_mod_cast hsn_gt

/-- Every integer sequence `s : ℕ → ℤ` satisfying `s n = O(n)` and
`((s n - log n / log(log n)) / (log n * log(log(log n)) / (log(log n))^2)) → ∞` as `n → ∞` is
eventually realized as `familySat n ℱ` for some nonempty family `ℱ` of nonempty finite simple
graphs. -/
theorem exists_family_eventually_eq_of_log_lower_bound (s : ℕ → ℤ)
    (hs_bigO : (fun n : ℕ ↦ (s n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hs_lb : Tendsto (fun n : ℕ ↦
        ((s n : ℝ) - Real.log n / Real.log (Real.log n)) /
          (Real.log n * Real.log (Real.log (Real.log n)) / (Real.log (Real.log n)) ^ 2))
      atTop atTop) :
    ∃ ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k)),
      ℱ.Nonempty ∧ (∀ F ∈ ℱ, F.2 ≠ ⊥) ∧
        ∀ᶠ n : ℕ in atTop, (familySat n ℱ : ℤ) = s n :=
  exists_family_eventually_eq_of_forall_log_lower_bound s hs_bigO
    ((tendsto_sub_div_log_iff_forall_eventually_le s).mp hs_lb)

end LogLowerBound

/-! ### Accumulation points of $\mathrm{sat}(n, \mathcal{F}) / n$ and Tuza's Conjecture -/

section AccumulationPoints

/-- The set of accumulation points of a real sequence `(u n)_{n ≥ 1}`, defined as the set of limits
of convergent subsequences `u ∘ φ` indexed by strictly increasing maps `φ : ℕ → ℕ` taking values
`≥ 1`. -/
def seqAccumulationPoints (u : ℕ → ℝ) : Set ℝ :=
  {x : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, 1 ≤ φ k) ∧ Tendsto (u ∘ φ) atTop (𝓝 x)}

/-- Definitional unfolding of `seqAccumulationPoints`. -/
theorem seqAccumulationPoints_def (u : ℕ → ℝ) :
    seqAccumulationPoints u =
      {x : ℝ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, 1 ≤ φ k) ∧ Tendsto (u ∘ φ) atTop (𝓝 x)} := by
  rfl

/-- Membership characterization for `seqAccumulationPoints`. -/
@[simp, grind =]
theorem mem_seqAccumulationPoints_iff {u : ℕ → ℝ} {x : ℝ} :
    x ∈ seqAccumulationPoints u ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, 1 ≤ φ k) ∧ Tendsto (u ∘ φ) atTop (𝓝 x) :=
  Iff.rfl

/-- Dropping the `1 ≤ φ k` condition yields an equivalent characterization of
`seqAccumulationPoints` (by shifting any subsequence by `+ 1`). -/
theorem mem_seqAccumulationPoints_iff_subseq {u : ℕ → ℝ} {x : ℝ} :
    x ∈ seqAccumulationPoints u ↔
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (u ∘ ψ) atTop (𝓝 x) := by
  rw [mem_seqAccumulationPoints_iff]
  refine ⟨fun ⟨φ, hφ, _, ht⟩ ↦ ⟨φ, hφ, ht⟩, fun ⟨ψ, hψ, ht⟩ ↦ ?_⟩
  refine ⟨fun k ↦ ψ (k + 1), fun a b hab ↦ hψ (Nat.add_lt_add_right hab 1),
    fun k ↦ (Nat.le_add_left 1 k).trans (hψ.id_le (k + 1)), ?_⟩
  exact (tendsto_add_atTop_iff_nat 1).mpr ht

/-- Sequential accumulation points of `(u n)_{n ≥ 1}` coincide with filter cluster points
`MapClusterPt x atTop u`. -/
theorem seqAccumulationPoints_eq_mapClusterPt (u : ℕ → ℝ) :
    seqAccumulationPoints u = {x : ℝ | MapClusterPt x atTop u} := by
  ext x
  rw [mem_seqAccumulationPoints_iff_subseq, Set.mem_ofPred_eq]
  refine ⟨fun ⟨ψ, hψ, ht⟩ ↦ ?_, fun hx ↦ hx.tendsto_subseq⟩
  rw [mapClusterPt_iff_frequently]
  intro V hV
  rw [frequently_atTop]
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually hV)
  intro N
  refine ⟨ψ (max K N), (le_max_right K N).trans (hψ.id_le _), hK (max K N) (le_max_left K N)⟩

/-- Every set of sequential accumulation points in `ℝ` is closed. -/
theorem isClosed_seqAccumulationPoints (u : ℕ → ℝ) : IsClosed (seqAccumulationPoints u) := by
  rw [seqAccumulationPoints_eq_mapClusterPt, ← closure_subset_iff_isClosed]
  intro x hx
  rw [Set.mem_ofPred_eq, (Metric.nhds_basis_ball).mapClusterPt_iff_frequently]
  intro ε hε
  rw [frequently_atTop]
  intro N
  obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  rw [Set.mem_ofPred_eq, (Metric.nhds_basis_ball).mapClusterPt_iff_frequently] at hy
  obtain ⟨n, hnN, hny⟩ := frequently_atTop.mp (hy (ε / 2) (half_pos hε)) N
  refine ⟨n, hnN, Metric.mem_ball.mpr ?_⟩
  have h1 : dist (u n) y < ε / 2 := Metric.mem_ball.mp hny
  have h2 : dist y x < ε / 2 := by rwa [_root_.dist_comm]
  linarith [dist_triangle (u n) y x]

private lemma seqAccumulationPoints_nonempty_compact_of_eventually_Icc {u : ℕ → ℝ} {B : ℝ}
    (hu : ∀ᶠ n : ℕ in atTop, u n ∈ Set.Icc 0 B) :
    (seqAccumulationPoints u).Nonempty ∧
      IsCompact (seqAccumulationPoints u) ∧
      seqAccumulationPoints u ⊆ Set.Icc 0 B := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hu
  have hsub : seqAccumulationPoints u ⊆ Set.Icc 0 B := by
    intro x hx
    rcases mem_seqAccumulationPoints_iff.mp hx with ⟨φ, hφ, _, ht⟩
    have hev : ∀ᶠ k : ℕ in atTop, (u ∘ φ) k ∈ Set.Icc 0 B := by
      filter_upwards [eventually_ge_atTop N₀] with k hk
      exact hN₀ (φ k) (hk.trans (hφ.id_le k))
    exact isClosed_Icc.mem_of_tendsto ht hev
  have hcomp : IsCompact (seqAccumulationPoints u) :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_seqAccumulationPoints u) hsub
  have hne : (seqAccumulationPoints u).Nonempty := by
    let v : ℕ → ℝ := fun k ↦ u (k + N₀)
    obtain ⟨x, _, ψ, hψ, ht⟩ :=
      isCompact_Icc.tendsto_subseq (x := v) fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    refine ⟨x, mem_seqAccumulationPoints_iff_subseq.mpr
      ⟨fun k ↦ ψ k + N₀, fun a b hab ↦ Nat.add_lt_add_right (hψ hab) N₀, ht⟩⟩
  exact ⟨hne, hcomp, hsub⟩

/-- Necessity of the conditions on `K`: for every nonempty family `ℱ` of nonempty finite simple
graphs, the set of accumulation points of `(familySat n ℱ / n)_{n ≥ 1}` is nonempty, compact, and
contained in `[0, ∞)`. -/
theorem familySat_accumulationPoints_nonempty_compact_nonneg
    (ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))) (hne : ℱ.Nonempty) (hpos : ∀ F ∈ ℱ, F.2 ≠ ⊥) :
    (seqAccumulationPoints (fun n : ℕ ↦ (familySat n ℱ : ℝ) / (n : ℝ))).Nonempty ∧
      IsCompact (seqAccumulationPoints (fun n : ℕ ↦ (familySat n ℱ : ℝ) / (n : ℝ))) ∧
      seqAccumulationPoints (fun n : ℕ ↦ (familySat n ℱ : ℝ) / (n : ℝ)) ⊆ Set.Ici 0 := by
  obtain ⟨C, hC⟩ := exists_familySat_le_mul ℱ hne hpos
  have hev : ∀ᶠ n : ℕ in atTop,
      (familySat n ℱ : ℝ) / (n : ℝ) ∈ Set.Icc 0 (C : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    refine ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, (div_le_iff₀ hn_pos).mpr ?_⟩
    exact_mod_cast hC n
  obtain ⟨hne', hcomp, hsub⟩ := seqAccumulationPoints_nonempty_compact_of_eventually_Icc hev
  exact ⟨hne', hcomp, hsub.trans fun _ hx ↦ hx.1⟩

/-- Grid construction of a countable dense subset `S ⊆ K` for any nonempty compact `K ⊆ [0, ∞)`,
following the rational-interval selection in the source proof. -/
private lemma exists_countable_dense_subset_of_compact_nonneg {K : Set ℝ}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKnonneg : ∀ x ∈ K, 0 ≤ x) :
    ∃ (S : Set ℝ) (B : ℝ),
      S.Nonempty ∧ S.Countable ∧ S ⊆ K ∧ closure S = K ∧ 0 ≤ B ∧
      ∀ y ∈ S, 0 ≤ y ∧ y ≤ B := by
  classical
  let cell : ℕ × ℤ → Set ℝ := fun p ↦
    K ∩ Set.Icc ((p.2 : ℝ) / ((p.1 : ℝ) + 1)) (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1))
  let piece : ℕ × ℤ → Set ℝ := fun p ↦
    if h : (cell p).Nonempty then {Classical.choose h} else ∅
  let S : Set ℝ := ⋃ p : ℕ × ℤ, piece p
  have hS_cnt : S.Countable := Set.countable_iUnion fun p ↦ by
    dsimp only [piece]
    split_ifs with h
    · exact Set.countable_singleton _
    · exact Set.countable_empty
  have hS_sub : S ⊆ K := by
    rintro y hy
    rcases Set.mem_iUnion.mp hy with ⟨p, hp⟩
    dsimp only [piece] at hp
    split_ifs at hp with h
    · rw [Set.mem_singleton_iff.mp hp]
      exact (Classical.choose_spec h).1
    · exact hp.elim
  have hK_sub_cl : K ⊆ closure S := by
    intro k hk
    rw [Metric.mem_closure_iff]
    intro ε hε
    let m : ℕ := ⌈1 / ε⌉₊
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hwidth : 1 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hm_pos]
      have h1 : 1 / ε ≤ (m : ℝ) := Nat.le_ceil (1 / ε)
      have h2 := (div_le_iff₀ hε).mp h1
      linarith only [h2, hε]
    let z : ℤ := ⌊k * ((m : ℝ) + 1)⌋
    have hk_in_cell : k ∈ cell (m, z) := by
      refine ⟨hk, ?_, ?_⟩
      · rw [div_le_iff₀ hm_pos]
        exact Int.floor_le _
      · rw [le_div_iff₀ hm_pos]
        exact (Int.lt_floor_add_one _).le
    have hne_cell : (cell (m, z)).Nonempty := ⟨k, hk_in_cell⟩
    let x : ℝ := Classical.choose hne_cell
    have hx_spec : x ∈ cell (m, z) := Classical.choose_spec hne_cell
    have hx_S : x ∈ S := Set.mem_iUnion.mpr ⟨(m, z), by simp [piece, hne_cell, x]⟩
    refine ⟨x, hx_S, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hk1 := hk_in_cell.2.1
    have hk2 := hk_in_cell.2.2
    have hx1 := hx_spec.2.1
    have hx2 := hx_spec.2.2
    have hdiff_eq :
        ((z : ℝ) + 1) / ((m : ℝ) + 1) - (z : ℝ) / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) := by
      ring
    constructor <;> linarith only [hk1, hk2, hx1, hx2, hdiff_eq, hwidth]
  have hcl_eq : closure S = K :=
    Set.Subset.antisymm (hKcomp.isClosed.closure_subset_iff.mpr hS_sub) hK_sub_cl
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, closure_empty] at hcl_eq
    exact hKne.ne_empty hcl_eq.symm
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp hKcomp.isBounded
  let B : ℝ := max R 0
  refine ⟨S, B, hS_ne, hS_cnt, hS_sub, hcl_eq, le_max_right _ _, fun y hy ↦ ?_⟩
  refine ⟨hKnonneg y (hS_sub hy), ?_⟩
  have hy_ball : dist y 0 ≤ R := Metric.mem_closedBall.mp (hR (hS_sub hy))
  rw [Real.dist_eq, sub_zero] at hy_ball
  exact (le_abs_self y).trans (hy_ball.trans (le_max_left R 0))

/-- For every nonempty compact subset `K ⊆ [0, ∞)` of nonnegative real numbers, there exists a
nonempty family `ℱ` of nonempty finite simple graphs such that the set of accumulation points of
`(familySat n ℱ / n)_{n ≥ 1}` is equal to `K`. -/
theorem exists_family_accumulationPoints_eq {K : Set ℝ}
    (hKne : K.Nonempty) (hKcomp : IsCompact K) (hKnonneg : ∀ x ∈ K, 0 ≤ x) :
    ∃ ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k)),
      ℱ.Nonempty ∧ (∀ F ∈ ℱ, F.2 ≠ ⊥) ∧
        seqAccumulationPoints (fun n : ℕ ↦ (familySat n ℱ : ℝ) / (n : ℝ)) = K := by
  obtain ⟨S, B, hS_ne, hS_cnt, hS_sub, hcl_eq, _, hS_bounds⟩ :=
    exists_countable_dense_subset_of_compact_nonneg hKne hKcomp hKnonneg
  obtain ⟨g, hg_surj⟩ := (Set.countable_iff_exists_surjective hS_ne).mp hS_cnt
  let α : ℕ → ℝ := fun n ↦ (g (Nat.unpair n).1).1
  have hα_mem : ∀ n : ℕ, α n ∈ S := fun n ↦ (g (Nat.unpair n).1).2
  let s : ℕ → ℤ := fun n ↦ ⌈α n * (n : ℝ) + Real.sqrt n⌉
  have hs_bigO : (fun n : ℕ ↦ (s n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    refine IsBigO.of_bound (B + 2) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hα_b := hS_bounds (α n) (hα_mem n)
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (by positivity)
      have h1 : 1 ≤ Real.sqrt n :=
        (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hnR1])
      nlinarith only [hsq, h1]
    have hsn_nonneg : 0 ≤ (s n : ℝ) := by
      have : 0 ≤ α n * (n : ℝ) + Real.sqrt n :=
        add_nonneg (mul_nonneg hα_b.1 (by positivity)) (Real.sqrt_nonneg _)
      exact this.trans (Int.le_ceil _)
    have hsn_ub : (s n : ℝ) ≤ (B + 2) * (n : ℝ) := by
      have hlt : (s n : ℝ) < α n * (n : ℝ) + Real.sqrt n + 1 := Int.ceil_lt_add_one _
      have hmul : α n * (n : ℝ) ≤ B * (n : ℝ) := mul_le_mul_of_nonneg_right hα_b.2 (by positivity)
      linarith only [hlt, hmul, hsqrt_le, hnR1]
    rw [Real.norm_of_nonneg hsn_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact hsn_ub
  have hs_log_lb : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
      Real.log n / Real.log (Real.log n) +
        C * (Real.log n * Real.log (Real.log (Real.log n)) / (Real.log (Real.log n)) ^ 2) ≤
        (s n : ℝ) := by
    intro C
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hllog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp hlog
    have hlllog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ)))) atTop atTop :=
      Real.tendsto_log_atTop.comp hllog
    have h_o1 := tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).bound
        (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [eventually_ge_atTop (⌈(1 + |C|) ^ 4⌉₊ + 1),
      hlog.eventually_ge_atTop 1, hllog.eventually_ge_atTop 1,
      hlllog.eventually_ge_atTop 0, h_o1] with n hn_large hlog1 hllog1 hlllog0 hlog_n18
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog_le_rpow : Real.log n ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (by linarith only [hlog1] : 0 ≤ Real.log n),
        abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)] using hlog_n18
    have hlllog_le_log : Real.log (Real.log (Real.log n)) ≤ Real.log n := by
      have h1 : Real.log (Real.log (Real.log n)) ≤ Real.log (Real.log n) := by
        linarith only [Real.add_one_le_exp (Real.log (Real.log (Real.log n))),
          Real.exp_log (show 0 < Real.log (Real.log n) by linarith only [hllog1])]
      have h2 : Real.log (Real.log n) ≤ Real.log n := by
        linarith only [Real.add_one_le_exp (Real.log (Real.log n)),
          Real.exp_log (show 0 < Real.log n by linarith only [hlog1])]
      exact h1.trans h2
    have hsq_rpow : (Real.log n) ^ 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        (Real.log n) ^ 2 ≤ ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hlog1]) hlog_le_rpow 2
        _ = (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
          norm_num
    have hterm1 : Real.log n / Real.log (Real.log n) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log n / Real.log (Real.log n) ≤ Real.log n :=
        div_le_self (by linarith only [hlog1]) hllog1
      have h2 : Real.log n ≤ (Real.log n) ^ 2 := by nlinarith only [hlog1]
      exact (h1.trans h2).trans hsq_rpow
    have hterm2 : C * (Real.log n * Real.log (Real.log (Real.log n)) /
        (Real.log (Real.log n)) ^ 2) ≤ |C| * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hnum_nonneg : 0 ≤ Real.log n * Real.log (Real.log (Real.log n)) :=
        mul_nonneg (by linarith only [hlog1]) hlllog0
      have hpsi_nonneg : 0 ≤ Real.log n * Real.log (Real.log (Real.log n)) /
          (Real.log (Real.log n)) ^ 2 := div_nonneg hnum_nonneg (sq_nonneg _)
      have hpsi_le : Real.log n * Real.log (Real.log (Real.log n)) /
          (Real.log (Real.log n)) ^ 2 ≤ (Real.log n) ^ 2 := by
        have hsq1 : 1 ≤ (Real.log (Real.log n)) ^ 2 := by nlinarith only [hllog1]
        calc
          Real.log n * Real.log (Real.log (Real.log n)) / (Real.log (Real.log n)) ^ 2
            ≤ Real.log n * Real.log (Real.log (Real.log n)) :=
              div_le_self hnum_nonneg hsq1
          _ ≤ Real.log n * Real.log n :=
              mul_le_mul_of_nonneg_left hlllog_le_log (by linarith only [hlog1])
          _ = (Real.log n) ^ 2 := (sq _).symm
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) hpsi_nonneg).trans
        (mul_le_mul_of_nonneg_left (hpsi_le.trans hsq_rpow) (abs_nonneg C))
    have hC_n14 : 1 + |C| ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow : (1 + |C|) ^ 4 ≤ (n : ℝ) := by
        have hceil : (1 + |C|) ^ 4 ≤ (⌈(1 + |C|) ^ 4⌉₊ : ℝ) := Nat.le_ceil _
        have hnat : (⌈(1 + |C|) ^ 4⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : _ ≤ n)
        exact hceil.trans hnat
      calc
        1 + |C| = ((1 + |C|) ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast (1 + |C|) 4, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    have hsqrt_lb : (1 + |C|) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt n := by
      rw [Real.sqrt_eq_rpow]
      calc
        (1 + |C|) * (n : ℝ) ^ (1 / 4 : ℝ)
          ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hC_n14 (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
    have hsn_ge_sqrt : Real.sqrt n ≤ (s n : ℝ) := by
      have hα_nonneg : 0 ≤ α n * (n : ℝ) :=
        mul_nonneg (hS_bounds (α n) (hα_mem n)).1 hn_pos.le
      exact (le_add_of_nonneg_left hα_nonneg).trans (Int.le_ceil _)
    linarith only [hterm1, hterm2, hsqrt_lb, hsn_ge_sqrt]
  obtain ⟨ℱ, hne, hpos, heq⟩ :=
    exists_family_eventually_eq_of_forall_log_lower_bound s hs_bigO hs_log_lb
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp heq
  let u : ℕ → ℝ := fun n ↦ (familySat n ℱ : ℝ) / (n : ℝ)
  have hu_approx : ∀ n ≥ max N₀ 1, dist (u n) (α n) ≤ 2 / Real.sqrt n := by
    intro n hn
    have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsqrt_ge1 : 1 ≤ Real.sqrt n :=
      (Real.le_sqrt (by norm_num) hn_pos.le).mpr (by linarith only [hnR1])
    have hsat_eq : (familySat n ℱ : ℝ) = (s n : ℝ) := by exact_mod_cast hN₀ n hnN₀
    have hlb : α n * (n : ℝ) + Real.sqrt n ≤ (s n : ℝ) := Int.le_ceil _
    have hub : (s n : ℝ) ≤ α n * (n : ℝ) + Real.sqrt n + 1 := (Int.ceil_lt_add_one _).le
    have hu_ge : α n ≤ u n := by
      dsimp only [u]
      rw [hsat_eq, le_div_iff₀ hn_pos]
      linarith only [hlb, hsqrt_pos]
    have hu_le : u n - α n ≤ 2 / Real.sqrt n := by
      dsimp only [u]
      rw [hsat_eq, div_sub' hn_pos.ne', div_le_div_iff₀ hn_pos hsqrt_pos]
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith only [hub, hsqrt_ge1, hsq, hsqrt_pos]
    rw [Real.dist_eq, abs_of_nonneg (by linarith only [hu_ge])]
    exact hu_le
  have herr_tendsto : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt n) atTop (𝓝 0) := by
    have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop := by
      have heq_fn : (fun n : ℕ ↦ Real.sqrt n) = fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ) :=
        funext fun n ↦ Real.sqrt_eq_rpow n
      rw [heq_fn]
      exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_atTop
    simpa [div_eq_mul_inv] using hinv.const_mul 2
  refine ⟨ℱ, hne, hpos, Set.Subset.antisymm ?_ ?_⟩
  · intro a ha
    rcases mem_seqAccumulationPoints_iff.mp ha with ⟨φ, hφ, _, ht⟩
    have hdist_u : Tendsto (fun k ↦ dist (u (φ k)) a) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp ht
    have herr_φ : Tendsto (fun k ↦ 2 / Real.sqrt (φ k)) atTop (𝓝 0) :=
      herr_tendsto.comp hφ.tendsto_atTop
    have hdist_α : Tendsto (fun k ↦ dist (α (φ k)) a) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
        (by simpa using herr_φ.add hdist_u)
      filter_upwards [eventually_ge_atTop (max N₀ 1)] with k hk
      have h1 : dist (α (φ k)) (u (φ k)) ≤ 2 / Real.sqrt (φ k) := by
        rw [_root_.dist_comm]
        exact hu_approx (φ k) (hk.trans (hφ.id_le k))
      linarith [dist_triangle (α (φ k)) (u (φ k)) a, h1]
    have hα_tend : Tendsto (fun k ↦ α (φ k)) atTop (𝓝 a) :=
      tendsto_iff_dist_tendsto_zero.mpr hdist_α
    exact hKcomp.isClosed.mem_of_tendsto hα_tend
      (Eventually.of_forall fun k ↦ hS_sub (hα_mem (φ k)))
  · have hS_in_A : S ⊆ seqAccumulationPoints u := by
      intro y hy
      obtain ⟨i, hi⟩ := hg_surj ⟨y, hy⟩
      let φ : ℕ → ℕ := fun k ↦ Nat.pair i (k + 1)
      have hφ_mono : StrictMono φ :=
        fun k₁ k₂ hk ↦ Nat.pair_lt_pair_right i (Nat.add_lt_add_right hk 1)
      have hφ_ge1 : ∀ k : ℕ, 1 ≤ φ k :=
        fun k ↦ (Nat.le_add_left 1 k).trans (Nat.right_le_pair i (k + 1))
      have hα_φ : ∀ k : ℕ, α (φ k) = y := fun k ↦ by
        dsimp only [α, φ]
        rw [Nat.unpair_pair, hi]
      have ht : Tendsto (u ∘ φ) atTop (𝓝 y) := by
        refine tendsto_iff_dist_tendsto_zero.mpr
          (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
            (herr_tendsto.comp hφ_mono.tendsto_atTop))
        filter_upwards [eventually_ge_atTop (max N₀ 1)] with k hk
        dsimp only [Function.comp_apply]
        rw [← hα_φ k]
        exact hu_approx (φ k) (hk.trans (hφ_mono.id_le k))
      exact mem_seqAccumulationPoints_iff.mpr ⟨φ, hφ_mono, hφ_ge1, ht⟩
    rw [← hcl_eq]
    exact (isClosed_seqAccumulationPoints u).closure_subset_iff.mpr hS_in_A

/-- Exact characterization of the subsets `K ⊆ ℝ` arising as the set of accumulation points of
`(familySat n ℱ / n)_{n ≥ 1}` for a nonempty family `ℱ` of nonempty finite simple graphs: `K` is
so realized if and only if `K` is nonempty, compact, and contained in `[0, ∞)`. -/
theorem exists_family_accumulationPoints_eq_iff (K : Set ℝ) :
    (∃ ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k)),
      ℱ.Nonempty ∧ (∀ F ∈ ℱ, F.2 ≠ ⊥) ∧
        seqAccumulationPoints (fun n : ℕ ↦ (familySat n ℱ : ℝ) / (n : ℝ)) = K) ↔
      K.Nonempty ∧ IsCompact K ∧ K ⊆ Set.Ici 0 := by
  refine ⟨?_, fun ⟨hne, hcomp, hsub⟩ ↦
    exists_family_accumulationPoints_eq hne hcomp fun x hx ↦ hsub hx⟩
  rintro ⟨ℱ, hne, hpos, rfl⟩
  exact familySat_accumulationPoints_nonempty_compact_nonneg ℱ hne hpos

private lemma exists_tendsto_iff_existsUnique_accumulationPoint {u : ℕ → ℝ} {B : ℝ}
    (hu : ∀ᶠ n : ℕ in atTop, u n ∈ Set.Icc 0 B) :
    (∃ L : ℝ, Tendsto u atTop (𝓝 L)) ↔ ∃! x : ℝ, x ∈ seqAccumulationPoints u := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L, mem_seqAccumulationPoints_iff_subseq.mpr ⟨id, strictMono_id, hL⟩, fun y hy ↦ ?_⟩
    rcases mem_seqAccumulationPoints_iff_subseq.mp hy with ⟨ψ, hψ, hyt⟩
    exact tendsto_nhds_unique hyt (hL.comp hψ.tendsto_atTop)
  · rintro ⟨L, _, hL_uniq⟩
    refine ⟨L, ?_⟩
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hu
    let step : ℕ → ℕ := fun M ↦ Classical.choose (hbad M)
    have hstep : ∀ M : ℕ, M ≤ step M ∧ ε ≤ dist (u (step M)) L :=
      fun M ↦ Classical.choose_spec (hbad M)
    let ψ : ℕ → ℕ := fun k ↦ Nat.recOn k (step N₀) (fun _ prev ↦ step (prev + 1))
    have hψ_lt : ∀ k : ℕ, ψ k < ψ (k + 1) := fun k ↦
      Nat.lt_of_succ_le (hstep (ψ k + 1)).1
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ hψ_lt
    have hψ_spec : ∀ k : ℕ, N₀ ≤ ψ k ∧ ε ≤ dist (u (ψ k)) L := by
      intro k
      induction k with
      | zero => exact hstep N₀
      | succ k ih =>
        exact ⟨ih.1.trans (Nat.le_of_lt (hψ_lt k)), (hstep (ψ k + 1)).2⟩
    obtain ⟨x', _, θ, hθ, hconv⟩ :=
      isCompact_Icc.tendsto_subseq (x := u ∘ ψ) fun k ↦ hN₀ (ψ k) (hψ_spec k).1
    have hx'_mem : x' ∈ seqAccumulationPoints u :=
      mem_seqAccumulationPoints_iff_subseq.mpr ⟨ψ ∘ θ, hψ_mono.comp hθ, hconv⟩
    have hx'_eq : x' = L := hL_uniq x' hx'_mem
    rw [hx'_eq] at hconv
    have hdist_zero : Tendsto (fun k ↦ dist (u (ψ (θ k))) L) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hconv
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hdist_zero ε hε
    have hlt := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hlt
    linarith only [hlt, (hψ_spec (θ K)).2]

/-- Tuza's saturation conjecture is equivalent to the sequence `(graphSat n F / n)_{n ≥ 1}` having
a unique accumulation point for every finite simple graph `F` with at least one edge. -/
theorem tuzaSaturationConjecture_iff_existsUnique_accumulationPoint :
    SimpleGraph.TuzaSaturationConjecture ↔
      ∀ (m : ℕ) (F : SimpleGraph (Fin m)), F ≠ ⊥ →
        ∃! x : ℝ, x ∈ seqAccumulationPoints (fun n : ℕ ↦ (graphSat n F : ℝ) / (n : ℝ)) := by
  rw [SimpleGraph.tuzaSaturationConjecture_iff]
  refine forall_congr' fun m ↦ forall_congr' fun F ↦ imp_congr_right fun hF ↦ ?_
  let ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k)) := {⟨m, F⟩}
  have hne : ℱ.Nonempty := ⟨⟨m, F⟩, rfl⟩
  have hpos : ∀ G ∈ ℱ, G.2 ≠ ⊥ := by
    rintro G rfl
    exact hF
  obtain ⟨C, hC⟩ := exists_familySat_le_mul ℱ hne hpos
  have hev : ∀ᶠ n : ℕ in atTop,
      (graphSat n F : ℝ) / (n : ℝ) ∈ Set.Icc 0 (C : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    refine ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, (div_le_iff₀ hn_pos).mpr ?_⟩
    rw [← familySat_singleton_eq_graphSat]
    exact_mod_cast hC n
  exact exists_tendsto_iff_existsUnique_accumulationPoint hev

end AccumulationPoints

end Papers.arxiv_2401_10847
