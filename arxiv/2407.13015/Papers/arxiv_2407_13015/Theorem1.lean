module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno De Paula Miranda, Jean Lelis, "On the
   Exceptional Sets of $p$-adic Transcendental Analytic Functions", arXiv:2407.13015v1,
   https://arxiv.org/abs/2407.13015v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13015.Defs

import Papers.arxiv_2407_13015.RationalCoeff
import Papers.arxiv_2407_13015.Theorem1Block
import Papers.arxiv_2407_13015.Theorem1Entire
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Content

/-!
# Theorem 1 of `arxiv-2407.13015`: Exceptional Sets for Rational and Integer Power Series

Formalization of Theorem 1 (`\label{theo1}`) of De Paula Miranda and Lelis, *On the Exceptional
Sets of $p$-adic Transcendental Analytic Functions* (`arXiv:2407.13015`), constructing
uncountably many $p$-adic transcendental analytic functions $f \in \mathbb{Q}_\rho[[z]]$
(and in $\mathbb{Z}_\rho[[z]]$ when $\rho \ge 1$) with prescribed exceptional set $S$.

## Main declarations

* `Papers.«arxiv-2407.13015».theo1`: uncountably many transcendental analytic power series
  $f \in \mathbb{Q}_\rho[[z]]$ (and $\mathbb{Z}_\rho[[z]]$ when $1 \le \rho$) satisfying
  $S_f = S$, for any $S \subseteq \overline{\mathbb{Q}} \cap B(0, \rho)$ containing $0$ and
  closed under $\mathbb{Q}$-conjugation inside $B(0, \rho)$.
* `Papers.«arxiv-2407.13015».theo1_of_full_conjClosed`: corollary under unrestricted
  $\mathbb{Q}$-conjugation closure of $S$ in $\mathbb{C}_p$.

## Source correspondence

* `main.tex:222-224` (`\label{theo1}`): `theo1`, `theo1_of_full_conjClosed`.
* `main.tex:423-458`: construction of the rational/integer auxiliary series $g$ of exact radius
  $\rho$ algebraic on $\overline{\mathbb{Q}} \cap B(0, \rho)$, combination $f = g + h$, and
  uncountability via `corollary1_countable_algebraic`.
-/

public section

open scoped Topology ENNReal NNReal
open Finset Polynomial PowerSeries Filter

namespace Papers.arxiv_2407_13015

section Theorem1

variable {p : ℕ} [Fact p.Prime]

private noncomputable def auxExpSeq (p : ℕ) (r₀ : ℝ≥0) (m : ℕ) : ℤ :=
  Int.floor ((m : ℝ) * Real.log (r₀ : ℝ) / Real.log (p : ℝ)) + 1

private lemma auxExpSeq_nonneg_of_one_le {r₀ : ℝ≥0} (hr₀ : 1 ≤ r₀) (m : ℕ) :
    1 ≤ auxExpSeq p r₀ m := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
  have hlogr₀ : 0 ≤ Real.log (r₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hr₀)
  have hdiv : 0 ≤ (m : ℝ) * Real.log (r₀ : ℝ) / Real.log (p : ℝ) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg m) hlogr₀) hlogp_pos.le
  have hfl : 0 ≤ Int.floor ((m : ℝ) * Real.log (r₀ : ℝ) / Real.log (p : ℝ)) :=
    Int.floor_nonneg.mpr hdiv
  dsimp only [auxExpSeq]
  omega

private noncomputable def blockNzIdx (P : ℕ → ℤ[X]) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (NSeq P n)).filter fun i ↦ (QSeq P n).coeff i ≠ 0

private lemma blockNzIdx_nonempty {P : ℕ → ℤ[X]} (hP : ∀ k, (P k).IsPrimitive)
    (hdeg : ∀ k, 1 ≤ (P k).natDegree) (n : ℕ) : (blockNzIdx P n).Nonempty := by
  refine ⟨NSeq P n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, ?_⟩⟩
  · exact ⟨(Nat.succ_pos n).trans_le (succ_le_NSeq (fun k ↦ (hP k).ne_zero) hdeg n), le_rfl⟩
  · rw [NSeq_def]
    exact Polynomial.leadingCoeff_ne_zero.mpr (QSeq_ne_zero hP n)

private noncomputable def psiSeq (p : ℕ) (r₀ : ℝ≥0) (P : ℕ → ℤ[X])
    (hP : ∀ k, (P k).IsPrimitive) (hdeg : ∀ k, 1 ≤ (P k).natDegree) (n : ℕ) : ℤ :=
  (blockNzIdx P n).sup' (blockNzIdx_nonempty hP hdeg n) fun i ↦
    auxExpSeq p r₀ (ωSeq P n + i) - (padicValInt p ((QSeq P n).coeff i) : ℤ)

private lemma psiSeq_nonneg_of_one_le {r₀ : ℝ≥0} (hr₀ : 1 ≤ r₀) {P : ℕ → ℤ[X]}
    (hP0 : P 0 = Polynomial.X) (hP : ∀ k, (P k).IsPrimitive)
    (hdeg : ∀ k, 1 ≤ (P k).natDegree) (n : ℕ) :
    0 ≤ psiSeq p r₀ P hP hdeg n := by
  have hex : ∃ i : ℕ, ¬ ((p : ℤ) ∣ (QSeq P n).coeff i) := by
    by_contra hall
    push Not at hall
    have hdvd : Polynomial.C (p : ℤ) ∣ QSeq P n :=
      (Polynomial.C_dvd_iff_dvd_coeff (p : ℤ) (QSeq P n)).mpr hall
    have hunit : IsUnit (p : ℤ) := QSeq_isPrimitive hP n (p : ℤ) hdvd
    have hp1 := Int.isUnit_iff.mp hunit
    have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
    omega
  obtain ⟨i₀, hi₀_ndvd⟩ := hex
  have hi₀_ne : (QSeq P n).coeff i₀ ≠ 0 := fun h0 ↦ hi₀_ndvd (h0 ▸ dvd_zero _)
  have hi₀_pos : 1 ≤ i₀ := by
    rcases Nat.eq_zero_or_pos i₀ with rfl | hpos
    · exact absurd (QSeq_coeff_zero hP0 n) hi₀_ne
    · exact hpos
  have hi₀_le : i₀ ≤ NSeq P n := by
    rw [NSeq_def]
    exact Polynomial.le_natDegree_of_ne_zero hi₀_ne
  have hi₀_mem : i₀ ∈ blockNzIdx P n :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi₀_pos, hi₀_le⟩, hi₀_ne⟩
  have hval0 : padicValInt p ((QSeq P n).coeff i₀) = 0 := by
    have hdvd1 : ¬ ((p : ℤ) ^ 1 ∣ (QSeq P n).coeff i₀) := by
      simpa using hi₀_ndvd
    have hnot := not_or.mp ((padicValInt_dvd_iff 1 ((QSeq P n).coeff i₀)).not.mp hdvd1)
    have hlt : padicValInt p ((QSeq P n).coeff i₀) < 1 := Nat.lt_of_not_le hnot.2
    omega
  have ha1 : 1 ≤ auxExpSeq p r₀ (ωSeq P n + i₀) := auxExpSeq_nonneg_of_one_le hr₀ _
  have hle_sup := Finset.le_sup' (f := fun i ↦
    auxExpSeq p r₀ (ωSeq P n + i) - (padicValInt p ((QSeq P n).coeff i) : ℤ)) hi₀_mem
  change auxExpSeq p r₀ (ωSeq P n + i₀) - (padicValInt p ((QSeq P n).coeff i₀) : ℤ) ≤
    psiSeq p r₀ P hP hdeg n at hle_sup
  rw [hval0, Int.ofNat_zero, sub_zero] at hle_sup
  omega

private noncomputable def auxSeries (r₀ : ℝ≥0) (P : ℕ → ℤ[X])
    (hP : ∀ k, (P k).IsPrimitive) (hdeg : ∀ k, 1 ≤ (P k).natDegree) : PowerSeries ℂ_[p] :=
  blockSeries P (psiSeq p r₀ P hP hdeg)

private lemma norm_auxSeries_coeff_in_block (r₀ : ℝ≥0) {P : ℕ → ℤ[X]}
    (hP : ∀ k, (P k).IsPrimitive) (hdeg : ∀ k, 1 ≤ (P k).natDegree) {n i : ℕ}
    (hi1 : 1 ≤ i) (hiN : i ≤ NSeq P n) (hcoeff : (QSeq P n).coeff i ≠ 0) :
    ‖(auxSeries (p := p) r₀ P hP hdeg).coeff (ωSeq P n + i)‖ =
      (p : ℝ) ^ (-(psiSeq p r₀ P hP hdeg n + (padicValInt p ((QSeq P n).coeff i) : ℤ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [auxSeries, blockSeries_coeff_in_block (fun k ↦ (hP k).ne_zero) hdeg _ hi1 hiN,
    norm_mul, norm_zpow, PadicComplex.norm_p, inv_zpow, ← zpow_neg,
    norm_intCast_eq_zpow_neg_padicValInt hcoeff, ← zpow_add₀ hp_pos.ne']
  congr 1
  ring

private lemma auxSeries_radius_eq {ρ : ℝ≥0∞} (hρ : 0 < ρ) (htop : ρ ≠ ⊤)
    {P : ℕ → ℤ[X]} (hP0 : P 0 = Polynomial.X) (hP : ∀ k, (P k).IsPrimitive)
    (hdeg : ∀ k, 1 ≤ (P k).natDegree) :
    (auxSeries (p := p) ρ.toNNReal P hP hdeg).radius = ρ := by
  let r₀ : ℝ≥0 := ρ.toNNReal
  have hr₀_eq : (r₀ : ℝ≥0∞) = ρ := ENNReal.coe_toNNReal htop
  have hr₀_pos_nn : 0 < r₀ := ENNReal.toNNReal_pos hρ.ne' htop
  have hr₀_pos : (0 : ℝ) < r₀ := hr₀_pos_nn
  have hp_gt : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt
  let g := auxSeries (p := p) r₀ P hP hdeg
  have hnorm_a (m : ℕ) :
      (p : ℝ) ^ (-auxExpSeq p r₀ m) * (r₀ : ℝ) ^ m ≤ 1 := by
    have hlt_a : (m : ℝ) * Real.log (r₀ : ℝ) / Real.log (p : ℝ) < (auxExpSeq p r₀ m : ℝ) := by
      dsimp only [auxExpSeq]
      push_cast
      exact Int.lt_floor_add_one _
    have hlt_mul : (m : ℝ) * Real.log (r₀ : ℝ) < (auxExpSeq p r₀ m : ℝ) * Real.log (p : ℝ) :=
      (div_lt_iff₀ hlogp_pos).mp hlt_a
    have hprod_pos : 0 < (p : ℝ) ^ (-auxExpSeq p r₀ m) * (r₀ : ℝ) ^ m :=
      mul_pos (zpow_pos hp_pos _) (pow_pos hr₀_pos _)
    have hlog_eq : Real.log ((p : ℝ) ^ (-auxExpSeq p r₀ m) * (r₀ : ℝ) ^ m) =
        -(auxExpSeq p r₀ m : ℝ) * Real.log (p : ℝ) + (m : ℝ) * Real.log (r₀ : ℝ) := by
      rw [Real.log_mul (zpow_pos hp_pos _).ne' (pow_pos hr₀_pos _).ne',
        Real.log_zpow, Real.log_pow]
      push_cast
      ring
    have hlog_neg : Real.log ((p : ℝ) ^ (-auxExpSeq p r₀ m) * (r₀ : ℝ) ^ m) < 0 := by
      rw [hlog_eq]
      linarith
    exact (Real.exp_zero ▸ (Real.log_lt_iff_lt_exp hprod_pos).mp hlog_neg).le
  have hle_rad : ρ ≤ g.radius := by
    rw [← hr₀_eq]
    refine PowerSeries.le_radius_of_bound 1 fun j ↦ ?_
    by_cases hj0 : j = 0
    · subst hj0
      simp [g, auxSeries]
    · by_cases hex : ∃ n, ωSeq P n + 1 ≤ j ∧ j ≤ ωSeq P n + NSeq P n
      · obtain ⟨n, hn1, hn2⟩ := hex
        let i := j - ωSeq P n
        have hi1 : 1 ≤ i := by omega
        have hiN : i ≤ NSeq P n := by omega
        have hj_eq : ωSeq P n + i = j := by omega
        by_cases hcoeff : (QSeq P n).coeff i = 0
        · rw [← hj_eq]
          dsimp only [g]
          rw [auxSeries, blockSeries_coeff_in_block (fun k ↦ (hP k).ne_zero) hdeg _ hi1 hiN,
            hcoeff, Int.cast_zero, mul_zero, norm_zero, zero_mul]
          exact zero_le_one
        · have hi_mem : i ∈ blockNzIdx P n :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hiN⟩, hcoeff⟩
          have hle_sup := Finset.le_sup' (f := fun t ↦
            auxExpSeq p r₀ (ωSeq P n + t) - (padicValInt p ((QSeq P n).coeff t) : ℤ)) hi_mem
          change auxExpSeq p r₀ (ωSeq P n + i) - (padicValInt p ((QSeq P n).coeff i) : ℤ) ≤
            psiSeq p r₀ P hP hdeg n at hle_sup
          have hexp_le : -(psiSeq p r₀ P hP hdeg n +
              (padicValInt p ((QSeq P n).coeff i) : ℤ)) ≤ -auxExpSeq p r₀ j := by
            rw [← hj_eq]
            omega
          have hnorm_j : ‖g.coeff j‖ ≤ (p : ℝ) ^ (-auxExpSeq p r₀ j) := by
            rw [← hj_eq]
            dsimp only [g]
            rw [norm_auxSeries_coeff_in_block r₀ hP hdeg hi1 hiN hcoeff, hj_eq]
            exact zpow_le_zpow_right₀ hp_gt.le hexp_le
          calc ‖g.coeff j‖ * (r₀ : ℝ) ^ j
              ≤ (p : ℝ) ^ (-auxExpSeq p r₀ j) * (r₀ : ℝ) ^ j :=
                mul_le_mul_of_nonneg_right hnorm_j (pow_nonneg hr₀_pos.le j)
            _ ≤ 1 := hnorm_a j
      · have hout : ∀ n, ¬ (ωSeq P n + 1 ≤ j ∧ j ≤ ωSeq P n + NSeq P n) := fun n hn ↦ hex ⟨n, hn⟩
        dsimp only [g]
        rw [auxSeries, blockSeries_coeff_outside P _ hj0 hout, norm_zero, zero_mul]
        exact zero_le_one
  have hrad_le : g.radius ≤ ρ := by
    by_contra hcon
    have hlt_rad : ρ < g.radius := lt_of_not_ge hcon
    rw [← hr₀_eq] at hlt_rad
    obtain ⟨r₁, hr₀₁, hr₁_rad⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt_rad
    have hr₀₁_coe : (r₀ : ℝ) ≤ (r₁ : ℝ) := by
      exact_mod_cast (ENNReal.coe_lt_coe.mp hr₀₁).le
    have henorm₁ : ‖(r₁ : ℝ)‖ₑ < g.radius := by
      simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg r₁.coe_nonneg] using hr₁_rad
    have hres : g.IsRestricted (r₁ : ℝ) := PowerSeries.isRestricted_of_lt_radius henorm₁
    have htend : Tendsto (fun m ↦ ‖g.coeff m‖ * (r₁ : ℝ) ^ m) atTop (𝓝 0) :=
      (PowerSeries.isRestricted_iff' (r₁ : ℝ) g).mp hres
    have hmax (n : ℕ) : ∃ i ∈ blockNzIdx P n,
        psiSeq p r₀ P hP hdeg n =
          auxExpSeq p r₀ (ωSeq P n + i) - (padicValInt p ((QSeq P n).coeff i) : ℤ) :=
      Finset.exists_mem_eq_sup' (blockNzIdx_nonempty hP hdeg n) _
    let idx : ℕ → ℕ := fun n ↦ Classical.choose (hmax n)
    have hidx_mem (n : ℕ) : idx n ∈ blockNzIdx P n := (Classical.choose_spec (hmax n)).1
    have hidx_eq (n : ℕ) : psiSeq p r₀ P hP hdeg n =
        auxExpSeq p r₀ (ωSeq P n + idx n) - (padicValInt p ((QSeq P n).coeff (idx n)) : ℤ) :=
      (Classical.choose_spec (hmax n)).2
    let seq : ℕ → ℕ := fun n ↦ ωSeq P n + idx n
    have hseq_tend : Tendsto seq atTop atTop := by
      refine tendsto_atTop_mono (fun n : ℕ ↦ ?_) tendsto_id
      have := succ_le_ωSeq hP0 (fun k ↦ (hP k).ne_zero) hdeg n
      change n ≤ ωSeq P n + idx n
      omega
    have htend_sub : Tendsto (fun n ↦ ‖g.coeff (seq n)‖ * (r₁ : ℝ) ^ seq n) atTop (𝓝 0) :=
      htend.comp hseq_tend
    have hlower (n : ℕ) : (p : ℝ)⁻¹ ≤ ‖g.coeff (seq n)‖ * (r₁ : ℝ) ^ seq n := by
      have hm := hidx_mem n
      rw [blockNzIdx, Finset.mem_filter, Finset.mem_Icc] at hm
      have hi1 : 1 ≤ idx n := hm.1.1
      have hiN : idx n ≤ NSeq P n := hm.1.2
      have hcoeff : (QSeq P n).coeff (idx n) ≠ 0 := hm.2
      have hexp_eq : -(psiSeq p r₀ P hP hdeg n +
          (padicValInt p ((QSeq P n).coeff (idx n)) : ℤ)) = -auxExpSeq p r₀ (seq n) := by
        rw [hidx_eq n]
        dsimp only [seq]
        ring
      have hnorm_seq : ‖g.coeff (seq n)‖ = (p : ℝ) ^ (-auxExpSeq p r₀ (seq n)) := by
        dsimp only [g, seq]
        rw [norm_auxSeries_coeff_in_block r₀ hP hdeg hi1 hiN hcoeff, hexp_eq]
      have hfl : (auxExpSeq p r₀ (seq n) : ℝ) - 1 ≤
          (seq n : ℝ) * Real.log (r₀ : ℝ) / Real.log (p : ℝ) := by
        dsimp only [auxExpSeq]
        push_cast
        simpa [sub_eq_add_neg] using Int.floor_le
          ((seq n : ℝ) * Real.log (r₀ : ℝ) / Real.log (p : ℝ))
      have hmul_le : (auxExpSeq p r₀ (seq n) : ℝ) * Real.log (p : ℝ) - Real.log (p : ℝ) ≤
          (seq n : ℝ) * Real.log (r₀ : ℝ) := by
        have := (le_div_iff₀ hlogp_pos).mp hfl
        linarith
      have hprod_pos : 0 < (p : ℝ) ^ (-auxExpSeq p r₀ (seq n)) * (r₀ : ℝ) ^ seq n :=
        mul_pos (zpow_pos hp_pos _) (pow_pos hr₀_pos _)
      have hlog_eq : Real.log ((p : ℝ) ^ (-auxExpSeq p r₀ (seq n)) * (r₀ : ℝ) ^ seq n) =
          -(auxExpSeq p r₀ (seq n) : ℝ) * Real.log (p : ℝ) +
            (seq n : ℝ) * Real.log (r₀ : ℝ) := by
        rw [Real.log_mul (zpow_pos hp_pos _).ne' (pow_pos hr₀_pos _).ne',
          Real.log_zpow, Real.log_pow]
        push_cast
        ring
      have hlog_ge :
          Real.log ((p : ℝ)⁻¹) ≤ Real.log (‖g.coeff (seq n)‖ * (r₀ : ℝ) ^ seq n) := by
        rw [Real.log_inv, hnorm_seq, hlog_eq]
        linarith
      have hbase : (p : ℝ)⁻¹ ≤ ‖g.coeff (seq n)‖ * (r₀ : ℝ) ^ seq n := by
        rw [hnorm_seq] at hlog_ge ⊢
        exact (Real.log_le_log_iff (inv_pos.mpr hp_pos) hprod_pos).mp hlog_ge
      calc (p : ℝ)⁻¹ ≤ ‖g.coeff (seq n)‖ * (r₀ : ℝ) ^ seq n := hbase
        _ ≤ ‖g.coeff (seq n)‖ * (r₁ : ℝ) ^ seq n := by gcongr
    have hzero_ge : (p : ℝ)⁻¹ ≤ 0 := ge_of_tendsto htend_sub (Eventually.of_forall hlower)
    linarith [inv_pos.mpr hp_pos]
  exact le_antisymm hrad_le hle_rad

private lemma exists_baseSeries_exceptionalSet {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    ∃ g : PowerSeries ℂ_[p],
      g.radius = ρ ∧
      (∀ j, g.coeff j ∈ ratSet p) ∧
      ((1 : ℝ≥0∞) ≤ ρ → ∀ j, g.coeff j ∈ intSet p) ∧
      (∀ α : ℂ_[p], IsAlgebraic ℚ α → ‖α‖ₑ < ρ → IsAlgebraic ℚ (g.evalAt α)) := by
  by_cases htop : ρ = ⊤
  · subst htop
    refine ⟨0, PowerSeries.radius_zero, ?_, ?_, ?_⟩
    · intro j
      exact mem_ratSet.mpr ⟨0, by simp⟩
    · intro _ j
      exact mem_intSet.mpr ⟨0, by simp⟩
    · intro α _ _
      have hev : (0 : PowerSeries ℂ_[p]).evalAt α = 0 := by
        simp
      rw [hev]
      exact isAlgebraic_zero
  · let S_full : Set ℂ_[p] := {α : ℂ_[p] | IsAlgebraic ℚ α ∧ ‖α‖ₑ < ρ}
    have hS0 : (0 : ℂ_[p]) ∈ S_full := ⟨isAlgebraic_zero, by simpa using hρ⟩
    have hS_alg : ∀ α ∈ S_full, IsAlgebraic ℚ α := fun _ hα ↦ hα.1
    let P := polySeq S_full hS0 hS_alg
    have hP0 := polySeq_zero S_full hS0 hS_alg
    have hP_prim := polySeq_isPrimitive S_full hS0 hS_alg
    have hP_deg := one_le_natDegree_polySeq S_full hS0 hS_alg
    let r₀ : ℝ≥0 := ρ.toNNReal
    have hr₀_eq : (r₀ : ℝ≥0∞) = ρ := ENNReal.coe_toNNReal htop
    let g := auxSeries (p := p) r₀ P hP_prim hP_deg
    have hg_rad : g.radius = ρ := auxSeries_radius_eq hρ htop hP0 hP_prim hP_deg
    refine ⟨g, hg_rad, ?_, ?_, ?_⟩
    · intro j
      exact blockSeries_coeff_ratSet P _ j
    · intro hρ1 j
      have hr1 : (1 : ℝ≥0) ≤ r₀ := by
        rw [← hr₀_eq, ENNReal.one_le_coe_iff] at hρ1
        exact hρ1
      exact blockSeries_coeff_intSet P
        (fun n ↦ psiSeq_nonneg_of_one_le hr1 hP0 hP_prim hP_deg n) j
    · intro α hα_alg hα_ball
      have hα_mem : α ∈ S_full := ⟨hα_alg, hα_ball⟩
      have hα_rad : ‖α‖ₑ < g.radius := hg_rad.symm ▸ hα_ball
      exact evalAt_blockSeries_isAlgebraic_of_mem hS0 hS_alg _ hα_mem hα_rad

private lemma uncountable_of_inj_family {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    {S : Set ℂ_[p]} {A : Set ℂ_[p]} (hA : A ⊆ {x : ℂ_[p] | IsAlgebraic ℚ x})
    (F : (ℕ → Bool) → PowerSeries ℂ_[p]) (hF_inj : Function.Injective F)
    (hF_coeff : ∀ b j, (F b).coeff j ∈ A) (hF_rad : ∀ b, (F b).radius = ρ)
    (hF_exc : ∀ b, exceptionalSet (F b) = S) :
    ¬Countable {f : PowerSeries ℂ_[p] |
      isTranscendentalAnalytic f ∧
      (∀ n, f.coeff n ∈ A) ∧
      f.radius = ρ ∧
      exceptionalSet f = S} := by
  let T_tr : Set (PowerSeries ℂ_[p]) := {f : PowerSeries ℂ_[p] |
    isTranscendentalAnalytic f ∧ (∀ n, f.coeff n ∈ A) ∧ f.radius = ρ ∧ exceptionalSet f = S}
  let T_alg : Set (PowerSeries ℂ_[p]) := {f : PowerSeries ℂ_[p] |
    (∀ n, f.coeff n ∈ algSubfield p) ∧ f.radius = ρ ∧ ¬isTranscendentalAnalytic f}
  have halg_cnt : T_alg.Countable :=
    corollary1_countable_algebraic (algSubfield p) (countable_algSubfield p) hρ
  intro htr_cnt
  have htr_set : T_tr.Countable := Set.countable_coe_iff.mpr htr_cnt
  have hunion : (T_tr ∪ T_alg).Countable := htr_set.union halg_cnt
  have hsub : Set.range F ⊆ T_tr ∪ T_alg := by
    rintro _ ⟨b, rfl⟩
    by_cases htr : isTranscendentalAnalytic (F b)
    · exact Or.inl ⟨htr, hF_coeff b, hF_rad b, hF_exc b⟩
    · exact Or.inr ⟨fun n ↦ mem_algSubfield.mpr (hA (hF_coeff b n)), hF_rad b, htr⟩
  have hrange_cnt : (Set.range F).Countable := hunion.mono hsub
  have : Countable (Set.range F) := hrange_cnt.to_subtype
  have hcnt_dom : Countable (ℕ → Bool) :=
    Countable.of_equiv (Set.range F) (Equiv.ofInjective F hF_inj).symm
  exact not_countable_nat_bool hcnt_dom

/-- Theorem 1 (`\label{theo1}`): for any `ρ ∈ (0, ∞]` and any `S ⊆ ℚ̄ ∩ B(0, ρ)` containing `0`
and closed under `ℚ`-conjugation inside `B(0, ρ)`, there exist uncountably many `p`-adic
transcendental analytic functions `f ∈ ℚ_ρ[[z]]` with `exceptionalSet f = S`; moreover, if
`1 ≤ ρ`, there exist uncountably many such functions in `ℤ_ρ[[z]]`. -/
theorem theo1 {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    {S : Set ℂ_[p]} (hS : S ⊆ {α : ℂ_[p] | IsAlgebraic ℚ α ∧ ‖α‖ₑ < ρ})
    (h0 : (0 : ℂ_[p]) ∈ S) (hconj : isConjClosedInBall p ρ S) :
    ¬Countable {f : PowerSeries ℂ_[p] |
      isTranscendentalAnalytic f ∧
      (∀ n, f.coeff n ∈ ratSet p) ∧
      f.radius = ρ ∧
      exceptionalSet f = S} ∧
    ((1 : ℝ≥0∞) ≤ ρ →
      ¬Countable {f : PowerSeries ℂ_[p] |
        isTranscendentalAnalytic f ∧
        (∀ n, f.coeff n ∈ intSet p) ∧
        f.radius = ρ ∧
        exceptionalSet f = S}) := by
  have hS_alg : ∀ α ∈ S, IsAlgebraic ℚ α := fun α hα ↦ (hS hα).1
  obtain ⟨h, hh_inj, hh_ent, _, hh_int, hh_alg, hh_trans⟩ :=
    exists_uncountable_entire_exceptionalSet (p := p) h0 hS_alg hconj
  obtain ⟨g, hg_rad, hg_rat, hg_int, hg_alg⟩ := exists_baseSeries_exceptionalSet (p := p) hρ
  let F : (ℕ → Bool) → PowerSeries ℂ_[p] := fun b ↦ g + h b
  have hF_inj : Function.Injective F := fun b₁ b₂ hb ↦
    hh_inj (add_left_cancel hb)
  have hF_rad : ∀ b, (F b).radius = ρ := fun b ↦ by
    dsimp only [F]
    rw [radius_add_of_isEntire (hh_ent b), hg_rad]
  have hF_rat : ∀ b j, (F b).coeff j ∈ ratSet p := fun b j ↦ by
    obtain ⟨q₁, hq₁⟩ := mem_ratSet.mp (hg_rat j)
    obtain ⟨q₂, hq₂⟩ := mem_ratSet.mp (intSet_subset_ratSet p (hh_int b j))
    refine mem_ratSet.mpr ⟨q₁ + q₂, ?_⟩
    simp [F, hq₁, hq₂]
  have hF_int : (1 : ℝ≥0∞) ≤ ρ → ∀ b j, (F b).coeff j ∈ intSet p := fun hρ1 b j ↦ by
    obtain ⟨m₁, hm₁⟩ := mem_intSet.mp (hg_int hρ1 j)
    obtain ⟨m₂, hm₂⟩ := mem_intSet.mp (hh_int b j)
    refine mem_intSet.mpr ⟨m₁ + m₂, ?_⟩
    simp [F, hm₁, hm₂]
  have hF_exc : ∀ b, exceptionalSet (F b) = S := fun b ↦ by
    ext α
    rw [mem_exceptionalSet, hF_rad b]
    constructor
    · rintro ⟨hα_ball, hα_alg, hFα_alg⟩
      by_contra hα_notS
      have hres_g : g.IsRestricted ‖α‖ :=
        isRestricted_of_enorm_lt_radius (hg_rad.symm ▸ hα_ball)
      have hres_h : (h b).IsRestricted ‖α‖ := (hh_ent b).isRestricted ‖α‖
      have heval_eq : (F b).evalAt α = g.evalAt α + (h b).evalAt α :=
        hres_g.evalAt_add hres_h le_rfl
      have hsub_alg : IsAlgebraic ℚ ((h b).evalAt α) := by
        have hh_eq : (h b).evalAt α = (F b).evalAt α - g.evalAt α := by
          rw [heval_eq]
          ring
        rw [hh_eq, ← mem_algSubfield (p := p)]
        exact (algSubfield p).sub_mem (mem_algSubfield.mpr hFα_alg)
          (mem_algSubfield.mpr (hg_alg α hα_alg hα_ball))
      exact hh_trans b α ⟨⟨hα_alg, hα_ball⟩, hα_notS⟩ hsub_alg
    · intro hαS
      have hα_full := hS hαS
      have hres_g : g.IsRestricted ‖α‖ :=
        isRestricted_of_enorm_lt_radius (hg_rad.symm ▸ hα_full.2)
      have hres_h : (h b).IsRestricted ‖α‖ := (hh_ent b).isRestricted ‖α‖
      have heval_eq : (F b).evalAt α = g.evalAt α + (h b).evalAt α :=
        hres_g.evalAt_add hres_h le_rfl
      refine ⟨hα_full.2, hα_full.1, ?_⟩
      rw [heval_eq, ← mem_algSubfield (p := p)]
      exact (algSubfield p).add_mem
        (mem_algSubfield.mpr (hg_alg α hα_full.1 hα_full.2))
        (mem_algSubfield.mpr (hh_alg b α hαS))
  refine ⟨?_, ?_⟩
  · exact uncountable_of_inj_family hρ (ratSet_subset_isAlgebraic p) F hF_inj hF_rat hF_rad hF_exc
  · intro hρ1
    exact uncountable_of_inj_family hρ
      ((intSet_subset_ratSet p).trans (ratSet_subset_isAlgebraic p))
      F hF_inj (hF_int hρ1) hF_rad hF_exc

/-- Variant of Theorem 1 assuming unrestricted closure of `S` under `ℚ`-conjugation in `ℂ_[p]`. -/
theorem theo1_of_full_conjClosed {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    {S : Set ℂ_[p]} (hS : S ⊆ {α : ℂ_[p] | IsAlgebraic ℚ α ∧ ‖α‖ₑ < ρ})
    (h0 : (0 : ℂ_[p]) ∈ S)
    (hconj : ∀ α ∈ S, ∀ β : ℂ_[p], IsAlgebraic ℚ β → minpoly ℚ β = minpoly ℚ α → β ∈ S) :
    ¬Countable {f : PowerSeries ℂ_[p] |
      isTranscendentalAnalytic f ∧
      (∀ n, f.coeff n ∈ ratSet p) ∧
      f.radius = ρ ∧
      exceptionalSet f = S} ∧
    ((1 : ℝ≥0∞) ≤ ρ →
      ¬Countable {f : PowerSeries ℂ_[p] |
        isTranscendentalAnalytic f ∧
        (∀ n, f.coeff n ∈ intSet p) ∧
        f.radius = ρ ∧
        exceptionalSet f = S}) :=
  theo1 hρ hS h0
    ((isConjClosedInBall_def p ρ S).mpr fun α hα β hβ _ hmin ↦ hconj α hα β hβ hmin)

end Theorem1

end Papers.arxiv_2407_13015
