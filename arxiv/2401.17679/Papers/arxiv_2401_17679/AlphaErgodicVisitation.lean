module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Bakhtawar, C. Carminati, S. Marmi,
   "Global and local minima of $\alpha$-Brjuno functions", arXiv:2401.17679 (v2),
   https://arxiv.org/abs/2401.17679, DOI: https://doi.org/10.1007/s00605-025-02074-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17679.Defs
public import Papers.arxiv_2401_17679.ContinuedFractionBridge
public import Papers.arxiv_2401_17679.AlphaTailRepresentation
public import Papers.arxiv_2401_17679.MatchingFunction
public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Almost-Everywhere Visitation, Brjuno Finiteness, and Section 5.3.1 / 5.3.3 Results

Formalization of:
1. **Almost-everywhere Brjuno finiteness (`BCM.tex:171`)**: almost every real number $x$ is a
   Brjuno number (`ae_brjunoFun_one_ne_top`).
2. **Almost-everywhere continued-fraction block visitation (`BCM.tex:1335`)**: almost every
   real number $x$ is irrational and contains every finite positive continued-fraction block
   inside `GenContFract.cfDigit (Int.fract x)` (`ae_forall_cfBlock_occurs`), proved directly via
   bounded-distortion cylinder splitting.
3. **Orbit visitation bridge (`BCM.tex:1335`)**: cylinder inclusion
   (`exists_cfBlock_openCylinder_subset`) and visitation of open intervals `(u, v) ⊆ (0, α)` and
   `(1 - v, 1 - u)` along `alphaOrbit α x` (`exists_alphaOrbit_mem_Ioo_of_cfBlock`,
   `exists_alphaOrbit_one_sub_mem_Ioo_of_cfBlock`).
4. **Section 5.3.1 and 5.3.3 (`BCM.tex:1365-1415`)**: convergence $\phi^n(g^2) \nearrow g$ and
   $B_g(\phi^n(g^2)) \to -3\log g$ (`tendsto_iterate_matchingPhi_goldenInv_sq`,
   `tendsto_brjunoFun_goldenInv_iterate_matchingPhi`), the bifurcation set $\mathcal{E}$
   (`bifurcationSet`, `isGreatest_bifurcationSet_goldenInv`, `silverInv_mem_bifurcationSet`,
   `not_mem_bifurcationSet_of_mem_Ioo_silver_goldenInv`,
   `mem_bifurcationSet_of_strictly_largest_digit`), and Question 5.9 (`infBrjunoFun`,
   `MatchingMinAttainedQuestion`, `MatchingInfContinuousQuestion`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2401_17679

/-! ### Periodic Almost-Everywhere Extension and Brjuno Finiteness (`BCM.tex:171`) -/

section BrjunoFiniteness

private lemma ae_of_ae_restrict_Ico_of_periodic {P : ℝ → Prop}
    (hper : ∀ x : ℝ, ∀ k : ℤ, P (x + k) ↔ P x)
    (hae : ∀ᵐ y ∂volume.restrict (Ico (0 : ℝ) 1), P y) :
    ∀ᵐ x ∂(volume : Measure ℝ), P x := by
  rw [ae_restrict_iff' measurableSet_Ico, ae_iff] at hae
  rw [ae_iff]
  set bad0 : Set ℝ := {y : ℝ | ¬ (y ∈ Ico (0 : ℝ) 1 → P y)}
  have hbad0_eq : bad0 = {y ∈ Ico (0 : ℝ) 1 | ¬ P y} := by
    ext y; simp [bad0, not_imp, and_assoc]
  have hcov : {x : ℝ | ¬ P x} ⊆ ⋃ k : ℤ, (· + ((-k : ℤ) : ℝ)) ⁻¹' bad0 := by
    intro x hx
    refine mem_iUnion.mpr ⟨⌊x⌋, ?_⟩
    rw [Set.mem_preimage, hbad0_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hfl := Int.floor_le x
      push_cast
      linarith
    · have hfl := Int.lt_floor_add_one x
      push_cast
      linarith
    · intro hp
      apply hx
      exact (hper x (-⌊x⌋)).mp (by simpa using hp)
  refine measure_mono_null hcov (measure_iUnion_null fun k ↦ ?_)
  rw [measure_preimage_add_right]
  exact hae

private lemma nat_add_two_le_two_mul_three_halves_pow (m : ℕ) :
    (m : ℝ) + 2 ≤ 2 * (3 / 2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    push_cast
    linarith

private lemma two_pow_sum_three_quarters_div_two_le (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M + 1), (3 / 4 : ℝ) ^ ((k - 1) / 2) ≤ 9 := by
  have hsum : ∀ K : ℕ,
      ∑ k ∈ Finset.range (2 * K + 1), (3 / 4 : ℝ) ^ ((k - 1) / 2) =
        1 + 2 * ∑ m ∈ Finset.range K, (3 / 4 : ℝ) ^ m := by
    intro K
    induction K with
    | zero => norm_num
    | succ K ih =>
      rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        show (2 * K + 1 - 1) / 2 = K by omega,
        show (2 * K + 1 + 1 - 1) / 2 = K by omega]
      ring
  have hgeom : ∀ K : ℕ, ∑ m ∈ Finset.range K, (3 / 4 : ℝ) ^ m ≤ 4 := by
    intro K
    have hmul : (1 - (3 / 4 : ℝ)) * ∑ m ∈ Finset.range K, (3 / 4 : ℝ) ^ m =
        1 - (3 / 4 : ℝ) ^ K := by
      rw [mul_sum]
      clear hsum
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ K := pow_nonneg (by norm_num) K
    linarith
  rw [hsum M]
  linarith [hgeom M]

private lemma classicalBrjunoSeries_ne_top_of_eventually_lt_sq {x : ℝ}
    (hx_mem : x ∈ Ico (0 : ℝ) 1) (hx_irr : Irrational x)
    (hev : ∀ᶠ n in atTop, GenContFract.cfDigit x n < n ^ 2) :
    classicalBrjunoSeries x ≠ ⊤ := by
  rw [classicalBrjunoSeries_of_irrational hx_irr, Int.fract_eq_self.mpr hx_mem]
  set a := GenContFract.cfDigit x
  have ha : ∀ j, 1 ≤ j → 1 ≤ a j := fun j hj ↦ by
    simpa [a, Int.fract_eq_self.mpr hx_mem] using one_le_cfDigit_fract hx_irr hj
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let N : ℕ := max 2 N₀
  let f : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (Real.log (a (k + 1) : ℝ) / (GenContFract.cfDenSeq a k : ℝ))
  change (∑' k : ℕ, f k) ≠ ⊤
  have hterm_le : ∀ k : ℕ, N ≤ k →
      f k ≤ ENNReal.ofReal (8 * (3 / 4 : ℝ) ^ ((k - 1) / 2)) := fun k hk ↦ by
    have hdig_lt : a (k + 1) < (k + 1) ^ 2 :=
      hN₀ (k + 1) (le_trans (le_max_right 2 N₀) (by omega))
    have ha_pos : (0 : ℝ) < a (k + 1) := by exact_mod_cast ha (k + 1) (by omega)
    have hlog_le : Real.log (a (k + 1) : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
      have h1 : Real.log (a (k + 1) : ℝ) ≤ Real.log (((k : ℝ) + 1) ^ 2) := by
        refine Real.log_le_log ha_pos ?_
        exact_mod_cast hdig_lt.le
      rw [Real.log_pow] at h1
      push_cast at h1 ⊢
      have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      linarith
    have hden_ge : (2 : ℝ) ^ ((k - 1) / 2) ≤ GenContFract.cfDenSeq a k := by
      exact_mod_cast GenContFract.two_pow_div_two_le_cfDenSeq fun j hj _ ↦ ha j hj
    have hk1_le : (k : ℝ) + 1 ≤ 4 * (3 / 2 : ℝ) ^ ((k - 1) / 2) := by
      have hm := nat_add_two_le_two_mul_three_halves_pow ((k - 1) / 2)
      have hk_r : (k : ℝ) + 1 ≤ 2 * (((k - 1) / 2 : ℕ) : ℝ) + 3 := by
        exact_mod_cast (by omega : k + 1 ≤ 2 * ((k - 1) / 2) + 3)
      linarith
    have hden_pos : (0 : ℝ) < 2 ^ ((k - 1) / 2) := by positivity
    have hpow_div : (3 / 2 : ℝ) ^ ((k - 1) / 2) / (2 : ℝ) ^ ((k - 1) / 2) =
        (3 / 4 : ℝ) ^ ((k - 1) / 2) := by
      rw [← div_pow]
      norm_num
    have hdiv_le : Real.log (a (k + 1) : ℝ) / (GenContFract.cfDenSeq a k : ℝ) ≤
        8 * (3 / 4 : ℝ) ^ ((k - 1) / 2) := by
      calc Real.log (a (k + 1) : ℝ) / (GenContFract.cfDenSeq a k : ℝ)
          ≤ (2 * ((k : ℝ) + 1)) / (2 : ℝ) ^ ((k - 1) / 2) := by
            refine div_le_div₀ (by positivity) hlog_le hden_pos hden_ge
        _ ≤ (2 * (4 * (3 / 2 : ℝ) ^ ((k - 1) / 2))) / (2 : ℝ) ^ ((k - 1) / 2) := by
            gcongr
        _ = 8 * ((3 / 2 : ℝ) ^ ((k - 1) / 2) / (2 : ℝ) ^ ((k - 1) / 2)) := by ring
        _ = 8 * (3 / 4 : ℝ) ^ ((k - 1) / 2) := by rw [hpow_div]
    exact ENNReal.ofReal_le_ofReal hdiv_le
  have hsum_bd : ∑' k : ℕ, f k ≤ (∑ k ∈ Finset.range N, f k) + ENNReal.ofReal 72 := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun M ↦ ?_
    have hsplit : ∑ k ∈ Finset.range M, f k ≤
        ∑ k ∈ Finset.range N, f k + ∑ k ∈ Finset.Ico N (max M N), f k := by
      calc ∑ k ∈ Finset.range M, f k
          ≤ ∑ k ∈ Finset.range (max M N), f k :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left M N))
        _ = ∑ k ∈ Finset.range N, f k + ∑ k ∈ Finset.Ico N (max M N), f k :=
            (Finset.sum_range_add_sum_Ico f (le_max_right M N)).symm
    have htail : ∑ k ∈ Finset.Ico N (max M N), f k ≤ ENNReal.ofReal 72 := by
      have h1 : ∑ k ∈ Finset.Ico N (max M N), f k ≤
          ∑ k ∈ Finset.Ico N (max M N), ENNReal.ofReal (8 * (3 / 4 : ℝ) ^ ((k - 1) / 2)) :=
        Finset.sum_le_sum fun k hk ↦ hterm_le k (Finset.mem_Ico.mp hk).1
      have h2 : ∑ k ∈ Finset.Ico N (max M N), ENNReal.ofReal (8 * (3 / 4 : ℝ) ^ ((k - 1) / 2)) ≤
          ∑ k ∈ Finset.range (2 * max M N + 1),
            ENNReal.ofReal (8 * (3 / 4 : ℝ) ^ ((k - 1) / 2)) :=
        Finset.sum_le_sum_of_subset fun k hk ↦
          Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 (by omega))
      have h3 : ∑ k ∈ Finset.range (2 * max M N + 1),
            ENNReal.ofReal (8 * (3 / 4 : ℝ) ^ ((k - 1) / 2)) =
          ENNReal.ofReal (∑ k ∈ Finset.range (2 * max M N + 1),
            8 * (3 / 4 : ℝ) ^ ((k - 1) / 2)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg]
        intro k _; positivity
      have h4 : ∑ k ∈ Finset.range (2 * max M N + 1), 8 * (3 / 4 : ℝ) ^ ((k - 1) / 2) ≤ 72 := by
        rw [← Finset.mul_sum]
        linarith [two_pow_sum_three_quarters_div_two_le (max M N)]
      exact h1.trans (h2.trans (h3 ▸ ENNReal.ofReal_le_ofReal h4))
    exact hsplit.trans (add_le_add le_rfl htail)
  have hfin_pref : ∑ k ∈ Finset.range N, f k ≠ ⊤ :=
    ne_top_of_lt (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_pref, ENNReal.ofReal_ne_top⟩) hsum_bd

/-- **Almost every real number is a Brjuno number** (`BCM.tex:171`):
$B_1(x) < \infty$ for Lebesgue-almost every $x \in \mathbb{R}$. -/
theorem ae_brjunoFun_one_ne_top : ∀ᵐ x ∂(volume : Measure ℝ), brjunoFun 1 x ≠ ⊤ := by
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < (n : ℝ) ^ 2 := fun _ hn ↦ pow_pos (Nat.cast_pos.mpr hn) 2
  have hs : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 := Real.summable_one_div_nat_pow.mpr (by omega)
  have hae_lt := GenContFract.ae_eventually_cfDigit_lt_of_summable hpos hs
  have hae_Ico : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), brjunoFun 1 x ≠ ⊤ := by
    filter_upwards [hae_lt, ae_restrict_mem measurableSet_Ico] with x ⟨hirr, hev⟩ hxmem
    rw [brjunoFun_one_ne_top_iff_classicalBrjunoSeries_ne_top]
    exact classicalBrjunoSeries_ne_top_of_eventually_lt_sq hxmem hirr
      (hev.mono fun _ hn ↦ by exact_mod_cast hn)
  exact ae_of_ae_restrict_Ico_of_periodic
    (fun x k ↦ by rw [brjunoFun_add_intCast]) hae_Ico

end BrjunoFiniteness

/-! ### Almost-Everywhere Regular Continued-Fraction Block Visitation (`BCM.tex:1335`) -/

section BlockVisitation

private abbrev PosDigit := {m : ℕ // 1 ≤ m}
private abbrev BlockWord (d : ℕ) := Fin d → PosDigit

private lemma pred_div_lt_of_le_mul {d k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k * d) :
    (j - 1) / d < k := by
  refine Nat.div_lt_of_lt_mul ?_
  rw [mul_comm]
  omega

private def blockSeq {d k : ℕ} (hd : 0 < d) (W : Fin k → BlockWord d) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ k * d then
    (W ⟨(j - 1) / d, pred_div_lt_of_le_mul h.1 h.2⟩
      ⟨(j - 1) % d, Nat.mod_lt (j - 1) hd⟩).1
  else 1

private lemma one_le_blockSeq {d k : ℕ} (hd : 0 < d) (W : Fin k → BlockWord d) (j : ℕ) :
    1 ≤ blockSeq hd W j := by
  dsimp only [blockSeq]
  split_ifs
  · exact (W _ _).2
  · exact le_rfl

private lemma blockSeq_apply {d k : ℕ} (hd : 0 < d) (W : Fin k → BlockWord d)
    (q : Fin k) (r : Fin d) :
    blockSeq hd W (q.1 * d + 1 + r.1) = (W q r).1 := by
  have hj1 : 1 ≤ q.1 * d + 1 + r.1 := by omega
  have hjd : q.1 * d + 1 + r.1 ≤ k * d := by
    have h1 : q.1 + 1 ≤ k := q.2
    nlinarith [r.2]
  dsimp only [blockSeq]
  split_ifs with h
  · have hsub : q.1 * d + 1 + r.1 - 1 = r.1 + d * q.1 := by
      rw [Nat.add_right_comm, Nat.add_sub_cancel]
      ring
    have hdiv : (q.1 * d + 1 + r.1 - 1) / d = q.1 := by
      rw [hsub, Nat.add_mul_div_left r.1 q.1 hd, Nat.div_eq_of_lt r.2, zero_add]
    have hmod : (q.1 * d + 1 + r.1 - 1) % d = r.1 := by
      rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
    congr 1
    exact congrArg₂ (W · ·) (Fin.ext hdiv) (Fin.ext hmod)
  · exact absurd ⟨hj1, hjd⟩ h

private lemma blockSeq_snoc_left {d k : ℕ} (hd : 0 < d) (W : Fin k → BlockWord d)
    (u : BlockWord d) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k * d) :
    blockSeq hd (Fin.snoc W u) j = blockSeq hd W j := by
  have hjk1 : j ≤ (k + 1) * d := hjk.trans (Nat.mul_le_mul_right d (Nat.le_succ k))
  dsimp only [blockSeq]
  split_ifs with h1 h2
  · have hq : (j - 1) / d < k := pred_div_lt_of_le_mul hj1 hjk
    have hidx : (⟨(j - 1) / d, pred_div_lt_of_le_mul hj1 hjk1⟩ : Fin (k + 1)) =
        (⟨(j - 1) / d, hq⟩ : Fin k).castSucc := rfl
    rw [hidx, Fin.snoc_castSucc]
  · exact absurd ⟨hj1, hjk⟩ h2
  · exact absurd ⟨hj1, hjk1⟩ h1
  · exact absurd ⟨hj1, hjk1⟩ h1

private lemma blockSeq_snoc_right {d k : ℕ} (hd : 0 < d) (W : Fin k → BlockWord d)
    (u : BlockWord d) {i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) :
    blockSeq hd (Fin.snoc W u) (k * d + i) = (u ⟨i - 1, by omega⟩).1 := by
  have h1 : k * d + i = k * d + 1 + (i - 1) := by omega
  rw [h1]
  have h := blockSeq_apply hd (Fin.snoc W u) (Fin.last k) ⟨i - 1, by omega⟩
  simpa [Fin.snoc_last] using h

private lemma openCylinder_snoc_subset {d k : ℕ} (hd : 0 < d) (W : Fin k → BlockWord d)
    (u : BlockWord d) :
    GenContFract.openCylinder (blockSeq hd (Fin.snoc W u)) ((k + 1) * d) ⊆
      GenContFract.openCylinder (blockSeq hd W) (k * d) := by
  have hmono := GenContFract.openCylinder_mono_subset
    (a := blockSeq hd (Fin.snoc W u)) (m := k * d) (n := (k + 1) * d)
    (Nat.mul_le_mul_right d (Nat.le_succ k))
    (fun j _ _ ↦ one_le_blockSeq hd (Fin.snoc W u) j)
  have hcongr : GenContFract.openCylinder (blockSeq hd (Fin.snoc W u)) (k * d) =
      GenContFract.openCylinder (blockSeq hd W) (k * d) :=
    GenContFract.openCylinder_congr fun j hj1 hjk ↦ blockSeq_snoc_left hd W u hj1 hjk
  rwa [hcongr] at hmono

private lemma disjoint_openCylinder_snoc {d k : ℕ} (hd : 0 < d) (W : Fin k → BlockWord d)
    {u₁ u₂ : BlockWord d} (hne : u₁ ≠ u₂) :
    Disjoint
      (GenContFract.openCylinder (blockSeq hd (Fin.snoc W u₁)) ((k + 1) * d))
      (GenContFract.openCylinder (blockSeq hd (Fin.snoc W u₂)) ((k + 1) * d)) := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
  refine GenContFract.disjoint_openCylinder_of_exists_ne
    (fun j _ _ ↦ one_le_blockSeq hd _ j) (fun j _ _ ↦ one_le_blockSeq hd _ j)
    ⟨k * d + 1 + r.1, by omega, by nlinarith [r.2], ?_⟩
  have h1 := blockSeq_apply hd (Fin.snoc W u₁) (Fin.last k) r
  have h2 := blockSeq_apply hd (Fin.snoc W u₂) (Fin.last k) r
  simp only [Fin.val_last, Fin.snoc_last] at h1 h2
  rw [h1, h2]
  exact fun heq ↦ hr (Subtype.ext heq)

private lemma volume_openCylinder_snoc_ge {d k : ℕ} (hd : 0 < d) (W : Fin k → BlockWord d)
    (u₀ : BlockWord d) :
    ENNReal.ofReal (1 / 8) *
        volume (GenContFract.openCylinder (blockSeq hd fun _ : Fin 1 ↦ u₀) d) *
        volume (GenContFract.openCylinder (blockSeq hd W) (k * d)) ≤
      volume (GenContFract.openCylinder (blockSeq hd (Fin.snoc W u₀)) ((k + 1) * d)) := by
  set a := blockSeq hd (Fin.snoc W u₀)
  set w := blockSeq hd W
  set b := blockSeq hd fun _ : Fin 1 ↦ u₀
  have ha1 : ∀ j, 1 ≤ j → j ≤ (k + 1) * d → 1 ≤ a j := fun j _ _ ↦ one_le_blockSeq hd _ j
  have hw1 : ∀ j, 1 ≤ j → j ≤ k * d → 1 ≤ w j := fun j _ _ ↦ one_le_blockSeq hd _ j
  have hb1 : ∀ j, 1 ≤ j → j ≤ d → 1 ≤ b j := fun j _ _ ↦ one_le_blockSeq hd _ j
  have hq_eq : GenContFract.cfDenSeq a (k * d) = GenContFract.cfDenSeq w (k * d) :=
    GenContFract.cfDenSeq_congr fun j hj1 hjk ↦ blockSeq_snoc_left hd W u₀ hj1 hjk
  have htail_eq : GenContFract.cfDenSeq (fun i ↦ a (k * d + i)) d =
      GenContFract.cfDenSeq b d :=
    GenContFract.cfDenSeq_congr fun i hi1 hid ↦ by
      dsimp only [a, b]
      rw [blockSeq_snoc_right hd W u₀ hi1 hid]
      have hb_i := blockSeq_apply hd (fun _ : Fin 1 ↦ u₀) ⟨0, zero_lt_one⟩ ⟨i - 1, by omega⟩
      rw [zero_mul, zero_add, show 1 + (i - 1) = i by omega] at hb_i
      rw [← hb_i]
  have hmul_le : GenContFract.cfDenSeq a ((k + 1) * d) ≤
      2 * GenContFract.cfDenSeq w (k * d) * GenContFract.cfDenSeq b d := by
    have hadd := GenContFract.cfDenSeq_add_le_two_mul (a := a) (m := k * d) (n := d)
      (fun j hj1 hjk ↦ ha1 j hj1 (by nlinarith))
    rw [show k * d + d = (k + 1) * d by ring, hq_eq, htail_eq] at hadd
    linarith
  have hprev_le : GenContFract.cfDenPrev a ((k + 1) * d) ≤
      GenContFract.cfDenSeq a ((k + 1) * d) :=
    GenContFract.cfDenPrev_le_cfDenSeq ha1
  have hQ_pos : (0 : ℝ) < GenContFract.cfDenSeq a ((k + 1) * d) :=
    Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos ha1)
  have hQw_pos : (0 : ℝ) < GenContFract.cfDenSeq w (k * d) :=
    Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos hw1)
  have hQb_pos : (0 : ℝ) < GenContFract.cfDenSeq b d :=
    Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos hb1)
  have hQp_nn : (0 : ℝ) ≤ GenContFract.cfDenPrev a ((k + 1) * d) := Nat.cast_nonneg _
  have hQwp_nn : (0 : ℝ) ≤ GenContFract.cfDenPrev w (k * d) := Nat.cast_nonneg _
  have hQbp_nn : (0 : ℝ) ≤ GenContFract.cfDenPrev b d := Nat.cast_nonneg _
  have hden_le : (GenContFract.cfDenSeq a ((k + 1) * d) : ℝ) *
        ((GenContFract.cfDenSeq a ((k + 1) * d) : ℝ) +
          (GenContFract.cfDenPrev a ((k + 1) * d) : ℝ)) ≤
      8 * ((GenContFract.cfDenSeq w (k * d) : ℝ) *
          ((GenContFract.cfDenSeq w (k * d) : ℝ) + (GenContFract.cfDenPrev w (k * d) : ℝ))) *
        ((GenContFract.cfDenSeq b d : ℝ) *
          ((GenContFract.cfDenSeq b d : ℝ) + (GenContFract.cfDenPrev b d : ℝ))) := by
    have hmul_r : (GenContFract.cfDenSeq a ((k + 1) * d) : ℝ) ≤
        2 * (GenContFract.cfDenSeq w (k * d) : ℝ) * (GenContFract.cfDenSeq b d : ℝ) := by
      exact_mod_cast hmul_le
    have hprev_r : (GenContFract.cfDenPrev a ((k + 1) * d) : ℝ) ≤
        (GenContFract.cfDenSeq a ((k + 1) * d) : ℝ) := by
      exact_mod_cast hprev_le
    have h1 : (GenContFract.cfDenSeq a ((k + 1) * d) : ℝ) *
          ((GenContFract.cfDenSeq a ((k + 1) * d) : ℝ) +
            (GenContFract.cfDenPrev a ((k + 1) * d) : ℝ)) ≤
        2 * (GenContFract.cfDenSeq a ((k + 1) * d) : ℝ) ^ 2 := by nlinarith
    have h2 : 2 * (GenContFract.cfDenSeq a ((k + 1) * d) : ℝ) ^ 2 ≤
        8 * ((GenContFract.cfDenSeq w (k * d) : ℝ) ^ 2 *
          (GenContFract.cfDenSeq b d : ℝ) ^ 2) := by
      have hsq : (GenContFract.cfDenSeq a ((k + 1) * d) : ℝ) ^ 2 ≤
          (2 * (GenContFract.cfDenSeq w (k * d) : ℝ) * (GenContFract.cfDenSeq b d : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hQ_pos.le hmul_r 2
      linarith
    have h3 : (GenContFract.cfDenSeq w (k * d) : ℝ) ^ 2 ≤
        (GenContFract.cfDenSeq w (k * d) : ℝ) *
          ((GenContFract.cfDenSeq w (k * d) : ℝ) + (GenContFract.cfDenPrev w (k * d) : ℝ)) := by
      nlinarith
    have h4 : (GenContFract.cfDenSeq b d : ℝ) ^ 2 ≤
        (GenContFract.cfDenSeq b d : ℝ) *
          ((GenContFract.cfDenSeq b d : ℝ) + (GenContFract.cfDenPrev b d : ℝ)) := by
      nlinarith
    have h34 : (GenContFract.cfDenSeq w (k * d) : ℝ) ^ 2 *
          (GenContFract.cfDenSeq b d : ℝ) ^ 2 ≤
        ((GenContFract.cfDenSeq w (k * d) : ℝ) *
            ((GenContFract.cfDenSeq w (k * d) : ℝ) + (GenContFract.cfDenPrev w (k * d) : ℝ))) *
          ((GenContFract.cfDenSeq b d : ℝ) *
            ((GenContFract.cfDenSeq b d : ℝ) + (GenContFract.cfDenPrev b d : ℝ))) :=
      mul_le_mul h3 h4 (sq_nonneg _) (by positivity)
    linarith
  have hrecip := one_div_le_one_div_of_le (by positivity) hden_le
  have hreal : (1 / 8 : ℝ) *
        (1 / ((GenContFract.cfDenSeq b d : ℝ) *
          ((GenContFract.cfDenSeq b d : ℝ) + (GenContFract.cfDenPrev b d : ℝ)))) *
        (1 / ((GenContFract.cfDenSeq w (k * d) : ℝ) *
          ((GenContFract.cfDenSeq w (k * d) : ℝ) + (GenContFract.cfDenPrev w (k * d) : ℝ)))) ≤
      1 / ((GenContFract.cfDenSeq a ((k + 1) * d) : ℝ) *
        ((GenContFract.cfDenSeq a ((k + 1) * d) : ℝ) +
          (GenContFract.cfDenPrev a ((k + 1) * d) : ℝ))) := by
    refine le_trans (le_of_eq ?_) hrecip
    field_simp
  rw [GenContFract.volume_openCylinder hb1, GenContFract.volume_openCylinder hw1,
    GenContFract.volume_openCylinder ha1,
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma tsum_volume_openCylinder_snoc_ne_le {d k : ℕ} (hd : 0 < d)
    (W : Fin k → BlockWord d) (u₀ : BlockWord d) :
    ∑' u : {u : BlockWord d // u ≠ u₀},
        volume (GenContFract.openCylinder (blockSeq hd (Fin.snoc W u.1)) ((k + 1) * d)) ≤
      (1 - ENNReal.ofReal (1 / 8) *
          volume (GenContFract.openCylinder (blockSeq hd fun _ : Fin 1 ↦ u₀) d)) *
        volume (GenContFract.openCylinder (blockSeq hd W) (k * d)) := by
  set b := blockSeq hd fun _ : Fin 1 ↦ u₀
  set V : ℝ≥0∞ := volume (GenContFract.openCylinder (blockSeq hd W) (k * d))
  set B : ℝ≥0∞ := volume (GenContFract.openCylinder b d)
  set c : ℝ≥0∞ := ENNReal.ofReal (1 / 8) * B
  have hB_le : B ≤ 1 := by
    have hsub := GenContFract.openCylinder_subset_Ioo_zero_one
      (a := b) (n := d) (fun j _ _ ↦ one_le_blockSeq hd _ j)
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Ioo]
    norm_num
  have hc_le : c ≤ 1 := by
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (by norm_num : (1 / 8 : ℝ) ≤ 1)) hB_le).trans ?_
    simp
  have hV_ne_top : V ≠ ⊤ := by
    have hsub := GenContFract.openCylinder_subset_Ioo_zero_one
      (a := blockSeq hd W) (n := k * d) (fun j _ _ ↦ one_le_blockSeq hd _ j)
    refine ne_top_of_le_ne_top (b := (1 : ℝ≥0∞)) ENNReal.one_ne_top ?_
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Ioo]
    norm_num
  set U₀ : Set ℝ := GenContFract.openCylinder (blockSeq hd (Fin.snoc W u₀)) ((k + 1) * d)
  set U' : Set ℝ := ⋃ u : {u : BlockWord d // u ≠ u₀},
    GenContFract.openCylinder (blockSeq hd (Fin.snoc W u.1)) ((k + 1) * d)
  have hdisj_U' : Pairwise (Disjoint on fun u : {u : BlockWord d // u ≠ u₀} ↦
      GenContFract.openCylinder (blockSeq hd (Fin.snoc W u.1)) ((k + 1) * d)) :=
    fun _ _ hne ↦ disjoint_openCylinder_snoc hd W (Subtype.coe_ne_coe.mpr hne)
  have hmeas_U' : ∀ u : {u : BlockWord d // u ≠ u₀},
      MeasurableSet (GenContFract.openCylinder (blockSeq hd (Fin.snoc W u.1)) ((k + 1) * d)) :=
    fun _ ↦ GenContFract.measurableSet_openCylinder _ _
  have hvol_U' : volume U' = ∑' u : {u : BlockWord d // u ≠ u₀},
      volume (GenContFract.openCylinder (blockSeq hd (Fin.snoc W u.1)) ((k + 1) * d)) :=
    measure_iUnion hdisj_U' hmeas_U'
  have hdisj_pair : Disjoint U₀ U' := by
    rw [disjoint_iUnion_right]
    intro u
    exact disjoint_openCylinder_snoc hd W u.2.symm
  have hmeas_union : MeasurableSet U' := MeasurableSet.iUnion hmeas_U'
  have hunion_le : volume U₀ + volume U' ≤ V := by
    rw [← measure_union hdisj_pair hmeas_union]
    refine measure_mono (union_subset (openCylinder_snoc_subset hd W u₀) ?_)
    exact iUnion_subset fun u ↦ openCylinder_snoc_subset hd W u.1
  have hU₀_ge : c * V ≤ volume U₀ := volume_openCylinder_snoc_ge hd W u₀
  have hadd : c * V + volume U' ≤ V :=
    (add_le_add hU₀_ge le_rfl).trans hunion_le
  have hcV_ne_top : c * V ≠ ⊤ :=
    ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hc_le) hV_ne_top
  have hsub_le := ENNReal.le_sub_of_add_le_left hcV_ne_top hadd
  have heq_sub : V - c * V = (1 - c) * V := by
    rw [ENNReal.sub_mul (fun _ _ ↦ hV_ne_top), one_mul]
  rw [heq_sub, hvol_U'] at hsub_le
  exact hsub_le

private def BadBlocks (d : ℕ) (u₀ : BlockWord d) (k : ℕ) : Type :=
  {W : Fin k → BlockWord d // ∀ q : Fin k, W q ≠ u₀}

private def badBlocksSnocEquiv (d : ℕ) (u₀ : BlockWord d) (k : ℕ) :
    BadBlocks d u₀ k × {u : BlockWord d // u ≠ u₀} ≃ BadBlocks d u₀ (k + 1) where
  toFun := fun ⟨W, u⟩ ↦ ⟨Fin.snoc W.1 u.1, fun q ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) q
    · simpa using u.2
    · simpa using W.2 i⟩
  invFun := fun W' ↦
    (⟨fun i ↦ W'.1 i.castSucc, fun i ↦ W'.2 i.castSucc⟩,
     ⟨W'.1 (Fin.last k), W'.2 (Fin.last k)⟩)
  left_inv := fun ⟨W, u⟩ ↦ Prod.ext
    (Subtype.ext (funext fun i ↦ by simp [Fin.snoc_castSucc]))
    (Subtype.ext (by simp))
  right_inv := fun W' ↦ Subtype.ext (funext fun q ↦
    Fin.lastCases (by simp) (fun i ↦ by simp) q)

private lemma tsum_badBlocks_le {d : ℕ} (hd : 0 < d) (u₀ : BlockWord d) (k : ℕ) :
    ∑' W : BadBlocks d u₀ k,
        volume (GenContFract.openCylinder (blockSeq hd W.1) (k * d)) ≤
      (1 - ENNReal.ofReal (1 / 8) *
        volume (GenContFract.openCylinder (blockSeq hd fun _ : Fin 1 ↦ u₀) d)) ^ k := by
  set r : ℝ≥0∞ := 1 - ENNReal.ofReal (1 / 8) *
    volume (GenContFract.openCylinder (blockSeq hd fun _ : Fin 1 ↦ u₀) d)
  induction k with
  | zero =>
    rw [pow_zero]
    let w₀ : BadBlocks d u₀ 0 := ⟨Fin.elim0, fun q ↦ Fin.elim0 q⟩
    have huniq : ∀ W : BadBlocks d u₀ 0, W = w₀ :=
      fun W ↦ Subtype.ext (funext fun q ↦ Fin.elim0 q)
    rw [tsum_eq_single w₀ fun W hne ↦ absurd (huniq W) hne]
    simp
  | succ k ih =>
    let g : BadBlocks d u₀ (k + 1) → ℝ≥0∞ :=
      fun W ↦ volume (GenContFract.openCylinder (blockSeq hd W.1) ((k + 1) * d))
    change (∑' W : BadBlocks d u₀ (k + 1), g W) ≤ r ^ (k + 1)
    rw [← (badBlocksSnocEquiv d u₀ k).tsum_eq, tsum_prod']
    have hstep : ∀ (W : BadBlocks d u₀ k),
        ∑' (u : {u : BlockWord d // u ≠ u₀}), g (badBlocksSnocEquiv d u₀ k (W, u)) ≤
          r * volume (GenContFract.openCylinder (blockSeq hd W.1) (k * d)) := fun W ↦ by
      dsimp only [g, badBlocksSnocEquiv, r]
      exact tsum_volume_openCylinder_snoc_ne_le hd W.1 u₀
    calc ∑' (W : BadBlocks d u₀ k), ∑' (u : {u : BlockWord d // u ≠ u₀}),
            g (badBlocksSnocEquiv d u₀ k (W, u))
        ≤ ∑' (W : BadBlocks d u₀ k),
            r * volume (GenContFract.openCylinder (blockSeq hd W.1) (k * d)) :=
          tsum_le_tsum hstep
      _ = r * ∑' (W : BadBlocks d u₀ k),
            volume (GenContFract.openCylinder (blockSeq hd W.1) (k * d)) :=
          ENNReal.tsum_mul_left
      _ ≤ r * r ^ k := mul_le_mul_of_nonneg_left ih zero_le
      _ = r ^ (k + 1) := (pow_succ' r k).symm

private lemma volume_avoid_cfBlock_Ico_eq_zero (L : List ℕ) (hL : ∀ d ∈ L, 1 ≤ d) :
    volume {x ∈ Ico (0 : ℝ) 1 | Irrational x ∧
      ¬ ∃ m : ℕ, ∀ i (hi : i < L.length), GenContFract.cfDigit x (m + 1 + i) = L[i]} = 0 := by
  by_cases hlen : L.length = 0
  · have hmt : {x ∈ Ico (0 : ℝ) 1 | Irrational x ∧
        ¬ ∃ m : ℕ, ∀ i (hi : i < L.length), GenContFract.cfDigit x (m + 1 + i) = L[i]} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
      intro _ _; exact ⟨0, fun i hi ↦ by omega⟩
    rw [hmt, measure_empty]
  have hd : 0 < L.length := Nat.pos_of_ne_zero hlen
  let d : ℕ := L.length
  let u₀ : BlockWord d := fun r ↦ ⟨L[r.1], hL L[r.1] (List.getElem_mem r.2)⟩
  set b := blockSeq hd fun _ : Fin 1 ↦ u₀
  set c : ℝ≥0∞ := ENNReal.ofReal (1 / 8) * volume (GenContFract.openCylinder b d)
  have hb1 : ∀ j, 1 ≤ j → j ≤ d → 1 ≤ b j := fun j _ _ ↦ one_le_blockSeq hd _ j
  have hB_pos : 0 < volume (GenContFract.openCylinder b d) := by
    rw [GenContFract.volume_openCylinder hb1, ENNReal.ofReal_pos]
    have hq_pos : (0 : ℝ) < GenContFract.cfDenSeq b d :=
      Nat.cast_pos.mpr (GenContFract.cfDenSeq_pos hb1)
    have hqp_nn : (0 : ℝ) ≤ GenContFract.cfDenPrev b d := Nat.cast_nonneg _
    positivity
  have hc_pos : 0 < c :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hB_pos.ne'
  have hr_lt : 1 - c < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc_pos.ne'
  have htend := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt
  refine bot_unique <| ge_of_tendsto' htend fun k ↦ ?_
  have hsub : {x ∈ Ico (0 : ℝ) 1 | Irrational x ∧
      ¬ ∃ m : ℕ, ∀ i (hi : i < L.length), GenContFract.cfDigit x (m + 1 + i) = L[i]} ⊆
      ⋃ W : BadBlocks d u₀ k, GenContFract.openCylinder (blockSeq hd W.1) (k * d) := by
    intro x ⟨hx, hirr, hno⟩
    have hdig := (GenContFract.irrational_iff_forall_one_le_cfDigit hx).mp hirr
    let Wfun : Fin k → BlockWord d := fun q r ↦
      ⟨GenContFract.cfDigit x (q.1 * d + 1 + r.1), hdig (q.1 * d + 1 + r.1) (by omega)⟩
    have hbad : ∀ q : Fin k, Wfun q ≠ u₀ := fun q heq ↦ by
      apply hno
      refine ⟨q.1 * d, fun i hi ↦ ?_⟩
      have hq := congrArg (fun f : BlockWord d ↦ (f ⟨i, hi⟩).1) heq
      simpa [Wfun, u₀] using hq
    refine mem_iUnion.mpr ⟨⟨Wfun, hbad⟩, ?_⟩
    rw [GenContFract.mem_openCylinder_iff_of_irrational hx hirr
      (fun j _ _ ↦ one_le_blockSeq hd Wfun j)]
    intro j hj1 hjk
    let q : ℕ := (j - 1) / d
    let r : ℕ := (j - 1) % d
    have hq_lt : q < k := pred_div_lt_of_le_mul hj1 hjk
    have hr_lt : r < d := Nat.mod_lt (j - 1) hd
    have hj_eq : q * d + 1 + r = j := by
      have hdiv : q * d + r = j - 1 := by
        dsimp only [q, r]
        rw [Nat.mul_comm]
        exact Nat.div_add_mod (j - 1) d
      omega
    have hba := blockSeq_apply hd Wfun ⟨q, hq_lt⟩ ⟨r, hr_lt⟩
    rw [hj_eq] at hba
    rw [hba]
    dsimp only [Wfun]
    rw [hj_eq]
  refine (measure_mono hsub).trans ?_
  have : Countable (BadBlocks d u₀ k) := Subtype.countable
  exact (measure_iUnion_le _).trans (tsum_badBlocks_le hd u₀ k)

/-- **Almost every real number visits every finite positive continued-fraction block**
(`BCM.tex:1335`): Lebesgue-almost every $x \in \mathbb{R}$ is irrational and contains every finite
positive digit block `L` inside `GenContFract.cfDigit (Int.fract x)`. -/
theorem ae_forall_cfBlock_occurs :
    ∀ᵐ x ∂(volume : Measure ℝ), Irrational x ∧
      ∀ (L : List ℕ), (∀ d ∈ L, 1 ≤ d) →
        ∃ m : ℕ, ∀ i (hi : i < L.length), GenContFract.cfDigit (Int.fract x) (m + 1 + i) =
          L[i] := by
  have hae_irr : ∀ᵐ x ∂(volume : Measure ℝ), Irrational x := by
    rw [ae_iff]
    have hrat : {x : ℝ | ¬ Irrational x} = Set.range (Rat.cast : ℚ → ℝ) := by
      ext x
      simp [Irrational]
    rw [hrat]
    exact (countable_range _).measure_zero volume
  have hae_L : ∀ L : List ℕ, ∀ᵐ x ∂(volume : Measure ℝ),
      (∀ d ∈ L, 1 ≤ d) →
        ∃ m : ℕ, ∀ i (hi : i < L.length),
          GenContFract.cfDigit (Int.fract x) (m + 1 + i) = L[i] := by
    intro L
    by_cases hL : ∀ d ∈ L, 1 ≤ d
    · have hae_Ico : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
          (∀ d ∈ L, 1 ≤ d) →
            ∃ m : ℕ, ∀ i (hi : i < L.length),
              GenContFract.cfDigit (Int.fract x) (m + 1 + i) = L[i] := by
        rw [ae_restrict_iff' measurableSet_Ico, ae_iff]
        have hnull_rat : volume {x ∈ Ico (0 : ℝ) 1 | ¬ Irrational x} = 0 :=
          measure_mono_null (fun x hx ↦ hx.2) (by rwa [ae_iff] at hae_irr)
        have hcov : {x : ℝ | ¬ (x ∈ Ico (0 : ℝ) 1 → (∀ d ∈ L, 1 ≤ d) →
            ∃ m : ℕ, ∀ i (hi : i < L.length),
              GenContFract.cfDigit (Int.fract x) (m + 1 + i) = L[i])} ⊆
            {x ∈ Ico (0 : ℝ) 1 | ¬ Irrational x} ∪
              {x ∈ Ico (0 : ℝ) 1 | Irrational x ∧
                ¬ ∃ m : ℕ, ∀ i (hi : i < L.length),
                  GenContFract.cfDigit x (m + 1 + i) = L[i]} := by
          intro x hx
          simp only [not_imp] at hx
          rcases hx with ⟨hxI, _, hno⟩
          by_cases hirr : Irrational x
          · right
            refine ⟨hxI, hirr, fun ⟨m, hm⟩ ↦ hno ⟨m, fun i hi ↦ ?_⟩⟩
            simpa [Int.fract_eq_self.mpr hxI] using hm i hi
          · left; exact ⟨hxI, hirr⟩
        exact measure_mono_null hcov
          (measure_union_null hnull_rat (volume_avoid_cfBlock_Ico_eq_zero L hL))
      refine ae_of_ae_restrict_Ico_of_periodic (fun x k ↦ ?_) hae_Ico
      simp only [Int.fract_add_intCast]
    · exact ae_of_all volume fun x h ↦ absurd h hL
  exact hae_irr.and (ae_all_iff.mpr hae_L)

end BlockVisitation

/-! ### Connecting Continued-Fraction Blocks to `alphaOrbit` Visitation (`BCM.tex:1335`) -/

section AlphaOrbitVisitation

/-- Any nonempty open subinterval `(u, v) ⊆ [0, 1]` contains a fundamental continued-fraction
cylinder defined by a finite positive digit block `L`. -/
theorem exists_cfBlock_openCylinder_subset {u v : ℝ} (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1) :
    ∃ (L : List ℕ), 1 ≤ L.length ∧ (∀ d ∈ L, 1 ≤ d) ∧
      ∀ (y : ℝ), Irrational y →
        (∀ i (hi : i < L.length), GenContFract.cfDigit (Int.fract y) (i + 1) = L[i]) →
        Int.fract y ∈ Ioo u v := by
  obtain ⟨z, hz_irr, huz, hzv⟩ := exists_irrational_btwn huv
  have hz_mem : z ∈ Ico (0 : ℝ) 1 := ⟨hu0.trans huz.le, hzv.trans_le hv1⟩
  let a := GenContFract.cfDigit z
  have ha : ∀ n, 1 ≤ n → 1 ≤ a n :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit hz_mem).mp hz_irr
  let ε : ℝ := min (z - u) (v - z)
  have hε : 0 < ε := lt_min (sub_pos.mpr huz) (sub_pos.mpr hzv)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
  let N : ℕ := N₀ + 1
  have hN1 : 1 ≤ N := by omega
  have hN_lt : 1 / (N : ℝ) < ε := by simpa [N, Nat.cast_add, Nat.cast_one] using hN₀
  refine ⟨(List.range N).map fun i ↦ a (i + 1), by simp [N], fun d hd ↦ ?_, fun y hy hy_dig ↦ ?_⟩
  · rcases List.mem_map.mp hd with ⟨i, _, rfl⟩
    exact ha (i + 1) (by omega)
  · have hy_mem : Int.fract y ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
    have hy_irr : Irrational (Int.fract y) := by rw [Int.fract]; exact hy.sub_intCast ⌊y⌋
    have hy_cyl : Int.fract y ∈ GenContFract.closedCylinder a N := by
      rw [GenContFract.mem_closedCylinder_iff_of_irrational hy_mem hy_irr fun j hj _ ↦ ha j hj]
      intro k hk1 hkN
      have hk_len : k - 1 < ((List.range N).map fun i ↦ a (i + 1)).length := by simp; omega
      have hdig_k := hy_dig (k - 1) hk_len
      simp only [List.getElem_map, List.getElem_range] at hdig_k
      rwa [show k - 1 + 1 = k by omega] at hdig_k
    have hz_cyl : z ∈ GenContFract.closedCylinder a N :=
      (GenContFract.mem_closedCylinder_iff_of_irrational hz_mem hz_irr
        fun j hj _ ↦ ha j hj).mpr fun _ _ _ ↦ rfl
    have hdist : |Int.fract y - z| ≤
        _root_.Metric.diam (GenContFract.closedCylinder a N) := by
      simpa only [Real.dist_eq] using Metric.dist_le_diam_of_mem
        (GenContFract.isCompact_closedCylinder a N).isBounded hy_cyl hz_cyl
    have hdiam : _root_.Metric.diam (GenContFract.closedCylinder a N) ≤ 1 / (N : ℝ) := by
      have han : ∀ j, 1 ≤ j → j ≤ N → 1 ≤ a j := fun j hj _ ↦ ha j hj
      have hqn : (N : ℝ) ≤ GenContFract.cfDenSeq a N := by
        exact_mod_cast GenContFract.le_cfDenSeq han
      have hq1 : (1 : ℝ) ≤ GenContFract.cfDenSeq a N := by
        exact_mod_cast GenContFract.one_le_cfDenSeq han
      exact (GenContFract.diam_closedCylinder_le_one_div_sq han).trans
        (one_div_le_one_div_of_le (Nat.cast_pos.mpr hN1) (by nlinarith))
    have hclose : |Int.fract y - z| < ε := by linarith [hdist, hdiam, hN_lt]
    rw [abs_sub_lt_iff] at hclose
    exact ⟨by linarith [hclose.2, min_le_left (z - u) (v - z)],
      by linarith [hclose.1, min_le_right (z - u) (v - z)]⟩

private lemma cfTailEval_eq_inv_add_tail {x : ℝ} (hx : Irrational x) (b b' K : ℕ)
    (hb : 1 ≤ b) (hb' : 1 ≤ b') (hK : 1 ≤ K) :
    cfTailEval x b b' K =
      ((b : ℝ) + GenContFract.infEvalInt 0 fun j ↦
        if j = 0 then 0 else if j = 1 then b' else cfA x (K + (j - 2)))⁻¹ := by
  let t : ℕ → ℕ := fun j ↦ if j = 0 then 0 else if j = 1 then b' else cfA x (K + (j - 2))
  have ht1 : ∀ i, 1 ≤ i → 1 ≤ t i := fun i hi ↦ by
    rcases i with _ | _ | m
    · omega
    · simp [t, hb']
    · dsimp only [t]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), cfA_apply]
      exact one_le_cfDigit_fract hx (by omega)
  have hseq : ∀ i, 1 ≤ i → cfTailSeq x b b' K i =
      (fun j ↦ if j = 0 then 0 else if j = 1 then b else t (i - 1)) i := fun i hi ↦ by
    rcases i with _ | _ | _ | m
    · omega
    · rw [cfTailSeq_one]; simp
    · simp [t]
    · simp [t, show m + 3 - 1 = m + 2 by omega]
  let s : ℕ → ℕ := fun i ↦ if i = 0 then 0 else if i = 1 then b else t (i - 1)
  have hcongr_tail : GenContFract.finEvalInt 0 (cfTailSeq x b b' K) =
      GenContFract.finEvalInt 0 s := by
    ext n
    simp only [GenContFract.finEvalInt_def, GenContFract.finEvalList_def, List.map_map]
    congr 2
    exact List.map_congr_left fun i _ ↦ by
      simp [s, hseq (i + 1) (by omega)]
  have hs1 : ∀ i, 1 ≤ i → 1 ≤ s i := fun i hi ↦ by
    rcases i with _ | _ | m
    · omega
    · simp [s, hb]
    · dsimp only [s]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      exact ht1 (m + 1) (by omega)
  have hrec := GenContFract.infEvalInt_eq_add_inv 0 hs1
  have hs_one : s 1 = b := by simp [s]
  have hs_shift : ∀ i, 1 ≤ i → s (i + 1) = t i := fun i hi ↦ by
    dsimp only [s]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), Nat.add_sub_cancel]
  have hcongr2 : GenContFract.finEvalInt 0 (fun i ↦ s (i + 1)) =
      GenContFract.finEvalInt 0 t := by
    ext n
    simp only [GenContFract.finEvalInt_def, GenContFract.finEvalList_def, List.map_map]
    congr 2
  have hs_pos : ∀ i, 1 ≤ i → 1 ≤ s (i + 1) := fun i hi ↦ by
    rw [hs_shift i hi]; exact ht1 i hi
  rw [Int.cast_zero, zero_add, hs_one, GenContFract.infEvalInt_eq_add (a₀ := (b : ℤ)) hs_pos,
    Int.cast_natCast] at hrec
  rw [cfTailEval_def, GenContFract.infEvalInt_def, hcongr_tail, ← GenContFract.infEvalInt_def,
    hrec, GenContFract.infEvalInt_def, hcongr2, ← GenContFract.infEvalInt_def]

private lemma cfState_tail_after_block {α x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hx : Irrational x) {L : List ℕ}
    {m : ℕ} (hm0 : cfA x (m + 1) = cfBound α + 3)
    (hmL : ∀ j (hj : j < L.length), cfA x (m + 2 + j) = L[j]) :
    ∃ k : ℕ, ∃ z ∈ Ioo (0 : ℝ) 1,
      alphaOrbit α x k ≠ 0 ∧
      (alphaOrbit α x k)⁻¹ = ((cfState α x k).1 : ℝ) + z ∧
      Irrational z ∧
      (∀ i (hi : i < L.length), GenContFract.cfDigit (Int.fract z) (i + 1) = L[i]) := by
  have hm_bd : cfBound α + 3 ≤ cfA x (m + 1) := by rw [hm0]
  obtain ⟨k, hkK, hkb⟩ := cfState_hits_large hα0 hα1 hx hm_bd
  have hbig : cfBound α < (cfState α x k).1 := by
    rcases hkb with h | h <;> rw [h, hm0] <;> omega
  have hconv := cfState_convergents_of_large hα0 hα1 hx hbig
  have hinv := cfState_inv hα0 hα1 hx k
  have hb' : (cfState α x k).2.1 = cfA x (m + 2) := by
    have h1 := hconv.1
    rw [hkK, show m + 3 - 3 + 2 = m + 2 by omega] at h1
    exact h1
  let aTail : ℕ → ℕ := fun j ↦ if j = 0 then 0 else cfA x (m + 1 + j)
  have haTail : ∀ i, 1 ≤ i → 1 ≤ aTail i := fun i hi ↦ by
    simp only [aTail, show i ≠ 0 by omega, ↓reduceIte, cfA_apply]
    exact one_le_cfDigit_fract hx (by omega)
  let z : ℝ := GenContFract.infEvalInt 0 aTail
  have hz_irr : Irrational z := GenContFract.irrational_infEvalInt 0 haTail
  have hz_mem : z ∈ Ioo (0 : ℝ) 1 :=
    ⟨GenContFract.infEvalInt_zero_pos haTail, GenContFract.infEvalInt_zero_lt_one haTail⟩
  have hseq_eq : (fun j ↦ if j = 0 then 0 else if j = 1 then (cfState α x k).2.1 else
      cfA x ((cfState α x k).2.2 + (j - 2))) = aTail := by
    ext j
    rcases j with _ | _ | r
    · rfl
    · simp only [aTail, hb', show m + 1 + 1 = m + 2 by omega]; rfl
    · dsimp only [aTail]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hkK]
      congr 1; omega
  have horb_inv : (alphaOrbit α x k)⁻¹ = ((cfState α x k).1 : ℝ) + z := by
    have horb_eq := hinv.2.2.2.1
    rw [cfTailEval_eq_inv_add_tail hx _ _ _ hinv.1 hinv.2.1 (by omega), hseq_eq] at horb_eq
    rw [horb_eq, inv_inv]
  refine ⟨k, z, hz_mem, (irrational_alphaOrbit hx k).ne_zero, horb_inv, hz_irr, fun i hi ↦ ?_⟩
  rw [Int.fract_eq_self.mpr (Ioo_subset_Ico_self hz_mem),
    GenContFract.cfDigit_infEvalInt_zero haTail (by omega)]
  dsimp only [aTail]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    show m + 1 + (i + 1) = m + 2 + i by omega]
  exact hmL i hi

/-- For $\alpha \in (0, 1]$ and any open interval $(u, v) \subseteq (0, \alpha)$, every irrational
$x$ whose fractional part contains all finite positive continued-fraction blocks eventually visits
$(u, v)$ under `alphaOrbit α x`. -/
theorem exists_alphaOrbit_mem_Ioo_of_cfBlock {α u v x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hu0 : 0 ≤ u) (huv : u < v) (hvα : v ≤ α)
    (hx : Irrational x ∧ ∀ (L : List ℕ), (∀ d ∈ L, 1 ≤ d) →
      ∃ m : ℕ, ∀ i (hi : i < L.length), GenContFract.cfDigit (Int.fract x) (m + 1 + i) = L[i]) :
    ∃ k : ℕ, alphaOrbit α x k ∈ Ioo u v := by
  obtain ⟨L, _, hLpos, hLsub⟩ := exists_cfBlock_openCylinder_subset hu0 huv (hvα.trans hα1)
  let M : ℕ := cfBound α + 3
  let L' : List ℕ := M :: L
  have hL'pos : ∀ d ∈ L', 1 ≤ d := fun d hd ↦ by
    rcases List.mem_cons.mp hd with rfl | hd'
    · dsimp [M]; omega
    · exact hLpos d hd'
  obtain ⟨m, hm⟩ := hx.2 L' hL'pos
  have hm0 : cfA x (m + 1) = M := by
    have h0 := hm 0 (by simp [L'])
    simp only [L', List.getElem_cons_zero] at h0
    simpa [cfA_apply] using h0
  have hmL : ∀ j (hj : j < L.length), cfA x (m + 2 + j) = L[j] := fun j hj ↦ by
    have h := hm (j + 1) (by simp [L', hj])
    simpa [cfA_apply, L', show m + 1 + (j + 1) = m + 2 + j by omega] using h
  obtain ⟨k, z, hz_mem, hne0, hinv, hz_irr, hz_dig⟩ :=
    cfState_tail_after_block hα0 hα1 hx.1 hm0 hmL
  have hz_Ioo : z ∈ Ioo u v := by
    have hfz := hLsub z hz_irr hz_dig
    rwa [Int.fract_eq_self.mpr (Ioo_subset_Ico_self hz_mem)] at hfz
  have hz_lt_α : z < α := hz_Ioo.2.trans_le hvα
  have hstep := (alphaStep_of_inv hα0 hα1 hne0 hinv hz_mem.1 hz_mem.2).1 hz_lt_α
  exact ⟨k + 1, by rwa [hstep.2.2]⟩

/-- For $\alpha \in (0, 1]$ and any open interval $(u, v) \subseteq (\alpha, 1)$, every irrational
$x$ whose fractional part contains all finite positive continued-fraction blocks eventually visits
$(1 - v, 1 - u)$ under `alphaOrbit α x`. -/
theorem exists_alphaOrbit_one_sub_mem_Ioo_of_cfBlock {α u v x : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (huα : α ≤ u) (huv : u < v) (hv1 : v ≤ 1)
    (hx : Irrational x ∧ ∀ (L : List ℕ), (∀ d ∈ L, 1 ≤ d) →
      ∃ m : ℕ, ∀ i (hi : i < L.length), GenContFract.cfDigit (Int.fract x) (m + 1 + i) = L[i]) :
    ∃ k : ℕ, alphaOrbit α x k ∈ Ioo (1 - v) (1 - u) := by
  obtain ⟨L, _, hLpos, hLsub⟩ :=
    exists_cfBlock_openCylinder_subset (hα0.le.trans huα) huv hv1
  let M : ℕ := cfBound α + 3
  let L' : List ℕ := M :: L
  have hL'pos : ∀ d ∈ L', 1 ≤ d := fun d hd ↦ by
    rcases List.mem_cons.mp hd with rfl | hd'
    · dsimp [M]; omega
    · exact hLpos d hd'
  obtain ⟨m, hm⟩ := hx.2 L' hL'pos
  have hm0 : cfA x (m + 1) = M := by
    have h0 := hm 0 (by simp [L'])
    simp only [L', List.getElem_cons_zero] at h0
    simpa [cfA_apply] using h0
  have hmL : ∀ j (hj : j < L.length), cfA x (m + 2 + j) = L[j] := fun j hj ↦ by
    have h := hm (j + 1) (by simp [L', hj])
    simpa [cfA_apply, L', show m + 1 + (j + 1) = m + 2 + j by omega] using h
  obtain ⟨k, z, hz_mem, hne0, hinv, hz_irr, hz_dig⟩ :=
    cfState_tail_after_block hα0 hα1 hx.1 hm0 hmL
  have hz_Ioo : z ∈ Ioo u v := by
    have hfz := hLsub z hz_irr hz_dig
    rwa [Int.fract_eq_self.mpr (Ioo_subset_Ico_self hz_mem)] at hfz
  have hα_le_z : α ≤ z := huα.trans hz_Ioo.1.le
  have hstep := (alphaStep_of_inv hα0 hα1 hne0 hinv hz_mem.1 hz_mem.2).2 hα_le_z
  refine ⟨k + 1, ?_⟩
  rw [hstep.2.2]
  exact ⟨by linarith [hz_Ioo.2], by linarith [hz_Ioo.1]⟩

/-- Lebesgue-almost every real $x$ visits `(u, v) ⊆ (0, α)` along `alphaOrbit α x`. -/
theorem ae_exists_alphaOrbit_mem_Ioo {α u v : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hu0 : 0 ≤ u) (huv : u < v) (hvα : v ≤ α) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∃ k : ℕ, alphaOrbit α x k ∈ Ioo u v :=
  Filter.Eventually.mono ae_forall_cfBlock_occurs fun _ hx ↦
    exists_alphaOrbit_mem_Ioo_of_cfBlock hα0 hα1 hu0 huv hvα hx

/-- Lebesgue-almost every real $x$ visits `(1 - v, 1 - u)` for `(u, v) ⊆ (α, 1)` along
`alphaOrbit α x`. -/
theorem ae_exists_alphaOrbit_one_sub_mem_Ioo {α u v : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (huα : α ≤ u) (huv : u < v) (hv1 : v ≤ 1) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∃ k : ℕ, alphaOrbit α x k ∈ Ioo (1 - v) (1 - u) :=
  Filter.Eventually.mono ae_forall_cfBlock_occurs fun _ hx ↦
    exists_alphaOrbit_one_sub_mem_Ioo_of_cfBlock hα0 hα1 huα huv hv1 hx

end AlphaOrbitVisitation

/-! ### Section 5.3.1 & 5.3.3 (`BCM.tex:1365-1415`) -/

section MatchingAndBifurcation

private lemma goldenInv_sq_lt_goldenInv : goldenInv ^ 2 < goldenInv := by
  rw [goldenInv_sq]
  linarith [one_half_lt_goldenInv]

private lemma iterate_matchingPhi_goldenInv_sq_mem_Ico (n : ℕ) :
    matchingPhi^[n] (goldenInv ^ 2) ∈ Ico (goldenInv ^ 2) goldenInv := by
  induction n with
  | zero => exact ⟨le_rfl, goldenInv_sq_lt_goldenInv⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hn0 : 0 ≤ matchingPhi^[n] (goldenInv ^ 2) := (sq_nonneg goldenInv).trans ih.1
    exact ⟨ih.1.trans (lt_matchingPhi_of_mem_Ico hn0 ih.2).le,
      matchingPhi_lt_goldenInv hn0 ih.2⟩

/-- Strict monotonicity of the scaling sequence `n ↦ matchingPhi^[n] (goldenInv ^ 2)`. -/
theorem strictMono_iterate_matchingPhi_goldenInv_sq :
    StrictMono (fun n : ℕ ↦ matchingPhi^[n] (goldenInv ^ 2)) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have hmem := iterate_matchingPhi_goldenInv_sq_mem_Ico n
    rw [Function.iterate_succ_apply']
    exact lt_matchingPhi_of_mem_Ico ((sq_nonneg goldenInv).trans hmem.1) hmem.2

/-- **Section 5.3.1 (`BCM.tex:1367`)**: $\phi^n(g^2) \to g$ as $n \to \infty$. -/
theorem tendsto_iterate_matchingPhi_goldenInv_sq :
    Tendsto (fun n ↦ matchingPhi^[n] (goldenInv ^ 2)) atTop (𝓝 goldenInv) := by
  have hmono := strictMono_iterate_matchingPhi_goldenInv_sq.monotone
  have hbdd : BddAbove (range fun n : ℕ ↦ matchingPhi^[n] (goldenInv ^ 2)) :=
    ⟨goldenInv, by rintro _ ⟨n, rfl⟩; exact (iterate_matchingPhi_goldenInv_sq_mem_Ico n).2.le⟩
  have ht := tendsto_atTop_ciSup hmono hbdd
  have hsup : ⨆ n : ℕ, matchingPhi^[n] (goldenInv ^ 2) = goldenInv := by
    refine le_antisymm (ciSup_le fun n ↦ (iterate_matchingPhi_goldenInv_sq_mem_Ico n).2.le) ?_
    refine le_of_forall_lt fun t ht_lt ↦ ?_
    obtain ⟨N, hN⟩ :=
      exists_iterate_matchingPhi_gt (sq_nonneg goldenInv) goldenInv_sq_lt_goldenInv ht_lt
    exact hN.trans_le (le_ciSup hbdd N)
  rwa [hsup] at ht

private noncomputable def shiftFrac (t : ℝ) : ℝ := t / (1 + t)

private lemma shiftFrac_goldenInv : shiftFrac goldenInv = goldenInv ^ 2 := by
  have hpos : (0 : ℝ) < 1 + goldenInv := by linarith [goldenInv_pos]
  rw [shiftFrac, div_eq_iff hpos.ne']
  linear_combination -goldenInv * goldenInv_sq

private lemma shiftFrac_mem_Ioo {t : ℝ} (ht0 : 0 < t) (htg : t < goldenInv) :
    shiftFrac t ∈ Ioo (0 : ℝ) (goldenInv ^ 2) := by
  have h1t : 0 < 1 + t := by linarith
  have h1g : 0 < 1 + goldenInv := by linarith [goldenInv_pos]
  refine ⟨div_pos ht0 h1t, ?_⟩
  rw [← shiftFrac_goldenInv, shiftFrac, shiftFrac, div_lt_div_iff₀ h1t h1g]
  linarith

private lemma continuousOn_shiftFrac : ContinuousOn shiftFrac (Ioi (-1 : ℝ)) :=
  continuousOn_id.div (continuousOn_const.add continuousOn_id) fun x hx ↦
    (by have := mem_Ioi.mp hx; linarith : (0 : ℝ) < 1 + x).ne'

private lemma irrational_goldenInv' : Irrational goldenInv := by
  rw [goldenInv_eq_goldenRatio_sub_one]
  simpa [sub_eq_add_neg] using Real.goldenRatio_irrational.add_intCast (-1)

private lemma irrational_matchingPhi {t : ℝ} (ht : Irrational t) :
    Irrational (matchingPhi t) := by
  have h2t : Irrational (2 + t) := by
    simpa [add_comm] using ht.add_intCast 2
  have heq : matchingPhi t = 1 - (2 + t)⁻¹ := by
    have hne : 2 + t ≠ 0 := h2t.ne_zero
    rw [matchingPhi_def]
    field_simp [hne]
    ring
  rw [heq]
  have hinv := h2t.inv.neg.add_intCast 1
  simpa [sub_eq_add_neg, add_comm] using hinv

private lemma alphaGaussMap_goldenInv_sq_self :
    alphaGaussMap goldenInv (goldenInv ^ 2) = goldenInv ^ 2 := by
  have hg2_pos : 0 < goldenInv ^ 2 := sq_pos_of_pos goldenInv_pos
  have hinv : (goldenInv ^ 2)⁻¹ = 2 + goldenInv := by
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    linear_combination (1 + goldenInv) * goldenInv_sq
  rw [alphaGaussMap_of_ne_zero hg2_pos.ne', hinv]
  have hfl : ⌊2 + goldenInv - goldenInv + 1⌋ = 3 := by
    rw [show 2 + goldenInv - goldenInv + 1 = ((3 : ℤ) : ℝ) by norm_num, Int.floor_intCast]
  rw [hfl, Int.cast_ofNat, goldenInv_sq]
  rw [abs_of_neg (by linarith [goldenInv_lt_one])]
  ring

private lemma alphaGaussMap_goldenInv_matchingPhi {t : ℝ} (ht0 : 0 < t) (htg : t < goldenInv) :
    alphaGaussMap goldenInv (matchingPhi t) = shiftFrac t := by
  have hpos : 0 < matchingPhi t := by
    rw [matchingPhi_def]; positivity
  have hinv : (matchingPhi t)⁻¹ = 1 + (1 + t)⁻¹ := by
    rw [matchingPhi_def, inv_div]
    have h1t : 1 + t ≠ 0 := by linarith
    field_simp [h1t]
    ring
  have hlo : goldenInv < (1 + t)⁻¹ := by
    have h1g : goldenInv⁻¹ = 1 + goldenInv :=
      goldenVal_eq_inv_goldenInv ▸ goldenVal_eq_one_add_goldenInv
    have hlt : 1 + t < goldenInv⁻¹ := by linarith
    simpa [inv_inv] using inv_strictAnti₀ (by linarith : (0 : ℝ) < 1 + t) hlt
  have hhi : (1 + t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hfl : ⌊(matchingPhi t)⁻¹ - goldenInv + 1⌋ = 2 := by
    rw [hinv]
    exact Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith [goldenInv_pos]⟩
  rw [alphaGaussMap_of_ne_zero hpos.ne', hfl, Int.cast_ofNat, hinv,
    abs_of_neg (by linarith), shiftFrac]
  have h1t : 1 + t ≠ 0 := by linarith
  field_simp [h1t]
  ring

private lemma alphaGaussMap_goldenInv_shiftFrac_goldenInv_sq :
    alphaGaussMap goldenInv (shiftFrac (goldenInv ^ 2)) = goldenInv ^ 2 := by
  have hpos : 0 < shiftFrac (goldenInv ^ 2) :=
    (shiftFrac_mem_Ioo (sq_pos_of_pos goldenInv_pos) goldenInv_sq_lt_goldenInv).1
  have hg2_inv : (goldenInv ^ 2)⁻¹ = 2 + goldenInv := by
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    linear_combination (1 + goldenInv) * goldenInv_sq
  have hinv : (shiftFrac (goldenInv ^ 2))⁻¹ = 3 + goldenInv := by
    rw [shiftFrac, inv_div, add_div, div_self (sq_pos_of_pos goldenInv_pos).ne', one_div, hg2_inv]
    ring
  have hfl : ⌊(shiftFrac (goldenInv ^ 2))⁻¹ - goldenInv + 1⌋ = 4 := by
    rw [hinv, show 3 + goldenInv - goldenInv + 1 = ((4 : ℤ) : ℝ) by norm_num, Int.floor_intCast]
  rw [alphaGaussMap_of_ne_zero hpos.ne', hfl, Int.cast_ofNat, hinv,
    abs_of_neg (by linarith [goldenInv_lt_one]), goldenInv_sq]
  ring

private lemma alphaGaussMap_goldenInv_shiftFrac_matchingPhi {t : ℝ}
    (ht0 : 0 < t) (htg : t < goldenInv) :
    alphaGaussMap goldenInv (shiftFrac (matchingPhi t)) = shiftFrac t := by
  have h0_phi : matchingPhi 0 = 1 / 2 := by norm_num [matchingPhi_def]
  have hu_mem : matchingPhi t ∈ Ioo (1 / 2 : ℝ) goldenInv := by
    rw [← h0_phi]
    exact ⟨matchingPhi_strictMonoOn le_rfl ht0.le ht0,
      matchingPhi_lt_goldenInv ht0.le htg⟩
  have hs_pos : 0 < shiftFrac (matchingPhi t) :=
    (shiftFrac_mem_Ioo (by linarith [hu_mem.1]) hu_mem.2).1
  have hu_inv_lo : 1 + goldenInv < (matchingPhi t)⁻¹ := by
    have h1g : goldenInv⁻¹ = 1 + goldenInv :=
      goldenVal_eq_inv_goldenInv ▸ goldenVal_eq_one_add_goldenInv
    rw [← h1g]
    exact inv_strictAnti₀ (by linarith [hu_mem.1]) hu_mem.2
  have hu_inv_hi : (matchingPhi t)⁻¹ < 2 := by
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) hu_mem.1
  have hinv : (shiftFrac (matchingPhi t))⁻¹ = 1 + (matchingPhi t)⁻¹ := by
    rw [shiftFrac, inv_div, add_div, div_self (by linarith [hu_mem.1] : matchingPhi t ≠ 0),
      one_div, add_comm]
  have hfl : ⌊(shiftFrac (matchingPhi t))⁻¹ - goldenInv + 1⌋ = 3 := by
    rw [hinv]
    exact Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith [goldenInv_pos]⟩
  rw [alphaGaussMap_of_ne_zero hs_pos.ne', hfl, Int.cast_ofNat, hinv,
    abs_of_neg (by linarith), matchingPhi_def, inv_div, shiftFrac]
  have h1t : 1 + t ≠ 0 := by linarith
  field_simp [h1t]
  ring

private lemma brjunoFun_goldenInv_goldenInv_sq :
    brjunoFun goldenInv (goldenInv ^ 2) =
      ENNReal.ofReal (-2 * Real.log goldenInv / goldenInv) := by
  have hirr : Irrational (goldenInv ^ 2) := by
    rw [goldenInv_sq]
    have h1 := irrational_goldenInv'.neg.add_intCast 1
    simpa [sub_eq_add_neg, add_comm] using h1
  have hg2_pos : 0 < goldenInv ^ 2 := sq_pos_of_pos goldenInv_pos
  have horb : ∀ j : ℕ, alphaOrbit goldenInv (goldenInv ^ 2) j = goldenInv ^ 2 := fun j ↦ by
    induction j with
    | zero =>
      rw [alphaOrbit_zero]
      exact alphaMod_eq_self goldenInv_lt_one.le hg2_pos.le goldenInv_sq_lt_goldenInv
    | succ j ih => rw [alphaOrbit_succ, ih, alphaGaussMap_goldenInv_sq_self]
  have hbeta : ∀ j : ℕ, alphaBeta goldenInv (goldenInv ^ 2) j = (goldenInv ^ 2) ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [alphaBeta_succ, ih, horb, pow_succ]; ring
  rw [brjunoFun_of_irrational hirr]
  have hlog_pos : 0 ≤ -Real.log (goldenInv ^ 2) :=
    neg_nonneg.mpr (Real.log_nonpos hg2_pos.le (goldenInv_sq_lt_goldenInv.le.trans
      goldenInv_lt_one.le))
  have hterm : ∀ j : ℕ,
      ENNReal.ofReal (alphaBeta goldenInv (goldenInv ^ 2) j *
          Real.log (1 / alphaOrbit goldenInv (goldenInv ^ 2) j)) =
        ENNReal.ofReal (-Real.log (goldenInv ^ 2)) * (ENNReal.ofReal (goldenInv ^ 2)) ^ j := by
    intro j
    rw [hbeta, horb, one_div, Real.log_inv, mul_comm,
      ENNReal.ofReal_mul hlog_pos, ENNReal.ofReal_pow hg2_pos.le]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 hg2_pos.le, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos (sub_pos.mpr (goldenInv_sq_lt_goldenInv.trans goldenInv_lt_one)),
    Real.log_pow, show (1 - goldenInv ^ 2 : ℝ) = goldenInv by linear_combination -goldenInv_sq]
  congr 2
  push_cast
  ring

private lemma contraction_tendsto_zero {d ε : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hd0 : ∀ n, 0 ≤ d n)
    (hstep : ∀ n, d (n + 1) ≤ ε n + r * d n)
    (hε : Tendsto ε atTop (𝓝 0)) : Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hε (δ * (1 - r) / 4) (by positivity)
  have hbound : ∀ m : ℕ, d (K + m) ≤ δ / 4 + r ^ m * d K := by
    intro m
    induction m with
    | zero => simp; linarith
    | succ m ih =>
      have hε_le : ε (K + m) ≤ δ * (1 - r) / 4 := by
        have := hK (K + m) (Nat.le_add_right K m)
        rw [Real.dist_eq, sub_zero] at this
        exact (le_abs_self _).trans this.le
      calc d (K + (m + 1)) = d (K + m + 1) := by ring_nf
        _ ≤ ε (K + m) + r * d (K + m) := hstep (K + m)
        _ ≤ δ * (1 - r) / 4 + r * (δ / 4 + r ^ m * d K) :=
            add_le_add hε_le (mul_le_mul_of_nonneg_left ih hr0)
        _ = δ / 4 + r ^ (m + 1) * d K := by rw [pow_succ']; ring
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos (by positivity : 0 < δ / 2)
    (add_pos_of_nonneg_of_pos (hd0 K) zero_lt_one)) hr1
  have hM_mul : r ^ M * d K < δ / 2 := by
    have h1 := (lt_div_iff₀ (add_pos_of_nonneg_of_pos (hd0 K) zero_lt_one)).mp hM
    have h2 : r ^ M * d K ≤ r ^ M * (d K + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hr0 M)
    linarith
  refine ⟨K + M, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hrm : r ^ (M + m) ≤ r ^ M := by
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hr0 M) (pow_le_one₀ hr0 hr1.le)
  have hdm : d (K + (M + m)) ≤ δ / 4 + δ / 2 :=
    (hbound (M + m)).trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_right hrm (hd0 K)).trans hM_mul.le))
  rw [show K + M + m = K + (M + m) by omega, Real.dist_eq, sub_zero, abs_of_nonneg (hd0 _)]
  linarith

/-- **Section 5.3.1 (`BCM.tex:1367`)**: $B_g(\phi^n(g^2)) \to -3\log g$ as $n \to \infty$. -/
theorem tendsto_brjunoFun_goldenInv_iterate_matchingPhi :
    Tendsto (fun n ↦ brjunoFun goldenInv (matchingPhi^[n] (goldenInv ^ 2))) atTop
      (𝓝 (ENNReal.ofReal (-3 * Real.log goldenInv))) := by
  let u : ℕ → ℝ := fun n ↦ matchingPhi^[n] (goldenInv ^ 2)
  have hu_mem : ∀ n, u n ∈ Ioo (0 : ℝ) goldenInv := fun n ↦
    ⟨lt_of_lt_of_le (sq_pos_of_pos goldenInv_pos)
        (iterate_matchingPhi_goldenInv_sq_mem_Ico n).1,
      (iterate_matchingPhi_goldenInv_sq_mem_Ico n).2⟩
  have hu_irr : ∀ n, Irrational (u n) := fun n ↦ by
    induction n with
    | zero =>
      rw [show u 0 = goldenInv ^ 2 from rfl, goldenInv_sq]
      simpa [sub_eq_add_neg, add_comm] using irrational_goldenInv'.neg.add_intCast 1
    | succ n ih =>
      rw [show u (n + 1) = matchingPhi (u n) from Function.iterate_succ_apply' matchingPhi n _]
      exact irrational_matchingPhi ih
  let w : ℕ → ℝ := fun n ↦ shiftFrac (u n)
  have hw_mem : ∀ n, w n ∈ Ioo (0 : ℝ) (goldenInv ^ 2) :=
    fun n ↦ shiftFrac_mem_Ioo (hu_mem n).1 (hu_mem n).2
  have hBg2_ne : brjunoFun goldenInv (goldenInv ^ 2) ≠ ⊤ := by
    rw [brjunoFun_goldenInv_goldenInv_sq]; exact ENNReal.ofReal_ne_top
  have hBw_rec : ∀ k : ℕ,
      brjunoFun goldenInv (w (k + 1)) =
        ENNReal.ofReal (-Real.log (w (k + 1))) +
          ENNReal.ofReal (w (k + 1)) * brjunoFun goldenInv (w k) := fun k ↦ by
    have hk_mem := hw_mem (k + 1)
    have hstep := brjunoFun_eq_add_mul one_half_lt_goldenInv goldenInv_lt_one.le
      hk_mem.1 (hk_mem.2.trans goldenInv_sq_lt_goldenInv)
    have hA : alphaGaussMap goldenInv (w (k + 1)) = w k := by
      dsimp only [w, u]
      rw [Function.iterate_succ_apply']
      exact alphaGaussMap_goldenInv_shiftFrac_matchingPhi (hu_mem k).1 (hu_mem k).2
    rwa [hA] at hstep
  have hBw_ne : ∀ k : ℕ, brjunoFun goldenInv (w k) ≠ ⊤ := fun k ↦ by
    induction k with
    | zero =>
      have h0_mem := hw_mem 0
      have hstep := brjunoFun_eq_add_mul one_half_lt_goldenInv goldenInv_lt_one.le
        h0_mem.1 (h0_mem.2.trans goldenInv_sq_lt_goldenInv)
      have hA : alphaGaussMap goldenInv (w 0) = goldenInv ^ 2 := by
        simpa [w, u] using alphaGaussMap_goldenInv_shiftFrac_goldenInv_sq
      rw [hstep, hA]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBg2_ne⟩
    | succ k ih =>
      rw [hBw_rec k]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ih⟩
  let v : ℕ → ℝ := fun k ↦ (brjunoFun goldenInv (w k)).toReal
  let L : ℝ := -2 * Real.log goldenInv / goldenInv
  have hL_eq : L = -Real.log (goldenInv ^ 2) + goldenInv ^ 2 * L := by
    have hinv : goldenInv ^ 2 + goldenInv = 1 := by linarith [goldenInv_sq]
    have hne : goldenInv ≠ 0 := goldenInv_pos.ne'
    dsimp only [L]
    rw [Real.log_pow]
    push_cast
    calc -2 * Real.log goldenInv / goldenInv
        = (-2 * Real.log goldenInv) * (goldenInv ^ 2 + goldenInv) / goldenInv := by
          rw [hinv, mul_one]
      _ = -(2 * Real.log goldenInv) + goldenInv ^ 2 * (-2 * Real.log goldenInv / goldenInv) := by
          field_simp [hne]; ring
  have hv_rec : ∀ k : ℕ, v (k + 1) = -Real.log (w (k + 1)) + w (k + 1) * v k := fun k ↦ by
    have hk_mem := hw_mem (k + 1)
    have hlog_nn : 0 ≤ -Real.log (w (k + 1)) :=
      neg_nonneg.mpr (Real.log_nonpos hk_mem.1.le
        (hk_mem.2.le.trans (goldenInv_sq_lt_goldenInv.le.trans goldenInv_lt_one.le)))
    dsimp only [v]
    rw [hBw_rec k, ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hBw_ne k)),
      ENNReal.toReal_ofReal hlog_nn, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk_mem.1.le]
  let ε : ℕ → ℝ := fun k ↦
    |-Real.log (w (k + 1)) + Real.log (goldenInv ^ 2) + (w (k + 1) - goldenInv ^ 2) * L|
  have hw_tend : Tendsto w atTop (𝓝 (goldenInv ^ 2)) := by
    rw [← shiftFrac_goldenInv]
    refine (continuousOn_shiftFrac.continuousAt (Ioi_mem_nhds (by linarith [goldenInv_pos] :
      (-1 : ℝ) < goldenInv))).tendsto.comp tendsto_iterate_matchingPhi_goldenInv_sq
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have hcomp : Tendsto (fun k ↦
        |-Real.log (w k) + Real.log (goldenInv ^ 2) + (w k - goldenInv ^ 2) * L|) atTop (𝓝 0) := by
      have hlog_cont : ContinuousAt (fun t : ℝ ↦ -Real.log t) (goldenInv ^ 2) :=
        (Real.continuousAt_log (sq_pos_of_pos goldenInv_pos).ne').neg
      have h0 : -Real.log (goldenInv ^ 2) + Real.log (goldenInv ^ 2) +
          (goldenInv ^ 2 - goldenInv ^ 2) * L = 0 := by ring
      have h1 : Tendsto (fun k ↦ -Real.log (w k) + Real.log (goldenInv ^ 2) +
          (w k - goldenInv ^ 2) * L) atTop (𝓝 0) := by
        rw [← h0]
        exact ((hlog_cont.tendsto.comp hw_tend).add_const (Real.log (goldenInv ^ 2))).add
          ((hw_tend.sub_const (goldenInv ^ 2)).mul_const L)
      simpa using h1.abs
    exact hcomp.comp (tendsto_add_atTop_nat 1)
  have hd_step : ∀ k : ℕ, |v (k + 1) - L| ≤ ε k + goldenInv ^ 2 * |v k - L| := fun k ↦ by
    have hid : v (k + 1) - L =
        (-Real.log (w (k + 1)) + Real.log (goldenInv ^ 2) + (w (k + 1) - goldenInv ^ 2) * L) +
          w (k + 1) * (v k - L) := by
      rw [hv_rec k]
      nth_rw 1 [hL_eq]
      ring
    rw [hid]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_pos (hw_mem (k + 1)).1]
    exact mul_le_mul_of_nonneg_right (hw_mem (k + 1)).2.le (abs_nonneg _)
  have hv_tend : Tendsto v atTop (𝓝 L) := by
    have hd_tend := contraction_tendsto_zero (d := fun k ↦ |v k - L|) (sq_nonneg goldenInv)
      (goldenInv_sq_lt_goldenInv.trans goldenInv_lt_one) (fun _ ↦ abs_nonneg _) hd_step hε_tend
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hd_tend)
  have hBu_succ : ∀ n : ℕ,
      brjunoFun goldenInv (u (n + 1)) =
        ENNReal.ofReal (-Real.log (u (n + 1)) + u (n + 1) * v n) := fun n ↦ by
    have hn_mem := hu_mem (n + 1)
    have hlog_nn : 0 ≤ -Real.log (u (n + 1)) :=
      neg_nonneg.mpr (Real.log_nonpos hn_mem.1.le (hn_mem.2.le.trans goldenInv_lt_one.le))
    have hstep := brjunoFun_eq_add_mul one_half_lt_goldenInv goldenInv_lt_one.le
      hn_mem.1 hn_mem.2
    have hA : alphaGaussMap goldenInv (u (n + 1)) = w n := by
      dsimp only [w, u]
      rw [Function.iterate_succ_apply']
      exact alphaGaussMap_goldenInv_matchingPhi (hu_mem n).1 (hu_mem n).2
    rw [hstep, hA, ← ENNReal.ofReal_toReal (hBw_ne n),
      ← ENNReal.ofReal_mul hn_mem.1.le,
      ← ENNReal.ofReal_add hlog_nn (mul_nonneg hn_mem.1.le ENNReal.toReal_nonneg)]
  have hL_target : -Real.log goldenInv + goldenInv * L = -3 * Real.log goldenInv := by
    dsimp only [L]
    have hne : goldenInv ≠ 0 := goldenInv_pos.ne'
    field_simp [hne]
    ring
  have h_succ_tend :
      Tendsto (fun n ↦ brjunoFun goldenInv (u (n + 1))) atTop
        (𝓝 (ENNReal.ofReal (-3 * Real.log goldenInv))) := by
    have hreal_tend : Tendsto (fun n ↦ -Real.log (u (n + 1)) + u (n + 1) * v n) atTop
        (𝓝 (-Real.log goldenInv + goldenInv * L)) := by
      have hu_shift : Tendsto (fun n ↦ u (n + 1)) atTop (𝓝 goldenInv) :=
        tendsto_iterate_matchingPhi_goldenInv_sq.comp (tendsto_add_atTop_nat 1)
      have hlog_cont : ContinuousAt (fun t : ℝ ↦ -Real.log t) goldenInv :=
        (Real.continuousAt_log goldenInv_pos.ne').neg
      exact (hlog_cont.tendsto.comp hu_shift).add (hu_shift.mul hv_tend)
    rw [hL_target] at hreal_tend
    have hev : (fun n ↦ brjunoFun goldenInv (u (n + 1))) =
        fun n ↦ ENNReal.ofReal (-Real.log (u (n + 1)) + u (n + 1) * v n) :=
      funext hBu_succ
    rw [hev]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_tend
  exact (tendsto_add_atTop_iff_nat 1).mp h_succ_tend

/-- The bifurcation set $\mathcal{E} = \{\alpha \in [0, 1] \mid \forall k,\, A_1^k(\alpha) \ge
\alpha\}$ (`BCM.tex:1393`, `\eqref{EE}`). -/
def bifurcationSet : Set ℝ :=
  {α ∈ Icc (0 : ℝ) 1 | ∀ k : ℕ, α ≤ (alphaGaussMap 1)^[k] α}

theorem bifurcationSet_def :
    bifurcationSet = {α ∈ Icc (0 : ℝ) 1 | ∀ k : ℕ, α ≤ (alphaGaussMap 1)^[k] α} := by rfl

@[simp]
theorem mem_bifurcationSet_iff {α : ℝ} :
    α ∈ bifurcationSet ↔ α ∈ Icc (0 : ℝ) 1 ∧ ∀ k : ℕ, α ≤ (alphaGaussMap 1)^[k] α := Iff.rfl

private lemma alphaGaussMap_one_goldenInv : alphaGaussMap 1 goldenInv = goldenInv :=
  alphaGaussMap_goldenInv goldenInv_lt_one le_rfl

private lemma alphaGaussMap_one_silverInv : alphaGaussMap 1 silverInv = silverInv := by
  rw [alphaGaussMap_of_ne_zero silverInv_pos.ne', ← silverVal_eq_inv_silverInv,
    silverVal_eq_two_add_silverInv]
  have hfl : ⌊2 + silverInv - 1 + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [silverInv_pos],
      by norm_num; linarith [silverInv_lt_one_half]⟩
  rw [hfl, Int.cast_ofNat, add_sub_cancel_left, abs_of_pos silverInv_pos]

private lemma alphaGaussMap_one_of_gt_half {α : ℝ} (hlo : 1 / 2 < α) (hhi : α < 1) :
    alphaGaussMap 1 α = α⁻¹ - 1 := by
  have hpos : 0 < α := by linarith
  have hinv1 : 1 < α⁻¹ := (one_lt_inv₀ hpos).mpr hhi
  have hinv2 : α⁻¹ < 2 := by rw [inv_lt_comm₀ hpos (by norm_num)]; linarith
  have hfl : ⌊α⁻¹ - 1 + 1⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [alphaGaussMap_of_ne_zero hpos.ne', hfl, Int.cast_one, abs_of_nonneg (by linarith)]

private lemma alphaGaussMap_one_of_mem_Ioo_third_half {α : ℝ}
    (hlo : 1 / 3 < α) (hhi : α < 1 / 2) :
    alphaGaussMap 1 α = α⁻¹ - 2 := by
  have hpos : 0 < α := by linarith
  have hinv2 : 2 < α⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hpos]; linarith
  have hinv3 : α⁻¹ < 3 := by rw [inv_lt_comm₀ hpos (by norm_num)]; linarith
  have hfl : ⌊α⁻¹ - 1 + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  rw [alphaGaussMap_of_ne_zero hpos.ne', hfl, Int.cast_ofNat, abs_of_nonneg (by linarith)]

/-- **Section 5.3.3 (`BCM.tex:1395`)**: $g$ is the largest element of $\mathcal{E}$. -/
theorem isGreatest_bifurcationSet_goldenInv : IsGreatest bifurcationSet goldenInv := by
  refine ⟨⟨⟨goldenInv_pos.le, goldenInv_lt_one.le⟩, fun k ↦ ?_⟩, fun α hα ↦ ?_⟩
  · have hfix : (alphaGaussMap 1)^[k] goldenInv = goldenInv := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, alphaGaussMap_one_goldenInv]
    rw [hfix]
  · by_contra hgt
    push Not at hgt
    rcases eq_or_lt_of_le hα.1.2 with rfl | hα1
    · have h1 := hα.2 1
      rw [Function.iterate_one, alphaGaussMap_of_ne_zero one_ne_zero] at h1
      norm_num at h1
    · have hA1 : alphaGaussMap 1 α = α⁻¹ - 1 :=
        alphaGaussMap_one_of_gt_half (one_half_lt_goldenInv.trans hgt) hα1
      have h1 := hα.2 1
      rw [Function.iterate_one, hA1] at h1
      have hpos : 0 < α := goldenInv_pos.trans hgt
      have hmul : α * α ≤ α * (α⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hpos.le
      rw [mul_sub, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
      have hquad : 0 < (α - goldenInv) * (α + 1 + goldenInv) :=
        mul_pos (sub_pos.mpr hgt) (by linarith [goldenInv_pos])
      nlinarith [goldenInv_sq]

/-- **Section 5.3.3 (`BCM.tex:1395`)**: $\gamma \in \mathcal{E}$. -/
theorem silverInv_mem_bifurcationSet : silverInv ∈ bifurcationSet := by
  refine ⟨⟨silverInv_pos.le, silverInv_lt_one_half.le.trans (by norm_num)⟩, fun k ↦ ?_⟩
  have hfix : (alphaGaussMap 1)^[k] silverInv = silverInv := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, alphaGaussMap_one_silverInv]
  rw [hfix]

/-- **Section 5.3.3 (`BCM.tex:1395`)**: the open interval $(\gamma, g)$ is disjoint from
$\mathcal{E}$. -/
theorem not_mem_bifurcationSet_of_mem_Ioo_silver_goldenInv {α : ℝ}
    (hα0 : silverInv < α) (hα1 : α < goldenInv) : α ∉ bifurcationSet := by
  intro hmem
  rcases lt_trichotomy α (1 / 2) with hlt | rfl | hgt
  · have h13 : (1 : ℝ) / 3 < α := by linarith [two_fifths_lt_silverInv, hα0]
    have hA : alphaGaussMap 1 α = α⁻¹ - 2 := alphaGaussMap_one_of_mem_Ioo_third_half h13 hlt
    have h1 := hmem.2 1
    rw [Function.iterate_one, hA] at h1
    have hpos : 0 < α := silverInv_pos.trans hα0
    have hmul : α * α ≤ α * (α⁻¹ - 2) := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_sub, mul_inv_cancel₀ hpos.ne'] at hmul
    have hquad : 0 < (α - silverInv) * (α + 2 + silverInv) :=
      mul_pos (sub_pos.mpr hα0) (by linarith [silverInv_pos])
    nlinarith [silverInv_sq]
  · have h1 := hmem.2 1
    rw [Function.iterate_one, alphaGaussMap_of_ne_zero (by norm_num)] at h1
    norm_num at h1
  · have hpos : 0 < α := by linarith
    have hA1 : alphaGaussMap 1 α = α⁻¹ - 1 := alphaGaussMap_one_of_gt_half hgt
      (hα1.trans goldenInv_lt_one)
    have h1g : goldenInv⁻¹ = 1 + goldenInv :=
      goldenVal_eq_inv_goldenInv ▸ goldenVal_eq_one_add_goldenInv
    have hy_gt : goldenInv < α⁻¹ - 1 := by
      have : goldenInv⁻¹ < α⁻¹ := inv_strictAnti₀ hpos hα1
      linarith
    have hy_lt : α⁻¹ - 1 < 1 := by
      have : α⁻¹ < (1 / 2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hgt
      norm_num at this
      linarith
    have hA2 : alphaGaussMap 1 (α⁻¹ - 1) = (α⁻¹ - 1)⁻¹ - 1 :=
      alphaGaussMap_one_of_gt_half (one_half_lt_goldenInv.trans hy_gt) hy_lt
    have h2 := hmem.2 2
    rw [Function.iterate_succ_apply', Function.iterate_one, hA1, hA2] at h2
    have h1α : 0 < 1 - α := by linarith [hα1.trans goldenInv_lt_one]
    have hinv_eq : (α⁻¹ - 1)⁻¹ - 1 = (2 * α - 1) / (1 - α) := by
      field_simp [hpos.ne', h1α.ne']
      ring
    rw [hinv_eq, le_div_iff₀ h1α] at h2
    have hquad : 0 < (goldenInv - α) * (α + 1 + goldenInv) :=
      mul_pos (sub_pos.mpr hα1) (by linarith [goldenInv_pos])
    nlinarith [goldenInv_sq]

/-- $\gamma$ is the greatest element of $\mathcal{E} \cap (-\infty, g)$. -/
theorem isGreatest_bifurcationSet_inter_Iio_goldenInv_silverInv :
    IsGreatest (bifurcationSet ∩ Iio goldenInv) silverInv := by
  refine ⟨⟨silverInv_mem_bifurcationSet, silverInv_lt_goldenInv⟩, fun α ⟨hα, hlt⟩ ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  exact not_mem_bifurcationSet_of_mem_Ioo_silver_goldenInv hgt hlt hα

/-- **Section 5.3.3 (`BCM.tex:1395`)**: every irrational $\alpha = [0; a_1, a_2, \dots] \in [0, 1]$
whose first partial quotient strictly dominates all subsequent ones ($a_1 > a_j$ for all $j \ge 2$)
belongs to $\mathcal{E}$. -/
theorem mem_bifurcationSet_of_strictly_largest_digit {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hirr : Irrational α)
    (hdig : ∀ j : ℕ, 2 ≤ j → GenContFract.cfDigit α j < GenContFract.cfDigit α 1) :
    α ∈ bifurcationSet := by
  have hα_Ico : α ∈ Ico (0 : ℝ) 1 := ⟨hα.1, lt_of_le_of_ne hα.2 (by
    intro heq; rw [heq] at hirr; exact absurd hirr (by simp))⟩
  have ha : ∀ j, 1 ≤ j → 1 ≤ GenContFract.cfDigit α j :=
    (GenContFract.irrational_iff_forall_one_le_cfDigit hα_Ico).mp hirr
  refine ⟨hα, fun k ↦ ?_⟩
  cases k with
  | zero => exact le_rfl
  | succ m =>
    have hiter_eq : (alphaGaussMap 1)^[m + 1] α = GenContFract.gaussMap^[m + 1] α := by
      rw [← alphaOrbit_eq_iterate le_rfl hα_Ico.1 hα_Ico.2,
        alphaOrbit_one_eq_iterate_gaussMap, Int.fract_eq_self.mpr hα_Ico]
    rw [hiter_eq]
    set y : ℝ := GenContFract.gaussMap^[m + 1] α
    have hy_Ico : y ∈ Ico (0 : ℝ) 1 := GenContFract.iterate_gaussMap_mem_Ico hα_Ico (m + 1)
    have hy_irr : Irrational y := by
      have h1 : Irrational (alphaOrbit 1 α (m + 1)) := irrational_alphaOrbit hirr (m + 1)
      rwa [alphaOrbit_one_eq_iterate_gaussMap, Int.fract_eq_self.mpr hα_Ico] at h1
    have hy_dig : ∀ j, 1 ≤ j → 1 ≤ GenContFract.cfDigit y j :=
      (GenContFract.irrational_iff_forall_one_le_cfDigit hy_Ico).mp hy_irr
    have hα_lt : α < (GenContFract.cfDigit α 1 : ℝ)⁻¹ := by
      nth_rw 1 [GenContFract.eq_infEvalInt_of_one_le_cfDigit hα_Ico ha]
      exact GenContFract.infEvalInt_zero_lt_inv ha
    have hy_gt : ((GenContFract.cfDigit y 1 : ℝ) + 1)⁻¹ < y := by
      nth_rw 2 [GenContFract.eq_infEvalInt_of_one_le_cfDigit hy_Ico hy_dig]
      exact GenContFract.inv_add_one_lt_infEvalInt_zero hy_dig
    have hy1_eq : GenContFract.cfDigit y 1 = GenContFract.cfDigit α (m + 2) := by
      dsimp only [y]
      rw [GenContFract.cfDigit_succ, Function.iterate_zero_apply, GenContFract.cfDigit_succ]
    have hcmp : GenContFract.cfDigit y 1 + 1 ≤ GenContFract.cfDigit α 1 := by
      rw [hy1_eq]
      exact Nat.succ_le_of_lt (hdig (m + 2) (by omega))
    have hinv_le : (GenContFract.cfDigit α 1 : ℝ)⁻¹ ≤ ((GenContFract.cfDigit y 1 : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast hcmp)
    exact (hα_lt.trans_le hinv_le).le.trans hy_gt.le

/-- `GenContFract.infEvalInt` form of `mem_bifurcationSet_of_strictly_largest_digit`:
$[0; a_1, a_2, \dots] \in \mathcal{E}$ whenever $a_1 > a_j \ge 1$ for all $j \ge 2$. -/
theorem infEvalInt_zero_mem_bifurcationSet_of_strictly_largest_digit {a : ℕ → ℕ}
    (ha : ∀ j, 1 ≤ j → 1 ≤ a j) (hmax : ∀ j, 2 ≤ j → a j < a 1) :
    GenContFract.infEvalInt 0 a ∈ bifurcationSet := by
  have hmem : GenContFract.infEvalInt 0 a ∈ Icc (0 : ℝ) 1 :=
    ⟨(GenContFract.infEvalInt_zero_pos ha).le, (GenContFract.infEvalInt_zero_lt_one ha).le⟩
  refine mem_bifurcationSet_of_strictly_largest_digit hmem (GenContFract.irrational_infEvalInt 0 ha)
    fun j hj ↦ ?_
  rw [GenContFract.cfDigit_infEvalInt_zero ha (by omega),
    GenContFract.cfDigit_infEvalInt_zero ha le_rfl]
  exact hmax j hj

/-- Global infimum $\inf_{x \in \mathbb{R}} B_\alpha(x)$ of the $\alpha$-Brjuno function. -/
noncomputable def infBrjunoFun (α : ℝ) : ℝ≥0∞ := ⨅ x : ℝ, brjunoFun α x

theorem infBrjunoFun_def (α : ℝ) : infBrjunoFun α = ⨅ x : ℝ, brjunoFun α x := by rfl

theorem infBrjunoFun_le (α x : ℝ) : infBrjunoFun α ≤ brjunoFun α x :=
  iInf_le (brjunoFun α) x

/-- **Section 5.3.1 (`BCM.tex:1367`)**: $\inf_x B_g(x) \le -3\log g$. -/
theorem infBrjunoFun_goldenInv_le :
    infBrjunoFun goldenInv ≤ ENNReal.ofReal (-3 * Real.log goldenInv) :=
  ge_of_tendsto tendsto_brjunoFun_goldenInv_iterate_matchingPhi
    (Filter.Eventually.of_forall fun n ↦
      infBrjunoFun_le goldenInv (matchingPhi^[n] (goldenInv ^ 2)))

/-- **Question 5.9, first part (`BCM.tex:1405-1407`)**: for every
$\alpha \in [0, 1] \setminus \mathcal{E}$, is $\inf_{x \in \mathbb{R}} B_\alpha(x)$ attained? -/
def MatchingMinAttainedQuestion : Prop :=
  ∀ α ∈ Icc (0 : ℝ) 1 \ bifurcationSet, ∃ x : ℝ, brjunoFun α x = infBrjunoFun α

theorem matchingMinAttainedQuestion_def :
    MatchingMinAttainedQuestion =
      (∀ α ∈ Icc (0 : ℝ) 1 \ bifurcationSet, ∃ x : ℝ, brjunoFun α x = infBrjunoFun α) := by rfl

/-- **Question 5.9, second part (`BCM.tex:1405-1408`)**: is the function
$\alpha \mapsto \inf_{x \in \mathbb{R}} B_\alpha(x)$ continuous at every
$\alpha \in [0, 1] \setminus \mathcal{E}$ (within $[0, 1]$)? -/
def MatchingInfContinuousQuestion : Prop :=
  ∀ α ∈ Icc (0 : ℝ) 1 \ bifurcationSet, ContinuousWithinAt infBrjunoFun (Icc (0 : ℝ) 1) α

theorem matchingInfContinuousQuestion_def :
    MatchingInfContinuousQuestion =
      (∀ α ∈ Icc (0 : ℝ) 1 \ bifurcationSet,
        ContinuousWithinAt infBrjunoFun (Icc (0 : ℝ) 1) α) := by rfl

end MatchingAndBifurcation

end Papers.arxiv_2401_17679
