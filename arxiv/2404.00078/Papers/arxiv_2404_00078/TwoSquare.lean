module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.ConvergentError
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_00078.OrigamiEquidistribution

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Modified 2-Square Torus, Wandering Zones, and Theorem 1

This module formalizes Section 2 of `arXiv:2404.00078` (*Irreversible and dissipative systems*,
J. Beck, W. W. L. Chen, Y. Yang), establishing the Irrational Rotation Lemma, general openness and
wandering properties of the no-go and reverse-flow zones, and Theorem 1 on the modified 2-square
torus.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter PaperLib
open scoped ENNReal Topology

/-! ### Part 1: Irrational Rotation Lemma (`irl`, eq. (2.7)) -/

section IrrationalRotationLemma

/-- Equation (2.7) convergent error bound: for irrational `α`, `k : ℕ`, and `1 ≤ ℓ ≤ q_k`, the
convergent numerator `p_k = Dynamics.convNum α k` and denominator `q_k = Dynamics.convDen α k` are
coprime and satisfy `|ℓ * α - ℓ * p_k / q_k| < ℓ / (q_k * q_{k+1}) ≤ 1 / q_{k+1}`. -/
theorem eq2_7_convergent_bound {α : ℝ} (hα : Irrational α) (k : ℕ) {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ ≤ Dynamics.convDen α k) :
    Nat.Coprime (Dynamics.convNum α k).natAbs (Dynamics.convDen α k) ∧
    |(ℓ : ℝ) * α - (ℓ : ℝ) * (Dynamics.convNum α k : ℝ) / (Dynamics.convDen α k : ℝ)| <
      (ℓ : ℝ) / ((Dynamics.convDen α k : ℝ) * (Dynamics.convDen α (k + 1) : ℝ)) ∧
    (ℓ : ℝ) / ((Dynamics.convDen α k : ℝ) * (Dynamics.convDen α (k + 1) : ℝ)) ≤
      1 / (Dynamics.convDen α (k + 1) : ℝ) := by
  let qk := Dynamics.convDen α k
  let qk1 := Dynamics.convDen α (k + 1)
  let pk := Dynamics.convNum α k
  have hqk_pos : (0 : ℝ) < qk := by exact_mod_cast Dynamics.one_le_convDen hα k
  have hqk1_pos : (0 : ℝ) < qk1 := by exact_mod_cast Dynamics.one_le_convDen hα (k + 1)
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
  have hcop : Nat.Coprime pk.natAbs qk := by
    dsimp only [pk, qk]
    rw [Dynamics.convNum_eq_num_convergent hα k, ← Dynamics.den_convergent_eq_convDen hα k]
    exact (α.convergent k).reduced
  have herr : |(qk : ℝ) * α - (pk : ℝ)| < 1 / (qk1 : ℝ) :=
    (Dynamics.cfApproxDist_def α k) ▸ Dynamics.cfApproxDist_lt_one_div_convDen hα k
  have habs : |(ℓ : ℝ) * α - (ℓ : ℝ) * (pk : ℝ) / (qk : ℝ)| =
      ((ℓ : ℝ) / (qk : ℝ)) * |(qk : ℝ) * α - (pk : ℝ)| := by
    rw [show (ℓ : ℝ) * α - (ℓ : ℝ) * (pk : ℝ) / (qk : ℝ) =
        ((ℓ : ℝ) / (qk : ℝ)) * ((qk : ℝ) * α - (pk : ℝ)) by field_simp [hqk_pos.ne'],
      abs_mul, abs_of_pos (div_pos hℓ_pos hqk_pos)]
  refine ⟨hcop, ?_, ?_⟩
  · rw [habs, show (ℓ : ℝ) / ((qk : ℝ) * (qk1 : ℝ)) = ((ℓ : ℝ) / (qk : ℝ)) * (1 / (qk1 : ℝ)) by
      ring]
    exact mul_lt_mul_of_pos_left herr (div_pos hℓ_pos hqk_pos)
  · rw [div_le_div_iff₀ (mul_pos hqk_pos hqk1_pos) hqk1_pos, one_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hℓq) hqk1_pos.le

/-- Strict denominator comparison `1 / q_{k+1} < 1 / q_k` in eq. (2.7) for `k ≥ 1`. -/
theorem eq2_7_inv_convDen_lt {α : ℝ} (hα : Irrational α) {k : ℕ} (hk : 1 ≤ k) :
    1 / (Dynamics.convDen α (k + 1) : ℝ) < 1 / (Dynamics.convDen α k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hqk_pos : (0 : ℝ) < Dynamics.convDen α (m + 1) := by
    exact_mod_cast Dynamics.one_le_convDen hα (m + 1)
  have hlt : Dynamics.convDen α (m + 1) < Dynamics.convDen α (m + 2) := by
    rw [Dynamics.convDen_add_two]
    have ha := Dynamics.one_le_cfPartQuotNat_succ hα (m + 1)
    rw [show m + 1 + 1 = m + 2 from rfl] at ha
    have hq0 := Dynamics.one_le_convDen hα m
    have hmul := Nat.le_mul_of_pos_left (Dynamics.convDen α (m + 1)) ha
    omega
  exact one_div_lt_one_div_of_lt hqk_pos (by exact_mod_cast hlt)

private lemma exists_convDen_gt {α : ℝ} (hα : Irrational α) (B : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ B < (Dynamics.convDen α k : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max B 0)
  refine ⟨2 * (m + 1), by omega, ?_⟩
  have hgrow := Dynamics.two_pow_mul_convDen_le hα 0 (m + 1)
  rw [Dynamics.convDen_zero, mul_one, zero_add] at hgrow
  have hlt : (m : ℝ) < (Dynamics.convDen α (2 * (m + 1)) : ℝ) := by
    exact_mod_cast ((Nat.lt_succ_self m).trans_le Nat.lt_two_pow_self.le).trans_le hgrow
  exact (le_max_left B 0).trans_lt (hm.trans hlt)

private lemma exists_mul_mod_eq_of_coprime {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (r : ℤ) :
    ∃ ℓ : ℕ, ℓ < q ∧ ∃ m : ℤ, (ℓ : ℤ) * p + m * (q : ℤ) = r := by
  have hq_pos : (0 : ℤ) < q := by exact_mod_cast hq
  have hgcd : p.gcd q = 1 := by rw [Int.gcd_def, Int.natAbs_natCast]; exact hcop.gcd_eq_one
  have hbez := Int.gcd_eq_gcd_ab p q
  rw [hgcd, Nat.cast_one] at hbez
  obtain ⟨ℓ, hℓ⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (r * p.gcdA q) hq_pos.ne')
  refine ⟨ℓ, by exact_mod_cast (hℓ ▸ Int.emod_lt_of_pos _ hq_pos),
    r * p.gcdB q + p * ((r * p.gcdA q) / q), ?_⟩
  have hdiv := Int.mul_ediv_add_emod (r * p.gcdA q) q
  rw [← hℓ]
  linear_combination (norm := ring) r * hbez.symm + p * hdiv

/-- **Irrational Rotation Lemma (`irl`)**: for any irrational `α` and `ε > 0`, there exists a
finite threshold `N ≥ 1` such that for every starting point `s₀ : ℝ`, the modulo-`1` `ε`-balls
around `s₀ + n α` (`0 ≤ n < N`) cover `[0, 1)`. -/
theorem irl_covering {α : ℝ} (hα : Irrational α) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ s₀ : ℝ,
      (⋃ n ∈ Finset.range N,
        { y ∈ Ico (0 : ℝ) 1 | ∃ m : ℤ, |y - (s₀ + (n : ℝ) * α + (m : ℝ))| < ε }) =
        Ico (0 : ℝ) 1 := by
  obtain ⟨k, hk1, hqk⟩ := exists_convDen_gt hα (2 / ε)
  let q := Dynamics.convDen α k; let p := Dynamics.convNum α k
  have hq1 : 1 ≤ q := Dynamics.one_le_convDen hα k
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hinv_lt : 2 / (q : ℝ) < ε := by
    rw [div_lt_iff₀ hq_pos, mul_comm, ← div_lt_iff₀ hε]; exact hqk
  have hcop : Nat.Coprime p.natAbs q := by
    dsimp only [p, q]
    rw [Dynamics.convNum_eq_num_convergent hα k, ← Dynamics.den_convergent_eq_convDen hα k]
    exact (α.convergent k).reduced
  refine ⟨q, hq1, fun s₀ ↦ Subset.antisymm (iUnion₂_subset fun _ _ _ hy ↦ hy.1) fun y hy ↦ ?_⟩
  let r : ℤ := ⌊(q : ℝ) * (y - s₀) + 1 / 2⌋
  have hr_abs : |(y - s₀) - (r : ℝ) / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
    rw [show y - s₀ - (r : ℝ) / (q : ℝ) = ((q : ℝ) * (y - s₀) - (r : ℝ)) / (q : ℝ) by
      field_simp [hq_pos.ne'], abs_div, abs_of_pos hq_pos,
      show 1 / (2 * (q : ℝ)) = (1 / 2 : ℝ) / (q : ℝ) by ring]
    exact div_le_div_of_nonneg_right (abs_le.mpr
      ⟨by linarith [Int.floor_le ((q : ℝ) * (y - s₀) + 1 / 2)],
       by linarith [Int.lt_floor_add_one ((q : ℝ) * (y - s₀) + 1 / 2)]⟩) hq_pos.le
  obtain ⟨ℓ, hℓq, m, hm⟩ := exists_mul_mod_eq_of_coprime hq1 hcop r
  refine mem_biUnion (Finset.mem_range.mpr hℓq) ⟨hy, m, ?_⟩
  have hr_eq : (r : ℝ) / (q : ℝ) = (ℓ : ℝ) * (p : ℝ) / (q : ℝ) + (m : ℝ) := by
    have hmr : (r : ℝ) = (ℓ : ℝ) * (p : ℝ) + (m : ℝ) * (q : ℤ) := by exact_mod_cast hm.symm
    rw [hmr]; push_cast; field_simp [hq_pos.ne']
  have hdiff : y - (s₀ + (ℓ : ℝ) * α + (m : ℝ)) =
      ((y - s₀) - (r : ℝ) / (q : ℝ)) - ((ℓ : ℝ) * α - (ℓ : ℝ) * (p : ℝ) / (q : ℝ)) := by
    rw [hr_eq]; ring
  have hhalf : 1 / (2 * (q : ℝ)) < 1 / (q : ℝ) := one_div_lt_one_div_of_lt hq_pos (by linarith)
  have h1_lt : 1 / (q : ℝ) < ε / 2 := by
    linarith [show 2 / (q : ℝ) = 2 * (1 / (q : ℝ)) by ring]
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · rw [hdiff, Nat.cast_zero, zero_mul, zero_mul, zero_div, sub_zero, sub_zero]; linarith
  · have ⟨_, hlt1, hle2⟩ := eq2_7_convergent_bound hα k (Nat.pos_of_ne_zero hℓ0) hℓq.le
    have herr_lt := (hlt1.trans_le hle2).trans (eq2_7_inv_convDen_lt hα hk1)
    rw [hdiff]; linarith [abs_sub ((y - s₀) - (r : ℝ) / (q : ℝ))
      ((ℓ : ℝ) * α - (ℓ : ℝ) * (p : ℝ) / (q : ℝ))]

end IrrationalRotationLemma

/-! ### Part 2: General Dissipative System Wandering & Invariance Lemmas -/

section GeneralWanderingAndInvariance

namespace DissipativeSystem

variable {Sq : Type*}

private lemma perm_inv_apply_self (σ : Equiv.Perm Sq) (x : Sq) : σ⁻¹ (σ x) = x := by
  rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

private lemma local_floor_fract_add {z δ : ℝ} (hδ1 : -(Int.fract z) < δ)
    (hδ2 : δ < 1 - Int.fract z) :
    ⌊z + δ⌋ = ⌊z⌋ ∧ Int.fract (z + δ) = Int.fract z + δ := by
  have hz : z + δ = (⌊z⌋ : ℝ) + (Int.fract z + δ) := by rw [Int.fract]; ring
  have hfl : ⌊z + δ⌋ = ⌊z⌋ := by
    rw [hz, add_comm, Int.floor_add_intCast,
      Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩, zero_add]
  exact ⟨hfl, by rw [Int.fract, hfl, Int.fract]; ring⟩

private lemma lin_pert_abs_lt {α r dx dy : ℝ} (hα : 0 ≤ α) (hx : |dx| < r) (hy : |dy| < r) :
    |dy - α * dx| < (1 + α) * r :=
  (abs_sub _ _).trans_lt (by rw [abs_mul, abs_of_nonneg hα]; nlinarith)

private lemma backwardStep_local_perturbation (P : DissipativeSystem Sq) {α : ℝ} (hα : 0 ≤ α)
    {p q : P.SystemDomain} (hy_int : (origamiBackwardStep P.origami α p.1).2 ∈ Ioo 0 1)
    {r : ℝ} (hrx : r ≤ p.1.2.1) (hq_ball : q ∈ surfaceBall P p r)
    (hr_bd : (1 + α) * r <
      min (origamiBackwardStep P.origami α p.1).2 (1 - (origamiBackwardStep P.origami α p.1).2)) :
    0 < q.1.2.1 ∧ ∃ δ : ℝ, |δ| < (1 + α) * r ∧
      origamiBackwardStep P.origami α q.1 =
        ((origamiBackwardStep P.origami α p.1).1,
          (origamiBackwardStep P.origami α p.1).2 + δ) := by
  let zp := p.1.2.2 - α * p.1.2.1
  have hzp_fr : Int.fract zp = (origamiBackwardStep P.origami α p.1).2 := by
    rw [origamiBackwardStep_def]
  rw [← hzp_fr] at hy_int hr_bd
  rcases mem_surfaceBall_iff.mp hq_ball with
      ⟨hc, hdist⟩ | ⟨hx_pos, hy_zero, hc, hdist⟩ | ⟨hx_zero, _, _, _, hdist⟩
  · have hdx : |q.1.2.1 - p.1.2.1| < r := (le_max_left _ _).trans_lt hdist
    have hdy : |q.1.2.2 - p.1.2.2| < r := (le_max_right _ _).trans_lt hdist
    let δ := (q.1.2.2 - α * q.1.2.1) - zp
    have hδ : |δ| < (1 + α) * r := by
      rw [show δ = (q.1.2.2 - p.1.2.2) - α * (q.1.2.1 - p.1.2.1) by dsimp only [δ, zp]; ring]
      exact lin_pert_abs_lt hα hdx hdy
    obtain ⟨hfl, hfr⟩ := local_floor_fract_add (z := zp) (δ := δ)
      (by linarith [(abs_lt.mp hδ).1, (lt_min_iff.mp hr_bd).1])
      (by linarith [(abs_lt.mp hδ).2, (lt_min_iff.mp hr_bd).2])
    refine ⟨by linarith [(abs_lt.mp hdx).1], δ, hδ, ?_⟩
    rw [origamiBackwardStep_def, origamiBackwardStep_def, hc,
      show q.1.2.2 - α * q.1.2.1 = zp + δ by dsimp only [δ]; ring, hfl, hfr]
  · have hdx : |q.1.2.1 - p.1.2.1| < r := (le_max_left _ _).trans_lt hdist
    have hdy : |q.1.2.2 - 1| < r := (le_max_right _ _).trans_lt hdist
    let δ := (q.1.2.2 - α * q.1.2.1) - (zp + 1)
    have hδ : |δ| < (1 + α) * r := by
      rw [show δ = (q.1.2.2 - 1) - α * (q.1.2.1 - p.1.2.1) by
        dsimp only [δ, zp]; rw [hy_zero]; ring]
      exact lin_pert_abs_lt hα hdx hdy
    obtain ⟨hfl, hfr⟩ := local_floor_fract_add (z := zp) (δ := δ)
      (by linarith [(abs_lt.mp hδ).1, (lt_min_iff.mp hr_bd).1])
      (by linarith [(abs_lt.mp hδ).2, (lt_min_iff.mp hr_bd).2])
    have hzq : q.1.2.2 - α * q.1.2.1 = (zp + δ) + (1 : ℤ) := by
      dsimp only [δ]; push_cast; ring
    have hfl_q : ⌊q.1.2.2 - α * q.1.2.1⌋ = ⌊zp⌋ + 1 := by rw [hzq, Int.floor_add_intCast, hfl]
    have hzp_neg : zp < 0 := by
      dsimp only [zp]; rw [hy_zero, zero_sub, neg_lt_zero]
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hz0 : zp = 0 := by dsimp only [zp]; rw [hy_zero, zero_mul, sub_zero]
        rw [hz0, Int.fract_zero] at hy_int; exact (lt_irrefl (0 : ℝ) hy_int.1).elim
      · exact mul_pos hα_pos hx_pos
    have hfl_neg : ⌊zp⌋ ≤ -1 := by
      by_contra! hge
      have h0 : (0 : ℝ) ≤ (⌊zp⌋ : ℝ) := by exact_mod_cast (by omega : 0 ≤ ⌊zp⌋)
      linarith [Int.floor_le zp]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, -⌊zp⌋ = (m : ℤ) + 1 := by
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -⌊zp⌋ - 1)
      exact ⟨m, by omega⟩
    refine ⟨by linarith [(abs_lt.mp hdx).1], δ, hδ, ?_⟩
    have hfl_δ : ⌊zp + δ⌋ = ⌊zp⌋ := hfl
    have hfr_δ : Int.fract (zp + δ) = Int.fract zp + δ := hfr
    rw [origamiBackwardStep_def, origamiBackwardStep_def, hc,
      show (-⌊zp⌋).toNat = m + 1 by omega, show (-⌊q.1.2.2 - α * q.1.2.1⌋).toNat = m by
        rw [hfl_q]; omega,
      hzq, Int.fract_add_intCast, hfr_δ]
    exact Prod.ext (by dsimp only; rw [pow_succ', mul_inv_rev, Equiv.Perm.mul_apply]) rfl
  · linarith [hrx.trans_eq hx_zero, (dist_nonneg : 0 ≤ dist q.1.2 (1, p.1.2.2))]

private lemma origamiEdgeInv_iterate_local (O : Dynamics.Origami Sq) (α : ℝ)
    (k : ℕ) (c₀ : Sq) (y₀ : ℝ) :
    ∃ ε > 0, ∀ δ : ℝ, |δ| < ε →
      (∀ j : ℕ, j ≤ k → 0 < ((origamiEdgeInv O α)^[j] (c₀, y₀)).2) →
      ∀ j : ℕ, j ≤ k →
        (origamiEdgeInv O α)^[j] (c₀, y₀ + δ) =
          (((origamiEdgeInv O α)^[j] (c₀, y₀)).1,
            ((origamiEdgeInv O α)^[j] (c₀, y₀)).2 + δ) := by
  induction k with
  | zero =>
    refine ⟨1, one_pos, fun δ _ _ j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.le_zero.mp hj; rfl
  | succ k ih =>
    obtain ⟨ε₁, hε₁, hih⟩ := ih
    let z := (origamiEdgeInv O α)^[k] (c₀, y₀)
    by_cases hfr_pos : 0 < Int.fract (z.2 - α)
    · let ε₂ := min (Int.fract (z.2 - α)) (1 - Int.fract (z.2 - α))
      have hε₂ : 0 < ε₂ := lt_min hfr_pos (sub_pos.mpr (Int.fract_lt_one _))
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun δ hδ hj j hjk1 ↦ ?_⟩
      have hsub := hih δ (hδ.trans_le (min_le_left _ _)) (fun i hik ↦ hj i (Nat.le_succ_of_le hik))
      rcases Nat.of_le_succ hjk1 with hjk | rfl
      · exact hsub j hjk
      · have hδ₂ := hδ.trans_le (min_le_right _ _)
        have hε₂_l : ε₂ ≤ Int.fract (z.2 - α) := min_le_left _ _
        have hε₂_r : ε₂ ≤ 1 - Int.fract (z.2 - α) := min_le_right _ _
        obtain ⟨hfl, hfr⟩ := local_floor_fract_add (z := z.2 - α) (δ := δ)
          (by linarith [(abs_lt.mp hδ₂).1]) (by linarith [(abs_lt.mp hδ₂).2])
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hsub k le_rfl,
          origamiEdgeInv_def, origamiEdgeInv_def]
        dsimp only [z] at hfl hfr ⊢
        rw [show ((origamiEdgeInv O α)^[k] (c₀, y₀)).2 + δ - α =
          (((origamiEdgeInv O α)^[k] (c₀, y₀)).2 - α) + δ by ring, hfl, hfr]
    · refine ⟨1, one_pos, fun _ _ hj _ _ ↦ False.elim ?_⟩
      have hk1_pos := hj (k + 1) le_rfl
      rw [Function.iterate_succ_apply', origamiEdgeInv_def] at hk1_pos
      exact hfr_pos hk1_pos

private lemma backwardHit_local_nbhd (P : DissipativeSystem Sq) {α : ℝ} (hα : 0 ≤ α)
    {p : P.SystemDomain} (hx_pos : 0 < p.1.2.1) (k : ℕ)
    (hy_mem : (P.backwardHit α k p.1).2 ∈ P.openBarrierSet)
    (hj_pos : ∀ j : ℕ, j < k → 0 < (P.backwardHit α j p.1).2)
    {Avoid : ℕ → (Sq × ℝ) → Prop}
    (havoid_open : ∀ j : Fin k, ∃ ε_j > 0, ∀ δ : ℝ, |δ| < ε_j →
      Avoid j ((P.backwardHit α j p.1).1, (P.backwardHit α j p.1).2 + δ)) :
    ∃ r > 0, ∀ q ∈ surfaceBall P p r,
      0 < q.1.2.1 ∧
      (P.backwardHit α k q.1).1 = (P.backwardHit α k p.1).1 ∧
      (P.backwardHit α k q.1).2 ∈ P.openBarrierSet ∧
      ∀ j : ℕ, j < k →
        0 < (P.backwardHit α j q.1).2 ∧ Avoid j (P.backwardHit α j q.1) := by
  let z₀ := origamiBackwardStep P.origami α p.1
  have hy_open : IsOpen P.openBarrierSet := by rw [P.openBarrierSet_def]; exact isOpen_interior
  obtain ⟨ε_B, hε_B, hball_B⟩ := Metric.isOpen_iff.mp hy_open _ hy_mem
  have hk_int : (P.backwardHit α k p.1).2 ∈ Ioo 0 1 := P.openBarrierSet_subset_Ioo hy_mem
  have hj_pos_le : ∀ j ≤ k, 0 < ((origamiEdgeInv P.origami α)^[j] z₀).2 := fun j hjle ↦ by
    rw [← P.backwardHit_def]
    rcases eq_or_lt_of_le hjle with rfl | hjlt; exacts [hk_int.1, hj_pos j hjlt]
  have hz₀_int : z₀.2 ∈ Ioo 0 1 := ⟨hj_pos_le 0 (Nat.zero_le k), by
    dsimp only [z₀]; rw [origamiBackwardStep_def]; exact Int.fract_lt_one _⟩
  obtain ⟨ε_it, hε_it, hit_loc⟩ := origamiEdgeInv_iterate_local P.origami α k z₀.1 z₀.2
  have hj_wrap : ∀ i : Fin k, ∃ ε_j > 0, ∀ δ : ℝ, |δ| < ε_j →
      0 < (P.backwardHit α i p.1).2 + δ ∧
      Avoid i ((P.backwardHit α i p.1).1, (P.backwardHit α i p.1).2 + δ) := fun ⟨j, hjk⟩ ↦ by
    obtain ⟨e₁, he₁, hav⟩ := havoid_open ⟨j, hjk⟩
    exact ⟨min (P.backwardHit α j p.1).2 e₁, lt_min (hj_pos j hjk) he₁, fun δ hδ ↦
      ⟨by linarith [(abs_lt.mp (hδ.trans_le (min_le_left _ _))).1],
       hav δ (hδ.trans_le (min_le_right _ _))⟩⟩
  choose ε_fn hε_fn_pos hε_fn_spec using hj_wrap
  obtain ⟨ε_fin, hε_fin, hε_fin_le⟩ : ∃ ε_fin > 0, ∀ i : Fin k, ε_fin ≤ ε_fn i := by
    cases k with
    | zero => exact ⟨1, one_pos, fun i ↦ Fin.elim0 i⟩
    | succ m =>
      exact ⟨Finset.univ.inf' Finset.univ_nonempty ε_fn,
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hε_fn_pos i,
        fun i ↦ Finset.inf'_le ε_fn (Finset.mem_univ i)⟩
  let ε := min (min ε_B ε_it) (min ε_fin (min z₀.2 (1 - z₀.2)))
  have hε : 0 < ε :=
    lt_min (lt_min hε_B hε_it) (lt_min hε_fin (lt_min hz₀_int.1 (sub_pos.mpr hz₀_int.2)))
  let r := min p.1.2.1 (ε / (2 * (1 + α)))
  have hr : 0 < r := lt_min hx_pos (div_pos hε (by positivity))
  have hmul_r : (1 + α) * r ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (by field_simp [show (1 + α : ℝ) ≠ 0 by positivity])
  have hr_bd : (1 + α) * r < min z₀.2 (1 - z₀.2) := by
    have hε_le : ε ≤ min z₀.2 (1 - z₀.2) :=
      (min_le_right (min ε_B ε_it) _).trans (min_le_right ε_fin _)
    linarith
  refine ⟨r, hr, fun q hq ↦ ?_⟩
  obtain ⟨hqx, δ, hδ_abs, hq_back⟩ :=
    backwardStep_local_perturbation P hα hz₀_int (min_le_left _ _) hq hr_bd
  have hδ_ε : |δ| < ε := by linarith
  have hbh_eq : ∀ j ≤ k,
      P.backwardHit α j q.1 = ((P.backwardHit α j p.1).1, (P.backwardHit α j p.1).2 + δ) :=
    fun j hjle ↦ by
      rw [P.backwardHit_def, P.backwardHit_def, hq_back]
      exact hit_loc δ (hδ_ε.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hj_pos_le j hjle
  refine ⟨hqx, by rw [hbh_eq k le_rfl], ?_, fun j hjk ↦ ?_⟩
  · rw [hbh_eq k le_rfl]
    exact hball_B (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact hδ_ε.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
  · rw [hbh_eq j hjk.le]
    exact hε_fn_spec ⟨j, hjk⟩ δ
      ((hδ_ε.trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans_le
        (hε_fin_le ⟨j, hjk⟩))

/-- `P.noGoZone α` is open in the surface topology of `P.SystemDomain` for `α ≥ 0`. -/
theorem noGoZone_isOpen (P : DissipativeSystem Sq) {α : ℝ} (hα : 0 ≤ α) :
    IsOpen (P.noGoZone α) := by
  rw [isOpen_systemDomain_iff]
  intro p hp
  rcases mem_noGoZone_iff.mp hp with ⟨hx_pos, hc_eq, hy_mem⟩
  obtain ⟨r, hr, hq_all⟩ := backwardHit_local_nbhd P hα hx_pos 0
    (by simpa [P.backwardHit_def] using hy_mem) (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
    (Avoid := fun _ _ ↦ True) (fun i ↦ Fin.elim0 i)
  refine ⟨r, hr, fun q hq ↦ mem_noGoZone_iff.mpr ?_⟩
  obtain ⟨hqx, hc_q, hy_q, _⟩ := hq_all q hq
  rw [P.backwardHit_def, P.backwardHit_def, Function.iterate_zero_apply,
    Function.iterate_zero_apply] at hc_q
  rw [P.backwardHit_def, Function.iterate_zero_apply] at hy_q
  exact ⟨hqx, hc_q.trans hc_eq, hy_q⟩

private def reverseFlowLayer (P : DissipativeSystem Sq) (α : ℝ) (k : ℕ) : Set P.SystemDomain :=
  { p | 0 < p.1.2.1 ∧
    (P.backwardHit α k p.1).1 = P.origami.σa P.barrierSquare ∧
    (P.backwardHit α k p.1).2 ∈ P.openBarrierSet ∧
    ∀ j : ℕ, j < k →
      0 < (P.backwardHit α j p.1).2 ∧
      ¬ ((P.backwardHit α j p.1).1 = P.origami.σa P.barrierSquare ∧
          (P.backwardHit α j p.1).2 ∈ closure P.barrierSet) ∧
      ¬ ((P.backwardHit α j p.1).1 = P.jumpTargetSquare ∧
          (P.backwardHit α j p.1).2 ∈ closure P.barrierSet) }

private lemma reverseFlowZone_eq_iUnion_layer (P : DissipativeSystem Sq) (α : ℝ) :
    P.reverseFlowZone α = ⋃ k : ℕ, P.reverseFlowLayer α k := by
  ext p; simp [mem_reverseFlowZone_iff, reverseFlowLayer]

private lemma notMem_closure_local_nbhd (P : DissipativeSystem Sq) {c₀ : Sq}
    {y₀ : ℝ} (hnot : ¬ (c₀ = P.origami.σa P.barrierSquare ∧ y₀ ∈ closure P.barrierSet) ∧
      ¬ (c₀ = P.jumpTargetSquare ∧ y₀ ∈ closure P.barrierSet)) :
    ∃ ε > 0, ∀ δ : ℝ, |δ| < ε →
      ¬ (c₀ = P.origami.σa P.barrierSquare ∧ y₀ + δ ∈ closure P.barrierSet) ∧
      ¬ (c₀ = P.jumpTargetSquare ∧ y₀ + δ ∈ closure P.barrierSet) := by
  have hcl_open : IsOpen (closure P.barrierSet)ᶜ := isClosed_closure.isOpen_compl
  by_cases hcl : y₀ ∈ closure P.barrierSet
  · exact ⟨1, one_pos, fun _ _ ↦ ⟨fun ⟨hc, _⟩ ↦ hnot.1 ⟨hc, hcl⟩,
      fun ⟨hc, _⟩ ↦ hnot.2 ⟨hc, hcl⟩⟩⟩
  · obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.mp hcl_open y₀ hcl
    exact ⟨e, he, fun δ hδ ↦ ⟨fun ⟨_, hm⟩ ↦ hb (Metric.mem_ball.mpr (by
        rwa [Real.dist_eq, add_sub_cancel_left])) hm,
      fun ⟨_, hm⟩ ↦ hb (Metric.mem_ball.mpr (by
        rwa [Real.dist_eq, add_sub_cancel_left])) hm⟩⟩

private lemma reverseFlowLayer_isOpen (P : DissipativeSystem Sq) {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    IsOpen (P.reverseFlowLayer α k) := by
  rw [isOpen_systemDomain_iff]
  intro p ⟨hx_pos, hc_eq, hy_mem, hj_all⟩
  obtain ⟨r, hr, hq_all⟩ := backwardHit_local_nbhd P hα hx_pos k hy_mem
    (fun j hj ↦ (hj_all j hj).1)
    (Avoid := fun _ z ↦ ¬ (z.1 = P.origami.σa P.barrierSquare ∧ z.2 ∈ closure P.barrierSet) ∧
      ¬ (z.1 = P.jumpTargetSquare ∧ z.2 ∈ closure P.barrierSet))
    (fun ⟨j, hjk⟩ ↦ notMem_closure_local_nbhd P (hj_all j hjk).2)
  refine ⟨r, hr, fun q hq ↦ ?_⟩
  obtain ⟨hqx, hc_q, hy_q, hj_q⟩ := hq_all q hq
  exact ⟨hqx, hc_q.trans hc_eq, hy_q, fun j hjk ↦ ⟨(hj_q j hjk).1, (hj_q j hjk).2⟩⟩

/-- `P.reverseFlowZone α` is open in the surface topology of `P.SystemDomain` for `α ≥ 0`. -/
theorem reverseFlowZone_isOpen (P : DissipativeSystem Sq) {α : ℝ} (hα : 0 ≤ α) :
    IsOpen (P.reverseFlowZone α) := by
  rw [P.reverseFlowZone_eq_iUnion_layer α]
  exact isOpen_iUnion (P.reverseFlowLayer_isOpen hα)

lemma origamiBackwardStep_flow_right_of_lt (O : Dynamics.Origami Sq)
    {α x : ℝ} (_hx : x ∈ Ico 0 1) {c : Sq} {y : ℝ} (hy : y ∈ Ico 0 1) :
    origamiBackwardStep O α
        ((O.σb ^ ⌊y + α * x⌋.toNat) c, x, Int.fract (y + α * x)) = (c, y) := by
  have hsub : Int.fract (y + α * x) - α * x = y + ((-⌊y + α * x⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  have hfl : ⌊Int.fract (y + α * x) - α * x⌋ = -⌊y + α * x⌋ := by
    rw [hsub, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr hy, zero_add]
  have hfr : Int.fract (Int.fract (y + α * x) - α * x) = y := by
    rw [hsub, Int.fract_add_intCast, Int.fract_eq_self.mpr hy]
  rw [origamiBackwardStep_def, show (-⌊Int.fract (y + α * x) - α * x⌋).toNat = ⌊y + α * x⌋.toNat
    by rw [hfl, neg_neg], hfr]
  exact Prod.ext (perm_inv_apply_self _ _) rfl

private lemma edgeMapWith_not_barrier_output (P : DissipativeSystem Sq) (α : ℝ)
    (z : Sq × ℝ) :
    ¬ ((edgeMapWith P.origami P.edgeTarget α z).1 = P.origami.σa P.barrierSquare ∧
        (edgeMapWith P.origami P.edgeTarget α z).2 ∈ P.barrierSet) := by
  rw [edgeMapWith_def]
  rintro ⟨hc_out, hy_out⟩
  by_cases hcb : (P.origami.σb ^ ⌊z.2 + α⌋.toNat) z.1 = P.barrierSquare
  · rw [P.edgeTarget_of_mem hcb hy_out] at hc_out; exact P.distinctVertEdge hc_out
  · rw [P.edgeTarget_of_not_and (fun ⟨hc, _⟩ ↦ hcb hc)] at hc_out
    exact hcb (P.origami.σa.injective hc_out)

private lemma edgeMapWith_eq_origamiEdgeMap_or_jump (P : DissipativeSystem Sq) (α : ℝ)
    (z : Sq × ℝ) :
    (edgeMapWith P.origami P.edgeTarget α z = (P.jumpTargetSquare, Int.fract (z.2 + α)) ∧
      Int.fract (z.2 + α) ∈ P.barrierSet) ∨
    edgeMapWith P.origami P.edgeTarget α z = origamiEdgeMap P.origami α z := by
  rw [edgeMapWith_def, origamiEdgeMap_def]
  by_cases h : (P.origami.σb ^ ⌊z.2 + α⌋.toNat) z.1 = P.barrierSquare ∧
      Int.fract (z.2 + α) ∈ P.barrierSet
  · exact Or.inl ⟨Prod.ext (P.edgeTarget_of_mem h.1 h.2) rfl, h.2⟩
  · exact Or.inr (Prod.ext (P.edgeTarget_of_not_and h) rfl)

private lemma origamiBackwardStep_dissipativeFlow_of_lt (P : DissipativeSystem Sq)
    {α t : ℝ} {k : ℕ} {q : P.SystemDomain} (hh : (k : ℝ) + 1 < t / √(1 + α ^ 2)) :
    ∃ (m : ℕ) (startEdge : Sq × ℝ),
      k ≤ m ∧ startEdge.2 ∈ Ico 0 1 ∧
      ¬ (startEdge.1 = P.origami.σa P.barrierSquare ∧ startEdge.2 ∈ P.barrierSet) ∧
      origamiBackwardStep P.origami α (P.dissipativeFlow α t q.1) =
        (edgeMapWith P.origami P.edgeTarget α)^[m] startEdge := by
  let h := t / √(1 + α ^ 2)
  have hq_dom := mem_systemDomain_iff.mp q.2
  have hnot_lt : ¬ (q.1.2.1 + h < 1) := by dsimp only [h]; linarith [hq_dom.1]
  rw [P.dissipativeFlow_def, flowWithTime_def, flowWithHoriz_def, ite_eq_right hnot_lt]
  let y₁ := Int.fract (q.1.2.2 + α * (1 - q.1.2.1))
  let c₁_edge := (P.origami.σb ^ ⌊q.1.2.2 + α * (1 - q.1.2.1)⌋.toNat) q.1.1
  let startEdge : Sq × ℝ := (P.edgeTarget c₁_edge y₁, y₁)
  let m := ⌊q.1.2.1 + h⌋.toNat - 1
  have hkm : k ≤ m := by
    have hfl : ((k + 1 : ℕ) : ℤ) ≤ ⌊q.1.2.1 + h⌋ :=
      Int.le_floor.mpr (by push_cast; dsimp only [h]; linarith [hq_dom.1])
    dsimp only [m]; omega
  have hy₁_Ico : y₁ ∈ Ico 0 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hafter_Ico : ((edgeMapWith P.origami P.edgeTarget α)^[m] startEdge).2 ∈ Ico 0 1 := by
    cases m with
    | zero => exact hy₁_Ico
    | succ r =>
      rw [Function.iterate_succ_apply', edgeMapWith_def]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hstart_not : ¬ (startEdge.1 = P.origami.σa P.barrierSquare ∧ startEdge.2 ∈ P.barrierSet) :=
    by
    rintro ⟨hc_out, hy_out⟩
    dsimp only [startEdge] at hc_out hy_out
    by_cases hcb : c₁_edge = P.barrierSquare
    · rw [P.edgeTarget_of_mem hcb hy_out] at hc_out; exact P.distinctVertEdge hc_out
    · rw [P.edgeTarget_of_not_and (fun ⟨hc, _⟩ ↦ hcb hc)] at hc_out
      exact hcb (P.origami.σa.injective hc_out)
  exact ⟨m, startEdge, hkm, hy₁_Ico, hstart_not, origamiBackwardStep_flow_right_of_lt P.origami
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hafter_Ico⟩

/-- **Equation (2.2) (`noGoZone_disjoint_flow`)**: for any `α : ℝ`, any subset
`D ⊆ P.noGoZone α`, and any `t > √(1 + α ^ 2)` (`ht : 0 ≤ t`), `D` is disjoint from
`(P.dissipativeFlowDom α t ht) '' D`. -/
theorem noGoZone_disjoint_flow (P : DissipativeSystem Sq) {α : ℝ}
    {D : Set P.SystemDomain} (hD : D ⊆ P.noGoZone α) {t : ℝ} (ht : 0 ≤ t)
    (ht_gt : √(1 + α ^ 2) < t) :
    Disjoint D ((fun q ↦ P.dissipativeFlowDom α t ht q) '' D) := by
  refine disjoint_left.mpr fun p hpD ⟨q, _, hqp⟩ ↦ ?_
  have hp_ng := mem_noGoZone_iff.mp (hD hpD)
  have hh : ((0 : ℕ) : ℝ) + 1 < t / √(1 + α ^ 2) := by
    rw [Nat.cast_zero, zero_add]; exact (one_lt_div (Real.sqrt_pos.mpr (by positivity))).mpr ht_gt
  obtain ⟨m, startEdge, _, _, hstart_not, hback⟩ :=
    origamiBackwardStep_dissipativeFlow_of_lt P (k := 0) hh (q := q)
  rw [show p.1 = P.dissipativeFlow α t q.1 by rw [← hqp, coe_dissipativeFlowDom], hback] at hp_ng
  have hbar_sub : P.openBarrierSet ⊆ P.barrierSet := by
    rw [openBarrierSet_def]; exact interior_subset
  cases m with
  | zero => exact hstart_not ⟨hp_ng.2.1, hbar_sub hp_ng.2.2⟩
  | succ n =>
    rw [Function.iterate_succ_apply'] at hp_ng
    exact edgeMapWith_not_barrier_output P α _ ⟨hp_ng.2.1, hbar_sub hp_ng.2.2⟩

/-- **Step 1 (`noGoZone_subset_transientSet`)**: for `α ≥ 0`, `P.noGoZone α ⊆ P.transientSet α`. -/
theorem noGoZone_subset_transientSet (P : DissipativeSystem Sq) {α : ℝ} (hα : 0 ≤ α) :
    P.noGoZone α ⊆ P.transientSet α := fun _ hp ↦ by
  rw [mem_transientSet_iff, isWanderingPoint_def]
  exact ⟨P.noGoZone α, P.noGoZone_isOpen hα, hp, √(1 + α ^ 2), Real.sqrt_nonneg _,
    fun _ ht ht_gt ↦ P.noGoZone_disjoint_flow Subset.rfl ht ht_gt⟩

private lemma iterate_edgeInv_not_barrier_or_jump (P : DissipativeSystem Sq) (α : ℝ) :
    ∀ {k m : ℕ}, k ≤ m → ∀ {startEdge : Sq × ℝ},
      startEdge.2 ∈ Ico 0 1 →
      ¬ (startEdge.1 = P.origami.σa P.barrierSquare ∧ startEdge.2 ∈ P.barrierSet) →
      (∀ j : ℕ, j < k →
        let w := (origamiEdgeInv P.origami α)^[j]
          ((edgeMapWith P.origami P.edgeTarget α)^[m] startEdge)
        ¬ (w.1 = P.origami.σa P.barrierSquare ∧ w.2 ∈ closure P.barrierSet) ∧
        ¬ (w.1 = P.jumpTargetSquare ∧ w.2 ∈ closure P.barrierSet)) →
      let z := (origamiEdgeInv P.origami α)^[k]
        ((edgeMapWith P.origami P.edgeTarget α)^[m] startEdge)
      ¬ (z.1 = P.origami.σa P.barrierSquare ∧ z.2 ∈ P.openBarrierSet) := by
  intro k
  induction k with
  | zero =>
    intro m _ startEdge _ hstart_not _
    dsimp only
    rintro ⟨hc, hy⟩
    have hbar_sub : P.openBarrierSet ⊆ P.barrierSet := by
      rw [openBarrierSet_def]; exact interior_subset
    cases m with
    | zero => exact hstart_not ⟨hc, hbar_sub hy⟩
    | succ n =>
      rw [Function.iterate_succ_apply'] at hc hy
      exact edgeMapWith_not_barrier_output P α _ ⟨hc, hbar_sub hy⟩
  | succ k ih =>
    intro m hkm startEdge hstart_Ico hstart_not hj_avoid
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
    let w := (edgeMapWith P.origami P.edgeTarget α)^[n] startEdge
    have hw_Ico : w.2 ∈ Ico 0 1 := by
      cases n with
      | zero => exact hstart_Ico
      | succ r =>
        rw [show w = (edgeMapWith P.origami P.edgeTarget α)^[r + 1] startEdge from rfl,
          Function.iterate_succ_apply', edgeMapWith_def]
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hz_eq : (edgeMapWith P.origami P.edgeTarget α)^[n + 1] startEdge =
        edgeMapWith P.origami P.edgeTarget α w := Function.iterate_succ_apply' _ n startEdge
    rcases edgeMapWith_eq_origamiEdgeMap_or_jump P α w with ⟨hjump, hy_bar⟩ | horig
    · have hj0 := (hj_avoid 0 (Nat.zero_lt_succ k)).2
      rw [Function.iterate_zero_apply, hz_eq, hjump] at hj0
      exact False.elim (hj0 ⟨rfl, subset_closure hy_bar⟩)
    · have hstep1 : origamiEdgeInv P.origami α
          ((edgeMapWith P.origami P.edgeTarget α)^[n + 1] startEdge) = w := by
        rw [hz_eq, horig]; exact origamiEdgeInv_origamiEdgeMap P.origami α hw_Ico
      have hih := ih (Nat.le_of_succ_le_succ hkm) hstart_Ico hstart_not fun j hjk ↦ by
        have h := hj_avoid (j + 1) (Nat.succ_lt_succ hjk)
        rwa [Function.iterate_succ_apply (origamiEdgeInv P.origami α) j, hstep1] at h
      dsimp only
      rwa [Function.iterate_succ_apply (origamiEdgeInv P.origami α) k, hstep1]

private lemma reverseFlowLayer_disjoint_flow (P : DissipativeSystem Sq)
    (k : ℕ) {α t : ℝ} (ht : 0 ≤ t) (ht_gt : ((k : ℝ) + 1) * √(1 + α ^ 2) < t) :
    Disjoint (P.reverseFlowLayer α k)
      ((fun q ↦ P.dissipativeFlowDom α t ht q) '' (P.reverseFlowLayer α k)) := by
  refine disjoint_left.mpr fun p ⟨_, hc_eq, hy_mem, hj_all⟩ ⟨q, _, hqp⟩ ↦ ?_
  have hh_gt : (k : ℝ) + 1 < t / √(1 + α ^ 2) :=
    (lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr ht_gt
  obtain ⟨m, startEdge, hkm, hstart_Ico, hstart_not, hback⟩ :=
    origamiBackwardStep_dissipativeFlow_of_lt P hh_gt (q := q)
  have hbh : ∀ j : ℕ, P.backwardHit α j p.1 =
      (origamiEdgeInv P.origami α)^[j] ((edgeMapWith P.origami P.edgeTarget α)^[m] startEdge) :=
    fun j ↦ by
      rw [P.backwardHit_def, show p.1 = P.dissipativeFlow α t q.1 by
        rw [← hqp, coe_dissipativeFlowDom], hback]
  refine iterate_edgeInv_not_barrier_or_jump P α hkm hstart_Ico hstart_not (fun j hjk ↦ ?_) ?_
  · obtain ⟨_, hnb, hna⟩ := hj_all j hjk
    rw [hbh j] at hnb hna; exact ⟨hnb, hna⟩
  · rw [← hbh k]; exact ⟨hc_eq, hy_mem⟩

/-- **Equation (2.3) (`reverseFlowZone_subset_transientSet`)**: for `α ≥ 0`, every point in
`P.reverseFlowZone α` is wandering (`P.reverseFlowZone α ⊆ P.transientSet α`). -/
theorem reverseFlowZone_subset_transientSet (P : DissipativeSystem Sq) {α : ℝ} (hα : 0 ≤ α) :
    P.reverseFlowZone α ⊆ P.transientSet α := by
  rw [P.reverseFlowZone_eq_iUnion_layer α]
  refine iUnion_subset fun k p hp ↦ ?_
  rw [mem_transientSet_iff, isWanderingPoint_def]
  exact ⟨P.reverseFlowLayer α k, P.reverseFlowLayer_isOpen hα k, hp,
    ((k : ℝ) + 1) * √(1 + α ^ 2), by positivity,
    fun t ht ht_gt ↦ P.reverseFlowLayer_disjoint_flow k ht ht_gt⟩

/-- **Equation (2.4) (`recurrentSet_subset_reverseFlowComplement`)**: for `α ≥ 0`,
`P.recurrentSet α ⊆ P.reverseFlowComplement α`. -/
theorem recurrentSet_subset_reverseFlowComplement (P : DissipativeSystem Sq) {α : ℝ} (hα : 0 ≤ α) :
    P.recurrentSet α ⊆ P.reverseFlowComplement α := by
  rw [P.recurrentSet_def, P.reverseFlowComplement_def]
  exact compl_subset_compl.mpr (P.reverseFlowZone_subset_transientSet hα)

/-- Continuity-point forward invariance of `P.recurrentSet α`: if `α ≥ 0`, `t ≥ 0`,
`p ∈ P.recurrentSet α`, and `P.dissipativeFlowDom α t ht` is continuous at `p`, then
`P.dissipativeFlowDom α t ht p ∈ P.recurrentSet α`. -/
theorem recurrentSet_mapsTo_of_continuousAt (P : DissipativeSystem Sq) {α t : ℝ}
    (hα : 0 ≤ α) (ht : 0 ≤ t) {p : P.SystemDomain} (hp : p ∈ P.recurrentSet α)
    (hcont : ContinuousAt (P.dissipativeFlowDom α t ht) p) :
    P.dissipativeFlowDom α t ht p ∈ P.recurrentSet α := by
  rw [mem_recurrentSet_iff] at hp ⊢
  intro hwand
  rw [isWanderingPoint_def] at hwand
  obtain ⟨D, hD_open, hfpD, t₀, ht₀, hdisj⟩ := hwand
  obtain ⟨U, hU_sub, hU_open, hpU⟩ :=
    mem_nhds_iff.mp (hcont.preimage_mem_nhds (hD_open.mem_nhds hfpD))
  refine hp (isWanderingPoint_def P α p |>.mpr ⟨U, hU_open, hpU, t₀, ht₀, fun s hs hs_gt ↦ ?_⟩)
  refine disjoint_left.mpr fun q₁ hq₁U ⟨q₂, hq₂U, hsq⟩ ↦ ?_
  have hcomm : P.dissipativeFlowDom α s hs (P.dissipativeFlowDom α t ht q₂) =
      P.dissipativeFlowDom α t ht q₁ := Subtype.ext <| by
    rw [coe_dissipativeFlowDom, coe_dissipativeFlowDom, P.dissipativeFlow_add hα ht hs q₂.2,
      add_comm t s, ← P.dissipativeFlow_add hα hs ht q₂.2, ← hsq, coe_dissipativeFlowDom,
      coe_dissipativeFlowDom]
  exact disjoint_left.mp (hdisj s hs hs_gt) (hU_sub hq₁U)
    ⟨P.dissipativeFlowDom α t ht q₂, hU_sub hq₂U, hcomm⟩

end DissipativeSystem

end GeneralWanderingAndInvariance

/-! ### Part 3: Modified 2-Square Torus, Synchronization, and Fair Split -/

section TwoSquareModel

/-- The 2-square horizontal torus region `{(0, 0), (1, 0)}` with no internal walls. -/
@[expose]
def twoSquareRegion : Dynamics.PolysquareRegion := ⟨{(0, 0), (1, 0)}, ∅, ∅⟩

lemma twoSquareRegion_def : twoSquareRegion = ⟨{(0, 0), (1, 0)}, ∅, ∅⟩ := rfl

@[simp]
lemma twoSquareRegion_squares : twoSquareRegion.squares = {(0, 0), (1, 0)} := rfl

@[simp]
lemma twoSquareRegion_horizWalls : twoSquareRegion.horizWalls = ∅ := rfl

@[simp]
lemma twoSquareRegion_vertWalls : twoSquareRegion.vertWalls = ∅ := rfl

/-- Left atomic square `(0, 0)` of `twoSquareRegion`. -/
@[expose]
def twoSq0 : twoSquareRegion.squares := ⟨(0, 0), by decide⟩

/-- Right atomic square `(1, 0)` of `twoSquareRegion`. -/
@[expose]
def twoSq1 : twoSquareRegion.squares := ⟨(1, 0), by decide⟩

lemma twoSq0_ne_twoSq1 : twoSq0 ≠ twoSq1 := by decide

lemma twoSquare_cases (c : twoSquareRegion.squares) : c = twoSq0 ∨ c = twoSq1 := by
  rcases c with ⟨z, hz⟩
  simp only [twoSquareRegion_squares, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  exacts [Or.inl rfl, Or.inr rfl]

lemma card_twoSquareRegion_squares : Fintype.card twoSquareRegion.squares = 2 := by
  rw [Fintype.card_coe]; decide

/-- `twoSquareRegion` is a connected `PolysquareRegion`. -/
theorem isConnected_twoSquareRegion : twoSquareRegion.IsConnected := by
  refine Dynamics.PolysquareRegion.isConnected_of_star (c₀ := (0, 0)) (by decide) fun c hc ↦ ?_
  simp only [twoSquareRegion_squares, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  exacts [Relation.ReflTransGen.refl, Relation.ReflTransGen.single (by decide)]

lemma twoSquare_σa_twoSq0 : twoSquareRegion.toOrigami.σa twoSq0 = twoSq1 := by decide
lemma twoSquare_σa_twoSq1 : twoSquareRegion.toOrigami.σa twoSq1 = twoSq0 := by decide
lemma twoSquare_σa_inv_twoSq0 : twoSquareRegion.toOrigami.σa⁻¹ twoSq0 = twoSq1 := by decide
lemma twoSquare_σa_inv_twoSq1 : twoSquareRegion.toOrigami.σa⁻¹ twoSq1 = twoSq0 := by decide

lemma twoSquare_σb_eq_one : twoSquareRegion.toOrigami.σb = 1 := by
  ext c : 1
  rcases twoSquare_cases c with rfl | rfl <;> decide

lemma twoSquare_σb_apply (c : twoSquareRegion.squares) :
    twoSquareRegion.toOrigami.σb c = c := by
  rw [twoSquare_σb_eq_one, Equiv.Perm.one_apply]

lemma twoSquare_σb_pow_apply (n : ℕ) (c : twoSquareRegion.squares) :
    (twoSquareRegion.toOrigami.σb ^ n) c = c := by
  rw [twoSquare_σb_eq_one, one_pow, Equiv.Perm.one_apply]

lemma twoSquare_σb_pow_inv_apply (n : ℕ) (c : twoSquareRegion.squares) :
    (twoSquareRegion.toOrigami.σb ^ n)⁻¹ c = c := by
  rw [twoSquare_σb_eq_one, one_pow, inv_one, Equiv.Perm.one_apply]

/-- Modified 2-square torus `DissipativeSystem` with one-sided barrier `B` on the common vertical
edge separating `twoSq0 = (0, 0)` and `twoSq1 = (1, 0)`, jumping to the left vertical edge `A` of
`twoSq0 = (0, 0)`. -/
@[expose]
def twoSquareSystem (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    DissipativeSystem twoSquareRegion.squares :=
  DissipativeSystem.ofPolysquareRegion twoSquareRegion isConnected_twoSquareRegion
    twoSq0 twoSq0 (Dynamics.Origami.mem_horizStreet_self _ _) (by decide) B hB

lemma twoSquareSystem_origami_eq (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    (twoSquareSystem B hB).origami = twoSquareRegion.toOrigami := rfl

/-- **Key 2-square synchronization lemma**: whenever a vertical-edge crossing occurs at a vertical
coordinate `y' ∈ B`, `(twoSquareSystem B hB).edgeTarget c y' = twoSq0` regardless of which square
`c` the trajectory came from! -/
theorem twoSquareSystem_edgeTarget_sync (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (c : twoSquareRegion.squares) {y' : ℝ} (hy' : y' ∈ B) :
    (twoSquareSystem B hB).edgeTarget c y' = twoSq0 := by
  let P := twoSquareSystem B hB
  rcases twoSquare_cases c with rfl | rfl
  · exact P.edgeTarget_of_mem (c := twoSq0) rfl hy'
  · rw [P.edgeTarget_of_not_and (c := twoSq1) (fun ⟨hc, _⟩ ↦ twoSq0_ne_twoSq1 hc.symm)]
    exact twoSquare_σa_twoSq1

/-- Outside `B`, `(twoSquareSystem B hB).edgeTarget c y'` acts as the horizontal swap `σa`. -/
lemma twoSquareSystem_edgeTarget_of_notMem (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (c : twoSquareRegion.squares) {y' : ℝ} (hy' : y' ∉ B) :
    (twoSquareSystem B hB).edgeTarget c y' = twoSquareRegion.toOrigami.σa c :=
  (twoSquareSystem B hB).edgeTarget_of_not_and (c := c) fun ⟨_, hm⟩ ↦ hy' hm

lemma twoSquare_origamiBackwardStep (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ)
    (c : twoSquareRegion.squares) (x y : ℝ) :
    origamiBackwardStep (twoSquareSystem B hB).origami α (c, x, y) =
      (c, Int.fract (y - α * x)) := by
  rw [origamiBackwardStep_def]
  exact Prod.ext (twoSquare_σb_pow_inv_apply _ c) rfl

lemma fract_fract_sub (a b : ℝ) : Int.fract (Int.fract a - b) = Int.fract (a - b) := by
  have h : Int.fract a - b = a - b + ((-⌊a⌋ : ℤ) : ℝ) := by rw [Int.fract]; push_cast; ring
  rw [h, Int.fract_add_intCast]

lemma fract_fract_add' (a b : ℝ) : Int.fract (Int.fract a + b) = Int.fract (a + b) := by
  have h : Int.fract a + b = a + b + ((-⌊a⌋ : ℤ) : ℝ) := by rw [Int.fract]; push_cast; ring
  rw [h, Int.fract_add_intCast]

private lemma twoSquare_origamiEdgeInv_iterate (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ)
    (j : ℕ) (c : twoSquareRegion.squares) {y₀ : ℝ} (hy₀ : y₀ ∈ Ico 0 1) :
    (origamiEdgeInv (twoSquareSystem B hB).origami α)^[j] (c, y₀) =
      (((twoSquareRegion.toOrigami.σa⁻¹) ^ j) c, Int.fract (y₀ - (j : ℝ) * α)) := by
  change (origamiEdgeInv twoSquareRegion.toOrigami α)^[j] (c, y₀) = _
  induction j with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, Equiv.Perm.one_apply, Nat.cast_zero, zero_mul,
      sub_zero, Int.fract_eq_self.mpr hy₀]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, origamiEdgeInv_def (O := twoSquareRegion.toOrigami)]
    have hc : (twoSquareRegion.toOrigami.σb ^ (-⌊Int.fract (y₀ - (j : ℝ) * α) - α⌋).toNat)⁻¹
        (twoSquareRegion.toOrigami.σa⁻¹ (((twoSquareRegion.toOrigami.σa⁻¹) ^ j) c)) =
        ((twoSquareRegion.toOrigami.σa⁻¹) ^ (j + 1)) c := by
      rw [twoSquare_σb_pow_inv_apply, pow_succ', Equiv.Perm.mul_apply]
    have hy : Int.fract (Int.fract (y₀ - (j : ℝ) * α) - α) =
        Int.fract (y₀ - ((j + 1 : ℕ) : ℝ) * α) := by
      rw [fract_fract_sub, Nat.cast_add, Nat.cast_one]
      congr 1; ring
    exact Prod.ext hc hy

lemma twoSquare_backwardHit_eq (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ)
    (j : ℕ) (q : (twoSquareSystem B hB).PhaseSpace) :
    (twoSquareSystem B hB).backwardHit α j q =
      (((twoSquareRegion.toOrigami.σa⁻¹) ^ j) q.1, Int.fract (q.2.2 - α * q.2.1 - (j : ℝ) * α)) :=
  by
  rcases q with ⟨c, x, y⟩
  let c' : twoSquareRegion.squares := c
  have hstep : origamiBackwardStep (twoSquareSystem B hB).origami α (c', x, y) =
      (c', Int.fract (y - α * x)) := twoSquare_origamiBackwardStep B hB α c' x y
  have hit := twoSquare_origamiEdgeInv_iterate B hB α j c'
    (⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ : Int.fract (y - α * x) ∈ Ico 0 1)
  rw [(twoSquareSystem B hB).backwardHit_def]
  change (origamiEdgeInv (twoSquareSystem B hB).origami α)^[j]
      (origamiBackwardStep (twoSquareSystem B hB).origami α (c', x, y)) = _
  rw [hstep]
  exact hit.trans (Prod.ext rfl (fract_fract_sub _ _))

lemma twoSquare_σa_inv_pow_ne_self (j : ℕ) (c : twoSquareRegion.squares) :
    ((twoSquareRegion.toOrigami.σa⁻¹) ^ j) c = twoSquareRegion.toOrigami.σa⁻¹ c ↔ Odd j := by
  induction j with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, Nat.not_odd_zero, iff_false]
    rcases twoSquare_cases c with rfl | rfl <;> decide
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Nat.odd_add_one, ← ih]
    rcases twoSquare_cases (((twoSquareRegion.toOrigami.σa⁻¹) ^ j) c) with h | h <;>
      rcases twoSquare_cases c with rfl | rfl <;> rw [h] <;> decide

lemma twoSquare_σa_inv_pow_eq_self (j : ℕ) (c : twoSquareRegion.squares) :
    ((twoSquareRegion.toOrigami.σa⁻¹) ^ j) c = c ↔ Even j := by
  rw [← Nat.not_odd_iff_even, ← twoSquare_σa_inv_pow_ne_self j c]
  rcases twoSquare_cases (((twoSquareRegion.toOrigami.σa⁻¹) ^ j) c) with h | h <;>
    rcases twoSquare_cases c with rfl | rfl <;> rw [h] <;> decide

/-- Synchronization sheet selector on `[0, 1)²`: for `(x, y)`, picks `twoSq0` if the first
backward hitting index `k₀` into `interior B` is even (or none exists), and `twoSq1` if `k₀` is
odd. -/
@[expose] noncomputable def syncSheet (B : Set ℝ) (α : ℝ) (x y : ℝ) : twoSquareRegion.squares :=
  by classical
     exact if h : ∃ k : ℕ, Int.fract (y - α * x - (k : ℝ) * α) ∈ interior B then
       if Even (Nat.find h) then twoSq0 else twoSq1
     else twoSq0

lemma syncSheet_def (B : Set ℝ) (α : ℝ) (x y : ℝ) :
    syncSheet B α x y =
      by classical
         exact if h : ∃ k : ℕ, Int.fract (y - α * x - (k : ℝ) * α) ∈ interior B then
           if Even (Nat.find h) then twoSq0 else twoSq1
         else twoSq0 := rfl

/-- Open synchronization core inside `(twoSquareSystem B hB).SystemDomain`: points with `x > 0`
whose ordinary `(-1, -α)` backward geodesic hits `A°` (`jumpTargetSquare` with
`y ∈ openBarrierSet`) before hitting `closure B` or `y = 0`. -/
@[expose] def openSyncCore (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ) :
    Set (twoSquareSystem B hB).SystemDomain :=
  let P := twoSquareSystem B hB
  { p | 0 < p.1.2.1 ∧ ∃ k : ℕ,
    (P.backwardHit α k p.1).1 = P.jumpTargetSquare ∧
    (P.backwardHit α k p.1).2 ∈ P.openBarrierSet ∧
    ∀ j : ℕ, j < k →
      0 < (P.backwardHit α j p.1).2 ∧ (P.backwardHit α j p.1).2 ∉ closure P.barrierSet }

lemma openSyncCore_def (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ) :
    openSyncCore B hB α =
      let P := twoSquareSystem B hB
      { p | 0 < p.1.2.1 ∧ ∃ k : ℕ,
        (P.backwardHit α k p.1).1 = P.jumpTargetSquare ∧
        (P.backwardHit α k p.1).2 ∈ P.openBarrierSet ∧
        ∀ j : ℕ, j < k →
          0 < (P.backwardHit α j p.1).2 ∧ (P.backwardHit α j p.1).2 ∉ closure P.barrierSet } := rfl

lemma mem_openSyncCore_iff {B : Set ℝ} {hB : IsFiniteIntervalUnion B} {α : ℝ}
    {p : (twoSquareSystem B hB).SystemDomain} :
    p ∈ openSyncCore B hB α ↔
      0 < p.1.2.1 ∧ ∃ k : ℕ,
        ((twoSquareSystem B hB).backwardHit α k p.1).1 =
          (twoSquareSystem B hB).jumpTargetSquare ∧
        ((twoSquareSystem B hB).backwardHit α k p.1).2 ∈
          (twoSquareSystem B hB).openBarrierSet ∧
        ∀ j : ℕ, j < k →
          0 < ((twoSquareSystem B hB).backwardHit α j p.1).2 ∧
          ((twoSquareSystem B hB).backwardHit α j p.1).2 ∉
            closure (twoSquareSystem B hB).barrierSet := Iff.rfl

lemma openSyncCore_disjoint_reverseFlowZone (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) :
    Disjoint (openSyncCore B hB α) ((twoSquareSystem B hB).reverseFlowZone α) := by
  let P := twoSquareSystem B hB
  refine disjoint_left.mpr fun p ⟨_, k₁, hc₁, hy₁, hj₁⟩ hp_rfz ↦ ?_
  obtain ⟨_, k₂, hc₂, hy₂, hj₂⟩ := DissipativeSystem.mem_reverseFlowZone_iff.mp hp_rfz
  have hbar_cl : P.openBarrierSet ⊆ closure P.barrierSet := by
    rw [P.openBarrierSet_def]; exact interior_subset.trans subset_closure
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (hj₂ k₁ hlt).2.2 ⟨hc₁, hbar_cl hy₁⟩
  · exact P.distinctVertEdge (hc₁.symm.trans hc₂)
  · exact (hj₁ k₂ hgt).2 (hbar_cl hy₂)

lemma openSyncCore_isOpen (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    {α : ℝ} (hα : 0 ≤ α) : IsOpen (openSyncCore B hB α) := by
  let P := twoSquareSystem B hB
  rw [isOpen_systemDomain_iff]
  intro p ⟨hx_pos, k, hc_eq, hy_mem, hj_all⟩
  obtain ⟨r, hr, hq_all⟩ := DissipativeSystem.backwardHit_local_nbhd P hα hx_pos k hy_mem
    (fun j hj ↦ (hj_all j hj).1) (Avoid := fun _ z ↦ z.2 ∉ closure P.barrierSet)
    fun ⟨j, hjk⟩ ↦ by
      obtain ⟨e₁, he₁, hb₁⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ (hj_all j hjk).2
      exact ⟨e₁, he₁, fun δ hδ hm ↦ hb₁ (Metric.mem_ball.mpr (by
        rwa [Real.dist_eq, add_sub_cancel_left])) hm⟩
  exact ⟨r, hr, fun q hq ↦ let ⟨hqx, hc_q, hy_q, hj_q⟩ := hq_all q hq
    ⟨hqx, k, hc_q.trans hc_eq, hy_q, hj_q⟩⟩

lemma openSyncCore_iff_swap_mem_reverseFlowZone (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) (p : (twoSquareSystem B hB).SystemDomain)
    (hclean : ∀ j : ℕ, 0 < Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∧
      Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∉ frontier B)
    (hhit : ∃ k : ℕ, Int.fract (p.1.2.2 - α * p.1.2.1 - (k : ℝ) * α) ∈ interior B)
    (hx : 0 < p.1.2.1) :
    (p ∈ openSyncCore B hB α ↔ p.1.1 = syncSheet B α p.1.2.1 p.1.2.2) ∧
    (p ∈ (twoSquareSystem B hB).reverseFlowZone α ↔ p.1.1 ≠ syncSheet B α p.1.2.1 p.1.2.2) := by
  classical
  let P := twoSquareSystem B hB
  let k₀ := Nat.find hhit
  have hk₀_mem := Nat.find_spec hhit
  have hk₀_min : ∀ j < k₀, Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∉ closure B :=
    fun j hjk hcl ↦ (hclean j).2 ⟨hcl, Nat.find_min hhit hjk⟩
  have hsync_eq : syncSheet B α p.1.2.1 p.1.2.2 = if Even k₀ then twoSq0 else twoSq1 := by
    dsimp only [syncSheet, k₀]; rw [dite_eq_left hhit]
  have hc_sync_iff : ((twoSquareRegion.toOrigami.σa⁻¹) ^ k₀) p.1.1 = twoSq0 ↔
      p.1.1 = syncSheet B α p.1.2.1 p.1.2.2 := by
    rw [hsync_eq]
    by_cases hev : Even k₀
    · rw [ite_eq_left hev, (twoSquare_σa_inv_pow_eq_self k₀ p.1.1).mpr hev]
    · rw [ite_eq_right hev, (twoSquare_σa_inv_pow_ne_self k₀ p.1.1).mpr
        (Nat.not_even_iff_odd.mp hev)]
      rcases twoSquare_cases p.1.1 with h | h <;> rw [h]
      · rw [twoSquare_σa_inv_twoSq0]
        exact ⟨fun h1 ↦ False.elim (twoSq0_ne_twoSq1 h1.symm),
          fun h1 ↦ False.elim (twoSq0_ne_twoSq1 h1)⟩
      · rw [twoSquare_σa_inv_twoSq1]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hc_rfz_iff : ((twoSquareRegion.toOrigami.σa⁻¹) ^ k₀) p.1.1 = twoSq1 ↔
      p.1.1 ≠ syncSheet B α p.1.2.1 p.1.2.2 := by
    change _ ↔ ¬ (p.1.1 = syncSheet B α p.1.2.1 p.1.2.2); rw [← hc_sync_iff]
    rcases twoSquare_cases (((twoSquareRegion.toOrigami.σa⁻¹) ^ k₀) p.1.1) with h | h <;> rw [h]
    · exact ⟨fun h1 ↦ False.elim (twoSq0_ne_twoSq1 h1), fun h1 ↦ False.elim (h1 rfl)⟩
    · exact ⟨fun _ ↦ twoSq0_ne_twoSq1.symm, fun _ ↦ rfl⟩
  have hbar_cl : P.openBarrierSet ⊆ closure B := by
    rw [P.openBarrierSet_def]; exact interior_subset.trans subset_closure
  have hk_eq {k : ℕ} (hy : (P.backwardHit α k p.1).2 ∈ P.openBarrierSet)
      (hj : ∀ j < k, (P.backwardHit α j p.1).2 ∉ closure B) : k = k₀ := by
    rcases lt_trichotomy k k₀ with hlt | rfl | hgt
    · rw [twoSquare_backwardHit_eq] at hy; exact False.elim (hk₀_min k hlt (hbar_cl hy))
    · rfl
    · have hcl : (P.backwardHit α k₀ p.1).2 ∈ closure B := by
        rw [twoSquare_backwardHit_eq]; exact subset_closure (interior_subset hk₀_mem)
      exact False.elim (hj k₀ hgt hcl)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨_, k, hc, hy, hj⟩
    obtain rfl := hk_eq hy fun j hjk ↦ (hj j hjk).2
    rw [twoSquare_backwardHit_eq] at hc; exact hc_sync_iff.mp hc
  · intro hcs
    refine ⟨hx, k₀, ?_, ?_, fun j hjk ↦ ?_⟩
    · rw [twoSquare_backwardHit_eq]; exact hc_sync_iff.mpr hcs
    · rw [twoSquare_backwardHit_eq, P.openBarrierSet_def]; exact hk₀_mem
    · rw [twoSquare_backwardHit_eq]; exact ⟨(hclean j).1, hk₀_min j hjk⟩
  · intro hp_rfz
    obtain ⟨_, k, hc, hy, hj⟩ := DissipativeSystem.mem_reverseFlowZone_iff.mp hp_rfz
    obtain rfl := hk_eq hy fun j hjk hcl ↦ by
      rcases twoSquare_cases (P.backwardHit α j p.1).1 with hsq | hsq
      · exact (hj j hjk).2.2 ⟨hsq, hcl⟩
      · exact (hj j hjk).2.1 ⟨hsq.trans twoSquare_σa_twoSq0.symm, hcl⟩
    rw [twoSquare_backwardHit_eq] at hc; exact hc_rfz_iff.mp (hc.trans twoSquare_σa_twoSq0)
  · intro hc_ne
    refine DissipativeSystem.mem_reverseFlowZone_iff.mpr ⟨hx, k₀, ?_, ?_, fun j hjk ↦ ?_⟩
    · rw [twoSquare_backwardHit_eq]; exact (hc_rfz_iff.mpr hc_ne).trans twoSquare_σa_twoSq0.symm
    · rw [twoSquare_backwardHit_eq, P.openBarrierSet_def]; exact hk₀_mem
    · rw [twoSquare_backwardHit_eq]
      exact ⟨(hclean j).1, fun ⟨_, hm⟩ ↦ hk₀_min j hjk hm, fun ⟨_, hm⟩ ↦ hk₀_min j hjk hm⟩

lemma openBarrierSet_exists_Ioo {B : Set ℝ} (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) :
    ∃ u v : ℝ, u < v ∧ Ioo u v ⊆ interior B ∧ Ioo u v ⊆ Ioo 0 1 := by
  obtain ⟨y₀, hy₀⟩ := hB_ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  have hm {y : ℝ} (hy : y ∈ Ioo (y₀ - ε / 2) (y₀ + ε / 2)) : y ∈ interior B :=
    hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;>
      linarith [hy.1, hy.2]))
  exact ⟨y₀ - ε / 2, y₀ + ε / 2, by linarith, fun _ hy ↦ hm hy,
    fun _ hy ↦ (interior_mono hB.subset_Ico |>.trans (by rw [interior_Ico])) (hm hy)⟩

lemma twoSquare_uniform_hitting_N0 {B : Set ℝ} (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      (∀ z₀ : ℝ, ∃ k : ℕ, k ≤ N₀ ∧ Int.fract (z₀ - (k : ℝ) * α) ∈ interior B) ∧
      (∀ z₀ : ℝ, ∃ m : ℕ, 1 ≤ m ∧ m ≤ N₀ ∧ Int.fract (z₀ + (m : ℝ) * α) ∈ interior B) := by
  obtain ⟨u, v, huv, hIoo_B, hIoo_01⟩ := openBarrierSet_exists_Ioo hB hB_ne
  obtain ⟨N₁, hN₁⟩ := origamiEdgeInv_uniform_hitting_time Dynamics.Origami.trivial
    Dynamics.Origami.isConnected_trivial hα0 hα () huv hIoo_01
  obtain ⟨N₂, hN₂⟩ := origamiEdgeMap_uniform_hitting_time Dynamics.Origami.trivial
    Dynamics.Origami.isConnected_trivial hα0 hα () huv hIoo_01
  have htriv_inv (n : ℕ) (y₀ : ℝ) (hy₀ : y₀ ∈ Ico 0 1) :
      ((origamiEdgeInv Dynamics.Origami.trivial α)^[n] ((), y₀)).2 =
        Int.fract (y₀ - (n : ℝ) * α) := by
    induction n with
    | zero => simp [Int.fract_eq_self.mpr hy₀]
    | succ n ih =>
      rw [Function.iterate_succ_apply', origamiEdgeInv_def, ih, fract_fract_sub, Nat.cast_add,
        Nat.cast_one, show y₀ - (↑n + 1) * α = y₀ - ↑n * α - α by ring]
  have htriv_map (n : ℕ) (y₀ : ℝ) (hy₀ : y₀ ∈ Ico 0 1) :
      ((origamiEdgeMap Dynamics.Origami.trivial α)^[n] ((), y₀)).2 =
        Int.fract (y₀ + (n : ℝ) * α) := by
    induction n with
    | zero => simp [Int.fract_eq_self.mpr hy₀]
    | succ n ih =>
      rw [Function.iterate_succ_apply', origamiEdgeMap_def, ih, fract_fract_add', Nat.cast_add,
        Nat.cast_one, show y₀ + (↑n + 1) * α = y₀ + ↑n * α + α by ring]
  refine ⟨max (max N₁ N₂) 1, le_max_right _ _, fun z₀ ↦ ?_, fun z₀ ↦ ?_⟩
  · obtain ⟨k, _, hkN, _, hkI⟩ := hN₁ () (Int.fract z₀) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rw [htriv_inv k _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fract_fract_sub] at hkI
    exact ⟨k, hkN.trans ((le_max_left _ _).trans (le_max_left _ _)), hIoo_B hkI⟩
  · obtain ⟨m, hm1, hmN, _, hmI⟩ := hN₂ () (Int.fract z₀) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rw [htriv_map m _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fract_fract_add'] at hmI
    exact ⟨m, hm1, hmN.trans ((le_max_right _ _).trans (le_max_left _ _)), hIoo_B hmI⟩

lemma twoSquare_ae_clean (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ) :
    ∀ᵐ q : ℝ × ℝ ∂(volume.restrict (Ico 0 1 ×ˢ Ico 0 1)),
      0 < q.1 ∧ ∀ j : ℕ, 0 < Int.fract (q.2 - α * q.1 - (j : ℝ) * α) ∧
        Int.fract (q.2 - α * q.1 - (j : ℝ) * α) ∉ frontier B := by
  have hS_cnt : (insert (0 : ℝ) (frontier B)).Countable := (hB.finite_frontier.insert 0).countable
  let bad (j : ℕ) : Set (ℝ × ℝ) :=
    { q | Int.fract (q.2 - α * q.1 - (j : ℝ) * α) ∈ insert (0 : ℝ) (frontier B) }
  have hbad_null (j : ℕ) : (volume : Measure (ℝ × ℝ)) (bad j) = 0 := by
    let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
      { toFun := fun q ↦ (q.1, q.2 - α * q.1 - (j : ℝ) * α)
        invFun := fun q ↦ (q.1, q.2 + α * q.1 + (j : ℝ) * α)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp only; ring)
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by dsimp only; ring)
        measurable_toFun := measurable_fst.prodMk
          ((measurable_snd.sub (measurable_const.mul measurable_fst)).sub measurable_const)
        measurable_invFun := measurable_fst.prodMk
          ((measurable_snd.add (measurable_const.mul measurable_fst)).add measurable_const) }
    have hpre : bad j = e ⁻¹' (univ ×ˢ (Int.fract ⁻¹' insert (0 : ℝ) (frontier B))) := by
      ext ⟨x, y⟩; simp [bad, e]
    have hfr_cnt : (Int.fract ⁻¹' insert (0 : ℝ) (frontier B)).Countable :=
      (hS_cnt.biUnion fun y _ ↦ Set.countable_iUnion fun k : ℤ ↦
        Set.countable_singleton (y + (k : ℝ))).mono fun x hx ↦
          mem_biUnion (mem_preimage.mp hx) (mem_iUnion.mpr
            ⟨⌊x⌋, show x ∈ ({Int.fract x + (⌊x⌋ : ℝ)} : Set ℝ) from (Int.fract_add_floor x).symm⟩)
    have hmp : MeasurePreserving e volume volume := ⟨e.measurable, by
      ext s hs
      rw [Measure.map_apply e.measurable hs, Measure.volume_eq_prod,
        Measure.prod_apply (e.measurable hs)]
      have hslice (x : ℝ) : (volume : Measure ℝ) (Prod.mk x ⁻¹' (e ⁻¹' s)) =
          (volume : Measure ℝ) (Prod.mk x ⁻¹' s) := by
        rw [show Prod.mk x ⁻¹' (e ⁻¹' s) =
            (· + (-(α * x + (j : ℝ) * α))) ⁻¹' (Prod.mk x ⁻¹' s) from by
          ext y; simp only [mem_preimage, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]; ring_nf,
          measure_preimage_add_right]
      simp_rw [hslice]; rw [← Measure.prod_apply hs]⟩
    rw [hpre, hmp.measure_preimage
      (MeasurableSet.univ.prod hfr_cnt.measurableSet).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, hfr_cnt.measure_zero, mul_zero]
  have hbad0 : (volume : Measure (ℝ × ℝ)) ({ q : ℝ × ℝ | q.1 = 0 }) = 0 := by
    rw [show { q : ℝ × ℝ | q.1 = 0 } = ({0} : Set ℝ) ×ˢ univ from by ext ⟨_, _⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hunion_null := measure_union_null hbad0 (measure_iUnion_null hbad_null)
  have hbad_ae : ∀ᵐ q : ℝ × ℝ ∂(volume.restrict (Ico 0 1 ×ˢ Ico 0 1)),
      q ∉ ({ q : ℝ × ℝ | q.1 = 0 } ∪ ⋃ j : ℕ, bad j) :=
    ae_restrict_of_ae (ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hunion_null))
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico), hbad_ae] with q hqI hq
  rw [mem_union, not_or] at hq
  refine ⟨lt_of_le_of_ne hqI.1.1 (Ne.symm hq.1), fun j ↦ ?_⟩
  have hnj : Int.fract (q.2 - α * q.1 - (j : ℝ) * α) ∉ insert (0 : ℝ) (frontier B) :=
    fun hm ↦ hq.2 (mem_iUnion.mpr ⟨j, hm⟩)
  rw [mem_insert_iff, not_or] at hnj
  exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hnj.1), hnj.2⟩

lemma twoSquare_proj_map_phaseMeasure (B : Set ℝ) (hB : IsFiniteIntervalUnion B) :
    (twoSquareSystem B hB).phaseMeasure.map
        (fun p : (twoSquareSystem B hB).SystemDomain ↦ p.1.2) =
      (2 : ℝ≥0∞) • (volume.restrict (Ico 0 1 ×ˢ Ico 0 1)) := by
  let P := twoSquareSystem B hB
  let proj : P.SystemDomain → ℝ × ℝ := fun p ↦ p.1.2
  have hproj : Measurable proj := measurable_snd.comp measurable_subtype_coe
  ext S hSm
  rw [Measure.map_apply hproj hSm, P.phaseMeasure_apply, smul_apply, smul_eq_mul,
    Measure.restrict_apply hSm]
  have himg : Subtype.val '' (proj ⁻¹' S) = univ ×ˢ (S ∩ (Ico 0 1 ×ˢ Ico 0 1)) := by
    ext ⟨c, x, y⟩
    simp only [proj, mem_image, mem_preimage, Subtype.exists,
      DissipativeSystem.mem_systemDomain_iff, mem_prod, mem_univ, true_and, mem_inter_iff, mem_Ico]
    constructor
    · rintro ⟨p', hdom, hxS, rfl⟩
      exact ⟨hxS, ⟨hdom.1, hdom.2.1⟩, ⟨hdom.2.2.1, hdom.2.2.2⟩⟩
    · rintro ⟨hxS, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      exact ⟨(c, x, y), ⟨hx0, hx1, hy0, hy1⟩, hxS, rfl⟩
  rw [himg, Measure.prod_prod, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe, show Fintype.card twoSquareRegion.squares = 2 from
      card_twoSquareRegion_squares]
  rfl

lemma twoSquare_phaseMeasure_clean (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ) :
    ∀ᵐ p : (twoSquareSystem B hB).SystemDomain ∂(twoSquareSystem B hB).phaseMeasure,
      0 < p.1.2.1 ∧ ∀ j : ℕ, 0 < Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∧
        Int.fract (p.1.2.2 - α * p.1.2.1 - (j : ℝ) * α) ∉ frontier B := by
  let P := twoSquareSystem B hB
  let Good : Set (ℝ × ℝ) := { q | 0 < q.1 } ∩
    ⋂ j : ℕ, ({ q | 0 < Int.fract (q.2 - α * q.1 - (j : ℝ) * α) } ∩
      { q | Int.fract (q.2 - α * q.1 - (j : ℝ) * α) ∉ frontier B })
  have hm_set : MeasurableSet Good := by
    refine (measurableSet_lt measurable_const measurable_fst).inter (MeasurableSet.iInter fun j ↦
      (measurableSet_lt measurable_const (measurable_fract.comp
        ((measurable_snd.sub (measurable_const.mul measurable_fst)).sub measurable_const))).inter
        (hB.finite_frontier.countable.measurableSet.compl.preimage (measurable_fract.comp
          ((measurable_snd.sub (measurable_const.mul measurable_fst)).sub measurable_const))))
  have hclean_null : (volume.restrict (Ico 0 1 ×ˢ Ico 0 1)) Goodᶜ = 0 := by
    refine ae_iff.mp ?_
    filter_upwards [twoSquare_ae_clean B hB α] with q hq
    exact ⟨hq.1, mem_iInter.mpr hq.2⟩
  have hmap_null : (P.phaseMeasure.map (fun p : P.SystemDomain ↦ p.1.2)) Goodᶜ = 0 := by
    rw [twoSquare_proj_map_phaseMeasure B hB, smul_apply, smul_eq_mul, hclean_null, mul_zero]
  have hpre : P.phaseMeasure ((Prod.snd ∘ Subtype.val) ⁻¹' Goodᶜ) = 0 := by
    rwa [← Measure.map_apply (measurable_snd.comp measurable_subtype_coe) hm_set.compl]
  rw [ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hpre
  intro hgood
  exact hp ⟨hgood.1, fun j ↦ mem_iInter.mp hgood.2 j⟩

lemma twoSquare_edgeMapWith_sync_step (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (α : ℝ) (c : twoSquareRegion.squares) (y : ℝ) :
    ((edgeMapWith (twoSquareSystem B hB).origami (twoSquareSystem B hB).edgeTarget α (c, y)).1 =
      by classical exact if Int.fract (y + α) ∈ B then twoSq0 else
        twoSquareRegion.toOrigami.σa c) ∧
    (edgeMapWith (twoSquareSystem B hB).origami (twoSquareSystem B hB).edgeTarget α (c, y)).2 =
      Int.fract (y + α) := by
  classical
  have hσ : (((twoSquareSystem B hB).origami.σb ^ ⌊y + α⌋.toNat) c) = c :=
    twoSquare_σb_pow_apply _ _
  rw [edgeMapWith_def]
  dsimp only
  rw [hσ]
  refine ⟨?_, rfl⟩
  by_cases hyB : Int.fract (y + α) ∈ B
  · rw [twoSquareSystem_edgeTarget_sync B hB c hyB]
    exact (ite_eq_left_iff.mpr fun h ↦ (h hyB).elim).symm
  · rw [twoSquareSystem_edgeTarget_of_notMem B hB c hyB]
    exact (ite_eq_right_iff.mpr fun h ↦ (hyB h).elim).symm

lemma twoSquare_flow_eventual_sync (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (p : (twoSquareSystem B hB).SystemDomain) :
    ∃ t₁ : ℝ, 0 ≤ t₁ ∧
      ∀ t ≥ t₁, ∀ ht : 0 ≤ t,
        let q := (twoSquareSystem B hB).dissipativeFlowDom α t ht p
        (0 < q.1.2.1 → q ∈ openSyncCore B hB α) ∧
        (q.1.2.1 = 0 → ∀ r > 0, ∃ q' ∈ surfaceBall (twoSquareSystem B hB) q r,
          q' ∈ openSyncCore B hB α) := by
  classical
  let P := twoSquareSystem B hB
  let y₁_tot := p.1.2.2 + α * (1 - p.1.2.1)
  let badIdx : Set ℕ := { k : ℕ | Int.fract (y₁_tot + (k : ℝ) * α) ∈ insert (0 : ℝ) (frontier B) }
  have hbad_fin : badIdx.Finite := by
    refine (hB.finite_frontier.insert 0).preimage fun k₁ _ k₂ _ heq ↦ ?_
    by_contra hne
    refine Dynamics.fract_intCast_mul_ne_of_ne hα (by omega : (k₁ : ℤ) ≠ k₂) ?_
    rw [show (((k₁ : ℤ) : ℝ) * α) = (y₁_tot + (k₁ : ℝ) * α) - y₁_tot by push_cast; ring,
      show (((k₂ : ℤ) : ℝ) * α) = (y₁_tot + (k₂ : ℝ) * α) - y₁_tot by push_cast; ring,
      ← fract_fract_sub (y₁_tot + (k₁ : ℝ) * α), ← fract_fract_sub (y₁_tot + (k₂ : ℝ) * α)]
    exact congrArg (fun u ↦ Int.fract (u - y₁_tot)) heq
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, ∀ k : ℕ, K₁ ≤ k → k ∉ badIdx := by
    by_cases hne : badIdx.Nonempty
    · obtain ⟨M, hM⟩ := hbad_fin.bddAbove; exact ⟨M + 1, fun k hk hm ↦ by linarith [hM hm]⟩
    · exact ⟨0, fun k _ hm ↦ hne ⟨k, hm⟩⟩
  obtain ⟨N₀, _, _, hN₀_fwd⟩ := twoSquare_uniform_hitting_N0 hB hB_ne hα0 hα
  obtain ⟨m, hm1, _, hm_int⟩ := hN₀_fwd (y₁_tot + (K₁ : ℝ) * α)
  have hm_hit : Int.fract (y₁_tot + ((K₁ + m : ℕ) : ℝ) * α) ∈ interior B := by
    rwa [Nat.cast_add, add_mul, ← add_assoc]
  let k₀ : ℕ := K₁ + m
  have hden : 0 < √(1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨((k₀ : ℝ) + 1) * √(1 + α ^ 2), by positivity, fun t ht_ge ht ↦ ?_⟩
  let q := P.dissipativeFlowDom α t ht p
  have hp_dom := DissipativeSystem.mem_systemDomain_iff.mp p.2
  have hh_ge : (k₀ : ℝ) + 1 ≤ t / √(1 + α ^ 2) := (le_div_iff₀ hden).mpr ht_ge
  have hnot_lt : ¬ (p.1.2.1 + t / √(1 + α ^ 2) < 1) := by linarith [hp_dom.1]
  have hfl_ge : k₀ + 1 ≤ ⌊p.1.2.1 + t / √(1 + α ^ 2)⌋.toNat := by
    have h1 : ((k₀ + 1 : ℕ) : ℤ) ≤ ⌊p.1.2.1 + t / √(1 + α ^ 2)⌋ :=
      Int.le_floor.mpr (by push_cast; linarith [hp_dom.1])
    omega
  let startEdge : twoSquareRegion.squares × ℝ :=
    (P.edgeTarget ((P.origami.σb ^ ⌊y₁_tot⌋.toNat) p.1.1) (Int.fract y₁_tot), Int.fract y₁_tot)
  let M_step := ⌊p.1.2.1 + t / √(1 + α ^ 2)⌋.toNat - 1
  have hk₀_le_M : k₀ ≤ M_step := by dsimp only [M_step]; omega
  let afterSteps := (edgeMapWith P.origami P.edgeTarget α)^[M_step] startEdge
  have hq_eq : q.1 =
      ((P.origami.σb ^ ⌊afterSteps.2 + α * Int.fract (p.1.2.1 + t / √(1 + α ^ 2))⌋.toNat)
        afterSteps.1, Int.fract (p.1.2.1 + t / √(1 + α ^ 2)),
        Int.fract (afterSteps.2 + α * Int.fract (p.1.2.1 + t / √(1 + α ^ 2)))) := by
    change P.dissipativeFlow α t p.1 = _
    rw [P.dissipativeFlow_def, flowWithTime_def, flowWithHoriz_def, ite_eq_right hnot_lt]
  have hy_edge (n : ℕ) :
      ((edgeMapWith P.origami P.edgeTarget α)^[n] startEdge).2 =
        Int.fract (y₁_tot + (n : ℝ) * α) := by
    induction n with
    | zero => simp [startEdge]
    | succ n ih =>
      rw [Function.iterate_succ_apply', edgeMapWith_def, ih, fract_fract_add', Nat.cast_add,
        Nat.cast_one, show y₁_tot + (↑n + 1) * α = y₁_tot + ↑n * α + α by ring]
  have h_sync_step (n : ℕ) (hn1 : 1 ≤ n)
      (hhit : Int.fract (y₁_tot + (n : ℝ) * α) ∈ interior B) :
      ((edgeMapWith P.origami P.edgeTarget α)^[n] startEdge).1 = twoSq0 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hr, Function.iterate_succ_apply']
    have hr1 := (twoSquare_edgeMapWith_sync_step B hB α
      ((edgeMapWith P.origami P.edgeTarget α)^[r] startEdge).1
      ((edgeMapWith P.origami P.edgeTarget α)^[r] startEdge).2).1
    have hsync : Int.fract (((edgeMapWith P.origami P.edgeTarget α)^[r] startEdge).2 + α) ∈ B := by
      rw [hy_edge r, fract_fract_add', show y₁_tot + (r : ℝ) * α + α = y₁_tot + (n : ℝ) * α by
        rw [hr]; push_cast; ring]
      exact interior_subset hhit
    exact hr1.trans (ite_eq_left hsync)
  let n₀ := M_step - k₀
  let S : Set ℕ := { k : ℕ | k ≤ n₀ ∧
    Int.fract (y₁_tot + ((M_step - k : ℕ) : ℝ) * α) ∈ interior B }
  have hS_ne : S.Nonempty := ⟨n₀, le_rfl, by
    rwa [show M_step - n₀ = k₀ by dsimp only [n₀]; omega]⟩
  let k_min := Nat.find hS_ne
  have hk_spec : k_min ≤ n₀ ∧ Int.fract (y₁_tot + ((M_step - k_min : ℕ) : ℝ) * α) ∈ interior B :=
    Nat.find_spec hS_ne
  have hk_min_prop : ∀ j < k_min,
      Int.fract (y₁_tot + ((M_step - j : ℕ) : ℝ) * α) ∉ insert (0 : ℝ) (frontier B) ∧
      Int.fract (y₁_tot + ((M_step - j : ℕ) : ℝ) * α) ∉ closure B := fun j hj ↦ by
    have hj_le : j ≤ n₀ := (Nat.le_of_lt hj).trans hk_spec.1
    have hnb := hK₁ (M_step - j) (by dsimp only [n₀] at hj_le; omega)
    exact ⟨hnb, fun hcl ↦ hnb (Or.inr ⟨hcl, fun hm ↦ Nat.find_min hS_ne hj ⟨hj_le, hm⟩⟩)⟩
  have h_eq_all : ∀ j ≤ k_min,
      (origamiEdgeInv P.origami α)^[j] afterSteps =
        (edgeMapWith P.origami P.edgeTarget α)^[M_step - j] startEdge := fun j hj ↦ by
    induction j with
    | zero => rw [Function.iterate_zero_apply, Nat.sub_zero]
    | succ j ih =>
      have hj_le_n : j + 1 ≤ n₀ := hj.trans hk_spec.1
      have hstep_idx : M_step - j = (M_step - (j + 1)) + 1 := by
        dsimp only [n₀] at hj_le_n; omega
      rw [Function.iterate_succ_apply', ih (Nat.le_of_lt hj), hstep_idx,
        Function.iterate_succ_apply']
      have hw_Ico : ((edgeMapWith P.origami P.edgeTarget α)^[M_step - (j + 1)] startEdge).2 ∈
          Ico 0 1 := by rw [hy_edge]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hnotB :
          Int.fract (((edgeMapWith P.origami P.edgeTarget α)^[M_step - (j + 1)] startEdge).2 + α)
            ∉ B := by
        rw [hy_edge, fract_fract_add',
          show y₁_tot + ((M_step - (j + 1) : ℕ) : ℝ) * α + α =
            y₁_tot + (((M_step - (j + 1)) + 1 : ℕ) : ℝ) * α by push_cast; ring, ← hstep_idx]
        exact fun hm ↦ (hk_min_prop j hj).2 (subset_closure hm)
      have h_edge : edgeMapWith P.origami P.edgeTarget α
          ((edgeMapWith P.origami P.edgeTarget α)^[M_step - (j + 1)] startEdge) =
          origamiEdgeMap P.origami α
            ((edgeMapWith P.origami P.edgeTarget α)^[M_step - (j + 1)] startEdge) := by
        rw [edgeMapWith_def, origamiEdgeMap_def]
        exact Prod.ext (P.edgeTarget_of_not_and fun ⟨_, hm⟩ ↦ hnotB hm) rfl
      rw [h_edge]; exact origamiEdgeInv_origamiEdgeMap P.origami α hw_Ico
  have hkc : ((origamiEdgeInv P.origami α)^[k_min] afterSteps).1 = twoSq0 := by
    rw [h_eq_all k_min le_rfl]; exact h_sync_step (M_step - k_min) (by
      have hk1 := hk_spec.1; dsimp only [n₀] at hk1; dsimp only [k₀] at *; omega) hk_spec.2
  have hky : ((origamiEdgeInv P.origami α)^[k_min] afterSteps).2 ∈ interior B := by
    rw [h_eq_all k_min le_rfl, hy_edge]; exact hk_spec.2
  have hj_all : ∀ j < k_min, 0 < ((origamiEdgeInv P.origami α)^[j] afterSteps).2 ∧
      ((origamiEdgeInv P.origami α)^[j] afterSteps).2 ∉ closure B := fun j hj ↦ by
    rw [h_eq_all j (Nat.le_of_lt hj), hy_edge]
    have hnb := (hk_min_prop j hj).1; rw [mem_insert_iff, not_or] at hnb
    exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hnb.1), (hk_min_prop j hj).2⟩
  have hafter_Ico : afterSteps.2 ∈ Ico 0 1 := by
    rw [hy_edge]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hq_c : q.1.1 = afterSteps.1 := by
    have hq1 : q.1 = _ := hq_eq
    rw [hq1, twoSquareSystem_origami_eq]; exact twoSquare_σb_pow_apply _ _
  have hback_q : origamiBackwardStep P.origami α q.1 = afterSteps := by
    rw [hq_eq]
    have h1 := DissipativeSystem.origamiBackwardStep_flow_right_of_lt P.origami
      (α := α) (x := Int.fract (p.1.2.1 + t / √(1 + α ^ 2)))
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hafter_Ico (c := afterSteps.1)
    have hσ : (P.origami.σb ^
        ⌊afterSteps.2 + α * Int.fract (p.1.2.1 + t / √(1 + α ^ 2))⌋.toNat) afterSteps.1 =
        afterSteps.1 := twoSquare_σb_pow_apply _ _
    rw [hσ] at h1 ⊢
    exact h1
  refine ⟨fun hqx_pos ↦ ⟨hqx_pos, k_min, ?_, ?_, fun j hjk ↦ ?_⟩, fun hqx_zero r hr ↦ ?_⟩
  · rw [P.backwardHit_def, hback_q]; exact hkc
  · rw [P.backwardHit_def, hback_q, P.openBarrierSet_def]; exact hky
  · rw [P.backwardHit_def, hback_q]; exact hj_all j hjk
  · have hq_dom := DissipativeSystem.mem_systemDomain_iff.mp q.2
    let δ := min (r / (2 * (1 + α))) (min (1 / 2 : ℝ) (1 - q.1.2.2) / (2 * (1 + α)))
    have hδ_pos : 0 < δ := lt_min (by positivity)
      (div_pos (lt_min (by norm_num) (sub_pos.mpr hq_dom.2.2.2)) (by positivity))
    have hδ_lt1 : δ < 1 := by
      have hle : δ ≤ (1 / 2 : ℝ) / (2 * (1 + α)) :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
      linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : 1 ≤ 2 * (1 + α))]
    have hα_div : α / (2 * (1 + α)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have hδ_y : α * δ < 1 - q.1.2.2 := by
      have hle : δ ≤ (1 - q.1.2.2) / (2 * (1 + α)) :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
      have h2 := mul_le_mul_of_nonneg_left hle hα0.le
      rw [show α * ((1 - q.1.2.2) / (2 * (1 + α))) = (1 - q.1.2.2) * (α / (2 * (1 + α)))
        by ring] at h2
      nlinarith [sub_pos.mpr hq_dom.2.2.2]
    let q' : P.SystemDomain := ⟨(q.1.1, δ, q.1.2.2 + α * δ),
      DissipativeSystem.mem_systemDomain_iff.mpr
        ⟨hδ_pos.le, hδ_lt1, add_nonneg hq_dom.2.2.1 (mul_nonneg hα0.le hδ_pos.le), by linarith⟩⟩
    have hq'_ball : q' ∈ surfaceBall P q r := by
      refine Or.inl ⟨rfl, max_lt ?_ ?_⟩
      · rw [Real.dist_eq, hqx_zero, sub_zero, abs_of_pos hδ_pos]
        have h1 : δ ≤ r / (2 * (1 + α)) := min_le_left _ _
        have h2 : r / (2 * (1 + α)) < r := by rw [div_lt_iff₀ (by positivity)]; nlinarith
        linarith
      · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (mul_pos hα0 hδ_pos)]
        have h1 : α * δ ≤ α * (r / (2 * (1 + α))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hα0.le
        rw [show α * (r / (2 * (1 + α))) = r * (α / (2 * (1 + α))) by ring] at h1
        nlinarith
    have hq'_back : origamiBackwardStep P.origami α q'.1 = afterSteps := by
      have h1 : q.1.2.2 = afterSteps.2 := by
        have h0 : q.1.2.2 = Int.fract (afterSteps.2 + α * q.1.2.1) := by rw [hq_eq]
        rwa [hqx_zero, mul_zero, add_zero, Int.fract_eq_self.mpr hafter_Ico] at h0
      have h1_back : origamiBackwardStep twoSquareRegion.toOrigami α
          (afterSteps.1, δ, afterSteps.2 + α * δ) = afterSteps := by
        rw [origamiBackwardStep_def, twoSquare_σb_pow_inv_apply,
          show afterSteps.2 + α * δ - α * δ = afterSteps.2 by ring,
          Int.fract_eq_self.mpr hafter_Ico]
      change origamiBackwardStep P.origami α (q.1.1, δ, q.1.2.2 + α * δ) = afterSteps
      rw [h1, hq_c, twoSquareSystem_origami_eq]; exact h1_back
    refine ⟨q', hq'_ball, hδ_pos, k_min, ?_, ?_, fun j hjk ↦ ?_⟩
    · rw [P.backwardHit_def, hq'_back]; exact hkc
    · rw [P.backwardHit_def, hq'_back, P.openBarrierSet_def]; exact hky
    · rw [P.backwardHit_def, hq'_back]; exact hj_all j hjk

lemma openSyncCore_sheet_unique (B : Set ℝ) (hB : IsFiniteIntervalUnion B) (α : ℝ)
    {p₁ p₂ : (twoSquareSystem B hB).SystemDomain}
    (hp₁ : p₁ ∈ openSyncCore B hB α) (hp₂ : p₂ ∈ openSyncCore B hB α)
    (hxy : p₁.1.2 = p₂.1.2) : p₁ = p₂ := by
  let P := twoSquareSystem B hB
  rcases hp₁ with ⟨_, k₁, hc₁, hy₁, hj₁⟩
  rcases hp₂ with ⟨_, k₂, hc₂, hy₂, hj₂⟩
  have hbar_cl : P.openBarrierSet ⊆ closure B := by
    rw [P.openBarrierSet_def]; exact interior_subset.trans subset_closure
  have hkk : k₁ = k₂ := by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · rw [twoSquare_backwardHit_eq, hxy] at hy₁
      have h := (hj₂ k₁ hlt).2
      rw [twoSquare_backwardHit_eq] at h
      exact False.elim (h (hbar_cl hy₁))
    · rfl
    · rw [twoSquare_backwardHit_eq] at hy₂
      have h := (hj₁ k₂ hgt).2
      rw [twoSquare_backwardHit_eq, hxy] at h
      exact False.elim (h (hbar_cl hy₂))
  subst hkk; rw [twoSquare_backwardHit_eq] at hc₁ hc₂
  have hc_perm : ((twoSquareRegion.toOrigami.σa⁻¹) ^ k₁) p₁.1.1 =
      ((twoSquareRegion.toOrigami.σa⁻¹) ^ k₁) p₂.1.1 := hc₁.trans hc₂.symm
  exact Subtype.ext (Prod.ext (((twoSquareRegion.toOrigami.σa⁻¹) ^ k₁).injective hc_perm) hxy)

lemma openSyncCore_subset_recurrentSet (B : Set ℝ) (hB : IsFiniteIntervalUnion B)
    (hB_ne : (interior B).Nonempty) {α : ℝ} (hα0 : 0 < α) (hα : Irrational α) :
    openSyncCore B hB α ⊆ (twoSquareSystem B hB).recurrentSet α := by
  let P := twoSquareSystem B hB
  intro p hp_sync hwand
  rw [DissipativeSystem.mem_transientSet_iff, DissipativeSystem.isWanderingPoint_def] at hwand
  obtain ⟨D, hD_open, hpD, t₀, ht₀, hdisj⟩ := hwand
  have hU_open : IsOpen (D ∩ openSyncCore B hB α) := hD_open.inter (openSyncCore_isOpen B hB hα0.le)
  have hU_pos : 0 < P.phaseMeasure (D ∩ openSyncCore B hB α) :=
    phaseMeasure_pos_of_isOpen_nonempty hU_open ⟨p, hpD, hp_sync⟩
  obtain ⟨q, ⟨hqD, hq_sync⟩, hq_clean⟩ :
      ∃ q ∈ D ∩ openSyncCore B hB α,
        0 < q.1.2.1 ∧ ∀ j : ℕ, 0 < Int.fract (q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α) ∧
          Int.fract (q.1.2.2 - α * q.1.2.1 - (j : ℝ) * α) ∉ frontier B := by
    by_contra! hno
    refine hU_pos.ne' (measure_mono_null (fun q hq ↦ ?_)
      (ae_iff.mp (twoSquare_phaseMeasure_clean B hB α)))
    intro hgood
    have ⟨j, hj⟩ := hno q hq hgood.1
    exact (hgood.2 j).2 (hj (hgood.2 j).1)
  obtain ⟨r, hr, hr_sub⟩ := isOpen_systemDomain_iff.mp hU_open q ⟨hqD, hq_sync⟩
  have hqd := DissipativeSystem.mem_systemDomain_iff.mp q.2
  let ε := min (r / 2) (1 - q.1.2.2)
  have hε_pos : 0 < ε := lt_min (by positivity) (sub_pos.mpr hqd.2.2.2)
  obtain ⟨t₁, ht₁, hsync⟩ := twoSquare_flow_eventual_sync B hB hB_ne hα0 hα q
  obtain ⟨m, _, hm_gt, _, hm_y⟩ : ∃ m : ℕ, 1 ≤ m ∧
      (t₀ + t₁ < (m : ℝ) * √(1 + α ^ 2)) ∧
      ((q.1.2.1, Int.fract (q.1.2.2 + (m : ℝ) * α)) ∈
        {q.1.2.1} ×ˢ Ioo q.1.2.2 (q.1.2.2 + ε)) := by
    have hden : 0 < √(1 + α ^ 2) := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((t₀ + t₁) / √(1 + α ^ 2))
    obtain ⟨n, _, hn_mem⟩ := origamiEdgeMap_exists_iterate_mem Dynamics.Origami.trivial
      Dynamics.Origami.isConnected_trivial hα0 hα () ()
      (y₀ := Int.fract (q.1.2.2 + ((M₀ + 1 : ℕ) : ℝ) * α))
      (u := q.1.2.2) (v := q.1.2.2 + ε)
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hqd.2.2.1 (by linarith)
      (by linarith [min_le_right (r / 2) (1 - q.1.2.2)])
    have hid (k : ℕ) (y₀ : ℝ) (hy₀ : y₀ ∈ Ico 0 1) :
        ((origamiEdgeMap Dynamics.Origami.trivial α)^[k] ((), y₀)).2 =
          Int.fract (y₀ + (k : ℝ) * α) := by
      induction k with
      | zero => simp [Int.fract_eq_self.mpr hy₀]
      | succ k ih => rw [Function.iterate_succ_apply', origamiEdgeMap_def, ih, fract_fract_add',
          Nat.cast_add, Nat.cast_one, show y₀ + (↑k + 1) * α = y₀ + ↑k * α + α by ring]
    have htriv := hid n (Int.fract (q.1.2.2 + ((M₀ + 1 : ℕ) : ℝ) * α))
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rw [fract_fract_add', show q.1.2.2 + ((M₀ + 1 : ℕ) : ℝ) * α + (n : ℝ) * α =
      q.1.2.2 + ((M₀ + 1 + n : ℕ) : ℝ) * α by push_cast; ring] at htriv
    refine ⟨M₀ + 1 + n, by omega, (div_lt_iff₀ hden).mp ?_, rfl, ?_⟩
    · have : (M₀ : ℝ) < ((M₀ + 1 + n : ℕ) : ℝ) := by exact_mod_cast (by omega : M₀ < M₀ + 1 + n)
      linarith
    · change Int.fract (q.1.2.2 + ((M₀ + 1 + n : ℕ) : ℝ) * α) ∈ Ioo q.1.2.2 (q.1.2.2 + ε)
      rw [← htriv]; exact hn_mem.2
  let t : ℝ := (m : ℝ) * √(1 + α ^ 2)
  have ht_nonneg : 0 ≤ t := by positivity
  let qt := P.dissipativeFlowDom α t ht_nonneg q
  have htor : (Int.fract qt.1.2.1, Int.fract qt.1.2.2) =
      (Int.fract (q.1.2.1 + (m : ℝ)), Int.fract (q.1.2.2 + α * (m : ℝ))) := by
    have h1 := toUnitTorus_flowWithHoriz P.origami P.edgeTarget (α := α) (p := q.1)
      (h := t / √(1 + α ^ 2)) (div_nonneg ht_nonneg (Real.sqrt_nonneg _)) ⟨hqd.1, hqd.2.1⟩
    have hdiv : t / √(1 + α ^ 2) = (m : ℝ) :=
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'
    change (Int.fract (P.dissipativeFlow α t q.1).2.1, Int.fract (P.dissipativeFlow α t q.1).2.2) =
      _
    rw [P.dissipativeFlow_def, flowWithTime_def, hdiv]
    rw [hdiv] at h1
    exact h1
  have hqtd := DissipativeSystem.mem_systemDomain_iff.mp qt.2
  have hqx_eq : qt.1.2.1 = q.1.2.1 := by
    have h1 := congrArg Prod.fst htor
    rwa [Int.fract_eq_self.mpr ⟨hqtd.1, hqtd.2.1⟩,
      show q.1.2.1 + (m : ℝ) = q.1.2.1 + ((m : ℤ) : ℝ) by push_cast; ring,
      Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hqd.1, hqd.2.1⟩] at h1
  have hqy_eq : qt.1.2.2 = Int.fract (q.1.2.2 + (m : ℝ) * α) := by
    have h1 := congrArg Prod.snd htor
    rwa [Int.fract_eq_self.mpr ⟨hqtd.2.2.1, hqtd.2.2.2⟩, mul_comm α (m : ℝ)] at h1
  have hqt_sync : qt ∈ openSyncCore B hB α :=
    (hsync t (by linarith) ht_nonneg).1 (hqx_eq ▸ hq_clean.1)
  let q_star : P.SystemDomain := ⟨(q.1.1, qt.1.2), DissipativeSystem.mem_systemDomain_iff.mpr
    ⟨hqtd.1, hqtd.2.1, hqtd.2.2.1, hqtd.2.2.2⟩⟩
  have hqstar_ball : q_star ∈ surfaceBall P q r := by
    refine Or.inl ⟨rfl, max_lt ?_ ?_⟩
    · rw [Real.dist_eq, hqx_eq, sub_self, abs_zero]; exact hr
    · rw [Real.dist_eq, hqy_eq, abs_lt]
      have hε_r : ε ≤ r / 2 := min_le_left _ _
      constructor <;> linarith [hm_y.1, hm_y.2]
  have hqstar_mem := hr_sub hqstar_ball
  exact disjoint_left.mp (hdisj t ht_nonneg (by linarith)) hqstar_mem.1
    ⟨q, hqD, openSyncCore_sheet_unique B hB α hqt_sync hqstar_mem.2 rfl⟩

end TwoSquareModel

end Papers.arxiv_2404_00078
