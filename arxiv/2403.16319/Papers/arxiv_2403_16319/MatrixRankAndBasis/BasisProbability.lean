module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, "Erasure codes and Tur\'an
   hypercube problems", arXiv:2403.16319, https://arxiv.org/abs/2403.16319. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import Papers.arxiv_2403_16319.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Non-Uniform Basis Probabilities and Simplex Exclusion Bounds

This module proves Lemma 2.3 and Corollary 2.4 of Noga Alon, *Erasure codes and Turán hypercube
problems* (`arXiv:2403.16319`):

1. **Distribution-weighted exclusion bound (`sum_prob_mul_one_sub_pow_le`)**: for any probability
   distribution `p` on `𝔽₂^t \ {0}`, `∑ v, p v * (1 - p v)^(t - 1)` is maximized at the uniform
   distribution (`sum_prob_mul_one_sub_pow_uniform`).
2. **Non-uniform i.i.d. basis probability (`indepBasisProb`)**: `t` independent random nonzero
   vectors in `𝔽₂^t` drawn from an arbitrary distribution form a basis with probability at most
   `P(t)` (`indepBasisProb_le_basisProb`), with equality for the uniform distribution
   (`indepBasisProb_uniform`). Also exports the coordinate-projection linear map `coordProj` and
   `linearIndependent_cons_iff_coordProj` for downstream column-projection reductions.

## Main declarations

* `Papers.«arxiv-2403.16319».sum_prob_mul_one_sub_pow_uniform`
* `Papers.«arxiv-2403.16319».sum_prob_mul_one_sub_pow_le`
* `Papers.«arxiv-2403.16319».indepBasisProb`
* `Papers.«arxiv-2403.16319».indepBasisProb_def`
* `Papers.«arxiv-2403.16319».indepBasisProb_eq_sum`
* `Papers.«arxiv-2403.16319».exists_coord_eq_one_of_ne_zero`
* `Papers.«arxiv-2403.16319».coordProj`
* `Papers.«arxiv-2403.16319».coordProj_apply`
* `Papers.«arxiv-2403.16319».linearIndependent_cons_iff_coordProj`
* `Papers.«arxiv-2403.16319».indepBasisProb_le_basisProb`
* `Papers.«arxiv-2403.16319».indepBasisProb_uniform`

## Source correspondence

* `main.tex` (`\label{l23}`): `sum_prob_mul_one_sub_pow_le`,
  `sum_prob_mul_one_sub_pow_uniform`.
* `main.tex` (`\label{c24}`): `indepBasisProb`,
  `indepBasisProb_le_basisProb`, `indepBasisProb_uniform`.
-/

@[expose] public section

namespace Papers.arxiv_2403_16319

open Finset

/-! ### 1. Simplex inequality for `p_v (1 - p_v)^(t - 1)` -/

section SimplexInequality

/-- Evaluating `∑ v, p v * (1 - p v)^(t - 1)` at the uniform distribution on `𝔽₂^t \ {0}`. -/
theorem sum_prob_mul_one_sub_pow_uniform {t : ℕ} (ht : 1 ≤ t) :
    ∑ _v : TauCeti.NonzeroBitVec t,
        (((2 : ℝ) ^ t - 1)⁻¹ * (1 - ((2 : ℝ) ^ t - 1)⁻¹) ^ (t - 1)) =
      (((2 : ℝ) ^ t - 2) / ((2 : ℝ) ^ t - 1)) ^ (t - 1) := by
  have hgt : (1 : ℝ) < (2 : ℝ) ^ t := one_lt_pow₀ (by norm_num) (by omega)
  have hden : (2 : ℝ) ^ t - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
  have hcard : (Fintype.card (TauCeti.NonzeroBitVec t) : ℝ) = (2 : ℝ) ^ t - 1 := by
    rw [TauCeti.card_nonzeroBitVec, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← mul_assoc, mul_inv_cancel₀ hden,
    one_mul]
  congr 1
  field_simp [hden]
  ring

private lemma two_pow_sub_one_gt_of_three_le {t : ℕ} (ht : 3 ≤ t) : t < 2 ^ t - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h := ih (by omega)
    rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ']
    omega

private noncomputable def gWeight (t : ℕ) (z : ℝ) : ℝ := z * (1 - z) ^ (t - 1)

private lemma hasDerivAt_gWeight {t : ℕ} (ht : 3 ≤ t) (z : ℝ) :
    HasDerivAt (gWeight t) ((1 - z) ^ (t - 2) * (1 - (t : ℝ) * z)) z := by
  have ht1 : t - 1 = (t - 2) + 1 := by omega
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (t - 1))
      ((t - 1 : ℕ) * (1 - z) ^ (t - 2) * (-1)) z := by
    simpa [show t - 1 - 1 = t - 2 by omega] using hsub.fun_pow (t - 1)
  have hmul := (hasDerivAt_id z).fun_mul hpow
  change HasDerivAt (gWeight t) _ z
  have hrew : (1 - z) ^ (t - 2) * (1 - (t : ℝ) * z) =
      1 * (1 - z) ^ (t - 1) + id z * ((↑(t - 1) : ℝ) * (1 - z) ^ (t - 2) * -1) := by
    dsimp only [id]
    rw [Nat.cast_sub (show 1 ≤ t by omega), ht1, pow_succ]
    push_cast; ring
  rw [hrew]
  exact hmul

private lemma hasDerivAt_gWeight_deriv {t : ℕ} (ht : 3 ≤ t) (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (t - 2) * (1 - (t : ℝ) * x))
      ((1 - z) ^ (t - 3) * (-2 * (t : ℝ) + 2 + (t : ℝ) * ((t : ℝ) - 1) * z)) z := by
  have ht2 : t - 2 = (t - 3) + 1 := by omega
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (t - 2))
      ((t - 2 : ℕ) * (1 - z) ^ (t - 3) * (-1)) z := by
    simpa [show t - 2 - 1 = t - 3 by omega] using hsub.fun_pow (t - 2)
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - (t : ℝ) * x) (-(t : ℝ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (t : ℝ)).const_sub (1 : ℝ)
  convert hpow.fun_mul hlin using 1
  rw [Nat.cast_sub (show 2 ≤ t by omega), Nat.cast_ofNat, ht2, pow_succ]
  ring

private lemma gWeight_strictMonoOn {t : ℕ} (ht : 3 ≤ t) :
    StrictMonoOn (gWeight t) (Set.Icc 0 (1 / (t : ℝ))) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (by unfold gWeight; fun_prop) (fun z _ ↦ (hasDerivAt_gWeight ht z).hasDerivWithinAt) ?_
  intro z hz
  rw [interior_Icc] at hz
  have htpos : (0 : ℝ) < t := by positivity
  have ht1 : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have hz1 : z < 1 := hz.2.trans (by rw [div_lt_one htpos]; exact ht1)
  have htz : (t : ℝ) * z < 1 := by
    have := mul_lt_mul_of_pos_left hz.2 htpos
    rwa [mul_one_div_cancel htpos.ne'] at this
  exact mul_pos (pow_pos (sub_pos.mpr hz1) _) (sub_pos.mpr htz)

private lemma gWeight_strictAntiOn {t : ℕ} (ht : 3 ≤ t) :
    StrictAntiOn (gWeight t) (Set.Icc (1 / (t : ℝ)) 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (by unfold gWeight; fun_prop) (fun z _ ↦ (hasDerivAt_gWeight ht z).hasDerivWithinAt) ?_
  intro z hz
  rw [interior_Icc] at hz
  have htpos : (0 : ℝ) < t := by positivity
  have htz : 1 < (t : ℝ) * z := by
    have := mul_lt_mul_of_pos_left hz.1 htpos
    rwa [mul_one_div_cancel htpos.ne'] at this
  exact mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hz.2) _) (sub_neg.mpr htz)

private lemma gWeight_concaveOn {t : ℕ} (ht : 3 ≤ t) :
    ConcaveOn ℝ (Set.Icc 0 (1 / (t : ℝ))) (gWeight t) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (by unfold gWeight; fun_prop)
    (fun z _ ↦ (hasDerivAt_gWeight ht z).hasDerivWithinAt)
    (fun z _ ↦ (hasDerivAt_gWeight_deriv ht z).hasDerivWithinAt) ?_
  intro z hz
  rw [interior_Icc] at hz
  have htpos : (0 : ℝ) < t := by positivity
  have ht1 : (1 : ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have hz1 : z < 1 := hz.2.trans (by rw [div_lt_one htpos]; exact ht1)
  have htz : (t : ℝ) * z ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hz.2.le htpos.le
    rwa [mul_one_div_cancel htpos.ne'] at this
  have hquad : -2 * (t : ℝ) + 2 + (t : ℝ) * ((t : ℝ) - 1) * z ≤ 0 := by
    have hle : (t : ℝ) * ((t : ℝ) - 1) * z ≤ (t : ℝ) - 1 := by
      have hsub : 0 ≤ (t : ℝ) - 1 := by linarith
      calc (t : ℝ) * ((t : ℝ) - 1) * z = ((t : ℝ) - 1) * ((t : ℝ) * z) := by ring
        _ ≤ ((t : ℝ) - 1) * 1 := mul_le_mul_of_nonneg_left htz hsub
        _ = (t : ℝ) - 1 := mul_one _
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sub_pos.mpr hz1).le _) hquad

private lemma sum_split_two {α : Type*} [DecidableEq α] [Fintype α] {a b : α} (hab : a ≠ b)
    (f : α → ℝ) : ∑ x : α, f x = f a + f b + ∑ x ∈ (Finset.univ.erase a).erase b, f x := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) f hb]
  ring

/-- **Simplex sum bound**: for any `t ≥ 1` and any probability distribution `p` on the nonzero
vectors of `𝔽₂^t`, `∑ v, p v * (1 - p v) ^ (t - 1) ≤ ((2^t - 2) / (2^t - 1)) ^ (t - 1)`. -/
theorem sum_prob_mul_one_sub_pow_le {t : ℕ} (ht : 1 ≤ t)
    {p : TauCeti.NonzeroBitVec t → ℝ} (hp₀ : ∀ v, 0 ≤ p v) (hp₁ : ∑ v, p v = 1) :
    ∑ v, p v * (1 - p v) ^ (t - 1) ≤
      (((2 : ℝ) ^ t - 2) / ((2 : ℝ) ^ t - 1)) ^ (t - 1) := by
  classical
  rcases Nat.lt_trichotomy t 2 with ht1 | rfl | ht3
  · have ht_eq : t = 1 := by omega
    subst ht_eq
    simp [hp₁]
  · have hcs : (∑ v : TauCeti.NonzeroBitVec 2, p v) ^ 2 ≤
        (Fintype.card (TauCeti.NonzeroBitVec 2) : ℝ) *
          ∑ v : TauCeti.NonzeroBitVec 2, (p v) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := p)
    have hcard : (Fintype.card (TauCeti.NonzeroBitVec 2) : ℝ) = 3 := by
      rw [TauCeti.card_nonzeroBitVec]; norm_num
    rw [hp₁, one_pow, hcard] at hcs
    have hsum : ∑ v : TauCeti.NonzeroBitVec 2, p v * (1 - p v) ^ (2 - 1) =
        1 - ∑ v : TauCeti.NonzeroBitVec 2, (p v) ^ 2 := by
      calc _ = ∑ v : TauCeti.NonzeroBitVec 2, (p v - (p v) ^ 2) :=
            Finset.sum_congr rfl fun v _ ↦ by ring
        _ = (∑ v, p v) - ∑ v, (p v) ^ 2 := by rw [Finset.sum_sub_distrib]
        _ = 1 - ∑ v, (p v) ^ 2 := by rw [hp₁]
    rw [hsum]
    norm_num
    linarith
  · have ht3' : 3 ≤ t := ht3
    let S : Set (TauCeti.NonzeroBitVec t → ℝ) := {q | (∀ v, 0 ≤ q v) ∧ ∑ v, q v = 1}
    have hS_closed : IsClosed S := by
      have h1 : IsClosed (⋂ v : TauCeti.NonzeroBitVec t,
          {q : TauCeti.NonzeroBitVec t → ℝ | 0 ≤ q v}) :=
        isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)
      have h2 : IsClosed {q : TauCeti.NonzeroBitVec t → ℝ | ∑ v, q v = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      convert h1.inter h2 using 1; ext q; simp [S]
    have hS_sub : S ⊆ Set.univ.pi (fun _ ↦ Set.Icc (0 : ℝ) 1) := fun q hq v _ ↦
      ⟨hq.1 v, (Finset.single_le_sum (fun w _ ↦ hq.1 w) (Finset.mem_univ v)).trans_eq hq.2⟩
    have hS_compact : IsCompact S :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
    let obj : (TauCeti.NonzeroBitVec t → ℝ) → ℝ := fun q ↦ ∑ v, gWeight t (q v)
    have hobj_cont : Continuous obj := by unfold obj gWeight; fun_prop
    obtain ⟨q, hqS, hqMax⟩ := hS_compact.exists_isMaxOn ⟨p, hp₀, hp₁⟩ hobj_cont.continuousOn
    have hq_le : ∀ v, q v ≤ 1 / (t : ℝ) := by
      intro v; by_contra hv; push Not at hv
      have hex_lt : ∃ v' : TauCeti.NonzeroBitVec t, q v' < 1 / (t : ℝ) := by
        by_contra hnone; push Not at hnone
        have hcard_pos : 1 ≤ Fintype.card (TauCeti.NonzeroBitVec t) := by
          rw [TauCeti.card_nonzeroBitVec]
          have : 2 ^ 3 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht3'
          omega
        have hsum_ge : (Fintype.card (TauCeti.NonzeroBitVec t) : ℝ) * (1 / (t : ℝ)) < ∑ w, q w := by
          rw [← Finset.add_sum_erase Finset.univ q (Finset.mem_univ v)]
          have hcard_er : ((Finset.univ.erase v : Finset (TauCeti.NonzeroBitVec t)).card : ℝ) =
              (Fintype.card (TauCeti.NonzeroBitVec t) : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
              Nat.cast_sub hcard_pos, Nat.cast_one]
          have hrest : ((Finset.univ.erase v).card : ℝ) * (1 / (t : ℝ)) ≤
              ∑ w ∈ Finset.univ.erase v, q w := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum fun w _ ↦ hnone w
          rw [hcard_er] at hrest; linarith
        have hgt_one : 1 < (Fintype.card (TauCeti.NonzeroBitVec t) : ℝ) * (1 / (t : ℝ)) := by
          rw [TauCeti.card_nonzeroBitVec, mul_one_div, one_lt_div (by positivity)]
          exact_mod_cast two_pow_sub_one_gt_of_three_le ht3'
        linarith [hqS.2]
      obtain ⟨v', hv'⟩ := hex_lt
      have hv_ne : v ≠ v' := by rintro rfl; linarith
      let eps : ℝ := min (q v - 1 / (t : ℝ)) (1 / (t : ℝ) - q v')
      have heps_pos : 0 < eps := lt_min (sub_pos.mpr hv) (sub_pos.mpr hv')
      let q' : TauCeti.NonzeroBitVec t → ℝ :=
        Function.update (Function.update q v (q v - eps)) v' (q v' + eps)
      have hq'v : q' v = q v - eps := by simp [q', hv_ne]
      have hq'v' : q' v' = q v' + eps := by simp [q']
      have hq'other : ∀ w, w ≠ v → w ≠ v' → q' w = q w := fun w hwv hwv' ↦ by
        simp [q', hwv, hwv']
      have hq'S : q' ∈ S := by
        refine ⟨fun w ↦ ?_, ?_⟩
        · by_cases hwv : w = v
          · rw [hwv, hq'v]
            have := min_le_left (q v - 1 / (t : ℝ)) (1 / (t : ℝ) - q v')
            have : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
            linarith
          · by_cases hwv' : w = v'
            · rw [hwv', hq'v']; linarith [hqS.1 v']
            · rw [hq'other w hwv hwv']; exact hqS.1 w
        · have hsumq : ∑ x, q x = q v + q v' + ∑ x ∈ (Finset.univ.erase v).erase v', q x :=
            sum_split_two hv_ne q
          rw [sum_split_two hv_ne q', hq'v, hq'v']
          have hcongr : ∑ x ∈ (Finset.univ.erase v).erase v', q' x =
              ∑ x ∈ (Finset.univ.erase v).erase v', q x :=
            Finset.sum_congr rfl fun x hx ↦ hq'other x
              (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
          rw [hcongr]; linarith [hqS.2, hsumq]
      have hq_le1 : q v ≤ 1 := (hS_sub hqS v (Set.mem_univ v)).2
      have hq'v_ge : 1 / (t : ℝ) ≤ q' v := by
        rw [hq'v]; linarith [min_le_left (q v - 1 / (t : ℝ)) (1 / (t : ℝ) - q v')]
      have hq'v'_le : q' v' ≤ 1 / (t : ℝ) := by
        rw [hq'v']; linarith [min_le_right (q v - 1 / (t : ℝ)) (1 / (t : ℝ) - q v')]
      have hg1 : gWeight t (q v) < gWeight t (q' v) :=
        gWeight_strictAntiOn ht3' ⟨hq'v_ge, by linarith⟩ ⟨hv.le, hq_le1⟩ (by linarith)
      have hg2 : gWeight t (q v') < gWeight t (q' v') :=
        gWeight_strictMonoOn ht3' ⟨hqS.1 v', hv'.le⟩ ⟨by linarith [hqS.1 v'], hq'v'_le⟩
          (by linarith)
      have hobj_lt : obj q < obj q' := by
        unfold obj
        rw [sum_split_two hv_ne (fun x ↦ gWeight t (q x)),
          sum_split_two hv_ne (fun x ↦ gWeight t (q' x))]
        have hcongr : ∑ x ∈ (Finset.univ.erase v).erase v', gWeight t (q' x) =
            ∑ x ∈ (Finset.univ.erase v).erase v', gWeight t (q x) :=
          Finset.sum_congr rfl fun x hx ↦ by
            rw [hq'other x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              (Finset.mem_erase.mp hx).1]
        rw [hcongr]; linarith
      exact hobj_lt.not_ge (hqMax hq'S)
    have hq_obj_le : obj q ≤ (((2 : ℝ) ^ t - 2) / ((2 : ℝ) ^ t - 1)) ^ (t - 1) := by
      have hgt : (1 : ℝ) < (2 : ℝ) ^ t := one_lt_pow₀ (by norm_num) (by omega)
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ t - 1 := sub_pos.mpr hgt
      let w : TauCeti.NonzeroBitVec t → ℝ := fun _ ↦ ((2 : ℝ) ^ t - 1)⁻¹
      have hw₁ : ∑ v : TauCeti.NonzeroBitVec t, w v = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, TauCeti.card_nonzeroBitVec,
          Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        exact mul_inv_cancel₀ hden_pos.ne'
      have hjensen := (gWeight_concaveOn ht3').le_map_sum (fun _ _ ↦ by positivity) hw₁
        (fun v _ ↦ ⟨hqS.1 v, hq_le v⟩)
      simp only [smul_eq_mul] at hjensen
      have havg : ∑ v : TauCeti.NonzeroBitVec t, w v * q v = ((2 : ℝ) ^ t - 1)⁻¹ := by
        rw [← Finset.mul_sum, hqS.2, mul_one]
      rw [havg, ← Finset.mul_sum] at hjensen
      have hjensen' : obj q ≤ ((2 : ℝ) ^ t - 1) * gWeight t (((2 : ℝ) ^ t - 1)⁻¹) := by
        have hmul := mul_le_mul_of_nonneg_left hjensen hden_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul] at hmul
      calc obj q ≤ ((2 : ℝ) ^ t - 1) * gWeight t (((2 : ℝ) ^ t - 1)⁻¹) := hjensen'
        _ = ∑ _v : TauCeti.NonzeroBitVec t,
              (((2 : ℝ) ^ t - 1)⁻¹ * (1 - ((2 : ℝ) ^ t - 1)⁻¹) ^ (t - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, TauCeti.card_nonzeroBitVec,
            Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; rfl
        _ = (((2 : ℝ) ^ t - 2) / ((2 : ℝ) ^ t - 1)) ^ (t - 1) :=
          sum_prob_mul_one_sub_pow_uniform ht
    exact (hqMax ⟨hp₀, hp₁⟩).trans hq_obj_le

end SimplexInequality

/-! ### 2. Non-uniform i.i.d. basis probability -/

section IndepBasisProb

/-- The probability that `t` independent random nonzero vectors in `𝔽₂^t`, each drawn according
to distribution `p`, are linearly independent (form a basis of `𝔽₂^t`). -/
noncomputable def indepBasisProb {t : ℕ} (p : TauCeti.NonzeroBitVec t → ℝ) : ℝ :=
  ∑ f : Fin t → TauCeti.NonzeroBitVec t,
    @ite ℝ (LinearIndependent (ZMod 2) (fun i ↦ (f i).1)) (Classical.propDecidable _)
      (∏ i, p (f i)) 0

/-- Definitional unfolding of `indepBasisProb`. -/
lemma indepBasisProb_def {t : ℕ} (p : TauCeti.NonzeroBitVec t → ℝ) :
    indepBasisProb p =
      ∑ f : Fin t → TauCeti.NonzeroBitVec t,
        @ite ℝ (LinearIndependent (ZMod 2) (fun i ↦ (f i).1)) (Classical.propDecidable _)
          (∏ i, p (f i)) 0 := rfl

/-- Rewrites `indepBasisProb` using any decidable predicate instance for linear independence. -/
lemma indepBasisProb_eq_sum {t : ℕ} (p : TauCeti.NonzeroBitVec t → ℝ)
    [inst : DecidablePred fun f : Fin t → TauCeti.NonzeroBitVec t ↦
      LinearIndependent (ZMod 2) (fun i ↦ (f i).1)] :
    indepBasisProb p =
      ∑ f : Fin t → TauCeti.NonzeroBitVec t,
        if LinearIndependent (ZMod 2) (fun i ↦ (f i).1) then ∏ i, p (f i) else 0 := by
  rw [indepBasisProb_def]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have heq : @Classical.propDecidable (LinearIndependent (ZMod 2) fun i ↦ (f i).1) = inst f :=
    Subsingleton.elim _ _
  rw [heq]

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide
private lemma zmod_two_neg (x : ZMod 2) : -x = x := by revert x; decide

/-- Every nonzero binary vector has at least one coordinate equal to `1`. -/
lemma exists_coord_eq_one_of_ne_zero {m : ℕ} {v : Fin m → ZMod 2} (hv : v ≠ 0) :
    ∃ i : Fin m, v i = 1 := by
  by_contra h; push Not at h; apply hv; ext i
  exact (zmod_two_eq_zero_or_one (v i)).resolve_right (h i)

/-- Linear projection `(𝔽₂)^{n + 1} →ₗ[𝔽₂] (𝔽₂)^n` quotienting out the span of a nonzero
vector `v`. -/
noncomputable def coordProj {n : ℕ} (v : TauCeti.NonzeroBitVec (n + 1)) :
    (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  let i₀ := Classical.choose (exists_coord_eq_one_of_ne_zero v.2)
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀ 0
  { toFun := fun x j ↦ x (σ j.succ) + x (σ 0) * v.1 (σ j.succ)
    map_add' := fun x y ↦ by ext j; simp only [Pi.add_apply]; ring
    map_smul' := fun c x ↦ by
      ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

/-- Definitional unfolding of `coordProj` on coordinates. -/
lemma coordProj_apply {n : ℕ} (v : TauCeti.NonzeroBitVec (n + 1))
    (x : Fin (n + 1) → ZMod 2) (j : Fin n) :
    coordProj v x j =
      let i₀ := Classical.choose (exists_coord_eq_one_of_ne_zero v.2)
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀ 0
      x (σ j.succ) + x (σ 0) * v.1 (σ j.succ) := rfl

private lemma coordProj_apply_self {n : ℕ} (v : TauCeti.NonzeroBitVec (n + 1)) :
    coordProj v v.1 = 0 := by
  let i₀ := Classical.choose (exists_coord_eq_one_of_ne_zero v.2)
  have hi₀ : v.1 i₀ = 1 := Classical.choose_spec (exists_coord_eq_one_of_ne_zero v.2)
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀ 0
  have hσ0 : v.1 (σ 0) = 1 := by simpa [σ] using hi₀
  ext j; rw [coordProj_apply]; dsimp only
  rw [hσ0, one_mul]; exact zmod_two_add_self _

private lemma coordProj_surjective {n : ℕ} (v : TauCeti.NonzeroBitVec (n + 1)) :
    Function.Surjective (coordProj v) := by
  let i₀ := Classical.choose (exists_coord_eq_one_of_ne_zero v.2)
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀ 0
  intro y; refine ⟨fun k ↦ Fin.cases (0 : ZMod 2) y (σ.symm k), ?_⟩
  ext j; rw [coordProj_apply]; dsimp only
  simp [σ, i₀]

private lemma mem_ker_coordProj_iff {n : ℕ} (v : TauCeti.NonzeroBitVec (n + 1))
    (x : Fin (n + 1) → ZMod 2) :
    coordProj v x = 0 ↔ ∃ c : ZMod 2, x = c • v.1 := by
  let i₀ := Classical.choose (exists_coord_eq_one_of_ne_zero v.2)
  have hi₀ : v.1 i₀ = 1 := Classical.choose_spec (exists_coord_eq_one_of_ne_zero v.2)
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀ 0
  have hσ0 : v.1 (σ 0) = 1 := by simpa [σ] using hi₀
  constructor
  · intro hx; refine ⟨x (σ 0), ?_⟩; ext k; rw [← σ.apply_symm_apply k]
    refine Fin.cases (by simp [hσ0]) (fun j ↦ ?_) (σ.symm k)
    have hj := congrFun hx j
    rw [coordProj_apply] at hj; dsimp only at hj
    have heq := eq_neg_of_add_eq_zero_left hj
    rw [heq, zmod_two_neg]; simp [σ, i₀]
  · rintro ⟨c, rfl⟩; rw [map_smul, coordProj_apply_self, smul_zero]

private lemma coordProj_eq_zero_iff_of_ne_zero {n : ℕ} (v : TauCeti.NonzeroBitVec (n + 1))
    {x : Fin (n + 1) → ZMod 2} (hx : x ≠ 0) :
    coordProj v x = 0 ↔ x = v.1 := by
  rw [mem_ker_coordProj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · exact absurd (zero_smul (ZMod 2) v.1) hx
    · exact one_smul _ _
  · rintro rfl; exact ⟨1, (one_smul _ _).symm⟩

/-- Appending a nonzero vector `v` to a family `g` preserves linear independence over `𝔽₂`
if and only if the projected family `coordProj v ∘ g` is linearly independent. -/
lemma linearIndependent_cons_iff_coordProj {n : ℕ} (v : TauCeti.NonzeroBitVec (n + 1))
    (g : Fin n → Fin (n + 1) → ZMod 2) :
    LinearIndependent (ZMod 2) (Fin.cons v.1 g : Fin (n + 1) → Fin (n + 1) → ZMod 2) ↔
      LinearIndependent (ZMod 2) (fun i ↦ coordProj v (g i)) := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  constructor
  · intro h c hc
    have hker : coordProj v (∑ i, c i • g i) = 0 := by simpa [map_sum, map_smul] using hc
    obtain ⟨a, ha⟩ := (mem_ker_coordProj_iff v _).mp hker
    let c' : Fin (n + 1) → ZMod 2 := Fin.cons (-a) c
    have hsum : ∑ j : Fin (n + 1),
        c' j • (Fin.cons v.1 g : Fin (n + 1) → Fin (n + 1) → ZMod 2) j = 0 := by
      rw [Fin.sum_univ_succ]; simp only [c', Fin.cons_zero, Fin.cons_succ]
      rw [ha, neg_smul, neg_add_cancel]
    intro i; simpa [c'] using h c' hsum i.succ
  · intro h c hc
    rw [Fin.sum_univ_succ] at hc; simp only [Fin.cons_zero, Fin.cons_succ] at hc
    have hc' : ∑ i : Fin n, c i.succ • coordProj v (g i) = 0 := by
      have hmap := congrArg (coordProj v) hc
      simp only [map_add, map_sum, map_smul, coordProj_apply_self, smul_zero, zero_add,
        map_zero] at hmap
      exact hmap
    have hsucc : ∀ i : Fin n, c i.succ = 0 := h (fun i ↦ c i.succ) hc'
    have hc0 : c 0 • v.1 = 0 := by simpa [hsucc] using hc
    exact Fin.cases ((smul_eq_zero.mp hc0).resolve_right v.2) hsucc

private noncomputable def projVec {n : ℕ} (v : TauCeti.NonzeroBitVec (n + 1))
    (u : {u : TauCeti.NonzeroBitVec (n + 1) // u ≠ v}) : TauCeti.NonzeroBitVec n :=
  ⟨coordProj v u.1.1, fun h0 ↦ u.2 (TauCeti.NonzeroBitVec.ext
    ((coordProj_eq_zero_iff_of_ne_zero v u.1.2).mp h0))⟩

private noncomputable def projectedDist {n : ℕ} (p : TauCeti.NonzeroBitVec (n + 1) → ℝ)
    (v : TauCeti.NonzeroBitVec (n + 1)) : TauCeti.NonzeroBitVec n → ℝ :=
  fun w ↦ (∑ u ∈ Finset.univ.filter (fun u : {u : TauCeti.NonzeroBitVec (n + 1) // u ≠ v} ↦
    projVec v u = w), p u.1) / (1 - p v)

private lemma sum_projectedDist_num {n : ℕ} (p : TauCeti.NonzeroBitVec (n + 1) → ℝ)
    (hp₁ : ∑ v, p v = 1) (v : TauCeti.NonzeroBitVec (n + 1)) :
    (∑ w : TauCeti.NonzeroBitVec n, ∑ u ∈ Finset.univ.filter
      (fun u : {u : TauCeti.NonzeroBitVec (n + 1) // u ≠ v} ↦ projVec v u = w), p u.1) =
      1 - p v := by
  calc _ = ∑ u : {u : TauCeti.NonzeroBitVec (n + 1) // u ≠ v}, p u.1 :=
        Finset.sum_fiberwise Finset.univ (projVec v) (fun u ↦ p u.1)
    _ = ∑ u ∈ Finset.univ.erase v, p u := by
        rw [← Finset.sum_subtype (Finset.univ.erase v) (fun _ ↦ by simp) (fun u ↦ p u)]
    _ = 1 - p v := by linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ v)]

private lemma card_fiber_coordProj {n : ℕ} (v : TauCeti.NonzeroBitVec (n + 1))
    (w : TauCeti.NonzeroBitVec n) :
    (Finset.univ.filter (fun u : {u : TauCeti.NonzeroBitVec (n + 1) // u ≠ v} ↦
      projVec v u = w)).card = 2 := by
  obtain ⟨x, hx⟩ := coordProj_surjective v w.1
  have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact w.2 hx.symm
  have hxv : x ≠ v.1 := by rintro rfl; rw [coordProj_apply_self] at hx; exact w.2 hx.symm
  have hxv0 : x + v.1 ≠ 0 := fun h ↦ hxv (by
    ext i; have hi := congrFun (eq_neg_of_add_eq_zero_left h) i
    exact hi.trans (zmod_two_neg _))
  have hxvv : x + v.1 ≠ v.1 := fun h ↦ hx0 (by simpa using congrArg (· - v.1) h)
  let u₁ : {u : TauCeti.NonzeroBitVec (n + 1) // u ≠ v} :=
    ⟨⟨x, hx0⟩, fun h ↦ hxv (congrArg (fun z ↦ z.1) h)⟩
  let u₂ : {u : TauCeti.NonzeroBitVec (n + 1) // u ≠ v} :=
    ⟨⟨x + v.1, hxv0⟩, fun h ↦ hxvv (congrArg (fun z ↦ z.1) h)⟩
  have hu12 : u₁ ≠ u₂ := fun h ↦ v.2 (by
    ext i
    have hi := congrFun (congrArg (fun z ↦ z.1.1) h) i
    change x i = x i + v.1 i at hi
    calc v.1 i = (x i + x i) + v.1 i := by rw [zmod_two_add_self, zero_add]
      _ = x i + (x i + v.1 i) := by ring
      _ = x i + x i := by rw [← hi]
      _ = 0 := zmod_two_add_self _)
  have hfilt : Finset.univ.filter (fun u : {u : TauCeti.NonzeroBitVec (n + 1) // u ≠ v} ↦
      projVec v u = w) = {u₁, u₂} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hu
      have hu' : coordProj v u.1.1 = w.1 := congrArg (fun z ↦ z.1) hu
      have hker : coordProj v (u.1.1 - x) = 0 := by rw [map_sub, hu', hx, sub_self]
      obtain ⟨c, hc⟩ := (mem_ker_coordProj_iff v _).mp hker
      rcases zmod_two_eq_zero_or_one c with rfl | rfl
      · left; exact Subtype.ext (TauCeti.NonzeroBitVec.ext (by
          rw [zero_smul, sub_eq_zero] at hc; exact hc))
      · right; exact Subtype.ext (TauCeti.NonzeroBitVec.ext (by
          rw [one_smul, sub_eq_iff_eq_add] at hc; exact hc.trans (add_comm _ _)))
    · rintro (rfl | rfl)
      · exact TauCeti.NonzeroBitVec.ext hx
      · exact TauCeti.NonzeroBitVec.ext (by
          dsimp only [u₂, projVec]
          rw [map_add, hx, coordProj_apply_self, add_zero])
  rw [hfilt, Finset.card_pair hu12]

private lemma indepBasisProb_succ_eq_sum {n : ℕ} (hn : 1 ≤ n)
    (p : TauCeti.NonzeroBitVec (n + 1) → ℝ) (hp₀ : ∀ v, 0 ≤ p v) (hp₁ : ∑ v, p v = 1) :
    indepBasisProb p =
      ∑ v : TauCeti.NonzeroBitVec (n + 1), p v * if 1 - p v = 0 then 0
        else (1 - p v) ^ n * indepBasisProb (projectedDist p v) := by
  classical
  let e : (TauCeti.NonzeroBitVec (n + 1) × (Fin n → TauCeti.NonzeroBitVec (n + 1))) ≃
      (Fin (n + 1) → TauCeti.NonzeroBitVec (n + 1)) :=
    ⟨fun vg ↦ Fin.cons vg.1 vg.2, fun f ↦ (f 0, Fin.tail f),
      fun _ ↦ by ext <;> simp, fun f ↦ Fin.cons_self_tail f⟩
  rw [indepBasisProb_eq_sum, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hreidx :
      (∑ g : Fin n → TauCeti.NonzeroBitVec (n + 1),
          if LinearIndependent (ZMod 2) (fun i ↦ (e (v, g) i).1) then
            ∏ i, p (e (v, g) i) else 0) =
        p v * ∑ g : Fin n → TauCeti.NonzeroBitVec (n + 1),
          if LinearIndependent (ZMod 2)
              (Fin.cons v.1 (fun i ↦ (g i).1) : Fin (n + 1) → Fin (n + 1) → ZMod 2) then
            ∏ i, p (g i) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hfun : (fun i : Fin (n + 1) ↦ (e (v, g) i).1) =
        (Fin.cons v.1 (fun i ↦ (g i).1) : Fin (n + 1) → Fin (n + 1) → ZMod 2) := by
      ext i j; refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [hfun]
    have hprod : ∏ i : Fin (n + 1), p (e (v, g) i) = p v * ∏ i : Fin n, p (g i) := by
      have hcon : (fun i : Fin (n + 1) ↦ p (e (v, g) i)) =
          Fin.cons (p v) (fun i : Fin n ↦ p (g i)) := by
        ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [hcon, Fin.prod_univ_succ]; simp
    split_ifs <;> simp [hprod]
  rw [hreidx]; congr 1
  have hsub_sum :
      (∑ g : Fin n → TauCeti.NonzeroBitVec (n + 1),
          if LinearIndependent (ZMod 2)
              (Fin.cons v.1 (fun i ↦ (g i).1) : Fin (n + 1) → Fin (n + 1) → ZMod 2) then
            ∏ i, p (g i) else 0) =
        ∑ g : Fin n → {u : TauCeti.NonzeroBitVec (n + 1) // u ≠ v},
          if LinearIndependent (ZMod 2) (fun i ↦ (projVec v (g i)).1) then
            ∏ i, p (g i).1 else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun g : Fin n → TauCeti.NonzeroBitVec (n + 1) ↦ ∀ i, g i ≠ v)]
    have hzero : ∑ g ∈ Finset.univ.filter (fun g : Fin n → TauCeti.NonzeroBitVec (n + 1) ↦
        ¬ ∀ i, g i ≠ v), (if LinearIndependent (ZMod 2)
          (Fin.cons v.1 (fun i ↦ (g i).1) : Fin (n + 1) → Fin (n + 1) → ZMod 2) then
          ∏ i, p (g i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      rw [Finset.mem_filter] at hg; push Not at hg
      obtain ⟨i, hi⟩ := hg.2
      have hnot : ¬ LinearIndependent (ZMod 2)
          (Fin.cons v.1 (fun j ↦ (g j).1) : Fin (n + 1) → Fin (n + 1) → ZMod 2) := by
        rw [linearIndependent_cons_iff_coordProj]; intro hli
        exact hli.ne_zero i (by rw [hi, coordProj_apply_self])
      simp [hnot]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun g hg i ↦ ⟨g i, (Finset.mem_filter.mp hg).2 i⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun g₁ _ g₂ _ h ↦ funext fun i ↦ congrArg Subtype.val (congrFun h i))
      (fun g _ ↦ ⟨fun i ↦ (g i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (g i).2⟩,
        rfl⟩) ?_
    intro g _; rw [linearIndependent_cons_iff_coordProj]; rfl
  rw [hsub_sum]
  let F : TauCeti.NonzeroBitVec n → Finset {u : TauCeti.NonzeroBitVec (n + 1) // u ≠ v} :=
    fun w ↦ Finset.univ.filter (fun u ↦ projVec v u = w)
  let q' : TauCeti.NonzeroBitVec n → ℝ := fun w ↦ ∑ u ∈ F w, p u.1
  have hfib :
      (∑ g : Fin n → {u : TauCeti.NonzeroBitVec (n + 1) // u ≠ v},
          if LinearIndependent (ZMod 2) (fun i ↦ (projVec v (g i)).1) then
            ∏ i, p (g i).1 else 0) =
        ∑ w : Fin n → TauCeti.NonzeroBitVec n,
          if LinearIndependent (ZMod 2) (fun i ↦ (w i).1) then ∏ i, q' (w i) else 0 := by
    rw [← Finset.sum_fiberwise Finset.univ (fun g i ↦ projVec v (g i))]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hpart : (Finset.univ.filter (fun g : Fin n → {u : TauCeti.NonzeroBitVec (n + 1) // u ≠ v} ↦
        (fun i ↦ projVec v (g i)) = w)) = Fintype.piFinset (fun i ↦ F (w i)) := by
      ext g; simp [F, funext_iff]
    rw [hpart]
    by_cases hli : LinearIndependent (ZMod 2) (fun i ↦ (w i).1)
    · have hcongr : ∀ g ∈ Fintype.piFinset (fun i ↦ F (w i)),
          (if LinearIndependent (ZMod 2) (fun i ↦ (projVec v (g i)).1) then ∏ i, p (g i).1
          else 0) = ∏ i, p (g i).1 := fun g hg ↦ by
        have hfg : (fun i ↦ (projVec v (g i)).1) = fun i ↦ (w i).1 := funext fun i ↦
          congrArg (fun z ↦ z.1) (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hg) i)).2
        rw [hfg]; simp only [hli, ↓reduceIte]
      rw [Finset.sum_congr rfl hcongr]; simp only [hli, ↓reduceIte]
      have hps : ∏ i : Fin n, ∑ u ∈ F (w i), p u.1 =
          ∑ g ∈ Fintype.piFinset (fun i ↦ F (w i)), ∏ i, p (g i).1 := by
        rw [← Finset.prod_attach (Finset.univ : Finset (Fin n)) (fun i ↦ ∑ u ∈ F (w i), p u.1)]
        calc (∏ i ∈ (Finset.univ : Finset (Fin n)).attach, ∑ u ∈ F (w i.1), p u.1)
            = ∑ f ∈ Finset.univ.pi (fun i ↦ F (w i)),
                ∏ x ∈ (Finset.univ : Finset (Fin n)).attach, p (f x.1 x.2).1 := by
                simpa using Finset.prod_sum (Finset.univ : Finset (Fin n))
                  (fun i ↦ F (w i)) (fun _ u ↦ p u.1)
          _ = ∑ g ∈ Fintype.piFinset (fun i ↦ F (w i)), ∏ i, p (g i).1 := by
              refine Finset.sum_bij (fun f _ i ↦ f i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
              · intro f hf; rw [Fintype.mem_piFinset]; intro i
                exact (Finset.mem_pi.mp hf) i (Finset.mem_univ i)
              · intro f₁ _ f₂ _ h; funext i hi; exact congrFun h i
              · intro g hg; refine ⟨fun i _ ↦ g i, Finset.mem_pi.mpr fun i _ ↦
                  (Fintype.mem_piFinset.mp hg) i, rfl⟩
              · intro f _; exact Finset.prod_attach (Finset.univ : Finset (Fin n))
                  (fun i ↦ p (f i (Finset.mem_univ i)).1)
      exact hps.symm
    · simp only [hli, ↓reduceIte]
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      have hfg : (fun i ↦ (projVec v (g i)).1) = fun i ↦ (w i).1 := funext fun i ↦
        congrArg (fun z ↦ z.1) (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hg) i)).2
      rw [hfg]; simp only [hli, ↓reduceIte]
  rw [hfib]
  split_ifs with hpv1
  · have hq'0 : ∀ w : TauCeti.NonzeroBitVec n, q' w = 0 := fun w ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦
        Finset.sum_nonneg fun z _ ↦ hp₀ z.1)).mp
        ((sum_projectedDist_num p hp₁ v).trans hpv1) w (Finset.mem_univ w)
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    split_ifs
    · exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (hq'0 _)
    · rfl
  · rw [indepBasisProb_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs
    · dsimp only [projectedDist, q', F]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (mul_div_cancel₀ _ (pow_ne_zero n hpv1)).symm
    · simp

private lemma indepBasisProb_one {p : TauCeti.NonzeroBitVec 1 → ℝ} (hp₁ : ∑ v, p v = 1) :
    indepBasisProb p = 1 := by
  classical
  have hcard : Fintype.card (TauCeti.NonzeroBitVec 1) = 1 := by simp
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (TauCeti.NonzeroBitVec 1))
  have hsub : Subsingleton (TauCeti.NonzeroBitVec 1) := Fintype.card_le_one_iff_subsingleton.mp
    (by omega)
  have huniq : ∀ v : TauCeti.NonzeroBitVec 1, v = v₀ := fun v ↦ Subsingleton.elim v v₀
  have hpv₀ : p v₀ = 1 := by
    have h1 : Finset.univ = ({v₀} : Finset (TauCeti.NonzeroBitVec 1)) := by ext v; simp [huniq v]
    simpa [h1] using hp₁
  have hli : LinearIndependent (ZMod 2) (fun _ : Fin 1 ↦ v₀.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i; rw [Fin.eq_zero i]
    exact (smul_eq_zero.mp (by simpa using hc)).resolve_right v₀.2
  have hfun_univ : (Finset.univ : Finset (Fin 1 → TauCeti.NonzeroBitVec 1)) = {fun _ ↦ v₀} := by
    ext f; simp [funext_iff, huniq]
  rw [indepBasisProb_eq_sum, hfun_univ, Finset.sum_singleton]
  simp [hpv₀, v₀.2]

/-- **Upper bound on i.i.d. basis probability**: for any probability distribution `p` on the nonzero
vectors of `𝔽₂^t`, the probability that `t` i.i.d. draws from `p` form a basis of `𝔽₂^t` is at
most `P(t)`. -/
theorem indepBasisProb_le_basisProb : ∀ {t : ℕ} (p : TauCeti.NonzeroBitVec t → ℝ),
    (∀ v, 0 ≤ p v) → ∑ v, p v = 1 → indepBasisProb p ≤ basisProb t
  | 0, p, _, hp₁ => by
    exfalso; have h0 : ∑ v : TauCeti.NonzeroBitVec 0, p v = 0 := by simp
    linarith
  | 1, p, _, hp₁ => by rw [indepBasisProb_one hp₁, basisProb_one]
  | n + 2, p, hp₀, hp₁ => by
    have hn : 1 ≤ n + 1 := by omega
    rw [indepBasisProb_succ_eq_sum hn p hp₀ hp₁, basisProb_succ hn]
    have hstep :
        (∑ v : TauCeti.NonzeroBitVec (n + 2), p v * if 1 - p v = 0 then 0
          else (1 - p v) ^ (n + 1) * indepBasisProb (projectedDist p v)) ≤
          ∑ v : TauCeti.NonzeroBitVec (n + 2), p v * (1 - p v) ^ (n + 1) * basisProb (n + 1) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (hp₀ v)
      split_ifs with hv1
      · simp [hv1]
      · have hpv_lt : p v < 1 := lt_of_le_of_ne
          ((Finset.single_le_sum (fun u _ ↦ hp₀ u) (Finset.mem_univ v)).trans_eq hp₁)
          (fun h ↦ hv1 (by linarith))
        have hpos : 0 < 1 - p v := sub_pos.mpr hpv_lt
        have hq₀ : ∀ w, 0 ≤ projectedDist p v w := fun w ↦
          div_nonneg (Finset.sum_nonneg fun u _ ↦ hp₀ u.1) hpos.le
        have hq₁ : ∑ w : TauCeti.NonzeroBitVec (n + 1), projectedDist p v w = 1 := by
          simp only [projectedDist, ← Finset.sum_div, sum_projectedDist_num p hp₁ v,
            div_self hpos.ne']
        exact mul_le_mul_of_nonneg_left (indepBasisProb_le_basisProb _ hq₀ hq₁)
          (pow_nonneg hpos.le _)
    calc _ ≤ (∑ v : TauCeti.NonzeroBitVec (n + 2), p v * (1 - p v) ^ (n + 1)) *
            basisProb (n + 1) := hstep.trans_eq (Finset.sum_mul _ _ _).symm
      _ ≤ (((2 : ℝ) ^ (n + 2) - 2) / ((2 : ℝ) ^ (n + 2) - 1)) ^ (n + 1) * basisProb (n + 1) :=
          mul_le_mul_of_nonneg_right (sum_prob_mul_one_sub_pow_le (by omega) hp₀ hp₁)
            (basisProb_pos hn).le

/-- **Uniform tightness**: for `t ≥ 1`, `t` independent uniformly random nonzero vectors in `𝔽₂^t`
form a basis with probability exactly `P(t)`. -/
theorem indepBasisProb_uniform : ∀ {t : ℕ}, 1 ≤ t →
    indepBasisProb (fun _ : TauCeti.NonzeroBitVec t ↦ ((2 : ℝ) ^ t - 1)⁻¹) = basisProb t
  | 0, ht => absurd ht (by omega)
  | 1, _ =>
    (indepBasisProb_one (p := fun _ : TauCeti.NonzeroBitVec 1 ↦ ((2 : ℝ) ^ 1 - 1)⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, TauCeti.card_nonzeroBitVec]
      norm_num)).trans basisProb_one.symm
  | n + 2, _ => by
    have hn : 1 ≤ n + 1 := by omega
    let u : TauCeti.NonzeroBitVec (n + 2) → ℝ := fun _ ↦ ((2 : ℝ) ^ (n + 2) - 1)⁻¹
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (n + 2) := one_lt_pow₀ (by norm_num) (by omega)
    have hu₀ : ∀ v, 0 ≤ u v := fun _ ↦ by positivity
    have hu₁ : ∑ v : TauCeti.NonzeroBitVec (n + 2), u v = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, TauCeti.card_nonzeroBitVec,
        Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      exact mul_inv_cancel₀ (sub_ne_zero.mpr hgt.ne')
    have hgt2 : (2 : ℝ) < (2 : ℝ) ^ (n + 2) :=
      (pow_one (2 : ℝ)).symm.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))
    have hne1 : 1 - ((2 : ℝ) ^ (n + 2) - 1)⁻¹ ≠ 0 := by
      have : ((2 : ℝ) ^ (n + 2) - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    rw [indepBasisProb_succ_eq_sum hn u hu₀ hu₁, basisProb_succ hn]
    have hinner : ∀ v : TauCeti.NonzeroBitVec (n + 2),
        projectedDist u v = fun _ : TauCeti.NonzeroBitVec (n + 1) ↦ ((2 : ℝ) ^ (n + 1) - 1)⁻¹ := by
      intro v; ext w
      have hcard2 := card_fiber_coordProj v w
      simp only [projectedDist, u, Finset.sum_const, nsmul_eq_mul, hcard2, Nat.cast_ofNat]
      have hd1 : (2 : ℝ) ^ (n + 2) - 1 ≠ 0 := sub_ne_zero.mpr hgt.ne'
      have hd2 : (2 : ℝ) ^ (n + 1) - 1 ≠ 0 :=
        sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) (by omega)).ne'
      have h1u : 1 - ((2 : ℝ) ^ (n + 2) - 1)⁻¹ =
          ((2 : ℝ) ^ (n + 2) - 2) / ((2 : ℝ) ^ (n + 2) - 1) := by
        field_simp [hd1]; ring
      have h2p : (2 : ℝ) ^ (n + 2) - 2 = 2 * ((2 : ℝ) ^ (n + 1) - 1) := by
        rw [pow_succ']; ring
      rw [h1u, h2p]
      field_simp [hd1, hd2]
    have hih := indepBasisProb_uniform (t := n + 1) hn
    calc (∑ v : TauCeti.NonzeroBitVec (n + 2), u v * if 1 - u v = 0 then 0
          else (1 - u v) ^ (n + 1) * indepBasisProb (projectedDist u v))
        = ∑ v : TauCeti.NonzeroBitVec (n + 2),
            u v * ((1 - u v) ^ (n + 1) * basisProb (n + 1)) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs with hv
          · exact absurd hv hne1
          · rw [hinner v, hih]
      _ = (∑ v : TauCeti.NonzeroBitVec (n + 2), u v * (1 - u v) ^ (n + 1)) * basisProb (n + 1) := by
          simp_rw [← mul_assoc, ← Finset.sum_mul]
      _ = (((2 : ℝ) ^ (n + 2) - 2) / ((2 : ℝ) ^ (n + 2) - 1)) ^ (n + 1) * basisProb (n + 1) := by
          simpa [u] using congrArg (· * basisProb (n + 1))
            (sum_prob_mul_one_sub_pow_uniform (t := n + 2) (by omega))

end IndepBasisProb

end Papers.arxiv_2403_16319
