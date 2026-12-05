module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Furusawa, Tomo Narahara, "On a
   certain identity for the cotangent zeta finite Dirichlet series and its application to the
   Berndt--Arakawa formula", arXiv:2412.05627, https://arxiv.org/abs/2412.05627. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05627.Deformations

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second Deformation of `S_m(k)` into `T_m^{(1)}(k)`, `T_m^{(2)}(k)`, and `U_m(k)`

This module completes Subsection 2.2.2 of Furusawa and Narahara, proving the exact decomposition
`S_m(k) = 2 T_m^{(1)}(k) - 2 η^{2m - 2} T_m^{(2)}(k) + U_m(k)` by applying the partial-fraction
identity for `f_m(u, v)`, re-indexing the inner lattice sums via `u = d v + c w` and
`v = a u - c w`, folding negative indices `v < 0` and `u < 0` using the oddness of `2m - 1`,
and separating the `u = 0` and `v = 0` diagonal boundary sums into `U_m(k)`.

## Main declarations

* `Papers.arxiv_2412_05627.doubleLatticeSum_eq_t1_t2_u`: exact decomposition
  `S_m(k) = 2 T_m^{(1)}(k) - 2 η^{2m - 2} T_m^{(2)}(k) + U_m(k)`.

## Source correspondence

* Equations `\eqref{s_m^1}`, `\eqref{s_m^2}`, `\eqref{t_m^1}`, `\eqref{t_m^2}`, `\eqref{u}`
  (Subsection 2.2.2): `doubleLatticeSum_eq_t1_t2_u`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Real

namespace Papers.arxiv_2412_05627

private lemma c_dvd_sub_mul_iff (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (u v : ℤ) :
    V.1 1 0 ∣ (u - V.1 1 1 * v) ↔ V.1 1 0 ∣ (v - V.1 0 0 * u) := by
  have hdet := sl2_det_coord V
  set a := V.1 0 0
  set b := V.1 0 1
  set c := V.1 1 0
  set d := V.1 1 1
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨-b * v - a * q, ?_⟩
    calc v - a * u = (a * d - b * c) * v - a * u := by rw [hdet, one_mul]
      _ = -b * c * v - a * (u - d * v) := by ring
      _ = -b * c * v - a * (c * q) := by rw [hq]
      _ = c * (-b * v - a * q) := by ring
  · rintro ⟨q, hq⟩
    refine ⟨-b * u - d * q, ?_⟩
    calc u - d * v = (a * d - b * c) * u - d * v := by rw [hdet, one_mul]
      _ = -b * c * u - d * (v - a * u) := by ring
      _ = -b * c * u - d * (c * q) := by rw [hq]
      _ = c * (-b * u - d * q) := by ring

private lemma c_dvd_neg_mul_iff (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (u : ℤ) :
    V.1 1 0 ∣ (-(V.1 0 0 * u)) ↔ V.1 1 0 ∣ u := by
  have h := c_dvd_sub_mul_iff V u 0
  simpa using h.symm

private lemma mobiusAction_sub_eq (V : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {α : ℝ} (hc : (V.1 1 0 : ℝ) ≠ 0)
    (hη : (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ) ≠ 0) (u w : ℤ) :
    (((V.1 0 0 * u - V.1 1 0 * w : ℤ) : ℝ) -
        ((V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ))⁻¹ * (u : ℝ)) / (V.1 1 0 : ℝ) =
      mobiusAction V α * (u : ℝ) - (w : ℝ) := by
  have hdetR : (V.1 0 0 : ℝ) * (V.1 1 1 : ℝ) - (V.1 0 1 : ℝ) * (V.1 1 0 : ℝ) = 1 := by
    exact_mod_cast sl2_det_coord V
  rw [mobiusAction_def]
  push_cast
  field_simp [hc, hη]
  linear_combination (u : ℝ) * hdetR

private lemma inner_sum_t1_reindex {c d k v : ℤ} (hc : 0 < c) {α : ℝ} :
    (∑ u ∈ (Finset.Icc (-k) k).filter (fun u => c ∣ (u - d * v)),
      (1 : ℝ) / ((((c : ℝ) * α + (d : ℝ)) * (v : ℝ) - (u : ℝ)) / (c : ℝ))) =
    ∑ w ∈ Finset.Icc ⌈(-((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ))⌉
        ⌊(((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ))⌋,
      (1 : ℝ) / (α * (v : ℝ) - (w : ℝ)) := by
  have hcR : 0 < (c : ℝ) := Int.cast_pos.mpr hc
  refine Finset.sum_bij (fun u hu => (u - d * v) / c) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    obtain ⟨⟨hlo, hhi⟩, hdvd⟩ := hu
    have hmul : c * ((u - d * v) / c) = u - d * v := Int.mul_ediv_cancel' hdvd
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hcR, le_div_iff₀ hcR]
    have hmulR : (c : ℝ) * (((u - d * v) / c : ℤ) : ℝ) = (u : ℝ) - (d : ℝ) * (v : ℝ) := by
      exact_mod_cast hmul
    have hloR : -(k : ℝ) ≤ (u : ℝ) := by exact_mod_cast hlo
    have hhiR : (u : ℝ) ≤ (k : ℝ) := by exact_mod_cast hhi
    constructor <;> linarith
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_filter] at hu₁ hu₂
    have h1 : c * ((u₁ - d * v) / c) = u₁ - d * v := Int.mul_ediv_cancel' hu₁.2
    have h2 : c * ((u₂ - d * v) / c) = u₂ - d * v := Int.mul_ediv_cancel' hu₂.2
    rw [heq] at h1
    linarith
  · intro w hw
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hcR, le_div_iff₀ hcR] at hw
    refine ⟨d * v + c * w, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact_mod_cast (show -(k : ℝ) ≤ (d * v + c * w : ℤ) by push_cast; linarith)
    · exact_mod_cast (show ((d * v + c * w : ℤ) : ℝ) ≤ (k : ℝ) by push_cast; linarith)
    · refine ⟨w, by ring⟩
    · have hsub : d * v + c * w - d * v = c * w := by ring
      rw [hsub, Int.mul_ediv_cancel_left w hc.ne']
  · intro u hu
    rw [Finset.mem_filter] at hu
    have hmulR : (c : ℝ) * (((u - d * v) / c : ℤ) : ℝ) = (u : ℝ) - (d : ℝ) * (v : ℝ) := by
      exact_mod_cast Int.mul_ediv_cancel' hu.2
    congr 1
    field_simp [hcR.ne']
    linarith

private lemma inner_sum_t2_reindex (V : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hc : 0 < V.1 1 0) {α : ℝ} (hη : (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ) ≠ 0) (K u : ℤ) :
    (∑ v ∈ (Finset.Icc (-K) K).filter (fun v => V.1 1 0 ∣ (u - V.1 1 1 * v)),
      (1 : ℝ) / (((v : ℝ) - ((V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ))⁻¹ * (u : ℝ)) / (V.1 1 0 : ℝ))) =
    ∑ w ∈ Finset.Icc ⌈(-((K : ℝ) - (V.1 0 0 : ℝ) * (u : ℝ)) / (V.1 1 0 : ℝ))⌉
        ⌊(((K : ℝ) + (V.1 0 0 : ℝ) * (u : ℝ)) / (V.1 1 0 : ℝ))⌋,
      (1 : ℝ) / (mobiusAction V α * (u : ℝ) - (w : ℝ)) := by
  set a := V.1 0 0
  set c := V.1 1 0
  have hcR : 0 < (c : ℝ) := Int.cast_pos.mpr hc
  refine Finset.sum_bij (fun v hv => (a * u - v) / c) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter, Finset.mem_Icc, c_dvd_sub_mul_iff] at hv
    obtain ⟨⟨hlo, hhi⟩, ⟨q, hq⟩⟩ := hv
    have hdvd : c ∣ (a * u - v) := ⟨-q, by linarith⟩
    have hmul : c * ((a * u - v) / c) = a * u - v := Int.mul_ediv_cancel' hdvd
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hcR, le_div_iff₀ hcR]
    have hmulR : (c : ℝ) * (((a * u - v) / c : ℤ) : ℝ) = (a : ℝ) * (u : ℝ) - (v : ℝ) := by
      exact_mod_cast hmul
    have hloR : -(K : ℝ) ≤ (v : ℝ) := by exact_mod_cast hlo
    have hhiR : (v : ℝ) ≤ (K : ℝ) := by exact_mod_cast hhi
    constructor <;> linarith
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [Finset.mem_filter, c_dvd_sub_mul_iff] at hv₁ hv₂
    obtain ⟨q₁, hq₁⟩ := hv₁.2
    obtain ⟨q₂, hq₂⟩ := hv₂.2
    have h1 : c * ((a * u - v₁) / c) = a * u - v₁ := Int.mul_ediv_cancel' ⟨-q₁, by linarith⟩
    have h2 : c * ((a * u - v₂) / c) = a * u - v₂ := Int.mul_ediv_cancel' ⟨-q₂, by linarith⟩
    rw [heq] at h1
    linarith
  · intro w hw
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hcR, le_div_iff₀ hcR] at hw
    refine ⟨a * u - c * w, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact_mod_cast (show -(K : ℝ) ≤ (a * u - c * w : ℤ) by push_cast; linarith)
    · exact_mod_cast (show ((a * u - c * w : ℤ) : ℝ) ≤ (K : ℝ) by push_cast; linarith)
    · rw [c_dvd_sub_mul_iff]
      refine ⟨-w, by ring⟩
    · have hsub : a * u - (a * u - c * w) = c * w := by ring
      rw [hsub, Int.mul_ediv_cancel_left w hc.ne']
  · intro v hv
    rw [Finset.mem_filter, c_dvd_sub_mul_iff] at hv
    obtain ⟨q, hq⟩ := hv.2
    have hmul : c * ((a * u - v) / c) = a * u - v := Int.mul_ediv_cancel' ⟨-q, by linarith⟩
    have hv_eq : v = a * u - c * ((a * u - v) / c) := by linarith
    conv_lhs => rw [hv_eq]
    rw [mobiusAction_sub_eq V hcR.ne' hη u ((a * u - v) / c)]

/-- Second deformation of `S_m(k)` (Subsection 2.2.2):
`S_m(k) = 2 T_m^{(1)}(k) - 2 η^{2m - 2} T_m^{(2)}(k) + U_m(k)`. -/
theorem doubleLatticeSum_eq_t1_t2_u (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hc : 0 < V.1 1 0)
    {α : ℝ} (hα : Irrational α)
    (hη_pos : 0 < (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ)) :
    let c : ℤ := V.1 1 0;
    let d : ℤ := V.1 1 1;
    let η : ℝ := (c : ℝ) * α + (d : ℝ);
    (doubleLatticeSum k m c d η : ℂ) =
      2 * (t1Sum k m c d α η : ℂ) -
        2 * (η : ℂ) ^ (2 * m - 2) * (t2Sum k m V α η : ℂ) +
        uSum k m c d η := by
  intro c d η
  set a : ℤ := V.1 0 0
  set K : ℤ := ⌊(k : ℝ) / η⌋
  have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have hη : η ≠ 0 := hη_pos.ne'
  have hK_nn : 0 ≤ K := Int.floor_nonneg.mpr (div_nonneg (Nat.cast_nonneg k) hη_pos.le)
  have hK_toNat : (K.toNat : ℤ) = K := Int.toNat_of_nonneg hK_nn
  have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
  let U : Finset ℤ := (Finset.Icc (-(k : ℤ)) k).erase 0
  let W : Finset ℤ := (Finset.Icc (-K) K).erase 0
  have hsplit_S : doubleLatticeSum k m c d η =
      (∑ p ∈ (U ×ˢ W).filter (fun p => c ∣ (p.1 - d * p.2)),
        (c : ℝ) / ((p.2 : ℝ) ^ (2 * m - 1) * (η * (p.2 : ℝ) - (p.1 : ℝ)))) +
      (∑ p ∈ (U ×ˢ W).filter (fun p => c ∣ (p.1 - d * p.2)),
        -((c : ℝ) * η ^ (2 * m - 2)) /
          ((p.1 : ℝ) ^ (2 * m - 1) * ((p.2 : ℝ) - η⁻¹ * (p.1 : ℝ)))) := by
    rw [doubleLatticeSum_def]
    dsimp only
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have hu0 : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Finset.mem_erase.mp hp.1.1).1
    have hv0 : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Finset.mem_erase.mp hp.1.2).1
    have huv0 : (p.1 : ℝ) - η * (p.2 : ℝ) ≠ 0 :=
      sub_eta_mul_ne_zero_of_irrational hα hc.ne' (Finset.mem_erase.mp hp.1.2).1
    rw [doubleLatticeKernel_partial_fractions hm hη hu0 hv0 huv0]
    ring
  have hS1 :
      ((∑ p ∈ (U ×ˢ W).filter (fun p => c ∣ (p.1 - d * p.2)),
        (c : ℝ) / ((p.2 : ℝ) ^ (2 * m - 1) * (η * (p.2 : ℝ) - (p.1 : ℝ))) : ℝ) : ℂ) =
      2 * (t1Sum k m c d α η : ℂ) -
        ((η : ℂ)⁻¹) * ∑ j ∈ Finset.range c.natAbs,
          bernoulliExpSum K.toNat (2 * m) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ)) := by
    have hgroup_v :
        (∑ p ∈ (U ×ˢ W).filter (fun p => c ∣ (p.1 - d * p.2)),
          (c : ℝ) / ((p.2 : ℝ) ^ (2 * m - 1) * (η * (p.2 : ℝ) - (p.1 : ℝ)))) =
        (∑ v ∈ W, (1 / (v : ℝ) ^ (2 * m - 1)) *
          ∑ w ∈ Finset.Icc ⌈(-((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ))⌉
              ⌊(((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ))⌋,
            (1 : ℝ) / (α * (v : ℝ) - (w : ℝ))) -
        η⁻¹ * ∑ v ∈ W.filter (fun v => c ∣ (-d * v)), (c : ℝ) / (v : ℝ) ^ (2 * m) := by
      have hprod :
          (∑ p ∈ (U ×ˢ W).filter (fun p => c ∣ (p.1 - d * p.2)),
            (c : ℝ) / ((p.2 : ℝ) ^ (2 * m - 1) * (η * (p.2 : ℝ) - (p.1 : ℝ)))) =
          ∑ v ∈ W, (1 / (v : ℝ) ^ (2 * m - 1)) *
            ∑ u ∈ U.filter (fun u => c ∣ (u - d * v)),
              (1 : ℝ) / ((η * (v : ℝ) - (u : ℝ)) / (c : ℝ)) := by
        rw [Finset.sum_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs
        · field_simp [hcR]
        · ring
      rw [hprod]
      have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(k : ℤ)) k :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have herase : ∀ v ∈ W,
          (∑ u ∈ U.filter (fun u => c ∣ (u - d * v)),
            (1 : ℝ) / ((η * (v : ℝ) - (u : ℝ)) / (c : ℝ))) =
          (∑ u ∈ (Finset.Icc (-(k : ℤ)) k).filter (fun u => c ∣ (u - d * v)),
            (1 : ℝ) / ((η * (v : ℝ) - (u : ℝ)) / (c : ℝ))) -
          if c ∣ (-d * v) then (c : ℝ) / (η * (v : ℝ)) else 0 := by
        intro v _
        have hflt : (Finset.Icc (-(k : ℤ)) k).filter (fun u => c ∣ (u - d * v)) =
            if c ∣ (-d * v) then
              insert 0 (U.filter (fun u => c ∣ (u - d * v)))
            else U.filter (fun u => c ∣ (u - d * v)) := by
          ext u
          split_ifs with h0
          · simp only [U, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hu, hdvd⟩
              by_cases hu0 : u = 0
              · exact Or.inl hu0
              · exact Or.inr ⟨⟨hu0, hu⟩, hdvd⟩
            · rintro (rfl | ⟨⟨_, hu⟩, hdvd⟩)
              · exact ⟨h0_mem, by simpa using h0⟩
              · exact ⟨hu, hdvd⟩
          · simp only [U, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hu, hdvd⟩
              refine ⟨⟨?_, hu⟩, hdvd⟩
              intro hu0; subst hu0; apply h0; simpa using hdvd
            · rintro ⟨⟨_, hu⟩, hdvd⟩; exact ⟨hu, hdvd⟩
        rw [hflt]
        split_ifs with h0
        · rw [Finset.sum_insert (by simp [U])]
          simp only [Int.cast_zero, sub_zero, one_div_div]
          ring
        · ring
      have hsum_rw :
          (∑ v ∈ W, (1 / (v : ℝ) ^ (2 * m - 1)) *
            ∑ u ∈ U.filter (fun u => c ∣ (u - d * v)),
              (1 : ℝ) / ((η * (v : ℝ) - (u : ℝ)) / (c : ℝ))) =
          ∑ v ∈ W,
            ((1 / (v : ℝ) ^ (2 * m - 1)) *
               ∑ w ∈ Finset.Icc ⌈(-((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ))⌉
                   ⌊(((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ))⌋,
                 (1 : ℝ) / (α * (v : ℝ) - (w : ℝ)) -
             (1 / (v : ℝ) ^ (2 * m - 1)) *
               (if c ∣ (-d * v) then (c : ℝ) / (η * (v : ℝ)) else 0)) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [herase v hv, mul_sub]
        dsimp only [c, d, η]
        rw [inner_sum_t1_reindex hc, Int.cast_natCast]
      rw [hsum_rw, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv0 : (v : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Finset.mem_erase.mp hv).1
      split_ifs
      · have h2m : 2 * m = (2 * m - 1) + 1 := by omega
        conv_rhs => rw [h2m, pow_succ]
        field_simp [hv0, hη]
      · ring
    have hfold_v :
        (∑ v ∈ W, (1 / (v : ℝ) ^ (2 * m - 1)) *
          ∑ w ∈ Finset.Icc ⌈(-((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ))⌉
              ⌊(((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ))⌋,
            (1 : ℝ) / (α * (v : ℝ) - (w : ℝ))) =
        2 * t1Sum k m c d α η := by
      have hW_split : W = Finset.Icc (1 : ℤ) K ∪ Finset.Icc (-K) (-1) := by
        ext v
        simp only [W, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
        omega
      have hW_disj : Disjoint (Finset.Icc (1 : ℤ) K) (Finset.Icc (-K) (-1)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_Icc] at hv1 hv2
        omega
      rw [hW_split, Finset.sum_union hW_disj]
      have hneg_v :
          (∑ v ∈ Finset.Icc (-K) (-1), (1 / (v : ℝ) ^ (2 * m - 1)) *
            ∑ w ∈ Finset.Icc ⌈(-((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ))⌉
                ⌊(((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ))⌋,
              (1 : ℝ) / (α * (v : ℝ) - (w : ℝ))) =
          t1Sum k m c d α η := by
        rw [t1Sum_def]
        dsimp only
        refine Finset.sum_bij (fun v _ => -v) ?_ ?_ ?_ ?_
        · intro v hv; simp only [Finset.mem_Icc] at hv ⊢; omega
        · intro v₁ _ v₂ _ heq; omega
        · intro v hv; simp only [Finset.mem_Icc] at hv
          exact ⟨-v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_neg v⟩
        · intro v _
          have hlo_eq : ⌈(-((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ))⌉ =
              -⌊(((k : ℝ) - (d : ℝ) * ((-v : ℤ) : ℝ)) / (c : ℝ))⌋ := by
            have harg : -((k : ℝ) + (d : ℝ) * (v : ℝ)) / (c : ℝ) =
                -((((k : ℝ) - (d : ℝ) * ((-v : ℤ) : ℝ)) / (c : ℝ))) := by push_cast; ring
            rw [harg, Int.ceil_neg]
          have hhi_eq : ⌊(((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ))⌋ =
              -⌈(-((k : ℝ) + (d : ℝ) * ((-v : ℤ) : ℝ)) / (c : ℝ))⌉ := by
            have harg : (((k : ℝ) - (d : ℝ) * (v : ℝ)) / (c : ℝ)) =
                -((-((k : ℝ) + (d : ℝ) * ((-v : ℤ) : ℝ)) / (c : ℝ))) := by push_cast; ring
            rw [harg, Int.floor_neg]
          rw [hlo_eq, hhi_eq]
          have hinner_w :
              (∑ w ∈ Finset.Icc (-⌊(((k : ℝ) - (d : ℝ) * ((-v : ℤ) : ℝ)) / (c : ℝ))⌋)
                  (-⌈(-((k : ℝ) + (d : ℝ) * ((-v : ℤ) : ℝ)) / (c : ℝ))⌉),
                (1 : ℝ) / (α * (v : ℝ) - (w : ℝ))) =
              -(∑ w ∈ Finset.Icc ⌈(-((k : ℝ) + (d : ℝ) * ((-v : ℤ) : ℝ)) / (c : ℝ))⌉
                  ⌊(((k : ℝ) - (d : ℝ) * ((-v : ℤ) : ℝ)) / (c : ℝ))⌋,
                (1 : ℝ) / (α * ((-v : ℤ) : ℝ) - (w : ℝ))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun w _ => -w) ?_ ?_ ?_ ?_
            · intro w hw; simp only [Finset.mem_Icc] at hw ⊢; omega
            · intro w₁ _ w₂ _ heq; omega
            · intro w hw; simp only [Finset.mem_Icc] at hw
              exact ⟨-w, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_neg w⟩
            · intro w _
              have : α * (v : ℝ) - (w : ℝ) = -(α * ((-v : ℤ) : ℝ) - ((-w : ℤ) : ℝ)) := by
                push_cast; ring
              rw [this, div_neg]
          rw [hinner_w]
          have hpow_neg : ((-v : ℤ) : ℝ) ^ (2 * m - 1) = -((v : ℝ) ^ (2 * m - 1)) := by
            rw [Int.cast_neg, hodd.neg_pow]
          rw [hpow_neg]
          ring
      rw [hneg_v]
      rw [t1Sum_def]
      dsimp only
      ring
    have hdiag_v :
        ((η⁻¹ * ∑ v ∈ W.filter (fun v => c ∣ (-d * v)), (c : ℝ) / (v : ℝ) ^ (2 * m) : ℝ) : ℂ) =
        ((η : ℂ)⁻¹) * ∑ j ∈ Finset.range c.natAbs,
          bernoulliExpSum K.toNat (2 * m) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ)) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum, Complex.ofReal_div,
        Complex.ofReal_intCast, Complex.ofReal_pow]
      congr 1
      rw [Finset.sum_filter]
      have hterm_v : ∀ v ∈ W,
          (if c ∣ (-d * v) then (c : ℂ) / (v : ℂ) ^ (2 * m) else 0) =
          ∑ j ∈ Finset.range c.natAbs,
            eChar ((v : ℝ) * ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) *
              ((v : ℂ) ^ ((2 * m : ℕ) : ℤ))⁻¹ := by
        intro v _
        have hsum_j :
            (∑ j ∈ Finset.range c.natAbs,
              eChar ((v : ℝ) * ((-(d : ℝ) * (j : ℝ)) / (c : ℝ)))) =
            if c ∣ (-d * v) then (c : ℂ) else 0 := by
          convert sum_eChar_zmod hc (-d * v) using 2 with j
          congr 1
          push_cast
          ring
        rw [← Finset.sum_mul, hsum_j]
        split_ifs
        · rw [zpow_natCast, div_eq_mul_inv]
        · simp
      rw [Finset.sum_congr rfl hterm_v, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [bernoulliExpSum_def]
      dsimp only [W]
      rw [hK_toNat]
    rw [hgroup_v, hfold_v, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, hdiag_v]
  have hS2 :
      ((∑ p ∈ (U ×ˢ W).filter (fun p => c ∣ (p.1 - d * p.2)),
        -((c : ℝ) * η ^ (2 * m - 2)) /
          ((p.1 : ℝ) ^ (2 * m - 1) * ((p.2 : ℝ) - η⁻¹ * (p.1 : ℝ))) : ℝ) : ℂ) =
      -2 * (η : ℂ) ^ (2 * m - 2) * (t2Sum k m V α η : ℂ) -
        (η : ℂ) ^ ((2 * m : ℤ) - 1) * ∑ j ∈ Finset.range c.natAbs,
          bernoulliExpSum k (2 * m) ((j : ℝ) / (c : ℝ)) := by
    have hgroup_u :
        (∑ p ∈ (U ×ˢ W).filter (fun p => c ∣ (p.1 - d * p.2)),
          -((c : ℝ) * η ^ (2 * m - 2)) /
            ((p.1 : ℝ) ^ (2 * m - 1) * ((p.2 : ℝ) - η⁻¹ * (p.1 : ℝ)))) =
        -(η ^ (2 * m - 2) *
          ∑ u ∈ U, (1 / (u : ℝ) ^ (2 * m - 1)) *
            ∑ w ∈ Finset.Icc ⌈(-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))⌉
                ⌊(((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))⌋,
              (1 : ℝ) / (mobiusAction V α * (u : ℝ) - (w : ℝ))) -
        η ^ (2 * m - 1) * ∑ u ∈ U.filter (fun u => c ∣ u), (c : ℝ) / (u : ℝ) ^ (2 * m) := by
      have hprod :
          (∑ p ∈ (U ×ˢ W).filter (fun p => c ∣ (p.1 - d * p.2)),
            -((c : ℝ) * η ^ (2 * m - 2)) /
              ((p.1 : ℝ) ^ (2 * m - 1) * ((p.2 : ℝ) - η⁻¹ * (p.1 : ℝ)))) =
          -(η ^ (2 * m - 2) *
            ∑ u ∈ U, (1 / (u : ℝ) ^ (2 * m - 1)) *
              ∑ v ∈ W.filter (fun v => c ∣ (u - d * v)),
                (1 : ℝ) / (((v : ℝ) - η⁻¹ * (u : ℝ)) / (c : ℝ))) := by
        rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs
        · field_simp [hcR]
        · ring
      rw [hprod]
      have h0_mem : (0 : ℤ) ∈ Finset.Icc (-K) K :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have herase : ∀ u ∈ U,
          (∑ v ∈ W.filter (fun v => c ∣ (u - d * v)),
            (1 : ℝ) / (((v : ℝ) - η⁻¹ * (u : ℝ)) / (c : ℝ))) =
          (∑ v ∈ (Finset.Icc (-K) K).filter (fun v => c ∣ (u - d * v)),
            (1 : ℝ) / (((v : ℝ) - η⁻¹ * (u : ℝ)) / (c : ℝ))) -
          if c ∣ u then -((c : ℝ) * η / (u : ℝ)) else 0 := by
        intro u hu
        have hu0 : (u : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Finset.mem_erase.mp hu).1
        have hflt : (Finset.Icc (-K) K).filter (fun v => c ∣ (u - d * v)) =
            if c ∣ u then
              insert 0 (W.filter (fun v => c ∣ (u - d * v)))
            else W.filter (fun v => c ∣ (u - d * v)) := by
          ext v
          split_ifs with h0
          · simp only [W, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hv, hdvd⟩
              by_cases hv0 : v = 0
              · exact Or.inl hv0
              · exact Or.inr ⟨⟨hv0, hv⟩, hdvd⟩
            · rintro (rfl | ⟨⟨_, hv⟩, hdvd⟩)
              · exact ⟨h0_mem, by simpa using h0⟩
              · exact ⟨hv, hdvd⟩
          · simp only [W, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hv, hdvd⟩
              refine ⟨⟨?_, hv⟩, hdvd⟩
              intro hv0; subst hv0; apply h0; simpa using hdvd
            · rintro ⟨⟨_, hv⟩, hdvd⟩; exact ⟨hv, hdvd⟩
        rw [hflt]
        split_ifs with h0
        · rw [Finset.sum_insert (by simp [W])]
          simp only [Int.cast_zero, zero_sub]
          have h0val : (1 : ℝ) / (-(η⁻¹ * (u : ℝ)) / (c : ℝ)) = -((c : ℝ) * η / (u : ℝ)) := by
            field_simp [hcR, hη, hu0]
          rw [h0val]
          ring
        · ring
      have hsum_rw :
          (∑ u ∈ U, (1 / (u : ℝ) ^ (2 * m - 1)) *
            ∑ v ∈ W.filter (fun v => c ∣ (u - d * v)),
              (1 : ℝ) / (((v : ℝ) - η⁻¹ * (u : ℝ)) / (c : ℝ))) =
          ∑ u ∈ U,
            ((1 / (u : ℝ) ^ (2 * m - 1)) *
               ∑ w ∈ Finset.Icc ⌈(-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))⌉
                   ⌊(((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))⌋,
                 (1 : ℝ) / (mobiusAction V α * (u : ℝ) - (w : ℝ)) -
             (1 / (u : ℝ) ^ (2 * m - 1)) *
               (if c ∣ u then -((c : ℝ) * η / (u : ℝ)) else 0)) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [herase u hu, mul_sub]
        dsimp only [a, c, d, η]
        rw [inner_sum_t2_reindex V hc hη K]
      rw [hsum_rw, Finset.sum_sub_distrib, mul_sub, neg_sub, sub_eq_add_neg, add_comm]
      rw [sub_eq_add_neg (-(η ^ (2 * m - 2) * _))]
      congr 1
      rw [Finset.mul_sum, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu0 : (u : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Finset.mem_erase.mp hu).1
      split_ifs
      · have h2m1 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
        have h2m2 : 2 * m = (2 * m - 2) + 2 := by omega
        have hu_pow : (u : ℝ) ^ (2 * m) = (u : ℝ) ^ (2 * m - 2) * (u : ℝ) ^ 2 := by
          conv_lhs => rw [h2m2, pow_add]
        have hu1_pow : (u : ℝ) ^ (2 * m - 1) = (u : ℝ) ^ (2 * m - 2) * (u : ℝ) := by
          rw [← pow_succ, h2m1]
        have heta_pow : η ^ (2 * m - 1) = η ^ (2 * m - 2) * η := by
          rw [← pow_succ, h2m1]
        rw [hu_pow, hu1_pow, heta_pow]
        field_simp [hu0, hη]
      · ring
    have hfold_u :
        (∑ u ∈ U, (1 / (u : ℝ) ^ (2 * m - 1)) *
          ∑ w ∈ Finset.Icc ⌈(-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))⌉
              ⌊(((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))⌋,
            (1 : ℝ) / (mobiusAction V α * (u : ℝ) - (w : ℝ))) =
        2 * t2Sum k m V α η := by
      have hU_split : U = Finset.Icc (1 : ℤ) k ∪ Finset.Icc (-(k : ℤ)) (-1) := by
        ext u
        simp only [U, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
        omega
      have hU_disj : Disjoint (Finset.Icc (1 : ℤ) k) (Finset.Icc (-(k : ℤ)) (-1)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_Icc] at hu1 hu2
        omega
      rw [hU_split, Finset.sum_union hU_disj]
      have hneg_u :
          (∑ u ∈ Finset.Icc (-(k : ℤ)) (-1), (1 / (u : ℝ) ^ (2 * m - 1)) *
            ∑ w ∈ Finset.Icc ⌈(-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))⌉
                ⌊(((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))⌋,
              (1 : ℝ) / (mobiusAction V α * (u : ℝ) - (w : ℝ))) =
          t2Sum k m V α η := by
        rw [t2Sum_def]
        dsimp only
        refine Finset.sum_bij (fun u _ => -u) ?_ ?_ ?_ ?_
        · intro u hv; simp only [Finset.mem_Icc] at hv ⊢; omega
        · intro u₁ _ u₂ _ heq; omega
        · intro u hv; simp only [Finset.mem_Icc] at hv
          exact ⟨-u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_neg u⟩
        · intro u _
          have hlo_eq : ⌈(-((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))⌉ =
              -⌊(((K : ℝ) + (a : ℝ) * ((-u : ℤ) : ℝ)) / (c : ℝ))⌋ := by
            have harg : -((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ) =
                -((((K : ℝ) + (a : ℝ) * ((-u : ℤ) : ℝ)) / (c : ℝ))) := by push_cast; ring
            rw [harg, Int.ceil_neg]
          have hhi_eq : ⌊(((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ))⌋ =
              -⌈(-((K : ℝ) - (a : ℝ) * ((-u : ℤ) : ℝ)) / (c : ℝ))⌉ := by
            have harg : (((K : ℝ) + (a : ℝ) * (u : ℝ)) / (c : ℝ)) =
                -((-((K : ℝ) - (a : ℝ) * ((-u : ℤ) : ℝ)) / (c : ℝ))) := by push_cast; ring
            rw [harg, Int.floor_neg]
          rw [hlo_eq, hhi_eq]
          have hinner_w :
              (∑ w ∈ Finset.Icc (-⌊(((K : ℝ) + (a : ℝ) * ((-u : ℤ) : ℝ)) / (c : ℝ))⌋)
                  (-⌈(-((K : ℝ) - (a : ℝ) * ((-u : ℤ) : ℝ)) / (c : ℝ))⌉),
                (1 : ℝ) / (mobiusAction V α * (u : ℝ) - (w : ℝ))) =
              -(∑ w ∈ Finset.Icc ⌈(-((K : ℝ) - (a : ℝ) * ((-u : ℤ) : ℝ)) / (c : ℝ))⌉
                  ⌊(((K : ℝ) + (a : ℝ) * ((-u : ℤ) : ℝ)) / (c : ℝ))⌋,
                (1 : ℝ) / (mobiusAction V α * ((-u : ℤ) : ℝ) - (w : ℝ))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_bij (fun w _ => -w) ?_ ?_ ?_ ?_
            · intro w hw; simp only [Finset.mem_Icc] at hw ⊢; omega
            · intro w₁ _ w₂ _ heq; omega
            · intro w hw; simp only [Finset.mem_Icc] at hw
              exact ⟨-w, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, neg_neg w⟩
            · intro w _
              have : mobiusAction V α * (u : ℝ) - (w : ℝ) =
                  -(mobiusAction V α * ((-u : ℤ) : ℝ) - ((-w : ℤ) : ℝ)) := by push_cast; ring
              rw [this, div_neg]
          rw [hinner_w]
          have hpow_neg : ((-u : ℤ) : ℝ) ^ (2 * m - 1) = -((u : ℝ) ^ (2 * m - 1)) := by
            rw [Int.cast_neg, hodd.neg_pow]
          rw [hpow_neg]
          ring
      rw [hneg_u]
      rw [t2Sum_def]
      dsimp only
      ring
    have hdiag_u :
        ((η ^ (2 * m - 1) * ∑ u ∈ U.filter (fun u => c ∣ u),
          (c : ℝ) / (u : ℝ) ^ (2 * m) : ℝ) : ℂ) =
        (η : ℂ) ^ ((2 * m : ℤ) - 1) * ∑ j ∈ Finset.range c.natAbs,
          bernoulliExpSum k (2 * m) ((j : ℝ) / (c : ℝ)) := by
      have hexp : ((2 * m - 1 : ℕ) : ℤ) = (2 * m : ℤ) - 1 := by omega
      simp only [Complex.ofReal_mul, ← zpow_natCast, Complex.ofReal_zpow, hexp,
        Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_intCast]
      congr 1
      rw [Finset.sum_filter]
      have hterm_u : ∀ u ∈ U,
          (if c ∣ u then (c : ℂ) / (u : ℂ) ^ ((2 * m : ℕ) : ℤ) else 0) =
          ∑ j ∈ Finset.range c.natAbs,
            eChar ((u : ℝ) * ((j : ℝ) / (c : ℝ))) * ((u : ℂ) ^ ((2 * m : ℕ) : ℤ))⁻¹ := by
        intro u _
        have hsum_j :
            (∑ j ∈ Finset.range c.natAbs, eChar ((u : ℝ) * ((j : ℝ) / (c : ℝ)))) =
            if c ∣ u then (c : ℂ) else 0 := by
          convert sum_eChar_zmod hc u using 2 with j
          congr 1
          push_cast
          ring
        rw [← Finset.sum_mul, hsum_j]
        split_ifs <;> simp [div_eq_mul_inv]
      rw [Finset.sum_congr rfl hterm_u, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [bernoulliExpSum_def]
    rw [hgroup_u, hfold_u, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat, hdiag_u]
    ring
  rw [hsplit_S, Complex.ofReal_add, hS1, hS2]
  rw [uSum_def]
  dsimp only
  ring

end Papers.arxiv_2412_05627
