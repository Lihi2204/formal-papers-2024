module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Jackson Kernel and Exact Moment-Matching Weights

This module constructs the discrete Fejér and Jackson kernels `fejerKernel`, `jacksonKernel` on
`6 * d` equispaced nodes `u_j = π j / (3 d)` together with signed moment-matching weights
`jacksonWeight d` and their positive/negative probability split `jacksonMuP d`, `jacksonMuM d`.
-/

open scoped BigOperators

namespace Papers.arxiv_2403_09033

public section

/-! ### Part 1: Discrete roots of unity, Fejér kernel, and Jackson kernel -/

/-- The `j`-th equispaced grid angle `u_j = π * j / (3 * d)` on `[0, 2π)`. -/
noncomputable def jacksonAngle (d : ℕ) (j : Fin (6 * d)) : ℝ :=
  Real.pi * (j.1 : ℝ) / (3 * (d : ℝ))

theorem jacksonAngle_eq (d : ℕ) (j : Fin (6 * d)) :
    jacksonAngle d j = Real.pi * (j.1 : ℝ) / (3 * (d : ℝ)) := by rfl

private lemma sum_exp_jacksonAngle {d : ℕ} (hd : 1 ≤ d) (s : ℤ) :
    ∑ j : Fin (6 * d), Complex.exp (Complex.I * (s : ℂ) * (jacksonAngle d j : ℂ)) =
      if ((6 * d : ℕ) : ℤ) ∣ s then ((6 * d : ℕ) : ℂ) else 0 := by
  let M : ℕ := 6 * d
  have hM_pos : 0 < M := by omega
  let ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) / (M : ℂ))
  have hterm : ∀ j : Fin M,
      Complex.exp (Complex.I * (s : ℂ) * (jacksonAngle d j : ℂ)) = ω ^ j.1 := fun j => by
    simp only [ω, jacksonAngle, M, ← Complex.exp_nat_mul]
    congr 1
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hd0]; ring
  simp_rw [hterm]
  rw [← Finset.sum_range (n := M) (fun k : ℕ => ω ^ k)]
  by_cases hdvd : ((M : ℕ) : ℤ) ∣ s
  · simp only [M, hdvd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdvd
    have hω1 : ω = 1 := by
      simp only [ω]
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((M : ℤ) * q : ℤ) : ℂ) / (M : ℂ) =
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [hM0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hω1]
  · simp only [M, hdvd, ↓reduceIte]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hsC : (s : ℂ) = ((M : ℤ) * q : ℤ) := by
        have hmul : 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) =
            (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (M : ℂ) := by
          have := (div_eq_iff hM0).mp hq
          exact this
        have hfac : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
          exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) hI
        have hcancel : (s : ℂ) = (q : ℂ) * (M : ℂ) := by
          apply mul_left_cancel₀ hfac
          linear_combination hmul
        push_cast; linear_combination hcancel
      have hsZ : s = (M : ℤ) * q := Int.cast_injective hsC
      exact hdvd ⟨q, hsZ⟩
    have hωM : ω ^ M = 1 := by
      simp only [ω, ← Complex.exp_nat_mul]
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) / (M : ℂ)) =
          (s : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hM0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I s
    have hgeom := geom_sum_mul ω M
    rw [hωM, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hω_ne)

/-- Triangular Fejér Fourier coefficient `1 - |a| / d` for `|a| < d`, and `0` otherwise. -/
noncomputable def fejerCoeff (d : ℕ) (a : ℤ) : ℝ :=
  if a.natAbs < d then 1 - (a.natAbs : ℝ) / (d : ℝ) else 0

theorem fejerCoeff_nonneg (d : ℕ) (a : ℤ) : 0 ≤ fejerCoeff d a := by
  unfold fejerCoeff
  split_ifs with h
  · have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have ha : (a.natAbs : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr h.le
    rw [sub_nonneg, div_le_one hd]
    exact ha
  · exact le_rfl

theorem fejerCoeff_neg (d : ℕ) (a : ℤ) : fejerCoeff d (-a) = fejerCoeff d a := by
  simp [fejerCoeff]

/-- Fejér kernel `F_d(u) = ∑_{a = -(d-1)}^{d-1} (1 - |a|/d) cos(a u)`. -/
noncomputable def fejerKernel (d : ℕ) (u : ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1), fejerCoeff d a * Real.cos ((a : ℝ) * u)

theorem fejerKernel_eq (d : ℕ) (u : ℝ) :
    fejerKernel d u =
      ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1), fejerCoeff d a * Real.cos ((a : ℝ) * u) := by
  rfl

private lemma fejerKernel_eq_complex (d : ℕ) (u : ℝ) :
    (fejerKernel d u : ℂ) =
      ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1),
        (fejerCoeff d a : ℂ) * Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)) := by
  have hsym : ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1),
      fejerCoeff d a * Real.sin ((a : ℝ) * u) = 0 := by
    let S := Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1)
    have hneg : ∑ a ∈ S, fejerCoeff d a * Real.sin ((a : ℝ) * u) =
        ∑ a ∈ S, -(fejerCoeff d a * Real.sin ((a : ℝ) * u)) := by
      refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ ?_
      · intro a ha; simp only [S, Finset.mem_Icc] at ha ⊢; omega
      · intro a _ b _ hab; omega
      · intro a ha; exact ⟨-a, by simp only [S, Finset.mem_Icc] at ha ⊢; omega, neg_neg a⟩
      · intro a _
        rw [fejerCoeff_neg, Int.cast_neg, neg_mul, Real.sin_neg, mul_neg]; ring
    rw [Finset.sum_neg_distrib] at hneg
    linarith
  unfold fejerKernel
  rw [Complex.ofReal_sum]
  have hre : ∀ a : ℤ,
      (fejerCoeff d a : ℂ) * Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)) =
        (fejerCoeff d a * Real.cos ((a : ℝ) * u) : ℝ) +
          Complex.I * (fejerCoeff d a * Real.sin ((a : ℝ) * u) : ℝ) := fun a => by
    have he : Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)) =
        (Real.cos ((a : ℝ) * u) : ℂ) + Complex.I * (Real.sin ((a : ℝ) * u) : ℂ) := by
      rw [show Complex.I * (a : ℂ) * (u : ℂ) = (((a : ℝ) * u : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    rw [he]; push_cast; ring
  simp_rw [hre, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum, hsym,
    Complex.ofReal_zero, mul_zero, add_zero]

theorem fejerKernel_nonneg {d : ℕ} (hd : 1 ≤ d) (u : ℝ) : 0 ≤ fejerKernel d u := by
  let z : ℂ := ∑ k ∈ Finset.range d, Complex.exp (Complex.I * (k : ℂ) * (u : ℂ))
  have hnsq : (Complex.normSq z : ℂ) = (d : ℂ) * (fejerKernel d u : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul_sum]
    have hconj : ∀ k : ℕ,
        (starRingEnd ℂ) (Complex.exp (Complex.I * (k : ℂ) * (u : ℂ))) =
          Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * (u : ℂ)) := fun k => by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, map_natCast, Complex.conj_ofReal, Int.cast_natCast]
      ring
    have hpair : ∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d,
          (starRingEnd ℂ) (Complex.exp (Complex.I * (k : ℂ) * (u : ℂ))) *
            Complex.exp (Complex.I * (l : ℂ) * (u : ℂ)) =
        ∑ p ∈ Finset.range d ×ˢ Finset.range d,
          Complex.exp (Complex.I * (((p.2 : ℤ) - (p.1 : ℤ) : ℤ) : ℂ) * (u : ℂ)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [hconj k, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hpair, fejerKernel_eq_complex, Finset.mul_sum]
    have hmaps : ∀ p ∈ Finset.range d ×ˢ Finset.range d,
        ((p.2 : ℤ) - (p.1 : ℤ)) ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1) := fun p hp => by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_Icc]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Icc] at ha
    have hconst : ∑ p ∈ (Finset.range d ×ˢ Finset.range d).filter
          (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = a),
          Complex.exp (Complex.I * (((p.2 : ℤ) - (p.1 : ℤ) : ℤ) : ℂ) * (u : ℂ)) =
        (((Finset.range d ×ˢ Finset.range d).filter
          (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = a)).card : ℂ) *
          Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)) := by
      have hcongr : ∑ p ∈ (Finset.range d ×ˢ Finset.range d).filter
            (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = a),
            Complex.exp (Complex.I * (((p.2 : ℤ) - (p.1 : ℤ) : ℤ) : ℂ) * (u : ℂ)) =
          ∑ _p ∈ (Finset.range d ×ˢ Finset.range d).filter
            (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = a),
            Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)) :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hconst, ← mul_assoc]
    congr 1
    have hcard : ((Finset.range d ×ˢ Finset.range d).filter
        (fun p : ℕ × ℕ => (p.2 : ℤ) - (p.1 : ℤ) = a)).card = d - a.natAbs := by
      have ha_lt : a.natAbs < d := by omega
      rw [← Finset.card_range (d - a.natAbs)]
      by_cases ha0 : 0 ≤ a
      · refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          rw [Finset.mem_range]; omega
        · intro p hp q hq hpq
          rw [Finset.mem_filter] at hp hq
          ext
          · exact hpq
          · omega
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨(k, k + a.natAbs), ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          omega
      · refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          rw [Finset.mem_range]; omega
        · intro p hp q hq hpq
          rw [Finset.mem_filter] at hp hq
          ext
          · omega
          · exact hpq
        · intro l hl
          rw [Finset.mem_range] at hl
          refine ⟨(l + a.natAbs, l), ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          omega
    rw [hcard]
    have ha_lt : a.natAbs < d := by omega
    simp only [fejerCoeff, ha_lt, ↓reduceIte]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub ha_lt.le]
    push_cast; field_simp [hd0]
  have hreal : Complex.normSq z = (d : ℝ) * fejerKernel d u := by
    have := congrArg Complex.re hnsq
    simpa using this
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hnn : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
  nlinarith

theorem fejerKernel_zero {d : ℕ} (hd : 1 ≤ d) : fejerKernel d 0 = (d : ℝ) := by
  have hsum : ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1), fejerCoeff d a = (d : ℝ) := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpart :
        ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1), fejerCoeff d a =
          1 + 2 * ∑ m ∈ Finset.Icc 1 (d - 1), (1 - (m : ℝ) / (d : ℝ)) := by
      let posS := (Finset.Icc 1 (d - 1)).image (fun m : ℕ => (m : ℤ))
      let negS := (Finset.Icc 1 (d - 1)).image (fun m : ℕ => -(m : ℤ))
      have hdecomp : Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1) = insert 0 (posS ∪ negS) := by
        ext a
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image, posS,
          negS]
        constructor
        · intro ha
          by_cases h0 : a = 0
          · exact Or.inl h0
          · right
            by_cases hp : 0 < a
            · left; exact ⟨a.toNat, by omega, by omega⟩
            · right; exact ⟨(-a).toNat, by omega, by omega⟩
        · rintro (rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
      have h0not : (0 : ℤ) ∉ posS ∪ negS := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, posS, negS]; omega
      have hdisj : Disjoint posS negS := by
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_image, Finset.mem_Icc, posS, negS] at ha hb
        omega
      rw [hdecomp, Finset.sum_insert h0not, Finset.sum_union hdisj]
      have h0val : fejerCoeff d 0 = 1 := by
        simp [fejerCoeff, show 0 < d by omega]
      have hpos : ∑ a ∈ posS, fejerCoeff d a =
          ∑ m ∈ Finset.Icc 1 (d - 1), (1 - (m : ℝ) / (d : ℝ)) := by
        simp only [posS]
        rw [Finset.sum_image (fun x _ y _ hxy => by omega)]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        have hlt : m < d := by omega
        simp [fejerCoeff, hlt]
      have hneg : ∑ a ∈ negS, fejerCoeff d a =
          ∑ m ∈ Finset.Icc 1 (d - 1), (1 - (m : ℝ) / (d : ℝ)) := by
        simp only [negS]
        rw [Finset.sum_image (fun x _ y _ hxy => by omega)]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        have hlt : m < d := by omega
        simp [fejerCoeff, hlt]
      rw [h0val, hpos, hneg]; ring
    rw [hpart]
    have hsum_m : ∑ m ∈ Finset.Icc 1 (d - 1), (m : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
      have hnat : 2 * ∑ m ∈ Finset.range d, m = d * (d - 1) := by
        have := Finset.sum_range_id_mul_two d
        linarith
      have heq : ∑ m ∈ Finset.Icc 1 (d - 1), (m : ℝ) = ∑ m ∈ Finset.range d, (m : ℝ) := by
        symm
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hd]
        simp only [Nat.cast_zero, zero_add]
        have hset : Finset.Ico 1 d = Finset.Icc 1 (d - 1) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hset]
      rw [heq]
      have hreal : (2 : ℝ) * ∑ m ∈ Finset.range d, (m : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
        have hcast : ((2 * ∑ m ∈ Finset.range d, m : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_sub hd, Nat.cast_one] at hcast
        simpa using hcast
      linarith
    have hcard_Icc : ((Finset.Icc 1 (d - 1)).card : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.card_Icc, Nat.sub_add_cancel hd, Nat.cast_sub hd, Nat.cast_one]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_Icc,
      ← Finset.sum_div, hsum_m]
    field_simp [hd0]; ring
  unfold fejerKernel
  simpa using hsum

/-- Normalization constant `c_d = ∑_{|a| < d} (1 - |a|/d)² = (2 d² + 1) / (3 d)`. -/
noncomputable def jacksonConst (d : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1), (fejerCoeff d a) ^ 2

private lemma sum_range_sq_real (n : ℕ) :
    ∑ m ∈ Finset.range n, (m : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

theorem jacksonConst_eq {d : ℕ} (hd : 1 ≤ d) :
    jacksonConst d = (2 * (d : ℝ) ^ 2 + 1) / (3 * (d : ℝ)) := by
  unfold jacksonConst
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let posS := (Finset.Icc 1 (d - 1)).image (fun m : ℕ => (m : ℤ))
  let negS := (Finset.Icc 1 (d - 1)).image (fun m : ℕ => -(m : ℤ))
  have hdecomp : Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1) = insert 0 (posS ∪ negS) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image, posS, negS]
    constructor
    · intro ha
      by_cases h0 : a = 0
      · exact Or.inl h0
      · right
        by_cases hp : 0 < a
        · left; exact ⟨a.toNat, by omega, by omega⟩
        · right; exact ⟨(-a).toNat, by omega, by omega⟩
    · rintro (rfl | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> omega
  have h0not : (0 : ℤ) ∉ posS ∪ negS := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, posS, negS]; omega
  have hdisj : Disjoint posS negS := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_image, Finset.mem_Icc, posS, negS] at ha hb
    omega
  rw [hdecomp, Finset.sum_insert h0not, Finset.sum_union hdisj]
  have h0val : (fejerCoeff d 0) ^ 2 = 1 := by simp [fejerCoeff, show 0 < d by omega]
  have hpos : ∑ a ∈ posS, (fejerCoeff d a) ^ 2 =
      ∑ m ∈ Finset.Icc 1 (d - 1), (1 - (m : ℝ) / (d : ℝ)) ^ 2 := by
    simp only [posS]
    rw [Finset.sum_image (fun x _ y _ hxy => by omega)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    simp [fejerCoeff, show m < d by omega]
  have hneg : ∑ a ∈ negS, (fejerCoeff d a) ^ 2 =
      ∑ m ∈ Finset.Icc 1 (d - 1), (1 - (m : ℝ) / (d : ℝ)) ^ 2 := by
    simp only [negS]
    rw [Finset.sum_image (fun x _ y _ hxy => by omega)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    simp [fejerCoeff, show m < d by omega]
  rw [h0val, hpos, hneg]
  have hsum_range :
      ∑ m ∈ Finset.Icc 1 (d - 1), (1 - (m : ℝ) / (d : ℝ)) ^ 2 =
        (∑ m ∈ Finset.range d, (1 - (m : ℝ) / (d : ℝ)) ^ 2) - 1 := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hd]
    have hIco : Finset.Ico 1 d = Finset.Icc 1 (d - 1) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]; simp
  rw [hsum_range]
  have hexp : ∑ m ∈ Finset.range d, (1 - (m : ℝ) / (d : ℝ)) ^ 2 =
      (d : ℝ) - (2 / (d : ℝ)) * (∑ m ∈ Finset.range d, (m : ℝ)) +
        (1 / (d : ℝ) ^ 2) * (∑ m ∈ Finset.range d, (m : ℝ) ^ 2) := by
    have hpt : ∀ m : ℕ, (1 - (m : ℝ) / (d : ℝ)) ^ 2 =
        1 - (2 / (d : ℝ)) * (m : ℝ) + (1 / (d : ℝ) ^ 2) * (m : ℝ) ^ 2 := fun m => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hsum_m : ∑ m ∈ Finset.range d, (m : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    have hnat := Finset.sum_range_id_mul_two d
    have hreal : (2 : ℝ) * ∑ m ∈ Finset.range d, (m : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
      have hcast : ((∑ m ∈ Finset.range d, m) * 2 : ℝ) = ((d * (d - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one] at hcast
      linarith
    linarith
  rw [hexp, hsum_m, sum_range_sq_real]
  field_simp [hd0]; ring

theorem jacksonConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < jacksonConst d := by
  rw [jacksonConst_eq hd]; positivity

theorem jacksonConst_le {d : ℕ} (hd : 1 ≤ d) : jacksonConst d ≤ (d : ℝ) := by
  rw [jacksonConst_eq hd, div_le_iff₀ (by positivity)]
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  nlinarith

/-- Fourier coefficients `β_r` of the normalized Jackson kernel `J_d`. -/
noncomputable def jacksonCoeff (d : ℕ) (r : ℤ) : ℝ :=
  (∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1), fejerCoeff d a * fejerCoeff d (r - a)) /
    jacksonConst d

theorem jacksonCoeff_nonneg {d : ℕ} (hd : 1 ≤ d) (r : ℤ) : 0 ≤ jacksonCoeff d r :=
  div_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (fejerCoeff_nonneg d a)
    (fejerCoeff_nonneg d (r - a))) (jacksonConst_pos hd).le

theorem jacksonCoeff_zero {d : ℕ} (hd : 1 ≤ d) : jacksonCoeff d 0 = 1 := by
  unfold jacksonCoeff
  have heq : ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1), fejerCoeff d a * fejerCoeff d (0 - a) =
      jacksonConst d := by
    unfold jacksonConst
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [zero_sub, fejerCoeff_neg, sq]
  rw [heq, div_self (jacksonConst_pos hd).ne']

theorem jacksonCoeff_neg (d : ℕ) (r : ℤ) : jacksonCoeff d (-r) = jacksonCoeff d r := by
  unfold jacksonCoeff
  congr 1
  refine Finset.sum_bij (fun a _ => -a) ?_ ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_Icc] at ha ⊢; omega
  · intro a _ b _ hab; omega
  · intro a ha; exact ⟨-a, by simp only [Finset.mem_Icc] at ha ⊢; omega, neg_neg a⟩
  · intro a _
    rw [fejerCoeff_neg, show -r - a = -(r - -a) by ring, fejerCoeff_neg]

theorem jacksonCoeff_eq_zero_of_ge {d : ℕ} {r : ℤ} (hr : 2 * d - 1 ≤ r.natAbs) :
    jacksonCoeff d r = 0 := by
  unfold jacksonCoeff
  have h0 : ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1), fejerCoeff d a * fejerCoeff d (r - a) =
      0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.mem_Icc] at ha
    have hnot : ¬ (r - a).natAbs < d := by omega
    simp [fejerCoeff, hnot]
  rw [h0, zero_div]

theorem jacksonCoeff_one {d : ℕ} (hd : 1 ≤ d) :
    jacksonCoeff d 1 = (2 * (d : ℝ) ^ 2 - 2) / (2 * (d : ℝ) ^ 2 + 1) := by
  unfold jacksonCoeff
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum :
      ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1), fejerCoeff d a * fejerCoeff d (1 - a) =
        (2 * (d : ℝ) ^ 2 - 2) / (3 * (d : ℝ)) := by
    have hsplit :
        ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1), fejerCoeff d a * fejerCoeff d (1 - a) =
          (∑ m ∈ Finset.range (d - 1),
            (1 - (m : ℝ) / (d : ℝ)) * (1 - ((m + 1 : ℕ) : ℝ) / (d : ℝ))) * 2 := by
      let posS := (Finset.range (d - 1)).image (fun m : ℕ => ((m + 1 : ℕ) : ℤ))
      let negS := (Finset.range (d - 1)).image (fun m : ℕ => -(m : ℤ))
      have hsub : posS ∪ negS ⊆ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1) := by
        intro a ha
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, posS, negS] at ha
        rw [Finset.mem_Icc]
        rcases ha with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ <;> omega
      have hzero_out : ∀ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1), a ∉ posS ∪ negS →
          fejerCoeff d a * fejerCoeff d (1 - a) = 0 := by
        intro a ha hnot
        rw [Finset.mem_Icc] at ha
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, posS, negS, not_or,
          not_exists, not_and] at hnot
        have ha_eq : a = -(d : ℤ) + 1 := by
          by_contra hne
          by_cases hp : 0 < a
          · exact hnot.1 (a.toNat - 1) (by omega) (by omega)
          · exact hnot.2 (-a).toNat (by omega) (by omega)
        subst ha_eq
        simp [fejerCoeff]
      rw [← Finset.sum_subset hsub hzero_out]
      have hdisj : Disjoint posS negS := by
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_image, Finset.mem_range, posS, negS] at ha hb
        omega
      rw [Finset.sum_union hdisj]
      have hpos : ∑ a ∈ posS, fejerCoeff d a * fejerCoeff d (1 - a) =
          ∑ m ∈ Finset.range (d - 1),
            (1 - (m : ℝ) / (d : ℝ)) * (1 - ((m + 1 : ℕ) : ℝ) / (d : ℝ)) := by
        rw [Finset.sum_image (fun x _ y _ hxy => by omega)]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        have h1 : (((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := rfl
        have h2 : (1 - ((m + 1 : ℕ) : ℤ)).natAbs = m := by omega
        simp only [fejerCoeff, h1, h2, show m + 1 < d by omega, show m < d by omega, ↓reduceIte]
        ring
      have hneg : ∑ a ∈ negS, fejerCoeff d a * fejerCoeff d (1 - a) =
          ∑ m ∈ Finset.range (d - 1),
            (1 - (m : ℝ) / (d : ℝ)) * (1 - ((m + 1 : ℕ) : ℝ) / (d : ℝ)) := by
        rw [Finset.sum_image (fun x _ y _ hxy => by omega)]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm
        have h1 : (-(m : ℤ)).natAbs = m := Int.natAbs_neg _
        have h2 : (1 - -(m : ℤ)).natAbs = m + 1 := by omega
        simp only [fejerCoeff, h1, h2, show m < d by omega, show m + 1 < d by omega, ↓reduceIte]
      rw [hpos, hneg]; ring
    rw [hsplit]
    have hpt : ∀ m : ℕ,
        (1 - (m : ℝ) / (d : ℝ)) * (1 - ((m + 1 : ℕ) : ℝ) / (d : ℝ)) =
          (1 - 1 / (d : ℝ)) - ((2 * (d : ℝ) - 1) / (d : ℝ) ^ 2) * (m : ℝ) +
            (1 / (d : ℝ) ^ 2) * (m : ℝ) ^ 2 := fun m => by push_cast; field_simp [hd0]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_sq_real]
    have hsum_m : ∑ m ∈ Finset.range (d - 1), (m : ℝ) =
      ((d - 1 : ℕ) : ℝ) * (((d - 1 : ℕ) : ℝ) - 1) / 2 := by
      have hnat := Finset.sum_range_id_mul_two (d - 1)
      rcases Nat.eq_zero_or_pos (d - 1) with h0 | hpos
      · simp [h0]
      · have hcast : ((∑ m ∈ Finset.range (d - 1), m) * 2 : ℝ) =
            (((d - 1) * (d - 1 - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at hcast
        linarith
    rw [hsum_m, Nat.cast_sub hd, Nat.cast_one]
    field_simp [hd0]; ring
  rw [hnum, jacksonConst_eq hd]
  have hden : 2 * (d : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hd0, hden]

/-- Elementary uniform lower bound: `jacksonCoeff d r ≥ 1 / 8` for all `|r| ≤ d / 2` and `d ≥ 4`. -/
theorem jacksonCoeff_ge_one_eighth {d : ℕ} (hd : 4 ≤ d) {r : ℤ} (hr : r.natAbs ≤ d / 2) :
    1 / 8 ≤ jacksonCoeff d r := by
  wlog hr0 : 0 ≤ r generalizing r
  · rw [← jacksonCoeff_neg]
    exact this (by simpa using hr) (by omega)
  unfold jacksonCoeff
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsub : (Finset.range (d / 2 + 1)).image (fun m : ℕ => (m : ℤ)) ⊆
      Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1) := by
    intro a ha
    simp only [Finset.mem_image, Finset.mem_range] at ha
    rcases ha with ⟨m, hm, rfl⟩
    rw [Finset.mem_Icc]; omega
  have hnum_ge : (d : ℝ) / 8 ≤
      ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1), fejerCoeff d a * fejerCoeff d (r - a) := by
    calc (d : ℝ) / 8
        ≤ ((d / 2 + 1 : ℕ) : ℝ) * (1 / 4) := by
          have hnat : d ≤ 2 * (d / 2 + 1) := by omega
          have hreal : (d : ℝ) ≤ 2 * ((d / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
      _ = ∑ _m ∈ Finset.range (d / 2 + 1), (1 / 4 : ℝ) := by simp
      _ ≤ ∑ m ∈ Finset.range (d / 2 + 1), fejerCoeff d m * fejerCoeff d (r - m) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_range] at hm
          have h1 : 1 / 2 ≤ fejerCoeff d m := by
            simp only [fejerCoeff, Int.natAbs_natCast, show m < d by omega, ↓reduceIte]
            have hle : (2 : ℝ) * (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ d)
            have hdiv : (m : ℝ) / (d : ℝ) ≤ 1 / 2 := (div_le_iff₀ hd_pos).mpr (by linarith)
            linarith
          have h2 : 1 / 2 ≤ fejerCoeff d (r - m) := by
            have habs : (r - (m : ℤ)).natAbs ≤ d / 2 := by omega
            simp only [fejerCoeff, show (r - (m : ℤ)).natAbs < d by omega, ↓reduceIte]
            have hle : (2 : ℝ) * ((r - (m : ℤ)).natAbs : ℝ) ≤ (d : ℝ) := by
              exact_mod_cast (by omega : 2 * (r - (m : ℤ)).natAbs ≤ d)
            have hdiv : ((r - (m : ℤ)).natAbs : ℝ) / (d : ℝ) ≤ 1 / 2 :=
              (div_le_iff₀ hd_pos).mpr (by linarith)
            linarith
          nlinarith
      _ = ∑ a ∈ (Finset.range (d / 2 + 1)).image (fun m : ℕ => (m : ℤ)),
            fejerCoeff d a * fejerCoeff d (r - a) := by
          rw [Finset.sum_image (fun x _ y _ hxy => by omega)]
      _ ≤ ∑ a ∈ Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1), fejerCoeff d a * fejerCoeff d (r - a) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
            mul_nonneg (fejerCoeff_nonneg d a) (fejerCoeff_nonneg d (r - a))
  have hc_pos : 0 < jacksonConst d := jacksonConst_pos (by omega)
  have hc_le : jacksonConst d ≤ (d : ℝ) := jacksonConst_le (by omega)
  rw [le_div_iff₀ hc_pos]
  nlinarith

/-- Normalized Jackson kernel `J_d(u) = F_d(u)² / c_d`. -/
noncomputable def jacksonKernel (d : ℕ) (u : ℝ) : ℝ :=
  (fejerKernel d u) ^ 2 / jacksonConst d

theorem jacksonKernel_eq (d : ℕ) (u : ℝ) :
    jacksonKernel d u = (fejerKernel d u) ^ 2 / jacksonConst d := by rfl

theorem jacksonKernel_nonneg {d : ℕ} (hd : 1 ≤ d) (u : ℝ) : 0 ≤ jacksonKernel d u :=
  div_nonneg (sq_nonneg _) (jacksonConst_pos hd).le

theorem jacksonKernel_eq_complex {d : ℕ} (hd : 1 ≤ d) (u : ℝ) :
    (jacksonKernel d u : ℂ) =
      ∑ r ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2),
        (jacksonCoeff d r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) := by
  unfold jacksonKernel
  rw [Complex.ofReal_div, Complex.ofReal_pow, fejerKernel_eq_complex, sq, Finset.sum_mul_sum]
  let S := Finset.Icc (-(d : ℤ) + 1) ((d : ℤ) - 1)
  have hprod : ∑ a ∈ S, ∑ b ∈ S,
        ((fejerCoeff d a : ℂ) * Complex.exp (Complex.I * (a : ℂ) * (u : ℂ))) *
          ((fejerCoeff d b : ℂ) * Complex.exp (Complex.I * (b : ℂ) * (u : ℂ))) =
      ∑ p ∈ S ×ˢ S,
        ((fejerCoeff d p.1 : ℂ) * (fejerCoeff d p.2 : ℂ)) *
          Complex.exp (Complex.I * (((p.1 + p.2 : ℤ) : ℂ)) * (u : ℂ)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show (fejerCoeff d a : ℂ) * Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)) *
        ((fejerCoeff d b : ℂ) * Complex.exp (Complex.I * (b : ℂ) * (u : ℂ))) =
        ((fejerCoeff d a : ℂ) * (fejerCoeff d b : ℂ)) *
          (Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)) *
            Complex.exp (Complex.I * (b : ℂ) * (u : ℂ))) by ring, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hprod]
  have hmaps : ∀ p ∈ S ×ˢ S, p.1 + p.2 ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2) :=
    fun p hp => by
      simp only [S, Finset.mem_product, Finset.mem_Icc] at hp ⊢; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hfib :
      ∑ p ∈ (S ×ˢ S).filter (fun p : ℤ × ℤ => p.1 + p.2 = r),
          ((fejerCoeff d p.1 : ℂ) * (fejerCoeff d p.2 : ℂ)) *
            Complex.exp (Complex.I * ((p.1 + p.2 : ℤ) : ℂ) * (u : ℂ)) =
        (∑ a ∈ S, (fejerCoeff d a : ℂ) * (fejerCoeff d (r - a) : ℂ)) *
          Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) := by
    have hconst :
        ∑ p ∈ (S ×ˢ S).filter (fun p : ℤ × ℤ => p.1 + p.2 = r),
            ((fejerCoeff d p.1 : ℂ) * (fejerCoeff d p.2 : ℂ)) *
              Complex.exp (Complex.I * ((p.1 + p.2 : ℤ) : ℂ) * (u : ℂ)) =
          (∑ p ∈ (S ×ˢ S).filter (fun p : ℤ × ℤ => p.1 + p.2 = r),
            (fejerCoeff d p.1 : ℂ) * (fejerCoeff d p.2 : ℂ)) *
            Complex.exp (Complex.I * (r : ℂ) * (u : ℂ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hconst]
    congr 1
    let S' := S.filter fun a => r - a ∈ S
    have hbij : ∑ p ∈ (S ×ˢ S).filter (fun p : ℤ × ℤ => p.1 + p.2 = r),
          (fejerCoeff d p.1 : ℂ) * (fejerCoeff d p.2 : ℂ) =
        ∑ a ∈ S', (fejerCoeff d a : ℂ) * (fejerCoeff d (r - a) : ℂ) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, S'] at hp ⊢
        exact ⟨hp.1.1, by rw [show r - p.1 = p.2 by omega]; exact hp.1.2⟩
      · intro p hp q hq hpq
        simp only [Finset.mem_filter] at hp hq
        ext <;> omega
      · intro a ha
        simp only [S', Finset.mem_filter] at ha
        exact ⟨(a, r -
          a), by simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨ha, by omega⟩,
          rfl⟩
      · intro p hp
        simp only [Finset.mem_filter] at hp
        rw [show r - p.1 = p.2 by omega]
    rw [hbij]
    refine Finset.sum_subset (Finset.filter_subset _ S) fun a ha hnot => ?_
    simp only [S', Finset.mem_filter, not_and] at hnot
    have hnotS : r - a ∉ S := hnot ha
    simp only [S, Finset.mem_Icc] at hnotS
    have hnot_lt : ¬ (r - a).natAbs < d := by omega
    simp [fejerCoeff, hnot_lt]
  rw [hfib, mul_div_right_comm]
  congr 1
  unfold jacksonCoeff
  rw [Complex.ofReal_div, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, S]

/-! ### Part 2: Signed weights `jacksonWeight` and probability split `jacksonMuP / jacksonMuM` -/

/-- Signed Jackson weight `w_j = 2 * (-1)^j * J_d(u_j) / (6 d)` on `Fin (6 * d)`. -/
noncomputable def jacksonWeight (d : ℕ) (j : Fin (6 * d)) : ℝ :=
  2 * (-1 : ℝ) ^ j.1 * jacksonKernel d (jacksonAngle d j) / ((6 * d : ℕ) : ℝ)

theorem jacksonWeight_eq (d : ℕ) (j : Fin (6 * d)) :
    jacksonWeight d j =
      2 * (-1 : ℝ) ^ j.1 * jacksonKernel d (jacksonAngle d j) / ((6 * d : ℕ) : ℝ) := by rfl

/-- Positive part `μ₊(j) = max (w_j, 0)`. -/
noncomputable def jacksonMuP (d : ℕ) (j : Fin (6 * d)) : ℝ :=
  max (jacksonWeight d j) 0

/-- Negative part `μ₋(j) = max (-w_j, 0)`. -/
noncomputable def jacksonMuM (d : ℕ) (j : Fin (6 * d)) : ℝ :=
  max (-jacksonWeight d j) 0

theorem abs_jacksonWeight_eq (d : ℕ) (j : Fin (6 * d)) :
    |jacksonWeight d j| = jacksonMuP d j + jacksonMuM d j := by
  unfold jacksonMuP jacksonMuM
  rcases le_total 0 (jacksonWeight d j) with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring

theorem jacksonMuP_nonneg (d : ℕ) (j : Fin (6 * d)) : 0 ≤ jacksonMuP d j := le_max_right _ _

theorem jacksonMuM_nonneg (d : ℕ) (j : Fin (6 * d)) : 0 ≤ jacksonMuM d j := le_max_right _ _

theorem jacksonMuP_sub_jacksonMuM (d : ℕ) (j : Fin (6 * d)) :
    jacksonMuP d j - jacksonMuM d j = jacksonWeight d j := by
  unfold jacksonMuP jacksonMuM
  rcases le_total 0 (jacksonWeight d j) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem jacksonMuP_add_jacksonMuM {d : ℕ} (hd : 1 ≤ d) (j : Fin (6 * d)) :
    jacksonMuP d j + jacksonMuM d j =
      2 * jacksonKernel d (jacksonAngle d j) / ((6 * d : ℕ) : ℝ) := by
  have habs : jacksonMuP d j + jacksonMuM d j = |jacksonWeight d j| := by
    unfold jacksonMuP jacksonMuM
    rcases le_total 0 (jacksonWeight d j) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  rw [habs]
  unfold jacksonWeight
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (jacksonKernel_nonneg hd _),
    abs_of_nonneg (Nat.cast_nonneg _)]

/-- Exact trigonometric Fourier transform of `jacksonWeight d` at frequency `m : ℤ`. -/
theorem sum_jacksonWeight_exp {d : ℕ} (hd : 4 ≤ d) (m : ℤ) :
    ∑ j : Fin (6 * d),
        (jacksonWeight d j : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (jacksonAngle d j : ℂ)) =
      2 * ∑ r ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2),
        if ((6 * d : ℕ) : ℤ) ∣ (3 * (d : ℤ) + r + m) then (jacksonCoeff d r : ℂ) else 0 := by
  have hM0 : ((6 * d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsign : ∀ j : Fin (6 * d),
      ((-1 : ℝ) ^ j.1 : ℂ) =
        Complex.exp (Complex.I * (3 * (d : ℤ) : ℂ) * (jacksonAngle d j : ℂ)) := fun j => by
    have harg : Complex.I * (3 * (d : ℤ) : ℂ) * (jacksonAngle d j : ℂ) =
        (j.1 : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      simp only [jacksonAngle]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hd0]
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    push_cast; rfl
  have hexpand : ∀ j : Fin (6 * d),
      (jacksonWeight d j : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (jacksonAngle d j : ℂ)) =
        (2 / ((6 * d : ℕ) : ℂ)) *
          ∑ r ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2),
            (jacksonCoeff d r : ℂ) *
              Complex.exp (Complex.I * ((3 * (d : ℤ) + r + m : ℤ) : ℂ) * (jacksonAngle d j : ℂ)) :=
    fun j => by
      unfold jacksonWeight
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast,
        show ((-1 : ℂ) ^ j.1) = ((-1 : ℝ) ^ j.1 : ℂ) by push_cast; rfl, hsign j,
        jacksonKernel_eq_complex (by omega), Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hexp :
          Complex.exp (Complex.I * (3 * (d : ℤ) : ℂ) * (jacksonAngle d j : ℂ)) *
              Complex.exp (Complex.I * (r : ℂ) * (jacksonAngle d j : ℂ)) *
              Complex.exp (Complex.I * (m : ℂ) * (jacksonAngle d j : ℂ)) =
            Complex.exp (Complex.I * ((3 * (d : ℤ) + r + m : ℤ) : ℂ) * (jacksonAngle d j : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hexp]; ring
  simp_rw [hexpand, ← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, sum_exp_jacksonAngle (by omega)]
  split_ifs with hdvd
  · field_simp [hM0]
  · simp

private lemma re_ofReal_mul_exp_I (a θ : ℝ) :
    ((a : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = a * Real.cos θ := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add, Complex.add_re, ← Complex.ofReal_mul,
    Complex.ofReal_re, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, add_zero]

private lemma im_ofReal_mul_exp_I (a θ : ℝ) :
    ((a : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).im = a * Real.sin θ := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add, Complex.add_im, ← Complex.ofReal_mul,
    Complex.ofReal_im, zero_add, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_I_im,
    Complex.ofReal_re]

/-- Exact cosine transform `∑ j, w_j cos (m u_j)` (nonnegative, vanishes for `|m| ≤ d + 1`). -/
theorem sum_jacksonWeight_cos_eq {d : ℕ} (hd : 4 ≤ d) (m : ℤ) :
    ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j) =
      2 * ∑ r ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2),
        if ((6 * d : ℕ) : ℤ) ∣ (3 * (d : ℤ) + r + m) then jacksonCoeff d r else 0 := by
  have h := congrArg Complex.re (sum_jacksonWeight_exp hd m)
  have hlhs :
      (∑ j : Fin (6 * d),
          (jacksonWeight d j : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (jacksonAngle d j : ℂ))).re =
        ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Complex.I * (m : ℂ) * (jacksonAngle d j : ℂ) =
        Complex.I * (((m : ℝ) * jacksonAngle d j : ℝ) : ℂ) by push_cast; ring]
    exact re_ofReal_mul_exp_I _ _
  have hrhs :
      (2 * ∑ r ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2),
          if ((6 * d : ℕ) : ℤ) ∣ (3 * (d : ℤ) + r + m) then (jacksonCoeff d r : ℂ) else 0).re =
        2 * ∑ r ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2),
          if ((6 * d : ℕ) : ℤ) ∣ (3 * (d : ℤ) + r + m) then jacksonCoeff d r else 0 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  linarith

theorem sum_jacksonWeight_cos_nonneg {d : ℕ} (hd : 4 ≤ d) (m : ℤ) :
    0 ≤ ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j) := by
  rw [sum_jacksonWeight_cos_eq hd m]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => ?_)
  split_ifs
  · exact jacksonCoeff_nonneg (by omega) r
  · exact le_rfl

theorem sum_jacksonWeight_sin_eq_zero {d : ℕ} (hd : 4 ≤ d) (m : ℤ) :
    ∑ j : Fin (6 * d), jacksonWeight d j * Real.sin ((m : ℝ) * jacksonAngle d j) = 0 := by
  have h := congrArg Complex.im (sum_jacksonWeight_exp hd m)
  have hlhs :
      (∑ j : Fin (6 * d),
          (jacksonWeight d j : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (jacksonAngle d j : ℂ))).im =
        ∑ j : Fin (6 * d), jacksonWeight d j * Real.sin ((m : ℝ) * jacksonAngle d j) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Complex.I * (m : ℂ) * (jacksonAngle d j : ℂ) =
        Complex.I * (((m : ℝ) * jacksonAngle d j : ℝ) : ℂ) by push_cast; ring]
    exact im_ofReal_mul_exp_I _ _
  have hrhs :
      (2 * ∑ r ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2),
          if ((6 * d : ℕ) : ℤ) ∣ (3 * (d : ℤ) + r + m) then (jacksonCoeff d r : ℂ) else 0).im =
            0 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_im, Complex.ofReal_im, zero_mul,
      add_zero, Complex.im_sum]
    have h0 : ∑ r ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2),
        (if ((6 * d : ℕ) : ℤ) ∣ (3 * (d : ℤ) + r + m) then (jacksonCoeff d r : ℂ) else 0).im = 0 :=
      Finset.sum_eq_zero fun r _ => by split_ifs <;> simp
    rw [h0, mul_zero]
  linarith

theorem sum_jacksonWeight_exp_eq_zero {d : ℕ} (hd : 4 ≤ d) {m : ℤ} (hm : m.natAbs ≤ d + 1) :
    ∑ j : Fin (6 * d),
        (jacksonWeight d j : ℂ) * Complex.exp (Complex.I * (m : ℂ) * (jacksonAngle d j : ℂ)) =
          0 := by
  rw [sum_jacksonWeight_exp hd m]
  have h0 : ∑ r ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2),
      (if ((6 * d : ℕ) : ℤ) ∣ (3 * (d : ℤ) + r + m) then (jacksonCoeff d r : ℂ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_Icc] at hr
    have hnot : ¬ ((6 * d : ℕ) : ℤ) ∣ (3 * (d : ℤ) + r + m) := by
      rintro ⟨q, hq⟩
      have hlo : (0 : ℤ) < 3 * (d : ℤ) + r + m := by omega
      have hhi : 3 * (d : ℤ) + r + m < ((6 * d : ℕ) : ℤ) := by omega
      have hq1 : 1 ≤ q := by nlinarith
      nlinarith
    simp only [hnot, ↓reduceIte]
  rw [h0, mul_zero]

theorem sum_jacksonWeight_cos_eq_zero {d : ℕ} (hd : 4 ≤ d) {m : ℤ} (hm : m.natAbs ≤ d + 1) :
    ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j) = 0 := by
  have h := congrArg Complex.re (sum_jacksonWeight_exp_eq_zero hd hm)
  have hlhs :
      (∑ j : Fin (6 * d),
          (jacksonWeight d j : ℂ) *
            Complex.exp (Complex.I * (m : ℂ) * (jacksonAngle d j : ℂ))).re =
        ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Complex.I * (m : ℂ) * (jacksonAngle d j : ℂ) =
        Complex.I * (((m : ℝ) * jacksonAngle d j : ℝ) : ℂ) by push_cast; ring]
    exact re_ofReal_mul_exp_I _ _
  simpa [hlhs] using h

theorem sum_jacksonWeight_cos_ge_quarter {d : ℕ} (hd : 4 ≤ d) {m : ℕ}
    (hm_lo : 3 * d ≤ m) (hm_hi : m ≤ 3 * d + d / 2) :
    1 / 4 ≤ ∑ j : Fin (6 * d), jacksonWeight d j * Real.cos ((m : ℝ) * jacksonAngle d j) := by
  rw [show (m : ℝ) = ((m : ℤ) : ℝ) by norm_num, sum_jacksonWeight_cos_eq hd (m : ℤ)]
  let r₀ : ℤ := 3 * (d : ℤ) - (m : ℤ)
  have hr₀_mem : r₀ ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2) := by
    rw [Finset.mem_Icc]; omega
  have hr₀_dvd : ((6 * d : ℕ) : ℤ) ∣ (3 * (d : ℤ) + r₀ + (m : ℤ)) :=
    ⟨1, by push_cast; simp only [r₀]; ring⟩
  have hsingle : jacksonCoeff d r₀ ≤
      ∑ r ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2),
        if ((6 * d : ℕ) : ℤ) ∣ (3 * (d : ℤ) + r + (m : ℤ)) then jacksonCoeff d r else 0 := by
    have hle := Finset.single_le_sum (f := fun r : ℤ =>
        if ((6 * d : ℕ) : ℤ) ∣ (3 * (d : ℤ) + r + (m : ℤ)) then jacksonCoeff d r else 0)
      (fun r _ => by
        split_ifs
        · exact jacksonCoeff_nonneg (by omega) r
        · exact le_rfl) hr₀_mem
    simpa only [hr₀_dvd, ↓reduceIte] using hle
  have hcoeff : 1 / 8 ≤ jacksonCoeff d r₀ := jacksonCoeff_ge_one_eighth hd (by omega)
  linarith

/-- Exact complex Fourier transform of `jacksonKernel d` on the `6 * d` nodes for `|m| ≤ 2 * d`. -/
theorem sum_jacksonKernel_exp {d : ℕ} (hd : 4 ≤ d) {m : ℤ} (hm : m.natAbs ≤ 2 * d) :
    (∑ j : Fin (6 * d),
        (jacksonKernel d (jacksonAngle d j) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (jacksonAngle d j : ℂ))) / ((6 * d : ℕ) : ℂ) =
      (jacksonCoeff d m : ℂ) := by
  have hM0 : ((6 * d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ∀ j : Fin (6 * d),
      (jacksonKernel d (jacksonAngle d j) : ℂ) *
          Complex.exp (Complex.I * (m : ℂ) * (jacksonAngle d j : ℂ)) =
        ∑ r ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2),
          (jacksonCoeff d r : ℂ) *
            Complex.exp (Complex.I * ((r + m : ℤ) : ℂ) * (jacksonAngle d j : ℂ)) := fun j => by
    rw [jacksonKernel_eq_complex (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.sum_div]
  have hterm : ∀ r ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2),
      (∑ j : Fin (6 * d), (jacksonCoeff d r : ℂ) *
          Complex.exp (Complex.I * ((r + m : ℤ) : ℂ) * (jacksonAngle d j : ℂ))) /
        ((6 * d : ℕ) : ℂ) =
      if r = -m then (jacksonCoeff d (-m) : ℂ) else 0 := fun r hr => by
    rw [← Finset.mul_sum, sum_exp_jacksonAngle (by omega)]
    rw [Finset.mem_Icc] at hr
    have hiff : ((6 * d : ℕ) : ℤ) ∣ (r + m) ↔ r = -m := by
      constructor
      · rintro ⟨q, hq⟩
        have hlo : -((6 * d : ℕ) : ℤ) < r + m := by omega
        have hhi : r + m < ((6 * d : ℕ) : ℤ) := by omega
        have hq0 : q = 0 := by nlinarith
        subst hq0; omega
      · intro hrm; rw [hrm, neg_add_cancel]; exact dvd_zero _
    by_cases hrm : r = -m
    · simp only [hrm, neg_add_cancel, dvd_zero, ↓reduceIte]
      field_simp [hM0]
    · simp only [hrm, mt hiff.mp hrm, ↓reduceIte, mul_zero, zero_div]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : -m ∈ Finset.Icc (-(2 * (d : ℤ) - 2)) (2 * (d : ℤ) - 2)
  · rw [Finset.sum_ite_eq' _ (-m)]
    simp only [hmem, ↓reduceIte, jacksonCoeff_neg]
  · rw [Finset.sum_ite_eq' _ (-m)]
    simp only [hmem, ↓reduceIte]
    rw [Finset.mem_Icc] at hmem
    rw [jacksonCoeff_eq_zero_of_ge (by omega), Complex.ofReal_zero]

theorem sum_jacksonMuP {d : ℕ} (hd : 4 ≤ d) : ∑ j : Fin (6 * d), jacksonMuP d j = 1 := by
  have hsub : ∑ j : Fin (6 * d), jacksonMuP d j - ∑ j : Fin (6 * d), jacksonMuM d j = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [jacksonMuP_sub_jacksonMuM]
    have h0 := sum_jacksonWeight_cos_eq_zero hd (m := 0) (by omega)
    simpa using h0
  have hadd : ∑ j : Fin (6 * d), jacksonMuP d j + ∑ j : Fin (6 * d), jacksonMuM d j = 2 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [jacksonMuP_add_jacksonMuM (d := d) (by omega)]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    have h0 := congrArg Complex.re (sum_jacksonKernel_exp hd (m := 0) (by omega))
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_re] at h0
    rw [mul_div_assoc, h0, jacksonCoeff_zero (by omega), mul_one]
  linarith

theorem sum_jacksonMuM {d : ℕ} (hd : 4 ≤ d) : ∑ j : Fin (6 * d), jacksonMuM d j = 1 := by
  have hsub : ∑ j : Fin (6 * d), jacksonMuP d j - ∑ j : Fin (6 * d), jacksonMuM d j = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [jacksonMuP_sub_jacksonMuM]
    have h0 := sum_jacksonWeight_cos_eq_zero hd (m := 0) (by omega)
    simpa using h0
  linarith [sum_jacksonMuP hd]

theorem sum_abs_jacksonWeight {d : ℕ} (hd : 4 ≤ d) :
    ∑ j : Fin (6 * d), |jacksonWeight d j| = 2 := by
  simp_rw [abs_jacksonWeight_eq, Finset.sum_add_distrib, sum_jacksonMuP hd, sum_jacksonMuM hd]
  norm_num

/-- Exact moment matching through degree `d` for arbitrary affine transforms of `cos (θ₀ + u_j)`. -/
theorem sum_jacksonWeight_cos_pow_eq_zero {d : ℕ} (hd : 4 ≤ d) (θ₀ : ℝ) {r : ℕ} (hr : r ≤ d) :
    ∑ j : Fin (6 * d), jacksonWeight d j * (Real.cos (θ₀ + jacksonAngle d j)) ^ r = 0 := by
  have hC :
      ∑ j : Fin (6 * d),
          (jacksonWeight d j : ℂ) * ((Real.cos (θ₀ + jacksonAngle d j) : ℂ)) ^ r = 0 := by
    have hcos : ∀ j : Fin (6 * d),
        ((Real.cos (θ₀ + jacksonAngle d j) : ℂ)) ^ r =
          (1 / 2 : ℂ) ^ r *
            ∑ k ∈ Finset.range (r + 1),
              ((r.choose k : ℂ) * Complex.exp (Complex.I * (((2 * (k : ℤ) -
                (r : ℤ) : ℤ) : ℂ)) * (θ₀ : ℂ))) *
                Complex.exp (Complex.I * (((2 * (k : ℤ) -
                  (r : ℤ) : ℤ) : ℂ)) * (jacksonAngle d j : ℂ)) :=
      fun j => by
        have h1 : (Real.cos (θ₀ + jacksonAngle d j) : ℂ) =
            (1 / 2 : ℂ) * (Complex.exp (Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)) +
              Complex.exp (-(Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)))) := by
          rw [Complex.ofReal_cos, Complex.cos]
          have hmul1 : ((θ₀ + jacksonAngle d j : ℝ) : ℂ) * Complex.I =
              Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ) := mul_comm _ _
          have hmul2 : -((θ₀ + jacksonAngle d j : ℝ) : ℂ) * Complex.I =
              -(Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)) := by ring
          rw [hmul1, hmul2]; ring
        rw [h1, mul_pow, add_pow, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        have hexp :
            Complex.exp ((k : ℂ) * (Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ))) *
                Complex.exp (((r - k : ℕ) : ℂ) * -(Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ))) =
              Complex.exp (Complex.I * (((2 * (k : ℤ) - (r : ℤ) : ℤ) : ℂ)) * (θ₀ : ℂ)) *
                Complex.exp (Complex.I * (((2 * (k : ℤ) - (r : ℤ) : ℤ) : ℂ)) *
                  (jacksonAngle d j : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
          rw [Nat.cast_sub (by omega : k ≤ r)]
          push_cast; ring
        have hstep :
            (1 / 2 : ℂ) ^ r *
                (Complex.exp ((k : ℂ) * (Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ))) *
                  Complex.exp (((r - k : ℕ) : ℂ) *
                    -(Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ))) * (r.choose k : ℂ)) =
              (1 / 2 : ℂ) ^ r *
                ((r.choose k : ℂ) *
                  Complex.exp (Complex.I * ((2 * (k : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ₀ : ℂ)) *
                  Complex.exp (Complex.I * ((2 * (k : ℤ) - (r : ℤ) : ℤ) : ℂ) *
                    (jacksonAngle d j : ℂ))) := by
          rw [hexp]; ring
        exact hstep
    simp_rw [hcos, ← mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hfactor :
        ∑ j : Fin (6 * d),
            (jacksonWeight d j : ℂ) * (1 / 2 : ℂ) ^ r *
              ((r.choose k : ℂ) *
                Complex.exp (Complex.I * ((2 * (k : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ₀ : ℂ)) *
                Complex.exp (Complex.I * ((2 * (k : ℤ) - (r : ℤ) : ℤ) : ℂ) *
                  (jacksonAngle d j : ℂ))) =
          ((1 / 2 : ℂ) ^ r * (r.choose k : ℂ) *
              Complex.exp (Complex.I * ((2 * (k : ℤ) - (r : ℤ) : ℤ) : ℂ) * (θ₀ : ℂ))) *
            ∑ j : Fin (6 * d),
              (jacksonWeight d j : ℂ) *
                Complex.exp (Complex.I * ((2 * (k : ℤ) - (r : ℤ) : ℤ) : ℂ) *
                  (jacksonAngle d j : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfactor, sum_jacksonWeight_exp_eq_zero hd (by omega), mul_zero]
  have hre := congrArg Complex.re hC
  have hlhs :
      (∑ j : Fin (6 * d),
          (jacksonWeight d j : ℂ) * ((Real.cos (θ₀ + jacksonAngle d j) : ℂ)) ^ r).re =
        ∑ j : Fin (6 * d), jacksonWeight d j * (Real.cos (θ₀ + jacksonAngle d j)) ^ r := by
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hlhs, Complex.zero_re] at hre
  exact hre

/-- Moment matching for any affine function `a + b * cos (θ₀ + u_j)` through degree `d`. -/
theorem sum_jacksonWeight_affine_pow_eq_zero {d : ℕ} (hd : 4 ≤ d) (θ₀ a b : ℝ) {r : ℕ}
    (hr : r ≤ d) :
    ∑ j : Fin (6 * d), jacksonWeight d j * (a + b * Real.cos (θ₀ + jacksonAngle d j)) ^ r = 0 := by
  have hexp : ∀ j : Fin (6 * d),
      jacksonWeight d j * (a + b * Real.cos (θ₀ + jacksonAngle d j)) ^ r =
        ∑ k ∈ Finset.range (r + 1),
          ((r.choose k : ℝ) * a ^ k * b ^ (r - k)) *
            (jacksonWeight d j * (Real.cos (θ₀ + jacksonAngle d j)) ^ (r - k)) := fun j => by
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [← Finset.mul_sum, sum_jacksonWeight_cos_pow_eq_zero hd θ₀ (by omega), mul_zero]

/-- Exact mean of `cos (θ₀ + u_j)` under both `jacksonMuP d` and `jacksonMuM d`:
`∑ j, μ₊(j) * cos(θ₀ + u_j) = jacksonCoeff d 1 * cos θ₀`. -/
theorem sum_jacksonMuP_cos_add {d : ℕ} (hd : 4 ≤ d) (θ₀ : ℝ) :
    ∑ j : Fin (6 * d), jacksonMuP d j * Real.cos (θ₀ + jacksonAngle d j) =
      jacksonCoeff d 1 * Real.cos θ₀ := by
  have hsub :
      ∑ j : Fin (6 * d), jacksonMuP d j * Real.cos (θ₀ + jacksonAngle d j) -
        ∑ j : Fin (6 * d), jacksonMuM d j * Real.cos (θ₀ + jacksonAngle d j) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul, jacksonMuP_sub_jacksonMuM]
    simpa using sum_jacksonWeight_cos_pow_eq_zero hd θ₀ (r := 1) (by omega)
  have hadd :
      ∑ j : Fin (6 * d), jacksonMuP d j * Real.cos (θ₀ + jacksonAngle d j) +
        ∑ j : Fin (6 * d), jacksonMuM d j * Real.cos (θ₀ + jacksonAngle d j) =
      2 * jacksonCoeff d 1 * Real.cos θ₀ := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← add_mul, jacksonMuP_add_jacksonMuM (d := d) (by omega)]
    have hcos_sum :
        (∑ j : Fin (6 * d), jacksonKernel d (jacksonAngle d j) *
          Real.cos (θ₀ + jacksonAngle d j)) / ((6 * d : ℕ) : ℝ) =
        jacksonCoeff d 1 * Real.cos θ₀ := by
      have h1 := sum_jacksonKernel_exp hd (m := 1) (by omega)
      have hmul := congrArg (fun z : ℂ => Complex.exp (Complex.I * (θ₀ : ℂ)) * z) h1
      have hre := congrArg Complex.re hmul
      have hlhs :
          (Complex.exp (Complex.I * (θ₀ : ℂ)) *
              ((∑ j : Fin (6 * d), (jacksonKernel d (jacksonAngle d j) : ℂ) *
                Complex.exp (Complex.I * (1 : ℤ) * (jacksonAngle d j : ℂ))) /
              ((6 * d : ℕ) : ℂ))).re =
            (∑ j : Fin (6 * d), jacksonKernel d (jacksonAngle d j) *
              Real.cos (θ₀ + jacksonAngle d j)) / ((6 * d : ℕ) : ℝ) := by
        rw [mul_div_assoc', Finset.mul_sum, ← Complex.ofReal_natCast,
          Complex.div_ofReal_re, Complex.re_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have he :
            Complex.exp (Complex.I * (θ₀ : ℂ)) *
              ((jacksonKernel d (jacksonAngle d j) : ℂ) *
                Complex.exp (Complex.I * (1 : ℤ) * (jacksonAngle d j : ℂ))) =
              (jacksonKernel d (jacksonAngle d j) : ℂ) *
                Complex.exp (Complex.I * ((θ₀ + jacksonAngle d j : ℝ) : ℂ)) := by
          rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [he]
        exact re_ofReal_mul_exp_I _ _
      have hrhs :
          (Complex.exp (Complex.I * (θ₀ : ℂ)) * (jacksonCoeff d 1 : ℂ)).re =
            jacksonCoeff d 1 * Real.cos θ₀ := by
        rw [mul_comm]
        exact re_ofReal_mul_exp_I _ _
      linarith
    have hfactor :
        ∑ j : Fin (6 * d), 2 * jacksonKernel d (jacksonAngle d j) / ((6 * d : ℕ) : ℝ) *
            Real.cos (θ₀ + jacksonAngle d j) =
          2 * ((∑ j : Fin (6 * d), jacksonKernel d (jacksonAngle d j) *
            Real.cos (θ₀ + jacksonAngle d j)) / ((6 * d : ℕ) : ℝ)) := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfactor, hcos_sum]; ring
  linarith


end

end Papers.arxiv_2403_09033
