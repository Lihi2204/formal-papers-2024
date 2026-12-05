module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bochao Chen, Yixian Gao, Zhaosheng Feng,
   Huiying Liu, "Quasi-periodic response solutions of nonlinear plate models with nonlocal
   energy damping", arXiv:2401.02628 (v3), https://arxiv.org/abs/2401.02628. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02628.ConstantCoeffInverse

/-!
# Banach Algebra Products and Angle Primitive on Analytic-Sobolev Spaces

This module formalizes the Banach algebra multiplication on $H^{\rho,s}_\varphi$ and the module
action $H^{\rho,s}_\varphi \times \widetilde{H}^{\rho,s}_0 \to \widetilde{H}^{\rho,s}_0$,
together with the directional angle derivative $\omega \cdot \nabla_\varphi$ and the zero-mean
Diophantine directional primitive $(\omega \cdot \nabla_\varphi)^{-1}$ (`arXiv:2401.02628v3`,
Section 2, `main.tex` lines 220–241).

## Main declarations

- `angleAlgConst`, `angleAlgConst_pos`, `oneAngle`, `norm_oneAngle`, `mulAngle`,
  `norm_mulAngle_le`, `mulAngle_comm`, `mulAngle_assoc`, `smulAngleZeroMean`,
  `norm_smulAngleZeroMean_le`
- `omegaDerivAngle`, `norm_omegaDerivAngle_le_of_hasUnitFreqBound`, `omegaInvAngle`,
  `coeff_omegaInvAngle`, `norm_omegaInvAngle_le`, `omegaDerivAngle_omegaInvAngle_eq`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`):
- Section 2 (lines 220–231): Banach algebra estimates on $H^{\rho,s}_\varphi$ (`mulAngle`,
  `norm_mulAngle_le`) and $H^{\rho,s}_\varphi \times \widetilde{H}^{\rho,s}_0 \to
  \widetilde{H}^{\rho,s}_0$ (`smulAngleZeroMean`, `norm_smulAngleZeroMean_le`).
- Section 2 (lines 236–241, 252–256): zero-mean directional primitive
  $(\omega \cdot \nabla_\varphi)^{-1} : H^{\rho,s+\tau}_\varphi \to H^{\rho,s}_\varphi$ under the
  Diophantine condition (`omegaInvAngle`, `norm_omegaInvAngle_le`,
  `omegaDerivAngle_omegaInvAngle_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2401_02628

open Dynamics
open scoped ENNReal NNReal

/-! ### Part 1 — Weighted $\ell^2$ convolution on $\mathbb{Z}^\nu$ and Banach algebra products -/

section LatticeConvolution

private lemma rpow_sq_eq' {x y : ℝ} (hx : 0 ≤ x) : (x ^ y) ^ 2 = x ^ (2 * y) := by
  rw [← Real.rpow_natCast (x ^ y) 2, ← Real.rpow_mul hx]; push_cast; ring_nf

private lemma tsum_mul_le_sqrt_mul_sqrt' {ι : Type*} {a b : ι → ℝ} (ha0 : ∀ i, 0 ≤ a i)
    (hb0 : ∀ i, 0 ≤ b i) (ha2 : Summable fun i ↦ a i ^ 2) (hb2 : Summable fun i ↦ b i ^ 2) :
    (Summable fun i ↦ a i * b i) ∧
      (∑' i, a i * b i) ≤ Real.sqrt (∑' i, a i ^ 2) * Real.sqrt (∑' i, b i ^ 2) := by
  have hab := Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (ha0 i) (hb0 i))
    (fun i ↦ by nlinarith [sq_nonneg (a i - b i)]) ((ha2.add hb2).div_const 2)
  refine ⟨hab, Summable.tsum_le_of_sum_le hab fun s ↦
    (Real.sum_mul_le_sqrt_mul_sqrt s a b).trans ?_⟩
  exact mul_le_mul (Real.sqrt_le_sqrt (Summable.sum_le_tsum s (fun _ _ ↦ sq_nonneg _) ha2))
    (Real.sqrt_le_sqrt (Summable.sum_le_tsum s (fun _ _ ↦ sq_nonneg _) hb2))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private lemma angleBracket_rpow_le_two_rpow_mul {ν : ℕ} {s : ℝ} (hs : 0 < s)
    (k l : Fin ν → ℤ) :
    angleBracket k ^ s ≤
      2 ^ s * (angleBracket (k - l) ^ s * angleBracket l ^ s *
        (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
  have h1 : angleBracket k ≤ 2 * max (angleBracket (k - l)) (angleBracket l) := by
    have hadd : angleBracket k ≤ angleBracket (k - l) + angleBracket l := by
      simpa [sub_add_cancel] using angleBracket_add_le (k - l) l
    linarith [le_max_left (angleBracket (k - l)) (angleBracket l),
      le_max_right (angleBracket (k - l)) (angleBracket l)]
  have hpow : angleBracket k ^ s ≤ 2 ^ s * max (angleBracket (k - l)) (angleBracket l) ^ s := by
    calc angleBracket k ^ s
        ≤ (2 * max (angleBracket (k - l)) (angleBracket l)) ^ s :=
          Real.rpow_le_rpow (angleBracket_pos k).le h1 hs.le
      _ = 2 ^ s * max (angleBracket (k - l)) (angleBracket l) ^ s :=
          Real.mul_rpow (by norm_num) (le_max_of_le_left (angleBracket_pos _).le)
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total (angleBracket l) (angleBracket (k - l)) with hle | hle
  · rw [max_eq_left hle]
    have hcancel : angleBracket l ^ s * angleBracket l ^ (-s) = 1 := by
      rw [← Real.rpow_add (angleBracket_pos l), add_neg_cancel, Real.rpow_zero]
    calc angleBracket (k - l) ^ s
        = angleBracket (k - l) ^ s * (angleBracket l ^ s * angleBracket l ^ (-s)) := by
            rw [hcancel, mul_one]
      _ ≤ angleBracket (k - l) ^ s * angleBracket l ^ s *
            (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_right (Real.rpow_nonneg (angleBracket_pos _).le _))
              (mul_nonneg (Real.rpow_nonneg (angleBracket_pos _).le _)
                (Real.rpow_nonneg (angleBracket_pos _).le _))
  · rw [max_eq_right hle]
    have hcancel : angleBracket (k - l) ^ s * angleBracket (k - l) ^ (-s) = 1 := by
      rw [← Real.rpow_add (angleBracket_pos _), add_neg_cancel, Real.rpow_zero]
    calc angleBracket l ^ s
        = angleBracket l ^ s * (angleBracket (k - l) ^ s * angleBracket (k - l) ^ (-s)) := by
            rw [hcancel, mul_one]
      _ = angleBracket (k - l) ^ s * angleBracket l ^ s * angleBracket (k - l) ^ (-s) := by ring
      _ ≤ angleBracket (k - l) ^ s * angleBracket l ^ s *
            (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s)) := by
            exact mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_left (Real.rpow_nonneg (angleBracket_pos _).le _))
              (mul_nonneg (Real.rpow_nonneg (angleBracket_pos _).le _)
                (Real.rpow_nonneg (angleBracket_pos _).le _))

private lemma spatiotemporalBracket_rpow_le_two_rpow_mul {ν d : ℕ} {s : ℝ} (hs : 0 < s)
    (k l : Fin ν → ℤ) (j : Fin d → ℤ) :
    spatiotemporalBracket k j ^ s ≤
      2 ^ s * (angleBracket (k - l) ^ s * spatiotemporalBracket l j ^ s *
        (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
  have h1 : spatiotemporalBracket k j ≤
      2 * max (angleBracket (k - l)) (spatiotemporalBracket l j) := by
    have hadd : spatiotemporalBracket k j ≤ angleBracket (k - l) + spatiotemporalBracket l j := by
      simpa [sub_add_cancel] using spatiotemporalBracket_add_le (k - l) l (0 : Fin d → ℤ) j
    linarith [le_max_left (angleBracket (k - l)) (spatiotemporalBracket l j),
      le_max_right (angleBracket (k - l)) (spatiotemporalBracket l j)]
  have hpow : spatiotemporalBracket k j ^ s ≤
      2 ^ s * max (angleBracket (k - l)) (spatiotemporalBracket l j) ^ s := by
    calc spatiotemporalBracket k j ^ s
        ≤ (2 * max (angleBracket (k - l)) (spatiotemporalBracket l j)) ^ s :=
          Real.rpow_le_rpow (spatiotemporalBracket_pos k j).le h1 hs.le
      _ = 2 ^ s * max (angleBracket (k - l)) (spatiotemporalBracket l j) ^ s :=
          Real.mul_rpow (by norm_num) (le_max_of_le_left (angleBracket_pos _).le)
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total (spatiotemporalBracket l j) (angleBracket (k - l)) with hle | hle
  · rw [max_eq_left hle]
    have hcancel : spatiotemporalBracket l j ^ s * spatiotemporalBracket l j ^ (-s) = 1 := by
      rw [← Real.rpow_add (spatiotemporalBracket_pos l j), add_neg_cancel, Real.rpow_zero]
    have hbr_le : spatiotemporalBracket l j ^ (-s) ≤ angleBracket l ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (angleBracket_pos l) (angleBracket_le_spatiotemporalBracket l j)
        (by linarith)
    calc angleBracket (k - l) ^ s
        = angleBracket (k - l) ^ s *
            (spatiotemporalBracket l j ^ s * spatiotemporalBracket l j ^ (-s)) := by
            rw [hcancel, mul_one]
      _ ≤ angleBracket (k - l) ^ s * spatiotemporalBracket l j ^ s *
            (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s)) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (Real.rpow_nonneg (angleBracket_pos _).le _)
                (Real.rpow_nonneg (spatiotemporalBracket_pos _ _).le _))
            linarith [Real.rpow_nonneg (angleBracket_pos (k - l)).le (-s)]
  · rw [max_eq_right hle]
    have hcancel : angleBracket (k - l) ^ s * angleBracket (k - l) ^ (-s) = 1 := by
      rw [← Real.rpow_add (angleBracket_pos _), add_neg_cancel, Real.rpow_zero]
    calc spatiotemporalBracket l j ^ s
        = spatiotemporalBracket l j ^ s *
            (angleBracket (k - l) ^ s * angleBracket (k - l) ^ (-s)) := by
            rw [hcancel, mul_one]
      _ = angleBracket (k - l) ^ s * spatiotemporalBracket l j ^ s *
            angleBracket (k - l) ^ (-s) := by ring
      _ ≤ angleBracket (k - l) ^ s * spatiotemporalBracket l j ^ s *
            (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s)) := by
            exact mul_le_mul_of_nonneg_left
              (le_add_of_nonneg_left (Real.rpow_nonneg (angleBracket_pos _).le _))
              (mul_nonneg (Real.rpow_nonneg (angleBracket_pos _).le _)
                (Real.rpow_nonneg (spatiotemporalBracket_pos _ _).le _))

private lemma conv_l2_single_term {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s)
    {a b : (Fin ν → ℤ) → ℝ} (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha2 : Summable fun k ↦ a k ^ 2) (hb2 : Summable fun k ↦ b k ^ 2) (k : Fin ν → ℤ) :
    (Summable fun l : Fin ν → ℤ ↦ a (k - l) * b l * angleBracket l ^ (-s)) ∧
      (∑' l : Fin ν → ℤ, a (k - l) * b l * angleBracket l ^ (-s)) ^ 2 ≤
        (∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))) *
          (∑' l : Fin ν → ℤ, a (k - l) ^ 2 * b l ^ 2) := by
  have ha_shift : Summable fun l : Fin ν → ℤ ↦ a (k - l) ^ 2 :=
    (Equiv.subLeft k).summable_iff.mpr ha2
  have hM : ∀ l, b l ^ 2 ≤ ∑' m, b m ^ 2 := fun l ↦
    Summable.le_tsum hb2 l fun _ _ ↦ sq_nonneg _
  have hab2 : Summable fun l : Fin ν → ℤ ↦ (a (k - l) * b l) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun l ↦ ?_)
      (ha_shift.mul_right (∑' m, b m ^ 2))
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hM l) (sq_nonneg _)
  have hw2 : Summable fun l : Fin ν → ℤ ↦ (angleBracket l ^ (-s)) ^ 2 := by
    convert summable_angleBracket_rpow_neg hs using 1; ext l
    rw [rpow_sq_eq' (angleBracket_pos l).le]; ring_nf
  have hcs := tsum_mul_le_sqrt_mul_sqrt' (fun l ↦ mul_nonneg (ha0 _) (hb0 _))
    (fun l ↦ Real.rpow_nonneg (angleBracket_pos l).le _) hab2 hw2
  refine ⟨hcs.1, ?_⟩
  have hsq := pow_le_pow_left₀
    (tsum_nonneg fun l ↦ mul_nonneg (mul_nonneg (ha0 _) (hb0 _))
      (Real.rpow_nonneg (angleBracket_pos l).le _)) hcs.2 2
  rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _), mul_comm] at hsq
  convert hsq using 3 <;> ext l
  · rw [rpow_sq_eq' (angleBracket_pos l).le]; ring_nf
  · rw [mul_pow]

private lemma conv_l2_bound {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s)
    {a b : (Fin ν → ℤ) → ℝ} (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha2 : Summable fun k ↦ a k ^ 2) (hb2 : Summable fun k ↦ b k ^ 2) :
    (∀ k : Fin ν → ℤ, Summable fun l : Fin ν → ℤ ↦
      a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) ∧
    (Summable fun k : Fin ν → ℤ ↦
      (∑' l : Fin ν → ℤ,
        a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) ^ 2) ∧
    (∑' k : Fin ν → ℤ,
      (∑' l : Fin ν → ℤ,
        a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) ^ 2) ≤
      4 * (∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))) *
        (∑' k : Fin ν → ℤ, a k ^ 2) * (∑' l : Fin ν → ℤ, b l ^ 2) := by
  have h1 := fun k ↦ conv_l2_single_term hs ha0 hb0 ha2 hb2 k
  have h2_raw := fun k ↦ conv_l2_single_term hs hb0 ha0 hb2 ha2 k
  have h2 : ∀ k : Fin ν → ℤ,
      (Summable fun l : Fin ν → ℤ ↦ a (k - l) * b l * angleBracket (k - l) ^ (-s)) ∧
      (∑' l : Fin ν → ℤ, a (k - l) * b l * angleBracket (k - l) ^ (-s)) ^ 2 ≤
        (∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))) *
          (∑' l : Fin ν → ℤ, a (k - l) ^ 2 * b l ^ 2) := by
    intro k
    let e := Equiv.subLeft k
    have hcomp1 : ((fun m : Fin ν → ℤ ↦ b (k - m) * a m * angleBracket m ^ (-s)) ∘ e) =
        fun l : Fin ν → ℤ ↦ a (k - l) * b l * angleBracket (k - l) ^ (-s) := by
      ext l; simp [e, mul_comm, mul_left_comm, mul_assoc]
    have hcomp2 : ((fun m : Fin ν → ℤ ↦ b (k - m) ^ 2 * a m ^ 2) ∘ e) =
        fun l : Fin ν → ℤ ↦ a (k - l) ^ 2 * b l ^ 2 := by
      ext l; simp [e, mul_comm]
    refine ⟨by rw [← hcomp1]; exact e.summable_iff.mpr (h2_raw k).1, ?_⟩
    have hts1 : (∑' l : Fin ν → ℤ, a (k - l) * b l * angleBracket (k - l) ^ (-s)) =
        ∑' m : Fin ν → ℤ, b (k - m) * a m * angleBracket m ^ (-s) := by
      rw [← hcomp1]; exact e.tsum_eq fun m : Fin ν → ℤ ↦ b (k - m) * a m * angleBracket m ^ (-s)
    have hts2 : (∑' l : Fin ν → ℤ, a (k - l) ^ 2 * b l ^ 2) =
        ∑' m : Fin ν → ℤ, b (k - m) ^ 2 * a m ^ 2 := by
      rw [← hcomp2]; exact e.tsum_eq fun m : Fin ν → ℤ ↦ b (k - m) ^ 2 * a m ^ 2
    rw [hts1, hts2]; exact (h2_raw k).2
  let heq : (Fin ν → ℤ) × (Fin ν → ℤ) ≃ (Fin ν → ℤ) × (Fin ν → ℤ) :=
    (Equiv.prodShear (Equiv.refl (Fin ν → ℤ)) fun l : Fin ν → ℤ ↦ Equiv.addRight l).trans
      (Equiv.prodComm (Fin ν → ℤ) (Fin ν → ℤ))
  have hprod_ba : Summable fun p : (Fin ν → ℤ) × (Fin ν → ℤ) ↦ b p.1 ^ 2 * a p.2 ^ 2 :=
    hb2.mul_of_nonneg ha2 (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
  have hsum_double : Summable fun p : (Fin ν → ℤ) × (Fin ν → ℤ) ↦
      a (p.1 - p.2) ^ 2 * b p.2 ^ 2 := by
    rw [← heq.summable_iff]
    convert hprod_ba using 1
    ext ⟨m, l⟩; simp [heq, mul_comm]
  have hsum_k : Summable fun k : Fin ν → ℤ ↦ ∑' l : Fin ν → ℤ, a (k - l) ^ 2 * b l ^ 2 :=
    ((summable_prod_of_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum_double).2
  have hpointwise : ∀ k : Fin ν → ℤ,
      (∑' l : Fin ν → ℤ,
        a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) ^ 2 ≤
      4 * (∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))) *
        (∑' l : Fin ν → ℤ, a (k - l) ^ 2 * b l ^ 2) := by
    intro k
    have hsplit : (∑' l : Fin ν → ℤ,
        a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) =
        (∑' l, a (k - l) * b l * angleBracket l ^ (-s)) +
        (∑' l, a (k - l) * b l * angleBracket (k - l) ^ (-s)) := by
      simp_rw [mul_add]; exact (h1 k).1.tsum_add (h2 k).1
    rw [hsplit]
    calc ((∑' l, a (k - l) * b l * angleBracket l ^ (-s)) +
            (∑' l, a (k - l) * b l * angleBracket (k - l) ^ (-s))) ^ 2
        ≤ 2 * ((∑' l, a (k - l) * b l * angleBracket l ^ (-s)) ^ 2 +
            (∑' l, a (k - l) * b l * angleBracket (k - l) ^ (-s)) ^ 2) := by
            linarith [sq_nonneg ((∑' l, a (k - l) * b l * angleBracket l ^ (-s)) -
              (∑' l, a (k - l) * b l * angleBracket (k - l) ^ (-s)))]
      _ ≤ 2 * ((∑' m, angleBracket m ^ (-(2 * s))) * (∑' l, a (k - l) ^ 2 * b l ^ 2) +
            (∑' m, angleBracket m ^ (-(2 * s))) * (∑' l, a (k - l) ^ 2 * b l ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add (h1 k).2 (h2 k).2) zero_le_two
      _ = 4 * (∑' m, angleBracket m ^ (-(2 * s))) * (∑' l, a (k - l) ^ 2 * b l ^ 2) := by ring
  have hsum_lhs : Summable fun k : Fin ν → ℤ ↦
      (∑' l : Fin ν → ℤ,
        a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpointwise
      (hsum_k.mul_left (4 * ∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))))
  refine ⟨fun k ↦ by simpa [mul_add] using (h1 k).1.add (h2 k).1, hsum_lhs, ?_⟩
  have htonelli : (∑' k : Fin ν → ℤ, ∑' l : Fin ν → ℤ, a (k - l) ^ 2 * b l ^ 2) =
      (∑' k : Fin ν → ℤ, a k ^ 2) * (∑' l : Fin ν → ℤ, b l ^ 2) := by
    rw [← hsum_double.tsum_prod]
    have hts := heq.tsum_eq fun p : (Fin ν → ℤ) × (Fin ν → ℤ) ↦ a (p.1 - p.2) ^ 2 * b p.2 ^ 2
    rw [← hts]
    have hfn : (fun p : (Fin ν → ℤ) × (Fin ν → ℤ) ↦
          a ((heq p).1 - (heq p).2) ^ 2 * b (heq p).2 ^ 2) =
        fun p : (Fin ν → ℤ) × (Fin ν → ℤ) ↦ b p.1 ^ 2 * a p.2 ^ 2 := by
      ext ⟨m, l⟩
      simp [heq, mul_comm]
    rw [hfn, hprod_ba.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right]
    ring
  calc (∑' k : Fin ν → ℤ,
        (∑' l : Fin ν → ℤ,
          a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) ^ 2)
      ≤ ∑' k : Fin ν → ℤ,
          4 * (∑' m, angleBracket m ^ (-(2 * s))) * (∑' l, a (k - l) ^ 2 * b l ^ 2) :=
          Summable.tsum_le_tsum hpointwise hsum_lhs (hsum_k.mul_left _)
    _ = 4 * (∑' m, angleBracket m ^ (-(2 * s))) *
          (∑' k : Fin ν → ℤ, ∑' l : Fin ν → ℤ, a (k - l) ^ 2 * b l ^ 2) := tsum_mul_left
    _ = 4 * (∑' m, angleBracket m ^ (-(2 * s))) *
          (∑' k : Fin ν → ℤ, a k ^ 2) * (∑' l : Fin ν → ℤ, b l ^ 2) := by rw [htonelli]; ring

/-- Explicit Banach algebra constant $C_{\mathrm{alg},\varphi}(\nu, s) = 2^{s+1}
(\sum_{l \in \mathbb{Z}^\nu} \langle l \rangle^{-2s})^{1/2}$ on $H^{\rho,s}_\varphi$. -/
noncomputable def angleAlgConst (ν : ℕ) (s : ℝ) : ℝ :=
  2 ^ (s + 1) * Real.sqrt (∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * s)))

lemma angleAlgConst_def (ν : ℕ) (s : ℝ) :
    angleAlgConst ν s =
      2 ^ (s + 1) * Real.sqrt (∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * s))) := rfl

/-- Strict positivity $0 < \mathrm{angleAlgConst}\,\nu\,s$ for $s > \nu/2$. -/
theorem angleAlgConst_pos {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s) : 0 < angleAlgConst ν s := by
  rw [angleAlgConst_def]
  have h1 : (1 : ℝ) ≤ ∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * s)) := by
    simpa using Summable.le_tsum (summable_angleBracket_rpow_neg hs) (0 : Fin ν → ℤ)
      fun l _ ↦ Real.rpow_nonneg (angleBracket_pos l).le _
  have hsqrt : 0 < Real.sqrt (∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * s))) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le h1)
  positivity

private lemma angleWeight_le_two_rpow_mul {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs_pos : 0 < s)
    (k l : Fin ν → ℤ) :
    angleWeight ρ s k ≤
      2 ^ s * (angleWeight ρ s (k - l) * angleWeight ρ s l *
        (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
  calc angleWeight ρ s k
      = Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ s := angleWeight_def ρ s k
    _ ≤ (Real.exp (ρ * (intL1Norm (k - l) : ℝ)) * Real.exp (ρ * (intL1Norm l : ℝ))) *
          (2 ^ s * (angleBracket (k - l) ^ s * angleBracket l ^ s *
            (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s)))) := by
        refine mul_le_mul ?_ (angleBracket_rpow_le_two_rpow_mul hs_pos k l)
          (Real.rpow_nonneg (angleBracket_pos k).le s) (by positivity)
        rw [← Real.exp_add, ← mul_add]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hρ)
        exact_mod_cast (by simpa [sub_add_cancel] using intL1Norm_add_le (k - l) l)
    _ = 2 ^ s * (angleWeight ρ s (k - l) * angleWeight ρ s l *
          (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
        rw [angleWeight_def, angleWeight_def]; ring

private lemma summable_angle_conv {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (u v : BeamAngleSpace ν ρ s) (k : Fin ν → ℤ) :
    Summable fun l : Fin ν → ℤ ↦ u.coeff (k - l) * v.coeff l := by
  have hs_pos : 0 < s := (div_nonneg (Nat.cast_nonneg ν) zero_le_two).trans_lt hs
  let a : (Fin ν → ℤ) → ℝ := fun m ↦ ‖u.coeff m‖ * angleWeight ρ s m
  let b : (Fin ν → ℤ) → ℝ := fun l ↦ ‖v.coeff l‖ * angleWeight ρ s l
  have ha0 : ∀ m, 0 ≤ a m := fun m ↦ mul_nonneg (norm_nonneg _) (angleWeight_pos ρ s m).le
  have hb0 : ∀ l, 0 ≤ b l := fun l ↦ mul_nonneg (norm_nonneg _) (angleWeight_pos ρ s l).le
  have ha2 : Summable fun m ↦ a m ^ 2 := by
    convert u.summable_norm_sq using 1; ext m; dsimp [a]; rw [mul_pow, angleWeight_sq]; ring
  have hb2 : Summable fun l ↦ b l ^ 2 := by
    convert v.summable_norm_sq using 1; ext l; dsimp [b]; rw [mul_pow, angleWeight_sq]; ring
  have hconv := (conv_l2_bound hs ha0 hb0 ha2 hb2).1 k
  have hpos_wk : 0 < angleWeight ρ s k := angleWeight_pos ρ s k
  refine Summable.of_norm_bounded (hconv.mul_left (2 ^ s / angleWeight ρ s k)) fun l ↦ ?_
  rw [norm_mul, div_mul_eq_mul_div, le_div_iff₀' hpos_wk]
  calc angleWeight ρ s k * (‖u.coeff (k - l)‖ * ‖v.coeff l‖)
      ≤ (2 ^ s * (angleWeight ρ s (k - l) * angleWeight ρ s l *
          (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s)))) *
          (‖u.coeff (k - l)‖ * ‖v.coeff l‖) :=
        mul_le_mul_of_nonneg_right (angleWeight_le_two_rpow_mul hρ hs_pos k l) (by positivity)
    _ = 2 ^ s * (a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
        dsimp [a, b]; ring

/-- Multiplicative identity element $1 \in H^{\rho,s}_\varphi$. -/
noncomputable def oneAngle {ν : ℕ} {ρ s : ℝ} : BeamAngleSpace ν ρ s where
  coeff k := if k = 0 then 1 else 0
  conj_symm k := by split_ifs with hk <;> simp_all
  mem_weighted_l2 := by
    refine memℓp_gen ?_
    have heq : (fun k : Fin ν → ℤ ↦
        ‖(if k = 0 then (1 : ℂ) else 0) * (angleWeight ρ s k : ℂ)‖ ^ (2 : ℝ≥0∞).toReal) =
        fun k : Fin ν → ℤ ↦ if k = 0 then angleWeight (ν := ν) ρ s 0 ^ 2 else 0 := by
      ext k; rw [ENNReal.toReal_ofNat, Real.rpow_two]
      split_ifs with hk
      · subst hk; simp [angleWeight_def, intL1Norm_zero, angleBracket_zero]
      · simp
    rw [heq]
    exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ite_eq_right (by simpa using hk)

@[simp, grind =]
lemma coeff_oneAngle {ν : ℕ} {ρ s : ℝ} (k : Fin ν → ℤ) :
    (oneAngle (ν := ν) (ρ := ρ) (s := s)).coeff k = if k = 0 then 1 else 0 := rfl

/-- Norm of `oneAngle` is $1$. -/
@[simp]
theorem norm_oneAngle {ν : ℕ} {ρ s : ℝ} :
    ‖(oneAngle (ν := ν) (ρ := ρ) (s := s))‖ = 1 := by
  have h1 : ‖(oneAngle (ν := ν) (ρ := ρ) (s := s))‖ ^ 2 = 1 ^ 2 := by
    rw [BeamAngleSpace.norm_sq_eq_tsum]
    have heq : (fun k : Fin ν → ℤ ↦
        ‖(oneAngle (ν := ν) (ρ := ρ) (s := s)).coeff k‖ ^ 2 *
          Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s)) =
        fun k : Fin ν → ℤ ↦ if k = 0 then 1 else 0 := by
      ext k; split_ifs with hk
      · subst hk; simp
      · simp [hk]
    rw [heq, tsum_ite_eq]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h1

/-- Banach algebra multiplication on $H^{\rho,s}_\varphi$ ($0 \le \rho$, $s > \nu/2$). -/
noncomputable def mulAngle {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (u v : BeamAngleSpace ν ρ s) : BeamAngleSpace ν ρ s where
  coeff k := ∑' l : Fin ν → ℤ, u.coeff (k - l) * v.coeff l
  conj_symm k := by
    have hsum := summable_angle_conv hρ hs u v k
    have hconj : star (∑' l : Fin ν → ℤ, u.coeff (k - l) * v.coeff l) =
        ∑' l : Fin ν → ℤ, star (u.coeff (k - l) * v.coeff l) := by
      simpa using
        (ContinuousLinearMap.map_tsum ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) hsum)
    rw [hconj]
    have heq : (fun l : Fin ν → ℤ ↦ u.coeff (-k - l) * v.coeff l) =
        (fun l : Fin ν → ℤ ↦ star (u.coeff (k - l) * v.coeff l)) ∘ (fun l ↦ -l) := by
      ext l
      dsimp only [Function.comp_apply]
      rw [sub_neg_eq_add, show -k - l = -(k + l) by abel, u.conj_symm, star_mul',
        v.conj_symm l, star_star, mul_comm]
    rw [heq]
    exact (Equiv.neg (Fin ν → ℤ)).tsum_eq
      (fun l : Fin ν → ℤ ↦ star (u.coeff (k - l) * v.coeff l))
  mem_weighted_l2 := by
    have hs_pos : 0 < s := (div_nonneg (Nat.cast_nonneg ν) zero_le_two).trans_lt hs
    let a : (Fin ν → ℤ) → ℝ := fun m ↦ ‖u.coeff m‖ * angleWeight ρ s m
    let b : (Fin ν → ℤ) → ℝ := fun l ↦ ‖v.coeff l‖ * angleWeight ρ s l
    have ha0 : ∀ m, 0 ≤ a m := fun m ↦ mul_nonneg (norm_nonneg _) (angleWeight_pos ρ s m).le
    have hb0 : ∀ l, 0 ≤ b l := fun l ↦ mul_nonneg (norm_nonneg _) (angleWeight_pos ρ s l).le
    have ha2 : Summable fun m ↦ a m ^ 2 := by
      convert u.summable_norm_sq using 1; ext m; dsimp [a]; rw [mul_pow, angleWeight_sq]; ring
    have hb2 : Summable fun l ↦ b l ^ 2 := by
      convert v.summable_norm_sq using 1; ext l; dsimp [b]; rw [mul_pow, angleWeight_sq]; ring
    have hconv := conv_l2_bound hs ha0 hb0 ha2 hb2
    refine memℓp_gen ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hconv.2.1.mul_left ((2 ^ s) ^ 2))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (angleWeight_pos ρ s k).le, mul_pow]
    have hts : ‖∑' l : Fin ν → ℤ, u.coeff (k - l) * v.coeff l‖ * angleWeight ρ s k ≤
        2 ^ s * (∑' l : Fin ν → ℤ,
          a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
      calc ‖∑' l : Fin ν → ℤ, u.coeff (k - l) * v.coeff l‖ * angleWeight ρ s k
          ≤ (∑' l : Fin ν → ℤ, ‖u.coeff (k - l) * v.coeff l‖) * angleWeight ρ s k :=
            mul_le_mul_of_nonneg_right
              (norm_tsum_le_tsum_norm (summable_angle_conv hρ hs u v k).norm)
              (angleWeight_pos ρ s k).le
        _ = ∑' l : Fin ν → ℤ, ‖u.coeff (k - l)‖ * ‖v.coeff l‖ * angleWeight ρ s k := by
            simp_rw [← tsum_mul_right, norm_mul]
        _ ≤ ∑' l : Fin ν → ℤ, 2 ^ s * (a (k - l) * b l *
              (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
            have hnorm_mul : (fun l : Fin ν → ℤ ↦
                  ‖u.coeff (k - l)‖ * ‖v.coeff l‖ * angleWeight ρ s k) =
                fun l ↦ ‖u.coeff (k - l) * v.coeff l‖ * angleWeight ρ s k := by
              ext l; rw [norm_mul]
            rw [hnorm_mul]
            refine Summable.tsum_le_tsum (fun l ↦ ?_)
              ((summable_angle_conv hρ hs u v k).norm.mul_right (angleWeight ρ s k))
              ((hconv.1 k).mul_left (2 ^ s))
            rw [norm_mul]
            calc ‖u.coeff (k - l)‖ * ‖v.coeff l‖ * angleWeight ρ s k
                = ‖u.coeff (k - l)‖ * ‖v.coeff l‖ *
                    (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ s) := by
                    rw [angleWeight_def]
              _ ≤ ‖u.coeff (k - l)‖ * ‖v.coeff l‖ *
                    ((Real.exp (ρ * (intL1Norm (k - l) : ℝ)) * Real.exp (ρ * (intL1Norm l : ℝ))) *
                      (2 ^ s * (angleBracket (k - l) ^ s * angleBracket l ^ s *
                        (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))))) := by
                    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_
                      (angleBracket_rpow_le_two_rpow_mul hs_pos k l)
                      (Real.rpow_nonneg (angleBracket_pos k).le s) (by positivity)) (by positivity)
                    rw [← Real.exp_add, ← mul_add]
                    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hρ)
                    exact_mod_cast (by simpa [sub_add_cancel] using intL1Norm_add_le (k - l) l)
              _ = 2 ^ s * (a (k - l) * b l *
                    (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
                    dsimp [a, b]; rw [angleWeight_def, angleWeight_def]; ring
        _ = 2 ^ s * (∑' l : Fin ν → ℤ,
              a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) :=
            tsum_mul_left
    rw [← mul_pow]
    calc (‖∑' l : Fin ν → ℤ, u.coeff (k - l) * v.coeff l‖ * angleWeight ρ s k) ^ 2
        ≤ (2 ^ s * (∑' l : Fin ν → ℤ,
            a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s)))) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (angleWeight_pos ρ s k).le) hts 2
      _ = (2 ^ s) ^ 2 * (∑' l : Fin ν → ℤ,
            a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) ^ 2 := by ring

@[simp, grind =]
lemma coeff_mulAngle {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (u v : BeamAngleSpace ν ρ s) (k : Fin ν → ℤ) :
    (mulAngle hρ hs u v).coeff k = ∑' l : Fin ν → ℤ, u.coeff (k - l) * v.coeff l := rfl

/-- Banach algebra norm bound $\|u v\|_{\varphi,\rho,s} \le C_{\mathrm{alg},\varphi}(\nu, s)
\|u\|_{\varphi,\rho,s} \|v\|_{\varphi,\rho,s}$ on $H^{\rho,s}_\varphi$ (Section 2, line 203). -/
theorem norm_mulAngle_le {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (u v : BeamAngleSpace ν ρ s) :
    ‖mulAngle hρ hs u v‖ ≤ angleAlgConst ν s * ‖u‖ * ‖v‖ := by
  have hs_pos : 0 < s := (div_nonneg (Nat.cast_nonneg ν) zero_le_two).trans_lt hs
  let a : (Fin ν → ℤ) → ℝ := fun m ↦ ‖u.coeff m‖ * angleWeight ρ s m
  let b : (Fin ν → ℤ) → ℝ := fun l ↦ ‖v.coeff l‖ * angleWeight ρ s l
  have ha0 : ∀ m, 0 ≤ a m := fun m ↦ mul_nonneg (norm_nonneg _) (angleWeight_pos ρ s m).le
  have hb0 : ∀ l, 0 ≤ b l := fun l ↦ mul_nonneg (norm_nonneg _) (angleWeight_pos ρ s l).le
  have ha2 : Summable fun m ↦ a m ^ 2 := by
    convert u.summable_norm_sq using 1; ext m; dsimp [a]; rw [mul_pow, angleWeight_sq]; ring
  have hb2 : Summable fun l ↦ b l ^ 2 := by
    convert v.summable_norm_sq using 1; ext l; dsimp [b]; rw [mul_pow, angleWeight_sq]; ring
  have hconv := conv_l2_bound hs ha0 hb0 ha2 hb2
  have ha_norm : (∑' m : Fin ν → ℤ, a m ^ 2) = ‖u‖ ^ 2 := by
    rw [BeamAngleSpace.norm_sq_eq_tsum]; congr 1; ext m
    dsimp [a]; rw [mul_pow, angleWeight_sq]; ring
  have hb_norm : (∑' l : Fin ν → ℤ, b l ^ 2) = ‖v‖ ^ 2 := by
    rw [BeamAngleSpace.norm_sq_eq_tsum]; congr 1; ext l
    dsimp [b]; rw [mul_pow, angleWeight_sq]; ring
  refine BeamAngleSpace.norm_le_of_tsum_le
    (mul_nonneg (mul_nonneg (angleAlgConst_pos hs).le (norm_nonneg u)) (norm_nonneg v)) ?_
  have hterm : ∀ k : Fin ν → ℤ,
      ‖(mulAngle hρ hs u v).coeff k‖ ^ 2 *
        Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s) ≤
      (2 ^ s) ^ 2 * (∑' l : Fin ν → ℤ,
        a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) ^ 2 := by
    intro k
    have hts : ‖(mulAngle hρ hs u v).coeff k‖ * angleWeight ρ s k ≤
        2 ^ s * (∑' l : Fin ν → ℤ,
          a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
      rw [coeff_mulAngle]
      calc ‖∑' l : Fin ν → ℤ, u.coeff (k - l) * v.coeff l‖ * angleWeight ρ s k
          ≤ (∑' l : Fin ν → ℤ, ‖u.coeff (k - l) * v.coeff l‖) * angleWeight ρ s k :=
            mul_le_mul_of_nonneg_right
              (norm_tsum_le_tsum_norm (summable_angle_conv hρ hs u v k).norm)
              (angleWeight_pos ρ s k).le
        _ = ∑' l : Fin ν → ℤ, ‖u.coeff (k - l)‖ * ‖v.coeff l‖ * angleWeight ρ s k := by
            simp_rw [← tsum_mul_right, norm_mul]
        _ ≤ ∑' l : Fin ν → ℤ, 2 ^ s * (a (k - l) * b l *
              (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
            have hnorm_mul : (fun l : Fin ν → ℤ ↦
                  ‖u.coeff (k - l)‖ * ‖v.coeff l‖ * angleWeight ρ s k) =
                fun l ↦ ‖u.coeff (k - l) * v.coeff l‖ * angleWeight ρ s k := by
              ext l; rw [norm_mul]
            rw [hnorm_mul]
            refine Summable.tsum_le_tsum (fun l ↦ ?_)
              ((summable_angle_conv hρ hs u v k).norm.mul_right (angleWeight ρ s k))
              ((hconv.1 k).mul_left (2 ^ s))
            rw [norm_mul]
            calc ‖u.coeff (k - l)‖ * ‖v.coeff l‖ * angleWeight ρ s k
                = ‖u.coeff (k - l)‖ * ‖v.coeff l‖ *
                    (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ s) := by
                    rw [angleWeight_def]
              _ ≤ ‖u.coeff (k - l)‖ * ‖v.coeff l‖ *
                    ((Real.exp (ρ * (intL1Norm (k - l) : ℝ)) * Real.exp (ρ * (intL1Norm l : ℝ))) *
                      (2 ^ s * (angleBracket (k - l) ^ s * angleBracket l ^ s *
                        (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))))) := by
                    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_
                      (angleBracket_rpow_le_two_rpow_mul hs_pos k l)
                      (Real.rpow_nonneg (angleBracket_pos k).le s) (by positivity)) (by positivity)
                    rw [← Real.exp_add, ← mul_add]
                    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hρ)
                    exact_mod_cast (by simpa [sub_add_cancel] using intL1Norm_add_le (k - l) l)
              _ = 2 ^ s * (a (k - l) * b l *
                    (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
                    dsimp [a, b]; rw [angleWeight_def, angleWeight_def]; ring
        _ = 2 ^ s * (∑' l : Fin ν → ℤ,
              a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) :=
            tsum_mul_left
    calc ‖(mulAngle hρ hs u v).coeff k‖ ^ 2 *
          Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s)
        = (‖(mulAngle hρ hs u v).coeff k‖ * angleWeight ρ s k) ^ 2 := by
            rw [mul_pow, angleWeight_sq]; ring
      _ ≤ (2 ^ s * (∑' l : Fin ν → ℤ,
            a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s)))) ^ 2 :=
            pow_le_pow_left₀
              (mul_nonneg (norm_nonneg _) (angleWeight_pos ρ s k).le) hts 2
      _ = (2 ^ s) ^ 2 * (∑' l : Fin ν → ℤ,
            a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) ^ 2 := by ring
  calc (∑' k : Fin ν → ℤ,
        ‖(mulAngle hρ hs u v).coeff k‖ ^ 2 *
          Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s))
      ≤ ∑' k : Fin ν → ℤ,
          (2 ^ s) ^ 2 * (∑' l : Fin ν → ℤ,
            a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) ^ 2 :=
          Summable.tsum_le_tsum hterm (mulAngle hρ hs u v).summable_norm_sq
            (hconv.2.1.mul_left _)
    _ = (2 ^ s) ^ 2 * ∑' k : Fin ν → ℤ,
          (∑' l : Fin ν → ℤ,
            a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) ^ 2 :=
          tsum_mul_left
    _ ≤ (2 ^ s) ^ 2 * (4 * (∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))) *
          (∑' m : Fin ν → ℤ, a m ^ 2) * (∑' l : Fin ν → ℤ, b l ^ 2)) :=
          mul_le_mul_of_nonneg_left hconv.2.2 (by positivity)
    _ = (angleAlgConst ν s * ‖u‖ * ‖v‖) ^ 2 := by
          rw [ha_norm, hb_norm, angleAlgConst_def, Real.rpow_add two_pos, Real.rpow_one]
          have hS0 : 0 ≤ ∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s)) :=
            tsum_nonneg fun m ↦ Real.rpow_nonneg (angleBracket_pos m).le _
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hS0]; ring

@[simp]
theorem mulAngle_one_left {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (u : BeamAngleSpace ν ρ s) : mulAngle hρ hs oneAngle u = u := by
  ext k; rw [coeff_mulAngle]; simp [oneAngle, sub_eq_zero]

@[simp]
theorem mulAngle_one_right {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (u : BeamAngleSpace ν ρ s) : mulAngle hρ hs u oneAngle = u := by
  ext k; rw [coeff_mulAngle]; simp [oneAngle]

theorem mulAngle_comm {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (u v : BeamAngleSpace ν ρ s) : mulAngle hρ hs u v = mulAngle hρ hs v u := by
  ext k
  rw [coeff_mulAngle, coeff_mulAngle]
  have heq : (fun l : Fin ν → ℤ ↦ u.coeff (k - l) * v.coeff l) =
      (fun l : Fin ν → ℤ ↦ v.coeff (k - l) * u.coeff l) ∘ (fun l ↦ k - l) := by
    ext l; simp [mul_comm]
  rw [heq]; exact (Equiv.subLeft k).tsum_eq (fun l : Fin ν → ℤ ↦ v.coeff (k - l) * u.coeff l)

theorem mulAngle_add_left {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (u₁ u₂ v : BeamAngleSpace ν ρ s) :
    mulAngle hρ hs (u₁ + u₂) v = mulAngle hρ hs u₁ v + mulAngle hρ hs u₂ v := by
  ext k
  rw [BeamAngleSpace.coeff_add, coeff_mulAngle, coeff_mulAngle, coeff_mulAngle]
  simp_rw [BeamAngleSpace.coeff_add, add_mul]
  exact (summable_angle_conv hρ hs u₁ v k).tsum_add (summable_angle_conv hρ hs u₂ v k)

theorem mulAngle_add_right {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (u v₁ v₂ : BeamAngleSpace ν ρ s) :
    mulAngle hρ hs u (v₁ + v₂) = mulAngle hρ hs u v₁ + mulAngle hρ hs u v₂ := by
  ext k
  rw [BeamAngleSpace.coeff_add, coeff_mulAngle, coeff_mulAngle, coeff_mulAngle]
  simp_rw [BeamAngleSpace.coeff_add, mul_add]
  exact (summable_angle_conv hρ hs u v₁ k).tsum_add (summable_angle_conv hρ hs u v₂ k)

theorem mulAngle_smul_left {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (r : ℝ) (u v : BeamAngleSpace ν ρ s) :
    mulAngle hρ hs (r • u) v = r • mulAngle hρ hs u v := by
  ext k
  rw [BeamAngleSpace.coeff_smul, coeff_mulAngle, coeff_mulAngle]
  simp_rw [BeamAngleSpace.coeff_smul, mul_assoc, tsum_mul_left]

theorem mulAngle_smul_right {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (r : ℝ) (u v : BeamAngleSpace ν ρ s) :
    mulAngle hρ hs u (r • v) = r • mulAngle hρ hs u v := by
  rw [mulAngle_comm, mulAngle_smul_left, mulAngle_comm]

theorem mulAngle_assoc {ν : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (u v w : BeamAngleSpace ν ρ s) :
    mulAngle hρ hs (mulAngle hρ hs u v) w = mulAngle hρ hs u (mulAngle hρ hs v w) := by
  ext k
  have hs_pos : 0 < s := (div_nonneg (Nat.cast_nonneg ν) zero_le_two).trans_lt hs
  let a : (Fin ν → ℤ) → ℝ := fun m ↦ ‖u.coeff m‖ * angleWeight ρ s m
  let b : (Fin ν → ℤ) → ℝ := fun m ↦ ‖v.coeff m‖ * angleWeight ρ s m
  let c : (Fin ν → ℤ) → ℝ := fun m ↦ ‖w.coeff m‖ * angleWeight ρ s m
  have ha2 : Summable fun m ↦ a m ^ 2 := by
    convert u.summable_norm_sq using 1; ext m; dsimp [a]; rw [mul_pow, angleWeight_sq]; ring
  have hb2 : Summable fun m ↦ b m ^ 2 := by
    convert v.summable_norm_sq using 1; ext m; dsimp [b]; rw [mul_pow, angleWeight_sq]; ring
  have hc2 : Summable fun m ↦ c m ^ 2 := by
    convert w.summable_norm_sq using 1; ext m; dsimp [c]; rw [mul_pow, angleWeight_sq]; ring
  have ha0 : ∀ m, 0 ≤ a m := fun m ↦ mul_nonneg (norm_nonneg _) (angleWeight_pos ρ s m).le
  have hb0 : ∀ m, 0 ≤ b m := fun m ↦ mul_nonneg (norm_nonneg _) (angleWeight_pos ρ s m).le
  have hc0 : ∀ m, 0 ≤ c m := fun m ↦ mul_nonneg (norm_nonneg _) (angleWeight_pos ρ s m).le
  let ab : (Fin ν → ℤ) → ℝ := fun m ↦ 2 ^ s * ∑' r : Fin ν → ℤ,
    a (m - r) * b r * (angleBracket r ^ (-s) + angleBracket (m - r) ^ (-s))
  have hab0 : ∀ m, 0 ≤ ab m := fun m ↦
    mul_nonneg (Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) s)
      (tsum_nonneg fun r ↦ mul_nonneg (mul_nonneg (ha0 _) (hb0 _))
        (add_nonneg (Real.rpow_nonneg (angleBracket_pos _).le _)
          (Real.rpow_nonneg (angleBracket_pos _).le _)))
  have hab2 : Summable fun m ↦ ab m ^ 2 := by
    have hcv := (conv_l2_bound hs ha0 hb0 ha2 hb2).2.1
    simpa [ab, mul_pow] using hcv.mul_left ((2 ^ s) ^ 2)
  have habc := (conv_l2_bound hs hab0 hc0 hab2 hc2).1 k
  have hsum_pair : Summable fun p : (Fin ν → ℤ) × (Fin ν → ℤ) ↦
      u.coeff (k - p.1 - p.2) * v.coeff p.2 * w.coeff p.1 := by
    have hpos_wk : 0 < angleWeight ρ s k := angleWeight_pos ρ s k
    have hconv_ab := (conv_l2_bound hs ha0 hb0 ha2 hb2).1
    have hmaj : Summable fun p : (Fin ν → ℤ) × (Fin ν → ℤ) ↦
        (2 ^ s / angleWeight ρ s k) *
          ((2 ^ s * (a (k - p.1 - p.2) * b p.2 *
            (angleBracket p.2 ^ (-s) + angleBracket (k - p.1 - p.2) ^ (-s)))) *
           c p.1 * (angleBracket p.1 ^ (-s) + angleBracket (k - p.1) ^ (-s))) := by
      have hfst : Summable fun l : Fin ν → ℤ ↦
          ∑' r : Fin ν → ℤ,
            (2 ^ s * (a (k - l - r) * b r *
              (angleBracket r ^ (-s) + angleBracket (k - l - r) ^ (-s)))) *
            c l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s)) := by
        convert habc using 1; ext l
        dsimp only [ab]
        have hinner : (fun r : Fin ν → ℤ ↦
              ((2 : ℝ) ^ s * (a (k - l - r) * b r *
                (angleBracket r ^ (-s) + angleBracket (k - l - r) ^ (-s)))) *
              c l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) =
            fun r ↦ (2 : ℝ) ^ s * ((a (k - l - r) * b r *
              (angleBracket r ^ (-s) + angleBracket (k - l - r) ^ (-s))) *
              c l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := funext fun r ↦ by ring
        rw [hinner, tsum_mul_left, tsum_mul_right, tsum_mul_right, ← mul_assoc, ← mul_assoc]
      have hnonneg_maj : ∀ p : (Fin ν → ℤ) × (Fin ν → ℤ),
          0 ≤ (2 ^ s * (a (k - p.1 - p.2) * b p.2 *
            (angleBracket p.2 ^ (-s) + angleBracket (k - p.1 - p.2) ^ (-s)))) *
            c p.1 * (angleBracket p.1 ^ (-s) + angleBracket (k - p.1) ^ (-s)) := fun p ↦
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) s)
          (mul_nonneg (mul_nonneg (ha0 _) (hb0 _))
            (add_nonneg (Real.rpow_nonneg (angleBracket_pos _).le _)
              (Real.rpow_nonneg (angleBracket_pos _).le _)))) (hc0 _))
          (add_nonneg (Real.rpow_nonneg (angleBracket_pos _).le _)
            (Real.rpow_nonneg (angleBracket_pos _).le _))
      have hfiber_l : ∀ l : Fin ν → ℤ, Summable fun r : Fin ν → ℤ ↦
          (2 ^ s * (a (k - l - r) * b r *
            (angleBracket r ^ (-s) + angleBracket (k - l - r) ^ (-s)))) *
          c l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s)) := fun l ↦
        (((hconv_ab (k - l)).mul_left ((2 : ℝ) ^ s)).mul_right (c l)).mul_right
          (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))
      refine Summable.mul_left (2 ^ s / angleWeight ρ s k)
        ((summable_prod_of_nonneg hnonneg_maj).mpr ⟨hfiber_l, hfst⟩)
    refine Summable.of_norm_bounded hmaj fun p ↦ ?_
    rcases p with ⟨l, r⟩
    simp only
    rw [norm_mul, norm_mul, div_mul_eq_mul_div, le_div_iff₀' hpos_wk]
    have hstep1 : ‖u.coeff (k - l - r)‖ * ‖v.coeff r‖ * angleWeight ρ s (k - l) ≤
        2 ^ s * (a (k - l - r) * b r *
          (angleBracket r ^ (-s) + angleBracket (k - l - r) ^ (-s))) := by
      calc ‖u.coeff (k - l - r)‖ * ‖v.coeff r‖ * angleWeight ρ s (k - l)
          = ‖u.coeff (k - l - r)‖ * ‖v.coeff r‖ *
              (Real.exp (ρ * (intL1Norm (k - l) : ℝ)) * angleBracket (k - l) ^ s) := by
              rw [angleWeight_def]
        _ ≤ ‖u.coeff (k - l - r)‖ * ‖v.coeff r‖ *
              ((Real.exp (ρ * (intL1Norm (k - l - r) : ℝ)) * Real.exp (ρ * (intL1Norm r : ℝ))) *
                (2 ^ s * (angleBracket (k - l - r) ^ s * angleBracket r ^ s *
                  (angleBracket r ^ (-s) + angleBracket (k - l - r) ^ (-s))))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul ?_
                (angleBracket_rpow_le_two_rpow_mul hs_pos (k - l) r)
                (Real.rpow_nonneg (angleBracket_pos _).le s)
                (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              rw [← Real.exp_add, ← mul_add]
              refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hρ)
              exact_mod_cast (by simpa [sub_add_cancel] using intL1Norm_add_le (k - l - r) r)
        _ = 2 ^ s * (a (k - l - r) * b r *
              (angleBracket r ^ (-s) + angleBracket (k - l - r) ^ (-s))) := by
              dsimp [a, b]; rw [angleWeight_def, angleWeight_def]; ring
    have hstep2 : (‖u.coeff (k - l - r)‖ * ‖v.coeff r‖) * ‖w.coeff l‖ * angleWeight ρ s k ≤
        2 ^ s * ((‖u.coeff (k - l - r)‖ * ‖v.coeff r‖ * angleWeight ρ s (k - l)) * c l *
          (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
      calc (‖u.coeff (k - l - r)‖ * ‖v.coeff r‖) * ‖w.coeff l‖ * angleWeight ρ s k
          = (‖u.coeff (k - l - r)‖ * ‖v.coeff r‖) * ‖w.coeff l‖ *
              (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ s) := by
              rw [angleWeight_def]
        _ ≤ (‖u.coeff (k - l - r)‖ * ‖v.coeff r‖) * ‖w.coeff l‖ *
              ((Real.exp (ρ * (intL1Norm (k - l) : ℝ)) * Real.exp (ρ * (intL1Norm l : ℝ))) *
                (2 ^ s * (angleBracket (k - l) ^ s * angleBracket l ^ s *
                  (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul ?_
                (angleBracket_rpow_le_two_rpow_mul hs_pos k l)
                (Real.rpow_nonneg (angleBracket_pos k).le s)
                (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
                (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
              rw [← Real.exp_add, ← mul_add]
              refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hρ)
              exact_mod_cast (by simpa [sub_add_cancel] using intL1Norm_add_le (k - l) l)
        _ = 2 ^ s * ((‖u.coeff (k - l - r)‖ * ‖v.coeff r‖ * angleWeight ρ s (k - l)) * c l *
              (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
              dsimp [c]; rw [angleWeight_def, angleWeight_def]; ring
    rw [mul_comm (angleWeight ρ s k)]
    exact hstep2.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hstep1 (hc0 l))
        (add_nonneg (Real.rpow_nonneg (angleBracket_pos _).le (-s))
          (Real.rpow_nonneg (angleBracket_pos _).le (-s))))
      (Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) s))
  rw [coeff_mulAngle, coeff_mulAngle]
  simp_rw [coeff_mulAngle, ← tsum_mul_right, ← tsum_mul_left]
  rw [← hsum_pair.tsum_prod]
  let heq : (Fin ν → ℤ) × (Fin ν → ℤ) ≃ (Fin ν → ℤ) × (Fin ν → ℤ) :=
    (Equiv.prodShear (Equiv.refl (Fin ν → ℤ)) fun l : Fin ν → ℤ ↦ Equiv.addLeft l).trans
      (Equiv.prodComm (Fin ν → ℤ) (Fin ν → ℤ))
  let g : (Fin ν → ℤ) × (Fin ν → ℤ) → ℂ := fun q ↦
    u.coeff (k - q.1) * (v.coeff (q.1 - q.2) * w.coeff q.2)
  have hg_comp : ∀ p : (Fin ν → ℤ) × (Fin ν → ℤ),
      g (heq p) = u.coeff (k - p.1 - p.2) * v.coeff p.2 * w.coeff p.1 := by
    intro ⟨l, r⟩
    have hk_eq : k - (l + r) = k - l - r := by abel
    simp [g, heq, hk_eq, mul_assoc]
  have hg_sum : Summable g := by
    rw [← heq.summable_iff]
    exact hsum_pair.congr fun p ↦ (hg_comp p).symm
  calc ∑' p : (Fin ν → ℤ) × (Fin ν → ℤ), u.coeff (k - p.1 - p.2) * v.coeff p.2 * w.coeff p.1
      = ∑' p : (Fin ν → ℤ) × (Fin ν → ℤ), g (heq p) := tsum_congr fun p ↦ (hg_comp p).symm
    _ = ∑' q : (Fin ν → ℤ) × (Fin ν → ℤ), g q := heq.tsum_eq g
    _ = ∑' m : Fin ν → ℤ, ∑' x : Fin ν → ℤ, u.coeff (k - m) * (v.coeff (m - x) * w.coeff x) :=
        hg_sum.tsum_prod

private lemma summable_angleZeroMean_conv {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (a : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s) (k : Fin ν → ℤ) (j : Fin d → ℤ) :
    Summable fun l : Fin ν → ℤ ↦ a.coeff (k - l) * w.coeff (l, j) := by
  have hs_pos : 0 < s := (div_nonneg (Nat.cast_nonneg ν) zero_le_two).trans_lt hs
  let aW : (Fin ν → ℤ) → ℝ := fun m ↦ ‖a.coeff m‖ * angleWeight ρ s m
  let bW : (Fin ν → ℤ) → ℝ := fun l ↦ ‖w.coeff (l, j)‖ * spaceWeight ρ s (l, j)
  have ha0 : ∀ m, 0 ≤ aW m := fun m ↦ mul_nonneg (norm_nonneg _) (angleWeight_pos ρ s m).le
  have hb0 : ∀ l, 0 ≤ bW l := fun l ↦ mul_nonneg (norm_nonneg _) (spaceWeight_pos ρ s (l, j)).le
  have ha2 : Summable fun m ↦ aW m ^ 2 := by
    convert a.summable_norm_sq using 1; ext m; dsimp [aW]; rw [mul_pow, angleWeight_sq]; ring
  have hw2_all : Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖w.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2 := by
    convert w.summable_norm_sq using 1; ext p; rw [spaceWeight_sq]; ring
  have hb2 : Summable fun l ↦ bW l ^ 2 := by
    have hinj : Function.Injective (fun l : Fin ν → ℤ ↦ (l, j)) := fun _ _ hq ↦ (Prod.mk.inj hq).1
    convert hw2_all.comp_injective hinj using 1; ext l; dsimp [bW]; ring
  have hconv := (conv_l2_bound hs ha0 hb0 ha2 hb2).1 k
  have hpos_wk : 0 < spaceWeight ρ s (k, j) := spaceWeight_pos ρ s (k, j)
  refine Summable.of_norm_bounded (hconv.mul_left (2 ^ s / spaceWeight ρ s (k, j))) fun l ↦ ?_
  rw [norm_mul, div_mul_eq_mul_div, le_div_iff₀' hpos_wk]
  calc spaceWeight ρ s (k, j) * (‖a.coeff (k - l)‖ * ‖w.coeff (l, j)‖)
      = ‖a.coeff (k - l)‖ * ‖w.coeff (l, j)‖ *
          (Real.exp (ρ * ((intL1Norm k : ℝ) + spatialFreqNorm j)) *
            spatiotemporalBracket k j ^ s) := by
          rw [spaceWeight_def]; ring
    _ ≤ ‖a.coeff (k - l)‖ * ‖w.coeff (l, j)‖ *
          ((Real.exp (ρ * (intL1Norm (k - l) : ℝ)) *
              Real.exp (ρ * ((intL1Norm l : ℝ) + spatialFreqNorm j))) *
            (2 ^ s * (angleBracket (k - l) ^ s * spatiotemporalBracket l j ^ s *
              (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_
            (spatiotemporalBracket_rpow_le_two_rpow_mul hs_pos k l j)
            (Real.rpow_nonneg (spatiotemporalBracket_pos k j).le s) (by positivity)) (by positivity)
          rw [← Real.exp_add, ← mul_add]
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hρ)
          have htri : (intL1Norm k : ℝ) ≤ (intL1Norm (k - l) : ℝ) + (intL1Norm l : ℝ) := by
            exact_mod_cast (by simpa [sub_add_cancel] using intL1Norm_add_le (k - l) l)
          linarith
    _ = 2 ^ s * (aW (k - l) * bW l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
          dsimp [aW, bW]; rw [angleWeight_def, spaceWeight_def]; ring

lemma smulAngleZeroMean_summable_and_bound {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (a : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s) :
    (Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖(∑' l : Fin ν → ℤ, a.coeff (p.1 - l) * w.coeff (l, p.2)) *
        (spaceWeight ρ s p : ℂ)‖ ^ (2 : ℝ)) ∧
    (∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
      ‖∑' l : Fin ν → ℤ, a.coeff (p.1 - l) * w.coeff (l, p.2)‖ ^ 2 *
        Real.exp (2 * ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
        spatiotemporalBracket p.1 p.2 ^ (2 * s)) ≤
      (angleAlgConst ν s * ‖a‖ * ‖w‖) ^ 2 := by
  have hs_pos : 0 < s := (div_nonneg (Nat.cast_nonneg ν) zero_le_two).trans_lt hs
  let aW : (Fin ν → ℤ) → ℝ := fun m ↦ ‖a.coeff m‖ * angleWeight ρ s m
  have ha0 : ∀ m, 0 ≤ aW m := fun m ↦ mul_nonneg (norm_nonneg _) (angleWeight_pos ρ s m).le
  have ha2 : Summable fun m ↦ aW m ^ 2 := by
    convert a.summable_norm_sq using 1; ext m; dsimp [aW]; rw [mul_pow, angleWeight_sq]; ring
  have hw2_all : Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖w.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2 := by
    convert w.summable_norm_sq using 1; ext p; rw [spaceWeight_sq]; ring
  have hw2_swap : Summable fun q : (Fin d → ℤ) × (Fin ν → ℤ) ↦
      ‖w.coeff (q.2, q.1)‖ ^ 2 * spaceWeight ρ s (q.2, q.1) ^ 2 :=
    (Equiv.prodComm (Fin d → ℤ) (Fin ν → ℤ)).summable_iff.mpr hw2_all
  have hfiber_sq : ∀ j : Fin d → ℤ, Summable fun l : Fin ν → ℤ ↦
      (‖w.coeff (l, j)‖ * spaceWeight ρ s (l, j)) ^ 2 := fun j ↦ by
    have hinj : Function.Injective (fun l : Fin ν → ℤ ↦ (l, j)) := fun _ _ hq ↦ (Prod.mk.inj hq).1
    convert hw2_all.comp_injective hinj using 1; ext l; simp [mul_pow]
  have hconv_j := fun j ↦
    conv_l2_bound hs ha0 (fun l ↦ mul_nonneg (norm_nonneg _) (spaceWeight_pos ρ s (l, j)).le)
      ha2 (hfiber_sq j)
  let maj : (Fin d → ℤ) × (Fin ν → ℤ) → ℝ := fun q ↦
    (2 ^ s) ^ 2 * (∑' l : Fin ν → ℤ,
      aW (q.2 - l) * (‖w.coeff (l, q.1)‖ * spaceWeight ρ s (l, q.1)) *
        (angleBracket l ^ (-s) + angleBracket (q.2 - l) ^ (-s))) ^ 2
  have hmaj_fiber : ∀ j : Fin d → ℤ, Summable fun k : Fin ν → ℤ ↦ maj (j, k) := fun j ↦
    ((hconv_j j).2.1).mul_left _
  have houter : Summable fun j : Fin d → ℤ ↦
      (2 ^ s) ^ 2 * (4 * (∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))) *
        (∑' m : Fin ν → ℤ, aW m ^ 2) *
        (∑' l : Fin ν → ℤ, (‖w.coeff (l, j)‖ * spaceWeight ρ s (l, j)) ^ 2)) := by
    have hsw : Summable fun j : Fin d → ℤ ↦
        ∑' l : Fin ν → ℤ, (‖w.coeff (l, j)‖ * spaceWeight ρ s (l, j)) ^ 2 := by
      have hpf : Summable fun j : Fin d → ℤ ↦
          ∑' l : Fin ν → ℤ, ‖w.coeff (l, j)‖ ^ 2 * spaceWeight ρ s (l, j) ^ 2 :=
        ((summable_prod_of_nonneg fun _ ↦
          mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp hw2_swap).2
      convert hpf using 1; ext j; congr 1; ext l; simp [mul_pow]
    exact (hsw.mul_left ((2 ^ s) ^ 2 *
      (4 * (∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))) *
        (∑' m : Fin ν → ℤ, aW m ^ 2)))).congr fun j ↦ by ring
  have hmaj_sum : Summable maj := by
    refine (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr ⟨hmaj_fiber, ?_⟩
    refine Summable.of_nonneg_of_le (fun j ↦ tsum_nonneg fun _ ↦ by positivity) (fun j ↦ ?_) houter
    dsimp [maj]; rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hconv_j j).2.2 (by positivity)
  have hmaj_outer : Summable fun j : Fin d → ℤ ↦ ∑' k : Fin ν → ℤ, maj (j, k) :=
    ((summable_prod_of_nonneg fun _ ↦
      mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp hmaj_sum).2
  have hterm_le : ∀ p : (Fin ν → ℤ) × (Fin d → ℤ),
      ‖(∑' l : Fin ν → ℤ, a.coeff (p.1 - l) * w.coeff (l, p.2)) *
        (spaceWeight ρ s p : ℂ)‖ ^ (2 : ℝ) ≤ maj (p.2, p.1) := by
    intro p; rcases p with ⟨k, j⟩
    simp only
    rw [Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (spaceWeight_pos ρ s (k, j)).le, mul_pow]
    have hts : ‖∑' l : Fin ν → ℤ, a.coeff (k - l) * w.coeff (l, j)‖ * spaceWeight ρ s (k, j) ≤
        2 ^ s * (∑' l : Fin ν → ℤ,
          aW (k - l) * (‖w.coeff (l, j)‖ * spaceWeight ρ s (l, j)) *
            (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
      calc ‖∑' l : Fin ν → ℤ, a.coeff (k - l) * w.coeff (l, j)‖ * spaceWeight ρ s (k, j)
          ≤ (∑' l : Fin ν → ℤ, ‖a.coeff (k - l) * w.coeff (l, j)‖) * spaceWeight ρ s (k, j) :=
            mul_le_mul_of_nonneg_right
              (norm_tsum_le_tsum_norm (summable_angleZeroMean_conv hρ hs a w k j).norm)
              (spaceWeight_pos ρ s (k, j)).le
        _ = ∑' l : Fin ν → ℤ, ‖a.coeff (k - l)‖ * ‖w.coeff (l, j)‖ * spaceWeight ρ s (k, j) := by
            simp_rw [← tsum_mul_right, norm_mul]
        _ ≤ ∑' l : Fin ν → ℤ, 2 ^ s * (aW (k - l) * (‖w.coeff (l, j)‖ * spaceWeight ρ s (l, j)) *
              (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
            have hnorm_mul : (fun l : Fin ν → ℤ ↦
                  ‖a.coeff (k - l)‖ * ‖w.coeff (l, j)‖ * spaceWeight ρ s (k, j)) =
                fun l ↦ ‖a.coeff (k - l) * w.coeff (l, j)‖ * spaceWeight ρ s (k, j) := by
              ext l; rw [norm_mul]
            rw [hnorm_mul]
            refine Summable.tsum_le_tsum (fun l ↦ ?_)
              ((summable_angleZeroMean_conv hρ hs a w k j).norm.mul_right _)
              (((hconv_j j).1 k).mul_left _)
            rw [norm_mul]
            calc ‖a.coeff (k - l)‖ * ‖w.coeff (l, j)‖ * spaceWeight ρ s (k, j)
                = ‖a.coeff (k - l)‖ * ‖w.coeff (l, j)‖ *
                    (Real.exp (ρ * ((intL1Norm k : ℝ) + spatialFreqNorm j)) *
                      spatiotemporalBracket k j ^ s) := by rw [spaceWeight_def]
              _ ≤ ‖a.coeff (k - l)‖ * ‖w.coeff (l, j)‖ *
                    ((Real.exp (ρ * (intL1Norm (k - l) : ℝ)) *
                        Real.exp (ρ * ((intL1Norm l : ℝ) + spatialFreqNorm j))) *
                      (2 ^ s * (angleBracket (k - l) ^ s * spatiotemporalBracket l j ^ s *
                        (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))))) := by
                    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_
                      (spatiotemporalBracket_rpow_le_two_rpow_mul hs_pos k l j)
                      (Real.rpow_nonneg (spatiotemporalBracket_pos k j).le s)
                      (by positivity)) (by positivity)
                    rw [← Real.exp_add, ← mul_add]
                    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hρ)
                    have htri : (intL1Norm k : ℝ) ≤
                        (intL1Norm (k - l) : ℝ) + (intL1Norm l : ℝ) := by
                      exact_mod_cast (by simpa [sub_add_cancel] using intL1Norm_add_le (k - l) l)
                    linarith
              _ = 2 ^ s * (aW (k - l) * (‖w.coeff (l, j)‖ * spaceWeight ρ s (l, j)) *
                    (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
                    dsimp [aW]; rw [angleWeight_def, spaceWeight_def]; ring
        _ = 2 ^ s * (∑' l : Fin ν → ℤ,
              aW (k - l) * (‖w.coeff (l, j)‖ * spaceWeight ρ s (l, j)) *
                (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := tsum_mul_left
    have hnonneg_ts : 0 ≤ ‖∑' l, a.coeff (k - l) * w.coeff (l, j)‖ * spaceWeight ρ s (k, j) :=
      mul_nonneg (norm_nonneg _) (spaceWeight_pos ρ s (k, j)).le
    rw [← mul_pow]
    calc (‖∑' l, a.coeff (k - l) * w.coeff (l, j)‖ * spaceWeight ρ s (k, j)) ^ 2
        ≤ (2 ^ s * (∑' l, aW (k - l) * (‖w.coeff (l, j)‖ * spaceWeight ρ s (l, j)) *
            (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s)))) ^ 2 :=
          pow_le_pow_left₀ hnonneg_ts hts 2
      _ = maj (j, k) := by dsimp [maj]; ring
  have hsum_lhs : Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖(∑' l : Fin ν → ℤ, a.coeff (p.1 - l) * w.coeff (l, p.2)) *
        (spaceWeight ρ s p : ℂ)‖ ^ (2 : ℝ) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le
      ((Equiv.prodComm _ _).summable_iff.mpr hmaj_sum)
  refine ⟨hsum_lhs, ?_⟩
  have ha_norm : (∑' m : Fin ν → ℤ, aW m ^ 2) = ‖a‖ ^ 2 := by
    rw [BeamAngleSpace.norm_sq_eq_tsum]; congr 1; ext m
    dsimp [aW]; rw [mul_pow, angleWeight_sq]; ring
  have hw_eq : ‖w‖ ^ 2 = ∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
      ‖w.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2 := by
    rw [BeamZeroMeanSpace.norm_sq_eq_tsum]; congr 1; ext p; rw [spaceWeight_sq]; ring
  have hw_norm : (∑' j : Fin d → ℤ, ∑' l : Fin ν → ℤ,
      (‖w.coeff (l, j)‖ * spaceWeight ρ s (l, j)) ^ 2) = ‖w‖ ^ 2 := by
    have hswap_tsum : (∑' j : Fin d → ℤ, ∑' l : Fin ν → ℤ,
          (‖w.coeff (l, j)‖ * spaceWeight ρ s (l, j)) ^ 2) =
        ∑' q : (Fin d → ℤ) × (Fin ν → ℤ),
          ‖w.coeff (q.2, q.1)‖ ^ 2 * spaceWeight ρ s (q.2, q.1) ^ 2 := by
      rw [hw2_swap.tsum_prod]; congr 1; ext j; congr 1; ext l; simp [mul_pow]
    rw [hw_eq, hswap_tsum]
    exact (Equiv.prodComm (Fin d → ℤ) (Fin ν → ℤ)).tsum_eq
      (fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ‖w.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2)
  calc (∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
        ‖∑' l : Fin ν → ℤ, a.coeff (p.1 - l) * w.coeff (l, p.2)‖ ^ 2 *
          Real.exp (2 * ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
          spatiotemporalBracket p.1 p.2 ^ (2 * s))
      = ∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
          ‖(∑' l : Fin ν → ℤ, a.coeff (p.1 - l) * w.coeff (l, p.2)) *
            (spaceWeight ρ s p : ℂ)‖ ^ (2 : ℝ) := by
          congr 1; ext p
          rw [Real.rpow_two, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (spaceWeight_pos ρ s p).le, mul_pow, spaceWeight_sq]; ring
    _ ≤ ∑' p : (Fin ν → ℤ) × (Fin d → ℤ), maj (p.2, p.1) :=
          Summable.tsum_le_tsum hterm_le hsum_lhs ((Equiv.prodComm _ _).summable_iff.mpr hmaj_sum)
    _ = ∑' q : (Fin d → ℤ) × (Fin ν → ℤ), maj q :=
          (Equiv.prodComm _ _).tsum_eq maj
    _ = ∑' j : Fin d → ℤ, ∑' k : Fin ν → ℤ, maj (j, k) := hmaj_sum.tsum_prod
    _ ≤ ∑' j : Fin d → ℤ,
          (2 ^ s) ^ 2 * (4 * (∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))) *
            (∑' m : Fin ν → ℤ, aW m ^ 2) *
            (∑' l : Fin ν → ℤ, (‖w.coeff (l, j)‖ * spaceWeight ρ s (l, j)) ^ 2)) := by
          refine Summable.tsum_le_tsum (fun j ↦ ?_) hmaj_outer houter
          dsimp [maj]; rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (hconv_j j).2.2 (by positivity)
    _ = (2 ^ s) ^ 2 * (4 * (∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))) *
          (∑' m : Fin ν → ℤ, aW m ^ 2)) *
          (∑' j : Fin d → ℤ, ∑' l : Fin ν → ℤ,
            (‖w.coeff (l, j)‖ * spaceWeight ρ s (l, j)) ^ 2) := by
          simp_rw [← mul_assoc, tsum_mul_left]
    _ = (angleAlgConst ν s * ‖a‖ * ‖w‖) ^ 2 := by
          rw [ha_norm, hw_norm, angleAlgConst_def, Real.rpow_add two_pos, Real.rpow_one]
          have hS0 : 0 ≤ ∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s)) :=
            tsum_nonneg fun m ↦ Real.rpow_nonneg (angleBracket_pos m).le _
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hS0]; ring

/-- Module multiplication $H^{\rho,s}_\varphi \times H^{\rho,s}_0 \to H^{\rho,s}_0$
($0 \le \rho$, $s > \nu/2$). -/
noncomputable def smulAngleZeroMean {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (a : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s) : BeamZeroMeanSpace ν d ρ s where
  coeff p := ∑' l : Fin ν → ℤ, a.coeff (p.1 - l) * w.coeff (l, p.2)
  conj_symm k j := by
    have hsum := summable_angleZeroMean_conv hρ hs a w k j
    have hconj : star (∑' l : Fin ν → ℤ, a.coeff (k - l) * w.coeff (l, j)) =
        ∑' l : Fin ν → ℤ, star (a.coeff (k - l) * w.coeff (l, j)) := by
      simpa using
        (ContinuousLinearMap.map_tsum ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) hsum)
    rw [hconj]
    have heq : (fun l : Fin ν → ℤ ↦ a.coeff (-k - l) * w.coeff (l, -j)) =
        (fun l : Fin ν → ℤ ↦ star (a.coeff (k - l) * w.coeff (l, j))) ∘ (fun l ↦ -l) := by
      ext l
      dsimp only [Function.comp_apply]
      have hw : w.coeff (l, -j) = star (w.coeff (-l, j)) := by simpa using w.conj_symm (-l) j
      rw [sub_neg_eq_add, show -k - l = -(k + l) by abel, a.conj_symm, star_mul', hw, mul_comm]
    rw [heq]
    exact (Equiv.neg (Fin ν → ℤ)).tsum_eq
      (fun l : Fin ν → ℤ ↦ star (a.coeff (k - l) * w.coeff (l, j)))
  mem_weighted_l2 := by
    refine memℓp_gen ?_
    simpa [ENNReal.toReal_ofNat] using (smulAngleZeroMean_summable_and_bound hρ hs a w).1
  zero_spatial_mean k := by simp

@[simp, grind =]
lemma coeff_smulAngleZeroMean {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (a : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s)
    (p : (Fin ν → ℤ) × (Fin d → ℤ)) :
    (smulAngleZeroMean hρ hs a w).coeff p =
      ∑' l : Fin ν → ℤ, a.coeff (p.1 - l) * w.coeff (l, p.2) :=
  rfl

/-- Norm bound $\|a w\|_{\rho,s} \le C_{\mathrm{alg},\varphi}(\nu, s) \|a\|_{\varphi,\rho,s}
\|w\|_{\rho,s}$ for $a \in H^{\rho,s}_\varphi$ and $w \in H^{\rho,s}_0$. -/
theorem norm_smulAngleZeroMean_le {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (a : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s) :
    ‖smulAngleZeroMean hρ hs a w‖ ≤ angleAlgConst ν s * ‖a‖ * ‖w‖ :=
  BeamZeroMeanSpace.norm_le_of_tsum_le
    (mul_nonneg (mul_nonneg (angleAlgConst_pos hs).le (norm_nonneg a)) (norm_nonneg w))
    (smulAngleZeroMean_summable_and_bound hρ hs a w).2

@[simp]
theorem smulAngleZeroMean_one {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (w : BeamZeroMeanSpace ν d ρ s) : smulAngleZeroMean hρ hs oneAngle w = w := by
  ext ⟨k, j⟩
  rw [coeff_smulAngleZeroMean]
  dsimp only
  simp [oneAngle, sub_eq_zero]

theorem smulAngleZeroMean_add_left {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (a₁ a₂ : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s) :
    smulAngleZeroMean hρ hs (a₁ + a₂) w =
      smulAngleZeroMean hρ hs a₁ w + smulAngleZeroMean hρ hs a₂ w := by
  ext ⟨k, j⟩
  rw [BeamZeroMeanSpace.coeff_add, coeff_smulAngleZeroMean, coeff_smulAngleZeroMean,
    coeff_smulAngleZeroMean]
  dsimp only
  simp_rw [BeamAngleSpace.coeff_add, add_mul]
  exact (summable_angleZeroMean_conv hρ hs a₁ w k j).tsum_add
    (summable_angleZeroMean_conv hρ hs a₂ w k j)

theorem smulAngleZeroMean_add_right {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (a : BeamAngleSpace ν ρ s) (w₁ w₂ : BeamZeroMeanSpace ν d ρ s) :
    smulAngleZeroMean hρ hs a (w₁ + w₂) =
      smulAngleZeroMean hρ hs a w₁ + smulAngleZeroMean hρ hs a w₂ := by
  ext ⟨k, j⟩
  rw [BeamZeroMeanSpace.coeff_add, coeff_smulAngleZeroMean, coeff_smulAngleZeroMean,
    coeff_smulAngleZeroMean]
  dsimp only
  simp_rw [BeamZeroMeanSpace.coeff_add, mul_add]
  exact (summable_angleZeroMean_conv hρ hs a w₁ k j).tsum_add
    (summable_angleZeroMean_conv hρ hs a w₂ k j)

theorem smulAngleZeroMean_smul_left {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (r : ℝ) (a : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s) :
    smulAngleZeroMean hρ hs (r • a) w = r • smulAngleZeroMean hρ hs a w := by
  ext ⟨k, j⟩
  rw [BeamZeroMeanSpace.coeff_smul, coeff_smulAngleZeroMean, coeff_smulAngleZeroMean]
  dsimp only
  simp_rw [BeamAngleSpace.coeff_smul, mul_assoc, tsum_mul_left]

theorem smulAngleZeroMean_smul_right {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (r : ℝ) (a : BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s) :
    smulAngleZeroMean hρ hs a (r • w) = r • smulAngleZeroMean hρ hs a w := by
  ext ⟨k, j⟩
  rw [BeamZeroMeanSpace.coeff_smul, coeff_smulAngleZeroMean, coeff_smulAngleZeroMean]
  dsimp only
  simp_rw [BeamZeroMeanSpace.coeff_smul]
  have hmul : (fun l : Fin ν → ℤ ↦ a.coeff (k - l) * ((r : ℂ) * w.coeff (l, j))) =
      fun l ↦ (r : ℂ) * (a.coeff (k - l) * w.coeff (l, j)) := funext fun l ↦ by ring
  rw [hmul, tsum_mul_left]

end LatticeConvolution

/-! ### Part 2 — Directional angle derivative and primitive $(\omega \cdot \nabla_\varphi)^{-1}$ -/

section AnglePrimitive

private lemma abs_freqPairing_le_norm_mul_angleBracket {ν : ℕ} (ω : EuclideanSpace ℝ (Fin ν))
    (k : Fin ν → ℤ) :
    |freqPairing k ω.ofLp| ≤ ‖ω‖ * angleBracket k := by
  have hl1 : |freqPairing k ω.ofLp| ≤ ‖ω‖ * (intL1Norm k : ℝ) := by
    rw [freqPairing_def, cast_intL1Norm, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hi_sq : (ω.ofLp i) ^ 2 ≤ ‖ω‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq ω]
      exact Finset.single_le_sum (fun l _ ↦ sq_nonneg (ω.ofLp l)) (Finset.mem_univ i)
    rw [abs_mul, mul_comm ‖ω‖]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (abs_le_of_sq_le_sq' hi_sq (norm_nonneg ω)))
      (abs_nonneg _)
  exact hl1.trans (mul_le_mul_of_nonneg_left (intL1Norm_le_angleBracket k) (norm_nonneg ω))

/-- Directional angle derivative $\omega \cdot \nabla_\varphi : H^{\rho,s+1}_\varphi \to
H^{\rho,s}_\varphi$. -/
noncomputable def omegaDerivAngle {ν : ℕ} {ρ s : ℝ} (ω : EuclideanSpace ℝ (Fin ν)) :
    BeamAngleSpace ν ρ (s + 1) →L[ℝ] BeamAngleSpace ν ρ s :=
  LinearMap.mkContinuous
    ({ toFun := fun u ↦
        { coeff := fun k ↦ Complex.I * (freqPairing k ω.ofLp : ℂ) * u.coeff k
          conj_symm := fun k ↦ by simp [u.conj_symm k]
          mem_weighted_l2 := (u.mem_weighted_l2.const_smul ‖ω‖).mono' fun k ↦ by
            simp only [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg ω),
              abs_of_nonneg (Real.exp_nonneg _),
              abs_of_nonneg (Real.rpow_nonneg (angleBracket_pos k).le _),
              abs_of_nonneg (angleBracket_pos k).le,
              Real.rpow_add (angleBracket_pos k), Real.rpow_one]
            calc |freqPairing k ω.ofLp| * ‖u.coeff k‖ *
                  (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ s)
                = (|freqPairing k ω.ofLp| * ‖u.coeff k‖) *
                    (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ s) := rfl
              _ ≤ ((‖ω‖ * angleBracket k) * ‖u.coeff k‖) *
                    (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ s) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (abs_freqPairing_le_norm_mul_angleBracket ω k)
                      (norm_nonneg _))
                    (mul_nonneg (Real.exp_nonneg _)
                      (Real.rpow_nonneg (angleBracket_pos k).le _))
              _ = ‖ω‖ * (‖u.coeff k‖ *
                    (Real.exp (ρ * (intL1Norm k : ℝ)) *
                      (angleBracket k ^ s * angleBracket k))) := by ring }
       map_add' := fun u v ↦ by ext k; simp; ring
       map_smul' := fun r u ↦ by ext k; simp; ring } :
      BeamAngleSpace ν ρ (s + 1) →ₗ[ℝ] BeamAngleSpace ν ρ s)
    ‖ω‖ fun u ↦ by
      refine BeamAngleSpace.norm_le_of_tsum_le (mul_nonneg (norm_nonneg ω) (norm_nonneg u)) ?_
      have hsq : ∀ k : Fin ν → ℤ,
          ‖Complex.I * (freqPairing k ω.ofLp : ℂ) * u.coeff k‖ ^ 2 *
            Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s) ≤
          ‖ω‖ ^ 2 * (‖u.coeff k‖ ^ 2 *
            Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * (s + 1))) := fun k ↦ by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs, show 2 * (s + 1) = 2 * s + 2 by ring,
          Real.rpow_add (angleBracket_pos k), Real.rpow_two]
        have hfp : freqPairing k ω.ofLp ^ 2 ≤ ‖ω‖ ^ 2 * angleBracket k ^ 2 := by
          have ha := abs_freqPairing_le_norm_mul_angleBracket ω k
          have h2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
          rwa [sq_abs, mul_pow] at h2
        calc freqPairing k ω.ofLp ^ 2 * ‖u.coeff k‖ ^ 2 *
              Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s)
            ≤ (‖ω‖ ^ 2 * angleBracket k ^ 2) * ‖u.coeff k‖ ^ 2 *
                Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hfp (sq_nonneg _)) (Real.exp_nonneg _))
                (Real.rpow_nonneg (angleBracket_pos k).le _)
          _ = ‖ω‖ ^ 2 * (‖u.coeff k‖ ^ 2 *
                Real.exp (2 * ρ * (intL1Norm k : ℝ)) *
                (angleBracket k ^ (2 * s) * angleBracket k ^ 2)) := by ring
      have hsum_lhs : Summable fun k : Fin ν → ℤ ↦
          ‖Complex.I * (freqPairing k ω.ofLp : ℂ) * u.coeff k‖ ^ 2 *
            Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s) :=
        Summable.of_nonneg_of_le
          (fun _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
            (Real.rpow_nonneg (angleBracket_pos _).le _))
          hsq (u.summable_norm_sq.mul_left _)
      calc (∑' k : Fin ν → ℤ,
            ‖Complex.I * (freqPairing k ω.ofLp : ℂ) * u.coeff k‖ ^ 2 *
              Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s))
          ≤ ∑' k : Fin ν → ℤ,
              ‖ω‖ ^ 2 * (‖u.coeff k‖ ^ 2 *
                Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * (s + 1))) :=
            Summable.tsum_le_tsum hsq hsum_lhs (u.summable_norm_sq.mul_left _)
        _ = ‖ω‖ ^ 2 * ‖u‖ ^ 2 := by rw [tsum_mul_left, ← BeamAngleSpace.norm_sq_eq_tsum]
        _ = (‖ω‖ * ‖u‖) ^ 2 := by ring

@[simp, grind =]
lemma coeff_omegaDerivAngle {ν : ℕ} {ρ s : ℝ} (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamAngleSpace ν ρ (s + 1)) (k : Fin ν → ℤ) :
    (omegaDerivAngle ω u).coeff k = Complex.I * (freqPairing k ω.ofLp : ℂ) * u.coeff k := by
  simp only [omegaDerivAngle, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

theorem norm_omegaDerivAngle_le_of_hasUnitFreqBound {ν : ℕ} {ρ s : ℝ}
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (u : BeamAngleSpace ν ρ (s + 1)) :
    ‖omegaDerivAngle ω u‖ ≤ ‖u‖ :=
  ((omegaDerivAngle ω).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (norm_nonneg ω) _) u).trans
    (mul_le_of_le_one_left (norm_nonneg u) (hasUnitFreqBound_iff_norm_le_one.mp hω))

private lemma omegaInvAngle_coeff_sq_bound {ν : ℕ} {ρ s γ τ : ℝ}
    (ω : EuclideanSpace ℝ (Fin ν)) (hdio : IsDiophantineFreq ω γ τ)
    (h : BeamAngleSpace ν ρ (s + τ)) (k : Fin ν → ℤ) :
    ‖(if k = 0 then 0 else h.coeff k / (Complex.I * (freqPairing k ω.ofLp : ℂ)))‖ ^ 2 *
      Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s) ≤
    γ ^ 2 * (‖h.coeff k‖ ^ 2 * Real.exp (2 * ρ * (intL1Norm k : ℝ)) *
      angleBracket k ^ (2 * (s + τ))) := by
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      (Real.rpow_nonneg (angleBracket_pos 0).le _))
  · simp only [hk, ↓reduceIte]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      div_pow, div_eq_mul_inv, ← inv_pow]
    have hdiv2 : (|freqPairing k ω.ofLp|⁻¹) ^ 2 ≤ γ ^ 2 * angleBracket k ^ (2 * τ) := by
      have h1 : (|freqPairing k ω.ofLp|)⁻¹ ≤ γ * angleBracket k ^ τ := by
        simpa [angleBracket_def] using hdio.inv_abs_freqPairing_le_max_one_intL1Norm hk
      have h2 := pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) h1 2
      rw [mul_pow, rpow_sq_eq' (angleBracket_pos k).le] at h2
      exact h2
    have hbr_eq : angleBracket k ^ (2 * τ) * angleBracket k ^ (2 * s) =
        angleBracket k ^ (2 * (s + τ)) := by
      rw [← Real.rpow_add (angleBracket_pos k), show 2 * τ + 2 * s = 2 * (s + τ) by ring]
    calc ‖h.coeff k‖ ^ 2 * (|freqPairing k ω.ofLp|⁻¹) ^ 2 *
          Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s)
        ≤ ‖h.coeff k‖ ^ 2 * (γ ^ 2 * angleBracket k ^ (2 * τ)) *
            Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdiv2 (sq_nonneg _)) (Real.exp_nonneg _))
            (Real.rpow_nonneg (angleBracket_pos k).le _)
      _ = γ ^ 2 * (‖h.coeff k‖ ^ 2 * Real.exp (2 * ρ * (intL1Norm k : ℝ)) *
            (angleBracket k ^ (2 * τ) * angleBracket k ^ (2 * s))) := by ring
      _ = γ ^ 2 * (‖h.coeff k‖ ^ 2 * Real.exp (2 * ρ * (intL1Norm k : ℝ)) *
            angleBracket k ^ (2 * (s + τ))) := by rw [hbr_eq]

/-- Zero-mean Diophantine directional primitive $(\omega \cdot \nabla_\varphi)^{-1} :
H^{\rho,s+\tau}_\varphi \to H^{\rho,s}_\varphi$ defined by
$(\omega \cdot \nabla_\varphi)^{-1} 1 = 0$ and
$(\omega \cdot \nabla_\varphi)^{-1} e^{\mathrm{i}k\cdot\varphi} =
\frac{e^{\mathrm{i}k\cdot\varphi}}{\mathrm{i}\omega\cdot k}$ for $k \ne 0$
(`main.tex` lines 236–241, 252–256). -/
noncomputable def omegaInvAngle {ν : ℕ} {ρ s γ τ : ℝ} (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) :
    BeamAngleSpace ν ρ (s + τ) →L[ℝ] BeamAngleSpace ν ρ s :=
  LinearMap.mkContinuous
    ({ toFun := fun h ↦
        { coeff := fun k ↦
            if k = 0 then 0 else h.coeff k / (Complex.I * (freqPairing k ω.ofLp : ℂ))
          conj_symm := fun k ↦ by
            by_cases hk : k = 0
            · subst hk; simp
            · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
              simp only [hk, hnk, ↓reduceIte, h.conj_symm k, star_div₀]
              congr 1
              simp [mul_comm]
          mem_weighted_l2 := (h.mem_weighted_l2.const_smul γ).mono' fun k ↦ by
            have hγ : 0 < γ := zero_lt_one.trans hdio.1
            simp only [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hγ.le,
              Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
                (Real.rpow_nonneg (angleBracket_pos k).le _))]
            by_cases hk : k = 0
            · subst hk; simp [mul_nonneg hγ.le (norm_nonneg _)]
            · rw [ite_eq_right hk, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, div_eq_mul_inv]
              have hdiv : (|freqPairing k ω.ofLp|)⁻¹ ≤ γ * angleBracket k ^ τ := by
                simpa [angleBracket_def] using hdio.inv_abs_freqPairing_le_max_one_intL1Norm hk
              have hbr_eq : angleBracket k ^ τ * angleBracket k ^ s =
                  angleBracket k ^ (s + τ) := by
                rw [← Real.rpow_add (angleBracket_pos k), add_comm]
              calc ‖h.coeff k‖ * |freqPairing k ω.ofLp|⁻¹ *
                    (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ s)
                  ≤ ‖h.coeff k‖ * (γ * angleBracket k ^ τ) *
                      (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ s) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hdiv (norm_nonneg _))
                      (mul_nonneg (Real.exp_nonneg _)
                        (Real.rpow_nonneg (angleBracket_pos k).le _))
                _ = γ * (‖h.coeff k‖ *
                      (Real.exp (ρ * (intL1Norm k : ℝ)) *
                        (angleBracket k ^ τ * angleBracket k ^ s))) := by ring
                _ = γ * (‖h.coeff k‖ *
                      (Real.exp (ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (s + τ))) := by
                    rw [hbr_eq] }
       map_add' := fun u v ↦ by
         ext k; simp only [BeamAngleSpace.coeff_add]
         split_ifs with hk
         · simp
         · exact add_div _ _ _
       map_smul' := fun r u ↦ by
         ext k; simp only [BeamAngleSpace.coeff_smul, RingHom.id_apply]
         split_ifs with hk
         · simp
         · exact mul_div_assoc _ _ _ } :
      BeamAngleSpace ν ρ (s + τ) →ₗ[ℝ] BeamAngleSpace ν ρ s)
    γ fun h ↦ by
      have hγ : 0 < γ := zero_lt_one.trans hdio.1
      refine BeamAngleSpace.norm_le_of_tsum_le (mul_nonneg hγ.le (norm_nonneg h)) ?_
      have hsq := omegaInvAngle_coeff_sq_bound ω hdio h
      have hsum_lhs : Summable fun k : Fin ν → ℤ ↦
          ‖(if k = 0 then 0 else h.coeff k / (Complex.I * (freqPairing k ω.ofLp : ℂ)))‖ ^ 2 *
            Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s) :=
        Summable.of_nonneg_of_le
          (fun _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
            (Real.rpow_nonneg (angleBracket_pos _).le _))
          hsq (h.summable_norm_sq.mul_left _)
      calc (∑' k : Fin ν → ℤ,
            ‖(if k = 0 then 0 else h.coeff k / (Complex.I * (freqPairing k ω.ofLp : ℂ)))‖ ^ 2 *
              Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s))
          ≤ ∑' k : Fin ν → ℤ,
              γ ^ 2 * (‖h.coeff k‖ ^ 2 *
                Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * (s + τ))) :=
            Summable.tsum_le_tsum hsq hsum_lhs (h.summable_norm_sq.mul_left _)
        _ = γ ^ 2 * ‖h‖ ^ 2 := by rw [tsum_mul_left, ← BeamAngleSpace.norm_sq_eq_tsum]
        _ = (γ * ‖h‖) ^ 2 := by ring

/-- Fourier coefficients of the Diophantine angle primitive `omegaInvAngle`. -/
@[simp, grind =]
lemma coeff_omegaInvAngle {ν : ℕ} {ρ s γ τ : ℝ} (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (h : BeamAngleSpace ν ρ (s + τ)) (k : Fin ν → ℤ) :
    (omegaInvAngle ω hdio h).coeff k =
      if k = 0 then 0 else h.coeff k / (Complex.I * (freqPairing k ω.ofLp : ℂ)) := by
  simp only [omegaInvAngle, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Small-divisor norm bound $\|(\omega \cdot \nabla_\varphi)^{-1} h\|_{\varphi,\rho,s}
\le \gamma \|h\|_{\varphi,\rho,s+\tau}$ under `IsDiophantineFreq`. -/
theorem norm_omegaInvAngle_le {ν : ℕ} {ρ s γ τ : ℝ} (ω : EuclideanSpace ℝ (Fin ν))
    (hdio : IsDiophantineFreq ω γ τ) (h : BeamAngleSpace ν ρ (s + τ)) :
    ‖omegaInvAngle ω hdio h‖ ≤ γ * ‖h‖ :=
  (omegaInvAngle ω hdio).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (zero_lt_one.trans hdio.1).le _) h

/-- On zero-mean angle functions ($h_{0,0} = 0$), $(\omega \cdot \nabla_\varphi)$ is a left
inverse to $(\omega \cdot \nabla_\varphi)^{-1}$. -/
theorem omegaDerivAngle_omegaInvAngle_eq {ν : ℕ} {ρ s γ τ : ℝ}
    (ω : EuclideanSpace ℝ (Fin ν)) (hdio : IsDiophantineFreq ω γ τ)
    (h : BeamAngleSpace ν ρ (s + 1 + τ)) (hh0 : h.coeff 0 = 0) (hτ : 0 ≤ τ) :
    omegaDerivAngle ω (omegaInvAngle ω hdio h) = inclusionAngle le_rfl (by linarith) h := by
  ext k
  simp only [coeff_omegaDerivAngle, coeff_omegaInvAngle, coeff_inclusionAngle]
  split_ifs with hk
  · subst hk; simp [hh0]
  · have hden_ne : Complex.I * (freqPairing k ω.ofLp : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hdio.freqPairing_ne_zero hk))
    exact mul_div_cancel₀ _ hden_ne

end AnglePrimitive

end Papers.arxiv_2401_02628
