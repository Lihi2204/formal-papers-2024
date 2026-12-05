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

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2401_02628.AlgebraAndNonlinearity

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nonlocal Energy Pairing, Nonlinearity, and Fréchet Estimates

This module formalizes the general fiberwise $L^2(\mathbb{T}^d)$ spatial pairing
$(a, b) \mapsto \int_{\mathbb{T}^d} a(\varphi, x) b(\varphi, x)\,\mathrm{d}x$, the instantaneous
plate energy pairing $b(\varphi) = \lambda \int_{\mathbb{T}^d} |\Delta u|^2\,\mathrm{d}x +
\int_{\mathbb{T}^d} |(\omega \cdot \nabla_\varphi) u|^2\,\mathrm{d}x$, its anisotropic and
$H^{\rho, s+1}_0$ linearizations, the nonlocal nonlinearity
$F(u) = b(u)(\omega \cdot \nabla_\varphi)u$, its Fréchet derivative $\mathrm{D}F(u)[h]$ and
remainder operator $\mathcal{R}(u)$, the quantitative bounds of Lemma 3.2 and Lemma A.1, and the
full nonlinear plate operator $\mathcal{F}(\varepsilon, \omega, u)$ (`arXiv:2401.02628v3`,
Sections 2–3 and Appendix A).

## Main declarations

- `spatialInnerConst`, `spatialInnerAngleFull`, `spatialInnerAngle`,
  `norm_spatialInnerAngleFull_le`, `norm_spatialInnerAngle_le`,
  `coeff_spatialInnerAngleFull_zero_re_nonneg`, `coeff_spatialInnerAngle_zero_re_nonneg`
- `energyInnerConst`, `energyInnerAngle`, `energyAngle`, `energyInnerAngleAniso`,
  `energyInnerAngleOne`, `norm_energyInnerAngle_le`, `norm_energyAngle_le`,
  `norm_energyAngle_of_add_four_le`, `coeff_energyAngle_zero_re_nonneg`
- `beamNonlinConst`, `beamNonlin`, `beamRemainderOpAniso`, `beamRemainderOp`,
  `beamNonlinDerivAniso`, `beamNonlinDeriv`, `hasFDerivAt_beamNonlin`,
  `analyticOnNhd_beamNonlin`, `norm_beamRemainderOpAniso_le`, `norm_beamRemainderOp_le`,
  `norm_beamNonlin_le`, `norm_beamNonlinDerivAniso_le`, `norm_beamNonlinDeriv_le`,
  `norm_beamNonlin_taylor_le`, `norm_beamNonlin_sub_le`, `norm_beamNonlinDeriv_sub_le`,
  `beamNonlin_inclusion`
- `beamNonlinearOp`, `beamNonlinearOp_def`

## Source correspondence

From `arXiv:2401.02628v3` (`main.tex`):
- Section 2 (lines 274–289): nonlocal nonlinearity $F(u)$ (`beamNonlin`) and full plate operator
  $\mathcal{F}(\varepsilon, \omega, u)$ (`beamNonlinearOp`).
- Section 3, Lemma 3.2 (`\label{upper:b}`, lines 444–451):
  `norm_energyAngle_le`, `norm_energyAngle_of_add_four_le`, `norm_beamRemainderOpAniso_le`, and
  the sharp $H^{\rho, s+1}_0 \to H^{\rho, s}_0$ estimate `norm_beamRemainderOp_le`.
- Appendix A, Lemma A.1 (`\label{le:composition}`, lines 1002–1160):
  `hasFDerivAt_beamNonlin`, `analyticOnNhd_beamNonlin`, `norm_beamNonlin_le`,
  `norm_beamNonlinDeriv_le`, and `norm_beamNonlin_taylor_le`.
-/

public section

namespace Papers.arxiv_2401_02628

open Dynamics
open scoped ENNReal NNReal

/-! ### Part 1 — General fiberwise $L^2(\mathbb{T}^d)$ spatial pairing -/

section SpatialInner

private lemma rpow_sq_eq'' {x y : ℝ} (hx : 0 ≤ x) : (x ^ y) ^ 2 = x ^ (2 * y) := by
  rw [← Real.rpow_natCast (x ^ y) 2, ← Real.rpow_mul hx]; push_cast; ring_nf

private lemma tsum_mul_le_sqrt_mul_sqrt'' {ι : Type*} {a b : ι → ℝ} (ha0 : ∀ i, 0 ≤ a i)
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

private lemma conv_l2_single'' {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s)
    {a b : (Fin ν → ℤ) → ℝ} (ha0 : ∀ k, 0 ≤ a k) (hb0 : ∀ k, 0 ≤ b k)
    (ha2 : Summable fun k ↦ a k ^ 2) (hb2 : Summable fun k ↦ b k ^ 2) (k : Fin ν → ℤ) :
    (Summable fun l : Fin ν → ℤ ↦ a (k - l) * b l * angleBracket l ^ (-s)) ∧
      (∑' l : Fin ν → ℤ, a (k - l) * b l * angleBracket l ^ (-s)) ^ 2 ≤
        (∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))) *
          (∑' l : Fin ν → ℤ, a (k - l) ^ 2 * b l ^ 2) := by
  have hab2 : Summable fun l : Fin ν → ℤ ↦ (a (k - l) * b l) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun l ↦ by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (Summable.le_tsum hb2 l fun _ _ ↦ sq_nonneg _)
          (sq_nonneg _))
      (((Equiv.subLeft k).summable_iff.mpr ha2).mul_right (∑' m, b m ^ 2))
  have hw2 : Summable fun l : Fin ν → ℤ ↦ (angleBracket l ^ (-s)) ^ 2 := by
    convert summable_angleBracket_rpow_neg hs using 1; ext l
    rw [rpow_sq_eq'' (angleBracket_pos l).le]; ring_nf
  have hcs := tsum_mul_le_sqrt_mul_sqrt'' (fun l ↦ mul_nonneg (ha0 _) (hb0 _))
    (fun l ↦ Real.rpow_nonneg (angleBracket_pos l).le _) hab2 hw2
  refine ⟨hcs.1, ?_⟩
  have hsq := pow_le_pow_left₀ (tsum_nonneg fun l ↦ mul_nonneg (mul_nonneg (ha0 _) (hb0 _))
    (Real.rpow_nonneg (angleBracket_pos l).le _)) hcs.2 2
  rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _), mul_comm] at hsq
  convert hsq using 3 <;> ext l
  · rw [rpow_sq_eq'' (angleBracket_pos l).le]; ring_nf
  · rw [mul_pow]

private lemma conv_l2_bound'' {ν : ℕ} {s : ℝ} (hs : (ν : ℝ) / 2 < s)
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
  have h1 := fun k ↦ conv_l2_single'' hs ha0 hb0 ha2 hb2 k
  have h2_raw := fun k ↦ conv_l2_single'' hs hb0 ha0 hb2 ha2 k
  have h2 : ∀ k : Fin ν → ℤ,
      (Summable fun l : Fin ν → ℤ ↦ a (k - l) * b l * angleBracket (k - l) ^ (-s)) ∧
      (∑' l : Fin ν → ℤ, a (k - l) * b l * angleBracket (k - l) ^ (-s)) ^ 2 ≤
        (∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))) *
          (∑' l : Fin ν → ℤ, a (k - l) ^ 2 * b l ^ 2) := fun k ↦ by
    let e := Equiv.subLeft k
    have hc1 : ((fun m : Fin ν → ℤ ↦ b (k - m) * a m * angleBracket m ^ (-s)) ∘ e) =
        fun l ↦ a (k - l) * b l * angleBracket (k - l) ^ (-s) := by
      ext l; simp [e, mul_comm, mul_left_comm, mul_assoc]
    have hc2 : ((fun m : Fin ν → ℤ ↦ b (k - m) ^ 2 * a m ^ 2) ∘ e) =
        fun l ↦ a (k - l) ^ 2 * b l ^ 2 := by ext l; simp [e, mul_comm]
    refine ⟨hc1 ▸ e.summable_iff.mpr (h2_raw k).1, ?_⟩
    rw [show (∑' l, a (k - l) * b l * angleBracket (k - l) ^ (-s)) =
          ∑' m, b (k - m) * a m * angleBracket m ^ (-s) from
        hc1 ▸ e.tsum_eq fun m ↦ b (k - m) * a m * angleBracket m ^ (-s),
      show (∑' l, a (k - l) ^ 2 * b l ^ 2) = ∑' m, b (k - m) ^ 2 * a m ^ 2 from
        hc2 ▸ e.tsum_eq fun m ↦ b (k - m) ^ 2 * a m ^ 2]
    exact (h2_raw k).2
  let heq : (Fin ν → ℤ) × (Fin ν → ℤ) ≃ (Fin ν → ℤ) × (Fin ν → ℤ) :=
    (Equiv.prodShear (Equiv.refl (Fin ν → ℤ)) fun l : Fin ν → ℤ ↦ Equiv.addRight l).trans
      (Equiv.prodComm (Fin ν → ℤ) (Fin ν → ℤ))
  have hprod_ba : Summable fun p : (Fin ν → ℤ) × (Fin ν → ℤ) ↦ b p.1 ^ 2 * a p.2 ^ 2 :=
    hb2.mul_of_nonneg ha2 (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
  have hsum_double : Summable fun p : (Fin ν → ℤ) × (Fin ν → ℤ) ↦
      a (p.1 - p.2) ^ 2 * b p.2 ^ 2 := by
    rw [← heq.summable_iff]; convert hprod_ba using 1; ext ⟨m, l⟩; simp [heq, mul_comm]
  have hsum_k : Summable fun k : Fin ν → ℤ ↦ ∑' l : Fin ν → ℤ, a (k - l) ^ 2 * b l ^ 2 :=
    ((summable_prod_of_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum_double).2
  have hpw : ∀ k : Fin ν → ℤ,
      (∑' l : Fin ν → ℤ,
        a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) ^ 2 ≤
      4 * (∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))) *
        (∑' l : Fin ν → ℤ, a (k - l) ^ 2 * b l ^ 2) := fun k ↦ by
    have hsplit : (∑' l : Fin ν → ℤ,
        a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) =
        (∑' l, a (k - l) * b l * angleBracket l ^ (-s)) +
        (∑' l, a (k - l) * b l * angleBracket (k - l) ^ (-s)) := by
      simp_rw [mul_add]; exact (h1 k).1.tsum_add (h2 k).1
    rw [hsplit]
    nlinarith [sq_nonneg ((∑' l, a (k - l) * b l * angleBracket l ^ (-s)) -
      (∑' l, a (k - l) * b l * angleBracket (k - l) ^ (-s))), (h1 k).2, (h2 k).2]
  have hsum_lhs : Summable fun k : Fin ν → ℤ ↦
      (∑' l : Fin ν → ℤ,
        a (k - l) * b l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpw
      (hsum_k.mul_left (4 * ∑' m : Fin ν → ℤ, angleBracket m ^ (-(2 * s))))
  refine ⟨fun k ↦ by simpa [mul_add] using (h1 k).1.add (h2 k).1, hsum_lhs, ?_⟩
  have htonelli : (∑' k : Fin ν → ℤ, ∑' l : Fin ν → ℤ, a (k - l) ^ 2 * b l ^ 2) =
      (∑' k : Fin ν → ℤ, a k ^ 2) * (∑' l : Fin ν → ℤ, b l ^ 2) := by
    rw [← hsum_double.tsum_prod, ← heq.tsum_eq]
    have hfn : (fun p : (Fin ν → ℤ) × (Fin ν → ℤ) ↦
          a ((heq p).1 - (heq p).2) ^ 2 * b (heq p).2 ^ 2) =
        fun p ↦ b p.1 ^ 2 * a p.2 ^ 2 := by ext ⟨m, l⟩; simp [heq, mul_comm]
    rw [hfn, hprod_ba.tsum_prod]; simp_rw [tsum_mul_left, tsum_mul_right]; ring
  exact (Summable.tsum_le_tsum hpw hsum_lhs (hsum_k.mul_left _)).trans_eq
    (by rw [tsum_mul_left, htonelli]; ring)

private lemma beamSpace_sq_weighted {ν d : ℕ} {ρ s : ℝ} (a : BeamSpace ν d ρ s) :
    (Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ‖a.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2) ∧
      (∑' p : (Fin ν → ℤ) × (Fin d → ℤ), ‖a.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2) = ‖a‖ ^ 2 := by
  have heq : (fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ‖a.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2) =
      fun p ↦ ‖a.coeff p‖ ^ 2 * Real.exp (2 * ρ * ((intL1Norm p.1 : ℝ) + spatialFreqNorm p.2)) *
        spatiotemporalBracket p.1 p.2 ^ (2 * s) :=
    funext fun p ↦ by rw [spaceWeight_sq]; ring
  rw [heq]; exact ⟨a.summable_norm_sq, a.norm_sq_eq_tsum.symm⟩

private lemma rpow_absorb_st {a b c d s : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ c) (hbd : b ≤ d) : a ^ s ≤ c ^ s * d ^ s * b ^ (-s) := by
  have hc : d ^ s * d ^ (-s) = 1 := by
    rw [← Real.rpow_add (hb.trans_le hbd), add_neg_cancel, Real.rpow_zero]
  calc a ^ s ≤ c ^ s * (d ^ s * d ^ (-s)) := by
        rw [hc, mul_one]; exact Real.rpow_le_rpow ha.le hac hs.le
    _ = c ^ s * d ^ s * d ^ (-s) := by ring
    _ ≤ c ^ s * d ^ s * b ^ (-s) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hb hbd (by linarith))
        (mul_nonneg (Real.rpow_nonneg (ha.trans_le hac).le _)
          (Real.rpow_nonneg (hb.trans_le hbd).le _))

private lemma angleWeight_le_spaceWeight_mul {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s)
    (k l : Fin ν → ℤ) (j : Fin d → ℤ) :
    angleWeight ρ s k ≤ 2 ^ s * (spaceWeight ρ s (k - l, j) * spaceWeight ρ s (l, -j) *
      (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
  have h1 : angleBracket k ≤ 2 * max (angleBracket (k - l)) (angleBracket l) := by
    have hadd : angleBracket k ≤ angleBracket (k - l) + angleBracket l := by
      simpa [sub_add_cancel] using angleBracket_add_le (k - l) l
    linarith [le_max_left (angleBracket (k - l)) (angleBracket l),
      le_max_right (angleBracket (k - l)) (angleBracket l)]
  have hbr_le : angleBracket k ^ s ≤ 2 ^ s * (spatiotemporalBracket (k - l) j ^ s *
      spatiotemporalBracket l (-j) ^ s * (angleBracket l ^ (-s) +
        angleBracket (k - l) ^ (-s))) := by
    refine ((Real.rpow_le_rpow (angleBracket_pos k).le h1 hs.le).trans_eq
      (Real.mul_rpow (by norm_num) (le_max_of_le_left (angleBracket_pos _).le))).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hst_nn : 0 ≤ spatiotemporalBracket (k - l) j ^ s * spatiotemporalBracket l (-j) ^ s :=
      mul_nonneg (Real.rpow_nonneg (spatiotemporalBracket_pos _ _).le _)
        (Real.rpow_nonneg (spatiotemporalBracket_pos _ _).le _)
    rcases le_total (angleBracket l) (angleBracket (k - l)) with hle | hle
    · rw [max_eq_left hle]
      exact (rpow_absorb_st hs (angleBracket_pos _) (angleBracket_pos _)
        (angleBracket_le_spatiotemporalBracket (k - l) j)
        (angleBracket_le_spatiotemporalBracket l (-j))).trans
        (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (Real.rpow_nonneg (angleBracket_pos _).le _)) hst_nn)
    · rw [max_eq_right hle]
      exact ((rpow_absorb_st hs (angleBracket_pos _) (angleBracket_pos _)
        (angleBracket_le_spatiotemporalBracket l (-j))
        (angleBracket_le_spatiotemporalBracket (k - l) j)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (Real.rpow_nonneg (angleBracket_pos _).le _)) hst_nn)
  have hexp : Real.exp (ρ * (intL1Norm k : ℝ)) ≤
      Real.exp (ρ * ((intL1Norm (k - l) : ℝ) + spatialFreqNorm j)) *
        Real.exp (ρ * ((intL1Norm l : ℝ) + spatialFreqNorm (-j))) := by
    rw [← Real.exp_add, ← mul_add]; refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hρ)
    have htri : (intL1Norm k : ℝ) ≤ (intL1Norm (k - l) : ℝ) + (intL1Norm l : ℝ) := by
      exact_mod_cast (by simpa [sub_add_cancel] using intL1Norm_add_le (k - l) l)
    linarith [spatialFreqNorm_nonneg j, spatialFreqNorm_nonneg (-j)]
  rw [angleWeight_def, spaceWeight_def, spaceWeight_def]
  exact (mul_le_mul hexp hbr_le (Real.rpow_nonneg (angleBracket_pos _).le _)
    (by positivity)).trans_eq (by ring)

private lemma spatialInnerFull_fiber_bound {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s)
    (a b : BeamSpace ν d ρ s) (k l : Fin ν → ℤ) :
    (Summable fun j : Fin d → ℤ ↦ ‖a.coeff (k - l, j)‖ * ‖b.coeff (l, -j)‖) ∧
    angleWeight ρ s k * (∑' j : Fin d → ℤ, ‖a.coeff (k - l, j)‖ * ‖b.coeff (l, -j)‖) ≤
    2 ^ s *
      (Real.sqrt (∑' j : Fin d → ℤ, ‖a.coeff (k - l, j)‖ ^ 2 * spaceWeight ρ s (k - l, j) ^ 2) *
        Real.sqrt (∑' j : Fin d → ℤ, ‖b.coeff (l, -j)‖ ^ 2 * spaceWeight ρ s (l, -j) ^ 2) *
        (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
  let aJ : (Fin d → ℤ) → ℝ := fun j ↦ ‖a.coeff (k - l, j)‖ * spaceWeight ρ s (k - l, j)
  let bJ : (Fin d → ℤ) → ℝ := fun j ↦ ‖b.coeff (l, -j)‖ * spaceWeight ρ s (l, -j)
  have haJ2 : Summable fun j : Fin d → ℤ ↦ aJ j ^ 2 := by
    convert (beamSpace_sq_weighted a).1.comp_injective
      (show Function.Injective (fun j : Fin d → ℤ ↦ (k - l, j)) from fun _ _ h ↦ (Prod.mk.inj h).2)
      using 1
    ext j; dsimp [aJ]; ring
  have hbJ2 : Summable fun j : Fin d → ℤ ↦ bJ j ^ 2 := by
    convert (beamSpace_sq_weighted b).1.comp_injective
      (show Function.Injective (fun j : Fin d → ℤ ↦ (l, -j)) from
        fun _ _ h ↦ neg_injective (Prod.mk.inj h).2)
      using 1
    ext j; dsimp [bJ]; ring
  have hcs := tsum_mul_le_sqrt_mul_sqrt''
    (fun j ↦ mul_nonneg (norm_nonneg _) (spaceWeight_pos ρ s _).le)
    (fun j ↦ mul_nonneg (norm_nonneg _) (spaceWeight_pos ρ s _).le) haJ2 hbJ2
  have hpw : ∀ j : Fin d → ℤ, angleWeight ρ s k * (‖a.coeff (k - l, j)‖ * ‖b.coeff (l, -j)‖) ≤
      2 ^ s * ((aJ j * bJ j) * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := fun j ↦
    (mul_le_mul_of_nonneg_right (angleWeight_le_spaceWeight_mul hρ hs k l j)
      (by positivity)).trans_eq
      (by dsimp [aJ, bJ]; ring)
  have hsum_j : Summable fun j : Fin d → ℤ ↦ ‖a.coeff (k - l, j)‖ * ‖b.coeff (l, -j)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun j ↦ (le_div_iff₀' (angleWeight_pos ρ s k)).mpr (hpw j))
      (((hcs.1.mul_right _).mul_left (2 ^ s)).div_const (angleWeight ρ s k))
  refine ⟨hsum_j, ?_⟩
  rw [← tsum_mul_left]
  refine (Summable.tsum_le_tsum hpw (hsum_j.mul_left _) ((hcs.1.mul_right _).mul_left _)).trans ?_
  rw [tsum_mul_left, tsum_mul_right]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
    (add_nonneg (Real.rpow_nonneg (angleBracket_pos _).le _)
      (Real.rpow_nonneg (angleBracket_pos _).le _))) (Real.rpow_nonneg zero_le_two s)
  convert hcs.2 using 2 <;> (congr 1; exact tsum_congr fun j ↦ (mul_pow _ _ 2).symm)

/-- Summability and weighted $\ell^2$ estimate for the fiberwise $L^2(\mathbb{T}^d)$ pairing
on `BeamSpace ν d ρ s` without any $j \ne 0$ restriction. -/
lemma spatialInnerFull_summable_and_bound {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (a b : BeamSpace ν d ρ s) :
    (∀ k : Fin ν → ℤ, Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)) ∧
    (Summable fun k : Fin ν → ℤ ↦
      ‖((2 * Real.pi) ^ d : ℂ) * ∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
        a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)‖ ^ 2 *
        Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s)) ∧
    (∑' k : Fin ν → ℤ,
      ‖((2 * Real.pi) ^ d : ℂ) * ∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
        a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)‖ ^ 2 *
        Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s)) ≤
      ((2 * Real.pi) ^ d * angleAlgConst ν s * ‖a‖ * ‖b‖) ^ 2 := by
  have hs_pos : 0 < s := (div_nonneg (Nat.cast_nonneg ν) zero_le_two).trans_lt hs
  let A : (Fin ν → ℤ) → ℝ := fun m ↦
    Real.sqrt (∑' j : Fin d → ℤ, ‖a.coeff (m, j)‖ ^ 2 * spaceWeight ρ s (m, j) ^ 2)
  let B : (Fin ν → ℤ) → ℝ := fun l ↦
    Real.sqrt (∑' j : Fin d → ℤ, ‖b.coeff (l, -j)‖ ^ 2 * spaceWeight ρ s (l, -j) ^ 2)
  have hneg_all : Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖b.coeff (p.1, -p.2)‖ ^ 2 * spaceWeight ρ s (p.1, -p.2) ^ 2 :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)).summable_iff.mpr (beamSpace_sq_weighted b).1
  have hA2_eq : (fun m ↦ A m ^ 2) = fun m ↦
      ∑' j : Fin d → ℤ, ‖a.coeff (m, j)‖ ^ 2 * spaceWeight ρ s (m, j) ^ 2 :=
    funext fun _ ↦ Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity)
  have hB2_eq : (fun l ↦ B l ^ 2) = fun l ↦
      ∑' j : Fin d → ℤ, ‖b.coeff (l, -j)‖ ^ 2 * spaceWeight ρ s (l, -j) ^ 2 :=
    funext fun _ ↦ Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity)
  have hA2 : Summable fun m ↦ A m ^ 2 := hA2_eq ▸
    ((summable_prod_of_nonneg fun _ ↦ by positivity).mp (beamSpace_sq_weighted a).1).2
  have hB2 : Summable fun l ↦ B l ^ 2 := hB2_eq ▸
    ((summable_prod_of_nonneg fun _ ↦ by positivity).mp hneg_all).2
  have hconv := conv_l2_bound'' hs (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) hA2 hB2
  have hpair_norm : ∀ k : Fin ν → ℤ, Summable fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
      ‖a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)‖ := fun k ↦ by
    simp_rw [norm_mul]
    refine (summable_prod_of_nonneg fun _ ↦ by positivity).mpr
      ⟨fun l ↦ (spatialInnerFull_fiber_bound hρ hs_pos a b k l).1,
        Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity)
          (fun l ↦ by
            rw [div_mul_eq_mul_div, le_div_iff₀' (angleWeight_pos ρ s k)]
            exact (spatialInnerFull_fiber_bound hρ hs_pos a b k l).2)
          ((hconv.1 k).mul_left (2 ^ s / angleWeight ρ s k))⟩
  have hterm_k : ∀ k : Fin ν → ℤ,
      ‖((2 * Real.pi) ^ d : ℂ) * ∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
        a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)‖ ^ 2 *
        Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s) ≤
      ((2 * Real.pi) ^ d * 2 ^ s) ^ 2 * (∑' l : Fin ν → ℤ,
        A (k - l) * B l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) ^ 2 := fun k ↦ by
    have hpos_wk : 0 < angleWeight ρ s k := angleWeight_pos ρ s k
    have hts : ‖∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
          a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)‖ * angleWeight ρ s k ≤
        2 ^ s * (∑' l : Fin ν → ℤ,
          A (k - l) * B l * (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) := by
      have hsum_in : Summable fun l : Fin ν → ℤ ↦
          ∑' j : Fin d → ℤ, ‖a.coeff (k - l, j)‖ * ‖b.coeff (l, -j)‖ :=
        (((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp (hpair_norm k)).2).congr fun _ ↦
          tsum_congr fun _ ↦ norm_mul _ _
      calc ‖∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
              a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)‖ * angleWeight ρ s k
          ≤ (∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
              ‖a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)‖) * angleWeight ρ s k :=
            mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hpair_norm k)) hpos_wk.le
        _ = ∑' l : Fin ν → ℤ, angleWeight ρ s k *
              (∑' j : Fin d → ℤ, ‖a.coeff (k - l, j)‖ * ‖b.coeff (l, -j)‖) := by
            rw [mul_comm, Summable.tsum_prod (hpair_norm k), ← tsum_mul_left]
            exact tsum_congr fun _ ↦ congrArg _ (tsum_congr fun _ ↦ norm_mul _ _)
        _ ≤ ∑' l : Fin ν → ℤ, 2 ^ s * (A (k - l) * B l *
              (angleBracket l ^ (-s) + angleBracket (k - l) ^ (-s))) :=
            Summable.tsum_le_tsum (fun l ↦ (spatialInnerFull_fiber_bound hρ hs_pos a b k l).2)
              (hsum_in.mul_left _) ((hconv.1 k).mul_left _)
        _ = 2 ^ s * _ := tsum_mul_left
    have hnorm_pi : ‖((2 * Real.pi) ^ d : ℂ)‖ = (2 * Real.pi) ^ d := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg Real.two_pi_pos.le d)]
    have hpow := pow_le_pow_left₀
      (mul_nonneg (pow_nonneg Real.two_pi_pos.le d) (mul_nonneg (norm_nonneg _) hpos_wk.le))
      (mul_le_mul_of_nonneg_left hts (pow_nonneg Real.two_pi_pos.le d)) 2
    refine (le_of_eq ?_).trans (hpow.trans (le_of_eq (by ring)))
    rw [norm_mul, hnorm_pi, mul_pow, mul_pow ((2 * Real.pi) ^ d),
      mul_pow _ (angleWeight ρ s k), angleWeight_sq]; ring
  have hsum_k : Summable fun k : Fin ν → ℤ ↦
      ‖((2 * Real.pi) ^ d : ℂ) * ∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
        a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)‖ ^ 2 *
        Real.exp (2 * ρ * (intL1Norm k : ℝ)) * angleBracket k ^ (2 * s) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      (Real.rpow_nonneg (angleBracket_pos k).le _)) hterm_k (hconv.2.1.mul_left _)
  refine ⟨fun k ↦ (hpair_norm k).of_norm, hsum_k, ?_⟩
  have hA_norm : (∑' m : Fin ν → ℤ, A m ^ 2) = ‖a‖ ^ 2 := by
    rw [hA2_eq, ← Summable.tsum_prod (beamSpace_sq_weighted a).1, (beamSpace_sq_weighted a).2]
  have hB_norm : (∑' l : Fin ν → ℤ, B l ^ 2) = ‖b‖ ^ 2 := by
    rw [hB2_eq, ← Summable.tsum_prod hneg_all, ← (beamSpace_sq_weighted b).2]
    exact (Equiv.prodCongr (Equiv.refl (Fin ν → ℤ)) (Equiv.neg (Fin d → ℤ))).tsum_eq
      fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦ ‖b.coeff p‖ ^ 2 * spaceWeight ρ s p ^ 2
  have h1 := (Summable.tsum_le_tsum hterm_k hsum_k (hconv.2.1.mul_left _)).trans_eq tsum_mul_left
  refine h1.trans ((mul_le_mul_of_nonneg_left hconv.2.2 (sq_nonneg _)).trans_eq ?_)
  rw [hA_norm, hB_norm, angleAlgConst_def, Real.rpow_add two_pos, Real.rpow_one]
  have hS0 : 0 ≤ ∑' l : Fin ν → ℤ, angleBracket l ^ (-(2 * s)) :=
    tsum_nonneg fun l ↦ Real.rpow_nonneg (angleBracket_pos l).le _
  simp only [mul_pow, Real.sq_sqrt hS0]; ring

/-- Explicit constant $(2\pi)^d C_{\mathrm{alg},\varphi}(\nu, s)$ governing the fiberwise
$L^2(\mathbb{T}^d)$ spatial pairing. -/
noncomputable def spatialInnerConst (ν d : ℕ) (s : ℝ) : ℝ :=
  (2 * Real.pi) ^ d * angleAlgConst ν s
lemma spatialInnerConst_def (ν d : ℕ) (s : ℝ) :
    spatialInnerConst ν d s = (2 * Real.pi) ^ d * angleAlgConst ν s := by rfl
theorem spatialInnerConst_pos {ν : ℕ} (d : ℕ) {s : ℝ} (hs : (ν : ℝ) / 2 < s) :
    0 < spatialInnerConst ν d s := mul_pos (pow_pos Real.two_pi_pos d) (angleAlgConst_pos hs)

section SpatialInnerAPI
variable {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)

/-- Fiberwise $L^2(\mathbb{T}^d)$ spatial pairing
$(a, b) \mapsto \int_{\mathbb{T}^d} a(\varphi, x) b(\varphi, x)\,\mathrm{d}x \in H^{\rho,s}_\varphi$
on `BeamSpace ν d ρ s` ($0 \le \rho$, $s > \nu/2$). -/
noncomputable def spatialInnerAngleFull (a b : BeamSpace ν d ρ s) : BeamAngleSpace ν ρ s where
  coeff k :=
    ((2 * Real.pi) ^ d : ℂ) * ∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
      a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)
  conj_symm k := by
    have hsum := (spatialInnerFull_summable_and_bound hρ hs a b).1 k
    have hconj : star (∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
          a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)) =
        ∑' p : (Fin ν → ℤ) × (Fin d → ℤ), star (a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)) :=
      ContinuousLinearMap.map_tsum ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) hsum
    have hpi : star (((2 * Real.pi) ^ d : ℂ)) = ((2 * Real.pi) ^ d : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow, Complex.star_def,
        Complex.conj_ofReal]
    rw [star_mul', hconj, hpi]; congr 1
    have heq : (fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
          a.coeff (-k - p.1, p.2) * b.coeff (p.1, -p.2)) =
        (fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
          star (a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2))) ∘
          (Equiv.neg ((Fin ν → ℤ) × (Fin d → ℤ))) := by
      ext ⟨l, j⟩
      simp only [Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, Function.comp_apply,
        sub_neg_eq_add, neg_neg]
      have ha : a.coeff (-k - l, j) = star (a.coeff (k + l, -j)) := by
        rw [show -k - l = -(k + l) by abel]; simpa using a.conj_symm (k + l) (-j)
      have hb : b.coeff (l, -j) = star (b.coeff (-l, j)) := by simpa using b.conj_symm (-l) j
      rw [ha, hb, star_mul', mul_comm]
    rw [heq]
    exact (Equiv.neg ((Fin ν → ℤ) × (Fin d → ℤ))).tsum_eq
      fun p ↦ star (a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2))
  mem_weighted_l2 := by
    refine memℓp_gen ?_
    convert (spatialInnerFull_summable_and_bound hρ hs a b).2.1 using 1
    ext k
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (angleWeight_pos ρ s k).le, mul_pow, angleWeight_sq]; ring

@[simp, grind =] lemma coeff_spatialInnerAngleFull (a b : BeamSpace ν d ρ s) (k : Fin ν → ℤ) :
    (spatialInnerAngleFull hρ hs a b).coeff k =
      ((2 * Real.pi) ^ d : ℂ) * ∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
        a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2) := by rfl

theorem norm_spatialInnerAngleFull_le (a b : BeamSpace ν d ρ s) :
    ‖spatialInnerAngleFull hρ hs a b‖ ≤ spatialInnerConst ν d s * ‖a‖ * ‖b‖ :=
  BeamAngleSpace.norm_le_of_tsum_le
    (mul_nonneg (mul_nonneg (spatialInnerConst_pos d hs).le (norm_nonneg a)) (norm_nonneg b))
    (spatialInnerFull_summable_and_bound hρ hs a b).2.2

theorem spatialInnerAngleFull_symm (a b : BeamSpace ν d ρ s) :
    spatialInnerAngleFull hρ hs a b = spatialInnerAngleFull hρ hs b a := by
  ext k; simp only [coeff_spatialInnerAngleFull]; congr 1
  let e : ((Fin ν → ℤ) × (Fin d → ℤ)) ≃ ((Fin ν → ℤ) × (Fin d → ℤ)) :=
    Equiv.prodCongr (Equiv.subLeft k) (Equiv.neg (Fin d → ℤ))
  have heq : (fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
        a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)) =
      (fun q : (Fin ν → ℤ) × (Fin d → ℤ) ↦ b.coeff (k - q.1, q.2) * a.coeff (q.1, -q.2)) ∘ e := by
    ext ⟨l, j⟩; simp [e, mul_comm]
  rw [heq]; exact e.tsum_eq fun q ↦ b.coeff (k - q.1, q.2) * a.coeff (q.1, -q.2)

theorem spatialInnerAngleFull_add_left (a₁ a₂ b : BeamSpace ν d ρ s) :
    spatialInnerAngleFull hρ hs (a₁ + a₂) b =
      spatialInnerAngleFull hρ hs a₁ b + spatialInnerAngleFull hρ hs a₂ b := by
  ext k; simp only [BeamAngleSpace.coeff_add, coeff_spatialInnerAngleFull]
  have hsplit : (fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
        (a₁ + a₂).coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)) =
      fun p ↦ a₁.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2) +
        a₂.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2) := funext fun _ ↦ add_mul _ _ _
  rw [hsplit, ((spatialInnerFull_summable_and_bound hρ hs a₁ b).1 k).tsum_add
    ((spatialInnerFull_summable_and_bound hρ hs a₂ b).1 k), mul_add]

theorem spatialInnerAngleFull_add_right (a b₁ b₂ : BeamSpace ν d ρ s) :
    spatialInnerAngleFull hρ hs a (b₁ + b₂) =
      spatialInnerAngleFull hρ hs a b₁ + spatialInnerAngleFull hρ hs a b₂ := by
  rw [spatialInnerAngleFull_symm hρ hs a (b₁ + b₂), spatialInnerAngleFull_add_left,
    spatialInnerAngleFull_symm hρ hs b₁ a, spatialInnerAngleFull_symm hρ hs b₂ a]

theorem spatialInnerAngleFull_smul_left (r : ℝ) (a b : BeamSpace ν d ρ s) :
    spatialInnerAngleFull hρ hs (r • a) b = r • spatialInnerAngleFull hρ hs a b := by
  ext k; simp only [BeamAngleSpace.coeff_smul, coeff_spatialInnerAngleFull]
  have hsplit : (fun p : (Fin ν → ℤ) × (Fin d → ℤ) ↦
        (r • a).coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)) =
      fun p ↦ (r : ℂ) * (a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2)) :=
    funext fun p ↦ by rw [BeamSpace.coeff_smul]; ring
  rw [hsplit, tsum_mul_left]; ring

theorem spatialInnerAngleFull_smul_right (r : ℝ) (a b : BeamSpace ν d ρ s) :
    spatialInnerAngleFull hρ hs a (r • b) = r • spatialInnerAngleFull hρ hs a b := by
  rw [spatialInnerAngleFull_symm hρ hs a (r • b), spatialInnerAngleFull_smul_left,
    spatialInnerAngleFull_symm hρ hs b a]
@[simp] theorem spatialInnerAngleFull_zero_left (b : BeamSpace ν d ρ s) :
    spatialInnerAngleFull hρ hs 0 b = 0 := by ext k; simp
@[simp] theorem spatialInnerAngleFull_zero_right (a : BeamSpace ν d ρ s) :
    spatialInnerAngleFull hρ hs a 0 = 0 := by ext k; simp
theorem spatialInnerAngleFull_sub_left (a₁ a₂ b : BeamSpace ν d ρ s) :
    spatialInnerAngleFull hρ hs (a₁ - a₂) b =
      spatialInnerAngleFull hρ hs a₁ b - spatialInnerAngleFull hρ hs a₂ b := by
  rw [sub_eq_add_neg, spatialInnerAngleFull_add_left, ← neg_one_smul ℝ a₂,
    spatialInnerAngleFull_smul_left, neg_one_smul, sub_eq_add_neg]
theorem spatialInnerAngleFull_sub_right (a b₁ b₂ : BeamSpace ν d ρ s) :
    spatialInnerAngleFull hρ hs a (b₁ - b₂) =
      spatialInnerAngleFull hρ hs a b₁ - spatialInnerAngleFull hρ hs a b₂ := by
  rw [spatialInnerAngleFull_symm hρ hs a (b₁ - b₂), spatialInnerAngleFull_sub_left,
    spatialInnerAngleFull_symm hρ hs b₁ a, spatialInnerAngleFull_symm hρ hs b₂ a]

/-- Nonnegativity of the zeroth angle Fourier mode of $\int_{\mathbb{T}^d} |a|^2\,\mathrm{d}x$. -/
theorem coeff_spatialInnerAngleFull_zero_re_nonneg (a : BeamSpace ν d ρ s) :
    0 ≤ ((spatialInnerAngleFull hρ hs a a).coeff 0).re := by
  have hpi : ((2 * Real.pi) ^ d : ℂ) = (((2 * Real.pi) ^ d : ℝ) : ℂ) := by push_cast; rfl
  rw [coeff_spatialInnerAngleFull, hpi, Complex.re_ofReal_mul]
  refine mul_nonneg (pow_nonneg Real.two_pi_pos.le d) ?_
  have hre : (∑' p : (Fin ν → ℤ) × (Fin d → ℤ), a.coeff (0 - p.1, p.2) * a.coeff (p.1, -p.2)).re =
      ∑' p : (Fin ν → ℤ) × (Fin d → ℤ), (a.coeff (0 - p.1, p.2) * a.coeff (p.1, -p.2)).re :=
    Complex.reCLM.map_tsum ((spatialInnerFull_summable_and_bound hρ hs a a).1 0)
  rw [hre]; refine tsum_nonneg fun ⟨l, j⟩ ↦ ?_
  have hconj : a.coeff (0 - l, j) = star (a.coeff (l, -j)) := by
    simpa [zero_sub] using a.conj_symm l (-j)
  rw [hconj, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

/-- Fiberwise $L^2(\mathbb{T}^d)$ spatial pairing restricted to `BeamZeroMeanSpace ν d ρ s`. -/
noncomputable def spatialInnerAngle (a b : BeamZeroMeanSpace ν d ρ s) : BeamAngleSpace ν ρ s :=
  spatialInnerAngleFull hρ hs a.toBeamSpace b.toBeamSpace
lemma spatialInnerAngle_def (a b : BeamZeroMeanSpace ν d ρ s) :
    spatialInnerAngle hρ hs a b = spatialInnerAngleFull hρ hs a.toBeamSpace b.toBeamSpace := by rfl
@[simp, grind =] lemma coeff_spatialInnerAngle (a b : BeamZeroMeanSpace ν d ρ s) (k : Fin ν → ℤ) :
    (spatialInnerAngle hρ hs a b).coeff k =
      ((2 * Real.pi) ^ d : ℂ) * ∑' p : (Fin ν → ℤ) × (Fin d → ℤ),
        a.coeff (k - p.1, p.2) * b.coeff (p.1, -p.2) := by rfl
theorem norm_spatialInnerAngle_le (a b : BeamZeroMeanSpace ν d ρ s) :
    ‖spatialInnerAngle hρ hs a b‖ ≤ spatialInnerConst ν d s * ‖a‖ * ‖b‖ := by
  simpa [spatialInnerAngle] using norm_spatialInnerAngleFull_le hρ hs a.toBeamSpace b.toBeamSpace
theorem spatialInnerAngle_symm (a b : BeamZeroMeanSpace ν d ρ s) :
    spatialInnerAngle hρ hs a b = spatialInnerAngle hρ hs b a :=
  spatialInnerAngleFull_symm hρ hs a.toBeamSpace b.toBeamSpace
theorem spatialInnerAngle_add_left (a₁ a₂ b : BeamZeroMeanSpace ν d ρ s) :
    spatialInnerAngle hρ hs (a₁ + a₂) b =
      spatialInnerAngle hρ hs a₁ b + spatialInnerAngle hρ hs a₂ b := by
  simp only [spatialInnerAngle, map_add, spatialInnerAngleFull_add_left]
theorem spatialInnerAngle_add_right (a b₁ b₂ : BeamZeroMeanSpace ν d ρ s) :
    spatialInnerAngle hρ hs a (b₁ + b₂) =
      spatialInnerAngle hρ hs a b₁ + spatialInnerAngle hρ hs a b₂ := by
  simp only [spatialInnerAngle, map_add, spatialInnerAngleFull_add_right]
theorem spatialInnerAngle_smul_left (r : ℝ) (a b : BeamZeroMeanSpace ν d ρ s) :
    spatialInnerAngle hρ hs (r • a) b = r • spatialInnerAngle hρ hs a b := by
  simp only [spatialInnerAngle, map_smul, spatialInnerAngleFull_smul_left]
theorem spatialInnerAngle_smul_right (r : ℝ) (a b : BeamZeroMeanSpace ν d ρ s) :
    spatialInnerAngle hρ hs a (r • b) = r • spatialInnerAngle hρ hs a b := by
  simp only [spatialInnerAngle, map_smul, spatialInnerAngleFull_smul_right]
@[simp] theorem spatialInnerAngle_zero_left (b : BeamZeroMeanSpace ν d ρ s) :
    spatialInnerAngle hρ hs 0 b = 0 := by
  simp only [spatialInnerAngle, map_zero, spatialInnerAngleFull_zero_left]
@[simp] theorem spatialInnerAngle_zero_right (a : BeamZeroMeanSpace ν d ρ s) :
    spatialInnerAngle hρ hs a 0 = 0 := by
  simp only [spatialInnerAngle, map_zero, spatialInnerAngleFull_zero_right]
theorem spatialInnerAngle_sub_left (a₁ a₂ b : BeamZeroMeanSpace ν d ρ s) :
    spatialInnerAngle hρ hs (a₁ - a₂) b =
      spatialInnerAngle hρ hs a₁ b - spatialInnerAngle hρ hs a₂ b := by
  simp only [spatialInnerAngle, map_sub, spatialInnerAngleFull_sub_left]
theorem spatialInnerAngle_sub_right (a b₁ b₂ : BeamZeroMeanSpace ν d ρ s) :
    spatialInnerAngle hρ hs a (b₁ - b₂) =
      spatialInnerAngle hρ hs a b₁ - spatialInnerAngle hρ hs a b₂ := by
  simp only [spatialInnerAngle, map_sub, spatialInnerAngleFull_sub_right]
theorem coeff_spatialInnerAngle_zero_re_nonneg (a : BeamZeroMeanSpace ν d ρ s) :
    0 ≤ ((spatialInnerAngle hρ hs a a).coeff 0).re :=
  coeff_spatialInnerAngleFull_zero_re_nonneg hρ hs a.toBeamSpace

end SpatialInnerAPI

theorem spatialInnerAngleFull_inclusion {ν d : ℕ} {ρ ρ' s s' : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') (hρ_le : ρ' ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hs' : (ν : ℝ) / 2 < s') (hs_le : s' ≤ s)
    (a b : BeamSpace ν d ρ s) :
    inclusionAngle hρ_le hs_le (spatialInnerAngleFull hρ hs a b) =
      spatialInnerAngleFull hρ' hs' (inclusionSpace hρ_le hs_le a)
        (inclusionSpace hρ_le hs_le b) := by ext k; simp

theorem spatialInnerAngle_inclusion {ν d : ℕ} {ρ ρ' s s' : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') (hρ_le : ρ' ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hs' : (ν : ℝ) / 2 < s') (hs_le : s' ≤ s)
    (a b : BeamZeroMeanSpace ν d ρ s) :
    inclusionAngle hρ_le hs_le (spatialInnerAngle hρ hs a b) =
      spatialInnerAngle hρ' hs' (inclusionZeroMean hρ_le hs_le a)
        (inclusionZeroMean hρ_le hs_le b) := by ext k; simp

end SpatialInner

/-! ### Part 2 — Instantaneous plate energy pairing $b(\varphi)$ and linear variants -/

section EnergyPairing

private lemma norm_spatialInner_le_of_le {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    {a b : BeamZeroMeanSpace ν d ρ s} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖spatialInnerAngle hρ hs a b‖ ≤ spatialInnerConst ν d s * A * B :=
  (norm_spatialInnerAngle_le hρ hs a b).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ha (spatialInnerConst_pos d hs).le) hb (norm_nonneg b)
    (mul_nonneg (spatialInnerConst_pos d hs).le ((norm_nonneg a).trans ha)))

private lemma norm_smulAngle_le_of_le {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    {a : BeamAngleSpace ν ρ s} {w : BeamZeroMeanSpace ν d ρ s} {A W : ℝ}
    (ha : ‖a‖ ≤ A) (hw : ‖w‖ ≤ W) :
    ‖smulAngleZeroMean hρ hs a w‖ ≤ angleAlgConst ν s * A * W :=
  (norm_smulAngleZeroMean_le hρ hs a w).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ha (angleAlgConst_pos hs).le) hw (norm_nonneg w)
    (mul_nonneg (angleAlgConst_pos hs).le ((norm_nonneg a).trans ha)))

private lemma norm_omegaDeriv_incl_unit_le {ν d : ℕ} {ρ s s' : ℝ} (hs' : s + 1 ≤ s')
    {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) (u : BeamZeroMeanSpace ν d ρ s') :
    ‖omegaDerivZeroMean (ρ := ρ) (s := s) ω (inclusionZeroMean le_rfl hs' u)‖ ≤ ‖u‖ :=
  (norm_omegaDerivZeroMean_le_of_hasUnitFreqBound hω _).trans
    (norm_inclusionZeroMean_le le_rfl hs' u)

private noncomputable def mkEnergyPairOp {ν d : ℕ} {ρ s : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s) (lam : ℝ)
    (a₁ a₂ : BeamZeroMeanSpace ν d ρ s) (T₁ T₂ : E →L[ℝ] BeamZeroMeanSpace ν d ρ s) :
    E →L[ℝ] BeamAngleSpace ν ρ s :=
  LinearMap.mkContinuous
    ({ toFun := fun h ↦
        lam • spatialInnerAngle hρ hs a₁ (T₁ h) + spatialInnerAngle hρ hs a₂ (T₂ h)
       map_add' := fun _ _ ↦ by simp only [map_add, spatialInnerAngle_add_right, smul_add]; abel
       map_smul' := fun r _ ↦ by
         simp only [map_smul, spatialInnerAngle_smul_right, RingHom.id_apply, smul_add,
           smul_comm lam r] } : E →ₗ[ℝ] BeamAngleSpace ν ρ s)
    (spatialInnerConst ν d s * (|lam| * ‖a₁‖ * ‖T₁‖ + ‖a₂‖ * ‖T₂‖)) fun h ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : ‖lam • spatialInnerAngle hρ hs a₁ (T₁ h)‖ ≤
          |lam| * (spatialInnerConst ν d s * ‖a₁‖ * (‖T₁‖ * ‖h‖)) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (norm_spatialInner_le_of_le hρ hs le_rfl (T₁.le_opNorm h)) (abs_nonneg lam)
      have h2 := norm_spatialInner_le_of_le hρ hs (a := a₂) le_rfl (T₂.le_opNorm h)
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Constant $(|\lambda| + 1)(2\pi)^d C_{\mathrm{alg},\varphi}(\nu, s)$ governing the
instantaneous plate energy pairing. -/
noncomputable def energyInnerConst (ν d : ℕ) (s lam : ℝ) : ℝ :=
  (|lam| + 1) * spatialInnerConst ν d s
lemma energyInnerConst_def (ν d : ℕ) (s lam : ℝ) :
    energyInnerConst ν d s lam = (|lam| + 1) * spatialInnerConst ν d s := by rfl
theorem energyInnerConst_pos {ν : ℕ} (d : ℕ) {s : ℝ} (hs : (ν : ℝ) / 2 < s) (lam : ℝ) :
    0 < energyInnerConst ν d s lam :=
  mul_pos (by linarith [abs_nonneg lam]) (spatialInnerConst_pos d hs)

section EnergyAPI
variable {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s) (lam : ℝ)

/-- Symmetric bilinear instantaneous energy pairing
$(u, w) \mapsto \lambda \int_{\mathbb{T}^d} \Delta u \cdot \Delta w\,\mathrm{d}x +
\int_{\mathbb{T}^d} (\omega \cdot \nabla_\varphi)u \cdot (\omega \cdot \nabla_\varphi)w\,
\mathrm{d}x \in H^{\rho,s}_\varphi$. -/
noncomputable def energyInnerAngle (ω : EuclideanSpace ℝ (Fin ν))
    (u w : BeamZeroMeanSpace ν d ρ (s + 2)) : BeamAngleSpace ν ρ s :=
  lam • spatialInnerAngle hρ hs (spatialLapZeroMean u) (spatialLapZeroMean w) +
    spatialInnerAngle hρ hs
      (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u))
      (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) w))

lemma energyInnerAngle_def (ω : EuclideanSpace ℝ (Fin ν))
    (u w : BeamZeroMeanSpace ν d ρ (s + 2)) :
    energyInnerAngle hρ hs lam ω u w =
      lam • spatialInnerAngle hρ hs (spatialLapZeroMean u) (spatialLapZeroMean w) +
        spatialInnerAngle hρ hs
          (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u))
          (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) w)) := by rfl

/-- Instantaneous plate energy $b(\varphi) = \lambda \int_{\mathbb{T}^d} |\Delta u|^2\,\mathrm{d}x +
\int_{\mathbb{T}^d} |(\omega \cdot \nabla_\varphi)u|^2\,\mathrm{d}x \in H^{\rho,s}_\varphi$
(`main.tex` lines 323, 446). -/
noncomputable def energyAngle (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 2)) : BeamAngleSpace ν ρ s :=
  energyInnerAngle hρ hs lam ω u u
lemma energyAngle_def (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamZeroMeanSpace ν d ρ (s + 2)) :
    energyAngle hρ hs lam ω u = energyInnerAngle hρ hs lam ω u u := by rfl

theorem energyInnerAngle_symm (ω : EuclideanSpace ℝ (Fin ν))
    (u w : BeamZeroMeanSpace ν d ρ (s + 2)) :
    energyInnerAngle hρ hs lam ω u w = energyInnerAngle hρ hs lam ω w u := by
  simp only [energyInnerAngle]
  rw [spatialInnerAngle_symm hρ hs (spatialLapZeroMean u),
    spatialInnerAngle_symm hρ hs (omegaDerivZeroMean ω _)]
theorem energyInnerAngle_add_left (ω : EuclideanSpace ℝ (Fin ν))
    (u₁ u₂ w : BeamZeroMeanSpace ν d ρ (s + 2)) :
    energyInnerAngle hρ hs lam ω (u₁ + u₂) w =
      energyInnerAngle hρ hs lam ω u₁ w + energyInnerAngle hρ hs lam ω u₂ w := by
  simp only [energyInnerAngle, map_add, spatialInnerAngle_add_left, smul_add]; abel
theorem energyInnerAngle_add_right (ω : EuclideanSpace ℝ (Fin ν))
    (u w₁ w₂ : BeamZeroMeanSpace ν d ρ (s + 2)) :
    energyInnerAngle hρ hs lam ω u (w₁ + w₂) =
      energyInnerAngle hρ hs lam ω u w₁ + energyInnerAngle hρ hs lam ω u w₂ := by
  rw [energyInnerAngle_symm, energyInnerAngle_add_left, energyInnerAngle_symm hρ hs lam ω w₁ u,
    energyInnerAngle_symm hρ hs lam ω w₂ u]
theorem energyInnerAngle_smul_left (ω : EuclideanSpace ℝ (Fin ν)) (r : ℝ)
    (u w : BeamZeroMeanSpace ν d ρ (s + 2)) :
    energyInnerAngle hρ hs lam ω (r • u) w = r • energyInnerAngle hρ hs lam ω u w := by
  simp only [energyInnerAngle, map_smul, spatialInnerAngle_smul_left, smul_add, smul_comm lam r]
theorem energyInnerAngle_smul_right (ω : EuclideanSpace ℝ (Fin ν)) (r : ℝ)
    (u w : BeamZeroMeanSpace ν d ρ (s + 2)) :
    energyInnerAngle hρ hs lam ω u (r • w) = r • energyInnerAngle hρ hs lam ω u w := by
  rw [energyInnerAngle_symm, energyInnerAngle_smul_left, energyInnerAngle_symm]
theorem energyInnerAngle_sub_left (ω : EuclideanSpace ℝ (Fin ν))
    (u₁ u₂ w : BeamZeroMeanSpace ν d ρ (s + 2)) :
    energyInnerAngle hρ hs lam ω (u₁ - u₂) w =
      energyInnerAngle hρ hs lam ω u₁ w - energyInnerAngle hρ hs lam ω u₂ w := by
  rw [sub_eq_add_neg, energyInnerAngle_add_left, ← neg_one_smul ℝ u₂,
    energyInnerAngle_smul_left, neg_one_smul, sub_eq_add_neg]
theorem energyInnerAngle_sub_right (ω : EuclideanSpace ℝ (Fin ν))
    (u w₁ w₂ : BeamZeroMeanSpace ν d ρ (s + 2)) :
    energyInnerAngle hρ hs lam ω u (w₁ - w₂) =
      energyInnerAngle hρ hs lam ω u w₁ - energyInnerAngle hρ hs lam ω u w₂ := by
  rw [energyInnerAngle_symm, energyInnerAngle_sub_left, energyInnerAngle_symm hρ hs lam ω w₁ u,
    energyInnerAngle_symm hρ hs lam ω w₂ u]

/-- Quadratic expansion of $b(u + w)$. -/
theorem energyAngle_add (ω : EuclideanSpace ℝ (Fin ν)) (u w : BeamZeroMeanSpace ν d ρ (s + 2)) :
    energyAngle hρ hs lam ω (u + w) =
      energyAngle hρ hs lam ω u + (2 : ℝ) • energyInnerAngle hρ hs lam ω u w +
        energyAngle hρ hs lam ω w := by
  rw [energyAngle_def, energyAngle_def, energyAngle_def, energyInnerAngle_add_left,
    energyInnerAngle_add_right, energyInnerAngle_add_right,
    energyInnerAngle_symm hρ hs lam ω w u, two_smul]; abel

/-- Difference-of-squares identity $b(u) - b(w) = \mathcal{B}_E(u + w, u - w)$. -/
theorem energyAngle_sub (ω : EuclideanSpace ℝ (Fin ν)) (u w : BeamZeroMeanSpace ν d ρ (s + 2)) :
    energyAngle hρ hs lam ω u - energyAngle hρ hs lam ω w =
      energyInnerAngle hρ hs lam ω (u + w) (u - w) := by
  rw [energyAngle_def, energyAngle_def, energyInnerAngle_add_left, energyInnerAngle_sub_right,
    energyInnerAngle_sub_right, energyInnerAngle_symm hρ hs lam ω w u]; abel

/-- Bilinear norm bound for `energyInnerAngle` under `HasUnitFreqBound ω`. -/
theorem norm_energyInnerAngle_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u w : BeamZeroMeanSpace ν d ρ (s + 2)) :
    ‖energyInnerAngle hρ hs lam ω u w‖ ≤ energyInnerConst ν d s lam * ‖u‖ * ‖w‖ := by
  have h1 : ‖lam • spatialInnerAngle hρ hs (spatialLapZeroMean u) (spatialLapZeroMean w)‖ ≤
      |lam| * (spatialInnerConst ν d s * ‖u‖ * ‖w‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_spatialInner_le_of_le hρ hs (norm_spatialLapZeroMean_le u)
        (norm_spatialLapZeroMean_le w)) (abs_nonneg lam)
  have h2 := norm_spatialInner_le_of_le hρ hs
    (norm_omegaDeriv_incl_unit_le (by linarith) hω u)
    (norm_omegaDeriv_incl_unit_le (by linarith) hω w)
  rw [energyInnerConst_def]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma norm_energyInnerAngle_le_of_le {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω)
    {u w : BeamZeroMeanSpace ν d ρ (s + 2)} {U W : ℝ} (hu : ‖u‖ ≤ U) (hw : ‖w‖ ≤ W) :
    ‖energyInnerAngle hρ hs lam ω u w‖ ≤ energyInnerConst ν d s lam * U * W :=
  (norm_energyInnerAngle_le hρ hs lam hω u w).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hu (energyInnerConst_pos d hs lam).le) hw (norm_nonneg w)
    (mul_nonneg (energyInnerConst_pos d hs lam).le ((norm_nonneg u).trans hu)))

/-- Lemma 3.2 (`\label{upper:b}`, line 447) in sharp $H^{\rho, s+2}_0$ regularity:
$\|b(u)\|_{\varphi,\rho,s} \le C_E \|u\|^2_{\rho,s+2}$. -/
theorem norm_energyAngle_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ (s + 2)) :
    ‖energyAngle hρ hs lam ω u‖ ≤ energyInnerConst ν d s lam * ‖u‖ ^ 2 := by
  rw [energyAngle_def, sq, ← mul_assoc]; exact norm_energyInnerAngle_le hρ hs lam hω u u

/-- Lemma 3.2 (`\label{upper:b}`, line 447) on $H^{\rho, s+4}_0$:
$\|b(u)\|_{\varphi,\rho,s} \le C_E \|u\|^2_{\rho,s+4}$. -/
theorem norm_energyAngle_of_add_four_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    ‖energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)‖ ≤
      energyInnerConst ν d s lam * ‖u‖ ^ 2 :=
  (norm_energyAngle_le hρ hs lam hω _).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_inclusionZeroMean_le le_rfl (by linarith) u) 2)
      (energyInnerConst_pos d hs lam).le)

/-- Anisotropic energy pairing $h \mapsto \lambda \int_{\mathbb{T}^d} \Delta u \cdot \Delta h\,
\mathrm{d}x + \int_{\mathbb{T}^d} (\omega \cdot \nabla_\varphi) u \cdot
(\omega \cdot \nabla_\varphi) h\,\mathrm{d}x$ on `BeamAnisoSpace ν d ω ρ s`. -/
noncomputable def energyInnerAngleAniso (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 2)) :
    BeamAnisoSpace ν d ω ρ s →L[ℝ] BeamAngleSpace ν ρ s :=
  mkEnergyPairOp hρ hs lam (spatialLapZeroMean u)
    (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u)) anisoLap anisoOmegaDeriv

@[simp] lemma energyInnerAngleAniso_apply (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 2)) (h : BeamAnisoSpace ν d ω ρ s) :
    energyInnerAngleAniso hρ hs lam ω u h =
      lam • spatialInnerAngle hρ hs (spatialLapZeroMean u) (anisoLap h) +
        spatialInnerAngle hρ hs
          (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u))
          (anisoOmegaDeriv h) := by rfl

theorem energyInnerAngleAniso_zeroMeanToAniso {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) (u w : BeamZeroMeanSpace ν d ρ (s + 2)) :
    energyInnerAngleAniso hρ hs lam ω u (zeroMeanToAniso hω w) =
      energyInnerAngle hρ hs lam ω u w := by
  rw [energyInnerAngleAniso_apply, energyInnerAngle_def]
  have hlap : anisoLap (zeroMeanToAniso hω w) = spatialLapZeroMean w := by ext p; simp
  have hom : anisoOmegaDeriv (zeroMeanToAniso hω w) =
      omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) w) := by ext p; simp
  rw [hlap, hom]

theorem norm_energyInnerAngleAniso_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ (s + 2)) (h : BeamAnisoSpace ν d ω ρ s) :
    ‖energyInnerAngleAniso hρ hs lam ω u h‖ ≤ energyInnerConst ν d s lam * ‖u‖ * ‖h‖ := by
  rw [energyInnerAngleAniso_apply, energyInnerConst_def]
  have h1 : ‖lam • spatialInnerAngle hρ hs (spatialLapZeroMean u) (anisoLap h)‖ ≤
      |lam| * (spatialInnerConst ν d s * ‖u‖ * ‖h‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_spatialInner_le_of_le hρ hs (norm_spatialLapZeroMean_le u) (norm_anisoLap_le h))
      (abs_nonneg lam)
  have h2 := norm_spatialInner_le_of_le hρ hs
    (norm_omegaDeriv_incl_unit_le (by linarith) hω u) (norm_anisoOmegaDeriv_le h)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- $H^{\rho, s+1}_0$ energy pairing obtained by integrating the $\Delta$ term by parts:
$h \mapsto \lambda \int_{\mathbb{T}^d} (\Delta^2 u) h\,\mathrm{d}x +
\int_{\mathbb{T}^d} (\omega \cdot \nabla_\varphi) u \cdot (\omega \cdot \nabla_\varphi) h\,
\mathrm{d}x$ for $u \in H^{\rho, s+4}_0$ and $h \in H^{\rho, s+1}_0$. -/
noncomputable def energyInnerAngleOne (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    BeamZeroMeanSpace ν d ρ (s + 1) →L[ℝ] BeamAngleSpace ν ρ s :=
  mkEnergyPairOp hρ hs lam (spatialBiharmZeroMean u)
    (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u))
    (inclusionZeroMean le_rfl (by linarith)) (omegaDerivZeroMean ω)

@[simp] lemma energyInnerAngleOne_apply (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) (h : BeamZeroMeanSpace ν d ρ (s + 1)) :
    energyInnerAngleOne hρ hs lam ω u h =
      lam • spatialInnerAngle hρ hs (spatialBiharmZeroMean u)
          (inclusionZeroMean le_rfl (by linarith) h) +
        spatialInnerAngle hρ hs
          (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u))
          (omegaDerivZeroMean ω h) := by rfl

/-- Integration by parts in Fourier modes: `energyInnerAngleOne` agrees with `energyInnerAngle`
on $H^{\rho, s+2}_0$. -/
theorem energyInnerAngleOne_eq_energyInnerAngle (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) (h : BeamZeroMeanSpace ν d ρ (s + 2)) :
    energyInnerAngleOne hρ hs lam ω u (inclusionZeroMean le_rfl (by linarith) h) =
      energyInnerAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u) h := by
  rw [energyInnerAngleOne_apply, energyInnerAngle_def]
  have h1 : spatialInnerAngle hρ hs (spatialBiharmZeroMean u)
        (inclusionZeroMean le_rfl (by linarith)
          (inclusionZeroMean (ρ' := ρ) (s' := s + 1) le_rfl (by linarith) h)) =
      spatialInnerAngle hρ hs (spatialLapZeroMean (inclusionZeroMean le_rfl (by linarith) u))
        (spatialLapZeroMean h) := by
    ext k
    simp only [coeff_spatialInnerAngle, coeff_spatialBiharmZeroMean, coeff_spatialLapZeroMean,
      coeff_inclusionZeroMean, spatialFreqSq_neg]
    congr 1; refine tsum_congr fun p ↦ ?_; push_cast; ring
  have h2 : omegaDerivZeroMean (ρ := ρ) (s := s) ω (inclusionZeroMean le_rfl (by linarith) u) =
      omegaDerivZeroMean (ρ := ρ) (s := s) ω
        (inclusionZeroMean le_rfl (by linarith)
          (inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) u)) := by ext p; simp
  exact congrArg₂ (· + ·) (congrArg (lam • ·) h1) (congrArg (spatialInnerAngle hρ hs · _) h2)

theorem norm_energyInnerAngleOne_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) (h : BeamZeroMeanSpace ν d ρ (s + 1)) :
    ‖energyInnerAngleOne hρ hs lam ω u h‖ ≤ energyInnerConst ν d s lam * ‖u‖ * ‖h‖ := by
  rw [energyInnerAngleOne_apply, energyInnerConst_def]
  have h1 : ‖lam • spatialInnerAngle hρ hs (spatialBiharmZeroMean u)
        (inclusionZeroMean le_rfl (by linarith) h)‖ ≤
      |lam| * (spatialInnerConst ν d s * ‖u‖ * ‖h‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_spatialInner_le_of_le hρ hs (norm_spatialBiharmZeroMean_le u)
        (norm_inclusionZeroMean_le le_rfl (by linarith) h)) (abs_nonneg lam)
  have h2 := norm_spatialInner_le_of_le hρ hs
    (norm_omegaDeriv_incl_unit_le (by linarith) hω u)
    (norm_omegaDerivZeroMean_le_of_hasUnitFreqBound hω h)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end EnergyAPI

/-- Nonnegativity of the angle average $\widehat{b}_0 \ge 0$ when $\lambda \ge 0$. -/
theorem coeff_energyAngle_zero_re_nonneg {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    {lam : ℝ} (hlam : 0 ≤ lam) (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 2)) :
    0 ≤ ((energyAngle hρ hs lam ω u).coeff 0).re := by
  rw [energyAngle_def, energyInnerAngle_def, BeamAngleSpace.coeff_add, BeamAngleSpace.coeff_smul,
    Complex.add_re, Complex.re_ofReal_mul]
  exact add_nonneg (mul_nonneg hlam (coeff_spatialInnerAngle_zero_re_nonneg hρ hs _))
    (coeff_spatialInnerAngle_zero_re_nonneg hρ hs _)

end EnergyPairing

/-! ### Part 3 — Nonlinearity $F$, remainder $\mathcal{R}$, Fréchet derivative $\mathrm{D}F$, and
Lemma 3.2 / Lemma A.1 estimates -/

section Nonlinearity

/-- Unified constant $3 C_{\mathrm{alg},\varphi}(\nu, s) C_E(\nu, d, s, \lambda)$ for
Lemma A.1. -/
noncomputable def beamNonlinConst (ν d : ℕ) (s lam : ℝ) : ℝ :=
  3 * angleAlgConst ν s * energyInnerConst ν d s lam
lemma beamNonlinConst_def (ν d : ℕ) (s lam : ℝ) :
    beamNonlinConst ν d s lam = 3 * angleAlgConst ν s * energyInnerConst ν d s lam := by rfl
theorem beamNonlinConst_pos {ν : ℕ} (d : ℕ) {s : ℝ} (hs : (ν : ℝ) / 2 < s) (lam : ℝ) :
    0 < beamNonlinConst ν d s lam :=
  mul_pos (mul_pos (by norm_num) (angleAlgConst_pos hs)) (energyInnerConst_pos d hs lam)

private noncomputable def mkTwoSmulOp {ν d : ℕ} {ρ s : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (L : E →L[ℝ] BeamAngleSpace ν ρ s) (w : BeamZeroMeanSpace ν d ρ s) :
    E →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  LinearMap.mkContinuous
    ({ toFun := fun h ↦ (2 : ℝ) • smulAngleZeroMean hρ hs (L h) w
       map_add' := fun _ _ ↦ by rw [map_add, smulAngleZeroMean_add_left, smul_add]
       map_smul' := fun _ _ ↦ by
         rw [map_smul, smulAngleZeroMean_smul_left, RingHom.id_apply, smul_comm] } :
      E →ₗ[ℝ] BeamZeroMeanSpace ν d ρ s)
    (2 * angleAlgConst ν s * ‖L‖ * ‖w‖) fun h ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      have h1 := norm_smulAngle_le_of_le hρ hs (L.le_opNorm h) (w := w) le_rfl
      linarith

private noncomputable def mkSmulRightOp {ν d : ℕ} {ρ s : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (a : BeamAngleSpace ν ρ s) (T : E →L[ℝ] BeamZeroMeanSpace ν d ρ s) :
    E →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  LinearMap.mkContinuous
    ({ toFun := fun h ↦ smulAngleZeroMean hρ hs a (T h)
       map_add' := fun _ _ ↦ by rw [map_add, smulAngleZeroMean_add_right]
       map_smul' := fun _ _ ↦ by rw [map_smul, RingHom.id_apply, smulAngleZeroMean_smul_right] } :
      E →ₗ[ℝ] BeamZeroMeanSpace ν d ρ s)
    (angleAlgConst ν s * ‖a‖ * ‖T‖) fun h ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_smulAngle_le_of_le hρ hs (a := a) le_rfl (T.le_opNorm h)).trans_eq (by ring)

section NonlinearityAPI
variable {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s) (lam : ℝ)

private lemma smulAngleZeroMean_sub_left' (a₁ a₂ : BeamAngleSpace ν ρ s)
    (w : BeamZeroMeanSpace ν d ρ s) :
    smulAngleZeroMean hρ hs (a₁ - a₂) w =
      smulAngleZeroMean hρ hs a₁ w - smulAngleZeroMean hρ hs a₂ w := by
  rw [sub_eq_add_neg, smulAngleZeroMean_add_left, ← neg_one_smul ℝ a₂,
    smulAngleZeroMean_smul_left, neg_one_smul, sub_eq_add_neg]

private lemma smulAngleZeroMean_sub_right' (a : BeamAngleSpace ν ρ s)
    (w₁ w₂ : BeamZeroMeanSpace ν d ρ s) :
    smulAngleZeroMean hρ hs a (w₁ - w₂) =
      smulAngleZeroMean hρ hs a w₁ - smulAngleZeroMean hρ hs a w₂ := by
  rw [sub_eq_add_neg, smulAngleZeroMean_add_right, ← neg_one_smul ℝ w₂,
    smulAngleZeroMean_smul_right, neg_one_smul, sub_eq_add_neg]

private lemma norm_energyAngle_sub_incl_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u₁ u₂ : BeamZeroMeanSpace ν d ρ (s + 4)) :
    ‖energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u₁) -
        energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u₂)‖ ≤
      energyInnerConst ν d s lam * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ := by
  rw [energyAngle_sub]
  have hadd : ‖inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) u₁ +
      inclusionZeroMean le_rfl (by linarith) u₂‖ ≤ ‖u₁‖ + ‖u₂‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_inclusionZeroMean_le le_rfl (by linarith) u₁)
      (norm_inclusionZeroMean_le le_rfl (by linarith) u₂))
  have hsub : ‖inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) u₁ -
      inclusionZeroMean le_rfl (by linarith) u₂‖ ≤ ‖u₁ - u₂‖ := by
    rw [← map_sub]; exact norm_inclusionZeroMean_le le_rfl (by linarith) (u₁ - u₂)
  exact norm_energyInnerAngle_le_of_le hρ hs lam hω hadd hsub

private lemma norm_omegaDeriv_sub_incl_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u₁ u₂ : BeamZeroMeanSpace ν d ρ (s + 4)) :
    ‖omegaDerivZeroMean (ρ := ρ) (s := s) ω (inclusionZeroMean le_rfl (by linarith) u₁) -
        omegaDerivZeroMean (ρ := ρ) (s := s) ω (inclusionZeroMean le_rfl (by linarith) u₂)‖ ≤
      ‖u₁ - u₂‖ := by
  rw [← map_sub, ← map_sub]; exact norm_omegaDeriv_incl_unit_le (by linarith) hω (u₁ - u₂)

/-- Nonlocal plate nonlinearity $F(u) = (\omega \cdot \nabla_\varphi) u \bigl(\lambda
\int_{\mathbb{T}^d} |\Delta u|^2\,\mathrm{d}x + \int_{\mathbb{T}^d} |(\omega \cdot \nabla_\varphi)
u|^2\,\mathrm{d}x\bigr) \in H^{\rho,s}_0$ (`main.tex` line 276). -/
noncomputable def beamNonlin (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    BeamZeroMeanSpace ν d ρ s :=
  smulAngleZeroMean hρ hs
    (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u))
    (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u))

lemma beamNonlin_def (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    beamNonlin hρ hs lam ω u =
      smulAngleZeroMean hρ hs
        (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u))
        (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u)) := by rfl

/-- Anisotropic remainder operator $\mathcal{R}(u) : \mathrm{BeamAnisoSpace} \to H^{\rho,s}_0$. -/
noncomputable def beamRemainderOpAniso (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    BeamAnisoSpace ν d ω ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  mkTwoSmulOp hρ hs
    (energyInnerAngleAniso hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u))
    (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u))

@[simp] lemma beamRemainderOpAniso_apply (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) (h : BeamAnisoSpace ν d ω ρ s) :
    beamRemainderOpAniso hρ hs lam ω u h =
      (2 : ℝ) • smulAngleZeroMean hρ hs
        (energyInnerAngleAniso hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u) h)
        (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u)) := by rfl

theorem norm_beamRemainderOpAniso_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) (h : BeamAnisoSpace ν d ω ρ s) :
    ‖beamRemainderOpAniso hρ hs lam ω u h‖ ≤
      2 * angleAlgConst ν s * energyInnerConst ν d s lam * ‖u‖ ^ 2 * ‖h‖ := by
  rw [beamRemainderOpAniso_apply, norm_smul, Real.norm_of_nonneg zero_le_two]
  have h2 := (norm_energyInnerAngleAniso_le hρ hs lam hω
    (inclusionZeroMean le_rfl (by linarith) u) h).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (norm_inclusionZeroMean_le le_rfl (by linarith) u)
        (energyInnerConst_pos d hs lam).le) (norm_nonneg h))
  have h1 := norm_smulAngle_le_of_le hρ hs h2 (norm_omegaDeriv_incl_unit_le (by linarith) hω u)
  linarith

/-- Remainder operator $\mathcal{R}(u) : H^{\rho, s+1}_0 \to H^{\rho, s}_0$, giving the sharp
$H^{\rho, s+1}_0 \to H^{\rho, s}_0$ repair of Lemma 3.2 (`\eqref{upper:R}`, line 449). -/
noncomputable def beamRemainderOp (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    BeamZeroMeanSpace ν d ρ (s + 1) →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  mkTwoSmulOp hρ hs (energyInnerAngleOne hρ hs lam ω u)
    (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u))

@[simp] lemma beamRemainderOp_apply (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) (h : BeamZeroMeanSpace ν d ρ (s + 1)) :
    beamRemainderOp hρ hs lam ω u h =
      (2 : ℝ) • smulAngleZeroMean hρ hs
        (energyInnerAngleOne hρ hs lam ω u h)
        (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u)) := by rfl

theorem beamRemainderOp_eq_aniso {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) (h : BeamZeroMeanSpace ν d ρ (s + 2)) :
    beamRemainderOp hρ hs lam ω u (inclusionZeroMean le_rfl (by linarith) h) =
      beamRemainderOpAniso hρ hs lam ω u (zeroMeanToAniso hω h) := by
  rw [beamRemainderOp_apply, beamRemainderOpAniso_apply, energyInnerAngleOne_eq_energyInnerAngle,
    energyInnerAngleAniso_zeroMeanToAniso]

/-- Sharp Lemma 3.2 (`\eqref{upper:R}`) estimate on $H^{\rho, s+1}_0 \to H^{\rho, s}_0$. -/
theorem norm_beamRemainderOp_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) (h : BeamZeroMeanSpace ν d ρ (s + 1)) :
    ‖beamRemainderOp hρ hs lam ω u h‖ ≤
      2 * angleAlgConst ν s * energyInnerConst ν d s lam * ‖u‖ ^ 2 * ‖h‖ := by
  rw [beamRemainderOp_apply, norm_smul, Real.norm_of_nonneg zero_le_two]
  have h1 := norm_smulAngle_le_of_le hρ hs (norm_energyInnerAngleOne_le hρ hs lam hω u h)
    (norm_omegaDeriv_incl_unit_le (by linarith) hω u)
  linarith

/-- Anisotropic Fréchet derivative $\mathrm{D}F(u)[h] = \mathcal{R}(u) h +
b(u) (\omega \cdot \nabla_\varphi) h$ on `BeamAnisoSpace ν d ω ρ s`. -/
noncomputable def beamNonlinDerivAniso (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    BeamAnisoSpace ν d ω ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  beamRemainderOpAniso hρ hs lam ω u +
    mkSmulRightOp hρ hs (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u))
      anisoOmegaDeriv

@[simp] lemma beamNonlinDerivAniso_apply (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) (h : BeamAnisoSpace ν d ω ρ s) :
    beamNonlinDerivAniso hρ hs lam ω u h =
      beamRemainderOpAniso hρ hs lam ω u h +
        smulAngleZeroMean hρ hs
          (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u))
          (anisoOmegaDeriv h) := by rfl

theorem norm_beamNonlinDerivAniso_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) (h : BeamAnisoSpace ν d ω ρ s) :
    ‖beamNonlinDerivAniso hρ hs lam ω u h‖ ≤ beamNonlinConst ν d s lam * ‖u‖ ^ 2 * ‖h‖ := by
  rw [beamNonlinDerivAniso_apply, beamNonlinConst_def]
  have h1 := norm_beamRemainderOpAniso_le hρ hs lam hω u h
  have h2 := norm_smulAngle_le_of_le hρ hs (norm_energyAngle_of_add_four_le hρ hs lam hω u)
    (norm_anisoOmegaDeriv_le h)
  exact (norm_add_le _ _).trans (by linarith)

/-- Fréchet derivative $\mathrm{D}F(u) : H^{\rho, s+4}_0 \to H^{\rho, s}_0$
(Lemma A.1, `main.tex` lines 1009–1010). -/
noncomputable def beamNonlinDeriv (ω : EuclideanSpace ℝ (Fin ν))
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    BeamZeroMeanSpace ν d ρ (s + 4) →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  (beamRemainderOp hρ hs lam ω u).comp (inclusionZeroMean le_rfl (by linarith)) +
    mkSmulRightOp hρ hs (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u))
      ((omegaDerivZeroMean ω).comp (inclusionZeroMean le_rfl (by linarith)))

lemma beamNonlinDeriv_apply (ω : EuclideanSpace ℝ (Fin ν))
    (u h : BeamZeroMeanSpace ν d ρ (s + 4)) :
    beamNonlinDeriv hρ hs lam ω u h =
      beamRemainderOp hρ hs lam ω u (inclusionZeroMean le_rfl (by linarith) h) +
        smulAngleZeroMean hρ hs
          (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u))
          (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) h)) := by rfl

private lemma beamNonlinDeriv_apply_energyInner (ω : EuclideanSpace ℝ (Fin ν))
    (u h : BeamZeroMeanSpace ν d ρ (s + 4)) :
    beamNonlinDeriv hρ hs lam ω u h =
      (2 : ℝ) • smulAngleZeroMean hρ hs
        (energyInnerAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)
          (inclusionZeroMean le_rfl (by linarith) h))
        (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u)) +
      smulAngleZeroMean hρ hs
        (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u))
        (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) h)) := by
  rw [beamNonlinDeriv_apply, beamRemainderOp_apply]
  have hincl : inclusionZeroMean (ρ' := ρ) (s' := s + 1) le_rfl (by linarith) h =
      inclusionZeroMean le_rfl (by linarith)
        (inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) h) := by ext p; simp
  rw [hincl, energyInnerAngleOne_eq_energyInnerAngle]

theorem beamNonlinDeriv_eq_aniso {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u h : BeamZeroMeanSpace ν d ρ (s + 4)) :
    beamNonlinDeriv hρ hs lam ω u h =
      beamNonlinDerivAniso hρ hs lam ω u
        (zeroMeanToAniso hω (inclusionZeroMean le_rfl (by linarith) h)) := by
  rw [beamNonlinDeriv_apply, beamNonlinDerivAniso_apply]
  have hrem : beamRemainderOp hρ hs lam ω u (inclusionZeroMean le_rfl (by linarith) h) =
      beamRemainderOpAniso hρ hs lam ω u
        (zeroMeanToAniso hω (inclusionZeroMean le_rfl (by linarith) h)) := by
    have hincl : inclusionZeroMean (ρ' := ρ) (s' := s + 1) le_rfl (by linarith) h =
        inclusionZeroMean le_rfl (by linarith)
          (inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) h) := by ext p; simp
    rw [hincl, beamRemainderOp_eq_aniso]
  have hom : omegaDerivZeroMean (ρ := ρ) (s := s) ω (inclusionZeroMean le_rfl (by linarith) h) =
      anisoOmegaDeriv (zeroMeanToAniso hω (inclusionZeroMean le_rfl (by linarith) h)) := by
    ext p; simp
  rw [hrem, hom]

/-- Lemma A.1 (`\label{le:composition}`, eq. `\eqref{E:nonlinearity1}`, line 1015):
$\|F(u)\|_{\rho,s} \le C(s) \|u\|^3_{\rho,s+4}$. -/
theorem norm_beamNonlin_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    ‖beamNonlin hρ hs lam ω u‖ ≤ beamNonlinConst ν d s lam * ‖u‖ ^ 3 := by
  rw [beamNonlin_def, beamNonlinConst_def]
  have h1 := norm_smulAngle_le_of_le hρ hs (norm_energyAngle_of_add_four_le hρ hs lam hω u)
    (norm_omegaDeriv_incl_unit_le (by linarith) hω u)
  have hnn : 0 ≤ angleAlgConst ν s * energyInnerConst ν d s lam * ‖u‖ ^ 3 :=
    mul_nonneg (mul_nonneg (angleAlgConst_pos hs).le (energyInnerConst_pos d hs lam).le)
      (pow_nonneg (norm_nonneg u) 3)
  linarith

/-- Lemma A.1 (`\label{le:composition}`, eq. `\eqref{E:nonlinearity2}`, line 1016):
$\|\mathrm{D}F(u)[h]\|_{\rho,s} \le C(s) \|u\|^2_{\rho,s+4} \|h\|_{\rho,s+4}$. -/
theorem norm_beamNonlinDeriv_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u h : BeamZeroMeanSpace ν d ρ (s + 4)) :
    ‖beamNonlinDeriv hρ hs lam ω u h‖ ≤ beamNonlinConst ν d s lam * ‖u‖ ^ 2 * ‖h‖ := by
  rw [beamNonlinDeriv_apply, beamNonlinConst_def]
  have hpos_c : 0 ≤ 2 * angleAlgConst ν s * energyInnerConst ν d s lam * ‖u‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (angleAlgConst_pos hs).le)
      (energyInnerConst_pos d hs lam).le) (sq_nonneg _)
  have h1 := (norm_beamRemainderOp_le hρ hs lam hω u _).trans
    (mul_le_mul_of_nonneg_left (norm_inclusionZeroMean_le le_rfl (by linarith) h) hpos_c)
  have h2 := norm_smulAngle_le_of_le hρ hs (norm_energyAngle_of_add_four_le hρ hs lam hω u)
    (norm_omegaDeriv_incl_unit_le (by linarith) hω h)
  exact (norm_add_le _ _).trans (by linarith)

/-- Exact algebraic Taylor remainder identity for $F(u + h) - F(u) - \mathrm{D}F(u)[h]$
(`main.tex` lines 1151–1156). -/
theorem beamNonlin_taylor_eq (ω : EuclideanSpace ℝ (Fin ν))
    (u h : BeamZeroMeanSpace ν d ρ (s + 4)) :
    beamNonlin hρ hs lam ω (u + h) - beamNonlin hρ hs lam ω u -
        beamNonlinDeriv hρ hs lam ω u h =
      smulAngleZeroMean hρ hs
        (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) h))
        (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) u)) +
      (2 : ℝ) • smulAngleZeroMean hρ hs
        (energyInnerAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)
          (inclusionZeroMean le_rfl (by linarith) h))
        (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) h)) +
      smulAngleZeroMean hρ hs
        (energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) h))
        (omegaDerivZeroMean ω (inclusionZeroMean le_rfl (by linarith) h)) := by
  rw [beamNonlin_def, beamNonlin_def, beamNonlinDeriv_apply_energyInner]
  have hb : energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) (u + h)) =
      energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u) +
        (2 : ℝ) • energyInnerAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)
          (inclusionZeroMean le_rfl (by linarith) h) +
        energyAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) h) := by
    rw [map_add, energyAngle_add]
  have hd : omegaDerivZeroMean (ρ := ρ) (s := s) ω
      (inclusionZeroMean le_rfl (by linarith) (u + h)) =
      omegaDerivZeroMean (ρ := ρ) (s := s) ω (inclusionZeroMean le_rfl (by linarith) u) +
        omegaDerivZeroMean (ρ := ρ) (s := s) ω (inclusionZeroMean le_rfl (by linarith) h) := by
    rw [map_add, map_add]
  rw [hb, hd, two_smul ℝ, smulAngleZeroMean_add_left, smulAngleZeroMean_add_left,
    smulAngleZeroMean_add_left, smulAngleZeroMean_add_right, smulAngleZeroMean_add_right,
    smulAngleZeroMean_add_right]
  module

/-- Lemma A.1 (`\label{le:composition}`, eq. `\eqref{E:nonlinearity3}`, line 1017):
$\|F(u + h) - F(u) - \mathrm{D}F(u)[h]\|_{\rho,s} \le
C(s) (\|u\|_{\rho,s+4} \|h\|^2_{\rho,s+4} + \|h\|^3_{\rho,s+4})$. -/
theorem norm_beamNonlin_taylor_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u h : BeamZeroMeanSpace ν d ρ (s + 4)) :
    ‖beamNonlin hρ hs lam ω (u + h) - beamNonlin hρ hs lam ω u -
        beamNonlinDeriv hρ hs lam ω u h‖ ≤
      beamNonlinConst ν d s lam * (‖u‖ * ‖h‖ ^ 2 + ‖h‖ ^ 3) := by
  rw [beamNonlin_taylor_eq, beamNonlinConst_def]
  have hbi := norm_energyInnerAngle_le_of_le hρ hs lam hω
    (norm_inclusionZeroMean_le (s' := s + 2) le_rfl (by linarith) u)
    (norm_inclusionZeroMean_le (s' := s + 2) le_rfl (by linarith) h)
  have ht1 := norm_smulAngle_le_of_le hρ hs (norm_energyAngle_of_add_four_le hρ hs lam hω h)
    (norm_omegaDeriv_incl_unit_le (by linarith) hω u)
  have ht2 : ‖(2 : ℝ) • smulAngleZeroMean hρ hs
        (energyInnerAngle hρ hs lam ω (inclusionZeroMean le_rfl (by linarith) u)
          (inclusionZeroMean le_rfl (by linarith) h))
        (omegaDerivZeroMean (ρ := ρ) (s := s) ω (inclusionZeroMean le_rfl (by linarith) h))‖ ≤
      2 * (angleAlgConst ν s * (energyInnerConst ν d s lam * ‖u‖ * ‖h‖) * ‖h‖) := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left
      (norm_smulAngle_le_of_le hρ hs hbi (norm_omegaDeriv_incl_unit_le (by linarith) hω h))
      zero_le_two
  have ht3 := norm_smulAngle_le_of_le hρ hs (norm_energyAngle_of_add_four_le hρ hs lam hω h)
    (norm_omegaDeriv_incl_unit_le (by linarith) hω h)
  have hnn3 : 0 ≤ angleAlgConst ν s * energyInnerConst ν d s lam * ‖h‖ ^ 3 :=
    mul_nonneg (mul_nonneg (angleAlgConst_pos hs).le (energyInnerConst_pos d hs lam).le)
      (pow_nonneg (norm_nonneg h) 3)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

/-- Fréchet differentiability of $F : H^{\rho, s+4}_0 \to H^{\rho, s}_0$
(Lemma A.1, `main.tex` lines 1007–1011). -/
theorem hasFDerivAt_beamNonlin {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    HasFDerivAt (beamNonlin hρ hs lam ω) (beamNonlinDeriv hρ hs lam ω u) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  let K : ℝ := beamNonlinConst ν d s lam
  have hK : 0 < K := beamNonlinConst_pos d hs lam
  have hu1_pos : 0 < ‖u‖ + 1 := by linarith [norm_nonneg u]
  refine Metric.eventually_nhds_iff.mpr
    ⟨min 1 (c / (K * (‖u‖ + 1))), lt_min zero_lt_one (div_pos hc (mul_pos hK hu1_pos)),
      fun {h} hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := hh.le.trans (min_le_left _ _)
  have hhr : ‖h‖ ≤ c / (K * (‖u‖ + 1)) := hh.le.trans (min_le_right _ _)
  have h1 : ‖u‖ * ‖h‖ ^ 2 + ‖h‖ ^ 3 ≤ (‖u‖ + 1) * ‖h‖ * ‖h‖ := by
    nlinarith [norm_nonneg u, norm_nonneg h]
  calc ‖beamNonlin hρ hs lam ω (u + h) - beamNonlin hρ hs lam ω u -
          beamNonlinDeriv hρ hs lam ω u h‖
      ≤ K * (‖u‖ * ‖h‖ ^ 2 + ‖h‖ ^ 3) := norm_beamNonlin_taylor_le hρ hs lam hω u h
    _ ≤ K * (‖u‖ + 1) * ‖h‖ * ‖h‖ := (mul_le_mul_of_nonneg_left h1 hK.le).trans_eq (by ring)
    _ ≤ K * (‖u‖ + 1) * (c / (K * (‖u‖ + 1))) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhr (mul_pos hK hu1_pos).le)
          (norm_nonneg h)
    _ = c * ‖h‖ := by rw [mul_div_cancel₀ c (mul_pos hK hu1_pos).ne']

private noncomputable def smulAngleZeroMeanBilin :
    BeamAngleSpace ν ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
  LinearMap.mkContinuous₂
    { toFun := fun a ↦
        { toFun := fun w ↦ smulAngleZeroMean hρ hs a w
          map_add' := smulAngleZeroMean_add_right hρ hs a
          map_smul' := fun r w ↦ by simpa using smulAngleZeroMean_smul_right hρ hs r a w }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun w ↦ smulAngleZeroMean_add_left hρ hs a₁ a₂ w
      map_smul' := fun r a ↦ LinearMap.ext fun w ↦ by
        simpa using smulAngleZeroMean_smul_left hρ hs r a w }
    (angleAlgConst ν s) (norm_smulAngleZeroMean_le hρ hs)

private noncomputable def energyInnerAngleBilin {ω : EuclideanSpace ℝ (Fin ν)}
    (hω : HasUnitFreqBound ω) :
    BeamZeroMeanSpace ν d ρ (s + 2) →L[ℝ]
      BeamZeroMeanSpace ν d ρ (s + 2) →L[ℝ] BeamAngleSpace ν ρ s :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun w ↦ energyInnerAngle hρ hs lam ω u w
          map_add' := energyInnerAngle_add_right hρ hs lam ω u
          map_smul' := fun r w ↦ by
            simpa using energyInnerAngle_smul_right hρ hs lam ω r u w }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun w ↦
        energyInnerAngle_add_left hρ hs lam ω u₁ u₂ w
      map_smul' := fun r u ↦ LinearMap.ext fun w ↦ by
        simpa using energyInnerAngle_smul_left hρ hs lam ω r u w }
    (energyInnerConst ν d s lam) (norm_energyInnerAngle_le hρ hs lam hω)

/-- Real-analyticity of $F : H^{\rho, s+4}_0 \to H^{\rho, s}_0$
(Lemma A.1, `main.tex` line 1007). -/
theorem analyticOnNhd_beamNonlin {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω) :
    AnalyticOnNhd ℝ (beamNonlin (d := d) hρ hs lam ω) Set.univ := by
  let incl₂ : BeamZeroMeanSpace ν d ρ (s + 4) →L[ℝ] BeamZeroMeanSpace ν d ρ (s + 2) :=
    inclusionZeroMean le_rfl (by linarith)
  let dω : BeamZeroMeanSpace ν d ρ (s + 4) →L[ℝ] BeamZeroMeanSpace ν d ρ s :=
    (omegaDerivZeroMean ω).comp (inclusionZeroMean le_rfl (by linarith))
  have hE : AnalyticOnNhd ℝ
      (fun u : BeamZeroMeanSpace ν d ρ (s + 4) ↦
        energyInnerAngleBilin hρ hs lam hω (incl₂ u) (incl₂ u)) Set.univ :=
    ((energyInnerAngleBilin hρ hs lam hω).analyticOnNhd_bilinear Set.univ).comp₂
      (incl₂.analyticOnNhd Set.univ) (incl₂.analyticOnNhd Set.univ) fun _ _ ↦ Set.mem_univ _
  have hF : AnalyticOnNhd ℝ
      (fun u : BeamZeroMeanSpace ν d ρ (s + 4) ↦
        smulAngleZeroMeanBilin hρ hs
          (energyInnerAngleBilin hρ hs lam hω (incl₂ u) (incl₂ u)) (dω u)) Set.univ :=
    ((smulAngleZeroMeanBilin hρ hs).analyticOnNhd_bilinear Set.univ).comp₂
      hE (dω.analyticOnNhd Set.univ) fun _ _ ↦ Set.mem_univ _
  refine hF.congr isOpen_univ fun u _ ↦ ?_
  simp only [smulAngleZeroMeanBilin, energyInnerAngleBilin, LinearMap.mkContinuous₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply, incl₂, dω]
  rfl

/-- Local Lipschitz estimate $\|F(u_1) - F(u_2)\|_{\rho,s} \le C(s)
(\|u_1\|^2_{\rho,s+4} + \|u_2\|^2_{\rho,s+4}) \|u_1 - u_2\|_{\rho,s+4}$. -/
theorem norm_beamNonlin_sub_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u₁ u₂ : BeamZeroMeanSpace ν d ρ (s + 4)) :
    ‖beamNonlin hρ hs lam ω u₁ - beamNonlin hρ hs lam ω u₂‖ ≤
      beamNonlinConst ν d s lam * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) * ‖u₁ - u₂‖ := by
  set u₁' := inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) u₁
  set u₂' := inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) u₂
  set du₁ := omegaDerivZeroMean (ρ := ρ) (s := s) ω (inclusionZeroMean le_rfl (by linarith) u₁)
  set du₂ := omegaDerivZeroMean (ρ := ρ) (s := s) ω (inclusionZeroMean le_rfl (by linarith) u₂)
  have hsplit : beamNonlin hρ hs lam ω u₁ - beamNonlin hρ hs lam ω u₂ =
      smulAngleZeroMean hρ hs (energyAngle hρ hs lam ω u₁' - energyAngle hρ hs lam ω u₂') du₁ +
      smulAngleZeroMean hρ hs (energyAngle hρ hs lam ω u₂') (du₁ - du₂) := by
    rw [smulAngleZeroMean_sub_left', smulAngleZeroMean_sub_right']
    simp only [beamNonlin, u₁', u₂', du₁, du₂]; abel
  rw [hsplit, beamNonlinConst_def]
  have ht1 := norm_smulAngle_le_of_le hρ hs (norm_energyAngle_sub_incl_le hρ hs lam hω u₁ u₂)
    (norm_omegaDeriv_incl_unit_le (by linarith) hω u₁)
  have ht2 := norm_smulAngle_le_of_le hρ hs (norm_energyAngle_of_add_four_le hρ hs lam hω u₂)
    (norm_omegaDeriv_sub_incl_le hω u₁ u₂)
  have hquad : (‖u₁‖ + ‖u₂‖) * ‖u₁‖ + ‖u₂‖ ^ 2 ≤ 3 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u₁‖ - ‖u₂‖), norm_nonneg u₁, norm_nonneg u₂]
  have hAE : 0 ≤ angleAlgConst ν s * energyInnerConst ν d s lam :=
    mul_nonneg (angleAlgConst_pos hs).le (energyInnerConst_pos d hs lam).le
  exact (norm_add_le _ _).trans ((by linarith : _ ≤ angleAlgConst ν s * energyInnerConst ν d s lam *
    ((‖u₁‖ + ‖u₂‖) * ‖u₁‖ + ‖u₂‖ ^ 2) * ‖u₁ - u₂‖).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hquad hAE) (norm_nonneg _)).trans_eq (by ring)))

/-- Local Lipschitz estimate for the Fréchet derivative:
$\|\mathrm{D}F(u_1)[h] - \mathrm{D}F(u_2)[h]\|_{\rho,s} \le
C(s) (\|u_1\|_{\rho,s+4} + \|u_2\|_{\rho,s+4}) \|u_1 - u_2\|_{\rho,s+4} \|h\|_{\rho,s+4}$. -/
theorem norm_beamNonlinDeriv_sub_le {ω : EuclideanSpace ℝ (Fin ν)} (hω : HasUnitFreqBound ω)
    (u₁ u₂ h : BeamZeroMeanSpace ν d ρ (s + 4)) :
    ‖beamNonlinDeriv hρ hs lam ω u₁ h - beamNonlinDeriv hρ hs lam ω u₂ h‖ ≤
      beamNonlinConst ν d s lam * (‖u₁‖ + ‖u₂‖) * ‖u₁ - u₂‖ * ‖h‖ := by
  set u₁' := inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) u₁
  set u₂' := inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) u₂
  set h' := inclusionZeroMean (ρ' := ρ) (s' := s + 2) le_rfl (by linarith) h
  set du₁ := omegaDerivZeroMean (ρ := ρ) (s := s) ω (inclusionZeroMean le_rfl (by linarith) u₁)
  set du₂ := omegaDerivZeroMean (ρ := ρ) (s := s) ω (inclusionZeroMean le_rfl (by linarith) u₂)
  set dh := omegaDerivZeroMean (ρ := ρ) (s := s) ω (inclusionZeroMean le_rfl (by linarith) h)
  have hsplit : beamNonlinDeriv hρ hs lam ω u₁ h - beamNonlinDeriv hρ hs lam ω u₂ h =
      (2 : ℝ) • smulAngleZeroMean hρ hs (energyInnerAngle hρ hs lam ω (u₁' - u₂') h') du₁ +
      (2 : ℝ) • smulAngleZeroMean hρ hs (energyInnerAngle hρ hs lam ω u₂' h') (du₁ - du₂) +
      smulAngleZeroMean hρ hs (energyAngle hρ hs lam ω u₁' - energyAngle hρ hs lam ω u₂') dh := by
    rw [beamNonlinDeriv_apply_energyInner, beamNonlinDeriv_apply_energyInner,
      energyInnerAngle_sub_left, smulAngleZeroMean_sub_left', smulAngleZeroMean_sub_right',
      smulAngleZeroMean_sub_left']; module
  rw [hsplit, beamNonlinConst_def]
  have hh' : ‖h'‖ ≤ ‖h‖ := norm_inclusionZeroMean_le le_rfl (by linarith) h
  have hdiff' : ‖u₁' - u₂'‖ ≤ ‖u₁ - u₂‖ := by
    rw [show u₁' - u₂' = inclusionZeroMean le_rfl (by linarith) (u₁ - u₂) by
      simp [u₁', u₂', map_sub]]
    exact norm_inclusionZeroMean_le le_rfl (by linarith) (u₁ - u₂)
  have ht1 : ‖(2 : ℝ) • smulAngleZeroMean hρ hs
        (energyInnerAngle hρ hs lam ω (u₁' - u₂') h') du₁‖ ≤
      2 * (angleAlgConst ν s * (energyInnerConst ν d s lam * ‖u₁ - u₂‖ * ‖h‖) * ‖u₁‖) := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left (norm_smulAngle_le_of_le hρ hs
      (norm_energyInnerAngle_le_of_le hρ hs lam hω hdiff' hh')
      (norm_omegaDeriv_incl_unit_le (by linarith) hω u₁)) zero_le_two
  have ht2 : ‖(2 : ℝ) • smulAngleZeroMean hρ hs
        (energyInnerAngle hρ hs lam ω u₂' h') (du₁ - du₂)‖ ≤
      2 * (angleAlgConst ν s * (energyInnerConst ν d s lam * ‖u₂‖ * ‖h‖) * ‖u₁ - u₂‖) := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    exact mul_le_mul_of_nonneg_left (norm_smulAngle_le_of_le hρ hs
      (norm_energyInnerAngle_le_of_le hρ hs lam hω
        (norm_inclusionZeroMean_le (s' := s + 2) le_rfl (by linarith) u₂) hh')
      (norm_omegaDeriv_sub_incl_le hω u₁ u₂)) zero_le_two
  have ht3 := norm_smulAngle_le_of_le hρ hs (norm_energyAngle_sub_incl_le hρ hs lam hω u₁ u₂)
    (norm_omegaDeriv_incl_unit_le (by linarith) hω h)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

end NonlinearityAPI

/-- `beamNonlin` commutes with `inclusionZeroMean` across analytic strips and Sobolev scales. -/
theorem beamNonlin_inclusion {ν d : ℕ} {ρ ρ' s s' : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') (hρ_le : ρ' ≤ ρ)
    (hs : (ν : ℝ) / 2 < s) (hs' : (ν : ℝ) / 2 < s') (hs_le : s' ≤ s)
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    inclusionZeroMean hρ_le hs_le (beamNonlin hρ hs lam ω u) =
      beamNonlin hρ' hs' lam ω (inclusionZeroMean hρ_le (by linarith) u) := by
  ext p
  simp only [beamNonlin, energyAngle, energyInnerAngle, coeff_inclusionZeroMean,
    coeff_smulAngleZeroMean, BeamAngleSpace.coeff_add, BeamAngleSpace.coeff_smul,
    coeff_spatialInnerAngle, coeff_spatialLapZeroMean, coeff_omegaDerivZeroMean]

/-- Full nonlinear plate PDE map $\mathcal{F}(\varepsilon, \omega, u) =
(\omega \cdot \nabla_\varphi)^2 u + \lambda \Delta^2 u - \mu \Delta u +
\varepsilon (\omega \cdot \nabla_\varphi) u + \varepsilon^{2p} \alpha F(u) -
\varepsilon^{2 - p} g \in H^{\rho, s}_0$ (`main.tex` line 287). -/
noncomputable def beamNonlinearOp {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (g : BeamZeroMeanSpace ν d ρ s)
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) : BeamZeroMeanSpace ν d ρ s :=
  constBeamOp lam mu ε ω u + (ε ^ (2 * p) * α) • beamNonlin hρ hs lam ω u - (ε ^ (2 - p)) • g

lemma beamNonlinearOp_def {ν d : ℕ} {ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : (ν : ℝ) / 2 < s)
    (lam mu α p ε : ℝ) (ω : EuclideanSpace ℝ (Fin ν)) (g : BeamZeroMeanSpace ν d ρ s)
    (u : BeamZeroMeanSpace ν d ρ (s + 4)) :
    beamNonlinearOp hρ hs lam mu α p ε ω g u =
      constBeamOp lam mu ε ω u + (ε ^ (2 * p) * α) • beamNonlin hρ hs lam ω u -
        (ε ^ (2 - p)) • g := by rfl

end Nonlinearity

end Papers.arxiv_2401_02628
