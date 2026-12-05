module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
public import Papers.arxiv_2401_14689.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Stokes Operator Dispersion Linearity, Symmetries, and Complexifications

Section 1 of Berti–Maspero–Ventura (`arXiv:2401.14689`, `PD7.tex`):
linearity of `|D + μ|` (`grazieStrauss`), self-adjointness of `B(μ, ε)` (`sesqForm_BOp`),
reversibility of `L_{μ,ε}` (`LOp_revRhoY`), real-analytic complexifications `LOpC_of_notInt`,
`LOpC_right`, `LOpC_left`, and Brillouin spectral symmetries (`conj_mem_spectrum_neg`,
`spectrum_add_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate

/-! ### 1. Nonlocal dispersion linearity -/

private theorem absPlusMuOp_eq_add_smul {μ μ₀ : ℝ}
    {T : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ} {w : ℤ → ℝ}
    (hT : ∀ (u : CircleSobolev 1 ℂ) (j : ℤ), (T u).coeff j = (w j : ℂ) * u.coeff j)
    (h : ∀ j : ℤ, |(j : ℝ) + μ| = |(j : ℝ) + μ₀| + (μ - μ₀) * w j) :
    absPlusMuOp μ = absPlusMuOp μ₀ + ((μ - μ₀ : ℝ) : ℂ) • T := by
  ext u : 1; refine CircleSobolev.ext <| funext fun j ↦ ?_
  simp only [add_apply, smul_apply, CircleSobolev.coeff_add, CircleSobolev.coeff_smul,
    Pi.add_apply, Pi.smul_apply, coeff_absPlusMuOp, hT u j, smul_eq_mul, h j]
  push_cast; ring

/-- Linearity of `|D + μ|` on `[0, 1]`: `|D + μ| = |D| + μ sgn^+(D)`. -/
theorem grazieStrauss {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    absPlusMuOp μ = absPlusMuOp 0 + (μ : ℂ) • sgnPlusOp := by
  simpa only [sub_zero] using absPlusMuOp_eq_add_smul (μ₀ := 0) coeff_sgnPlusOp fun j ↦ by
    rcases le_or_gt 0 j with hj | hj
    · have hjr : (0 : ℝ) ≤ j := by exact_mod_cast hj
      rw [add_zero, abs_of_nonneg (add_nonneg hjr hμ.1), abs_of_nonneg hjr]
      simp [sgnPlus_def, hj]
    · have hjr : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj
      rw [add_zero, abs_of_nonpos (by linarith [hμ.2]), abs_of_nonpos (by linarith)]
      simp [sgnPlus_def, not_le.2 hj]; ring

/-- Left-sided linearity of `|D + μ|` on `[-1, 0]`: `|D + μ| = |D| + μ sgn^-(D)`. -/
theorem absPlusMuOp_of_Icc_neg {μ : ℝ} (hμ : μ ∈ Set.Icc (-1 : ℝ) 0) :
    absPlusMuOp μ = absPlusMuOp 0 + (μ : ℂ) • sgnMinusOp := by
  simpa only [sub_zero] using absPlusMuOp_eq_add_smul (μ₀ := 0) coeff_sgnMinusOp fun j ↦ by
    rcases le_or_gt j 0 with hj | hj
    · have hjr : (j : ℝ) ≤ 0 := by exact_mod_cast hj
      rw [add_zero, abs_of_nonpos (add_nonpos hjr hμ.2), abs_of_nonpos hjr]
      simp [sgnMinus_def, hj]; ring
    · have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
      rw [add_zero, abs_of_nonneg (by linarith [hμ.1]), abs_of_nonneg (by linarith)]
      simp [sgnMinus_def, not_le.2 hj]

/-- Local affine representation of `|D + μ|` near any `μ₀ ∉ ℤ`. -/
theorem absPlusMuOp_affine_of_not_int {μ₀ : ℝ} (hμ₀ : μ₀ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    ∃ r > 0, ∀ μ : ℝ, |μ - μ₀| < r →
      absPlusMuOp μ = absPlusMuOp μ₀ + ((μ - μ₀ : ℝ) : ℂ) • sgnAtOp μ₀ := by
  let k : ℤ := ⌊-μ₀⌋
  have hk1 : (k : ℝ) < -μ₀ := lt_of_le_of_ne (Int.floor_le _) fun h ↦
    hμ₀ ⟨-k, by push_cast; linarith⟩
  have hk2 : -μ₀ < (k : ℝ) + 1 := Int.lt_floor_add_one (-μ₀)
  refine ⟨min (-μ₀ - k) ((k : ℝ) + 1 + μ₀), lt_min (by linarith) (by linarith), fun μ hμ ↦ ?_⟩
  have hlt1 : μ - μ₀ < -μ₀ - k := (abs_lt.1 hμ).2.trans_le (min_le_left _ _)
  have hlt2 : -(μ - μ₀) < (k : ℝ) + 1 + μ₀ :=
    (neg_lt.1 (abs_lt.1 hμ).1).trans_le (min_le_right _ _)
  exact absPlusMuOp_eq_add_smul (coeff_sgnAtOp μ₀) fun j ↦ by
    rcases le_or_gt j k with hjk | hjk
    · have hjr : (j : ℝ) ≤ k := by exact_mod_cast hjk
      have h0 : (j : ℝ) + μ₀ < 0 := by linarith
      rw [abs_of_neg h0, abs_of_neg (by linarith)]; simp [sgnAt_def, not_le.2 h0]; ring
    · have hjr : (k : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt hjk
      have h0 : 0 < (j : ℝ) + μ₀ := by linarith
      rw [abs_of_pos h0, abs_of_pos (by linarith)]; simp [sgnAt_def, h0.le]

/-! ### 2. Self-adjointness and reversibility -/

private theorem inner_mulOpCLM_of_realEven {g : CircleSobolev 2 ℂ} (hg : IsRealEvenCoeff g)
    (u v : CircleSobolev 0 ℂ) :
    inner ℂ v (mulOpCLM (s := 0) (by norm_num) g u) =
      inner ℂ (mulOpCLM (s := 0) (by norm_num) g v) u := by
  have hsum := summable_weight_mul_norm_of_le_one (s := 0) (by norm_num) g
  have h1 : HasSum (fun m : ℤ ↦ g.coeff m * inner ℂ v (CircleSobolev.shift m u))
      (inner ℂ v (mulOpCLM (s := 0) (by norm_num) g u)) := by
    simpa [mulOpCLM_def, innerSL_apply_apply] using
      (CircleSobolev.hasSum_mulFourierSeries_apply hsum u).mapL (innerSL ℂ v)
  have hshift (m : ℤ) : inner ℂ v (CircleSobolev.shift m u) =
      inner ℂ (CircleSobolev.shift (-m) v) u := by
    rw [CircleSobolev.inner_eq_tsum, CircleSobolev.inner_eq_tsum, ← (Equiv.addRight m).tsum_eq]
    exact tsum_congr fun n ↦ by simp [CircleSobolev.weight_zero_left, sub_neg_eq_add, add_comm]
  have h2c : HasSum (fun m : ℤ ↦ star (g.coeff m * inner ℂ u (CircleSobolev.shift m v)))
      (inner ℂ (mulOpCLM (s := 0) (by norm_num) g v) u) := by
    rw [← inner_conj_symm]
    simpa [Complex.conjCLE_apply, innerSL_apply_apply, mulOpCLM_def, smul_eq_mul] using
      ((CircleSobolev.hasSum_mulFourierSeries_apply hsum v).mapL (innerSL ℂ u)).mapL
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  refine h1.unique (((Equiv.neg ℤ).hasSum_iff.2 h2c).congr_fun fun m ↦ ?_)
  have hgm := (isRealEvenCoeff_def g).1 hg m
  have hre : star (g.coeff (-m)) = g.coeff m := by
    rw [hgm.2, Complex.star_def, Complex.conj_eq_iff_im.2 hgm.1]
  simp only [Function.comp_apply, Equiv.neg_apply, star_mul, hre, hshift m]
  rw [Complex.star_def, inner_conj_symm, mul_comm]

private theorem inner_derivMuOp (μ : ℝ) (u v : CircleSobolev 1 ℂ) :
    inner ℂ (CircleSobolev.inclusion (by norm_num) v) (-(derivMuOp (μ : ℂ) u)) =
      inner ℂ (derivMuOp (μ : ℂ) v) (CircleSobolev.inclusion (by norm_num) u) := by
  rw [CircleSobolev.inner_eq_tsum, CircleSobolev.inner_eq_tsum]
  exact tsum_congr fun n ↦ by simp [CircleSobolev.weight_zero_left, RCLike.inner_apply]; ring

/-- Self-adjointness of `B(μ, ε)` with respect to `sesqForm` (`(WW)`). -/
theorem sesqForm_BOp (S : StokesWaveFamily) (μ ε : ℝ) (u v : YSpace) :
    sesqForm (BOp S μ ε u) (inclYX v) = sesqForm (inclYX u) (BOp S μ ε v) := by
  let u0 := compS 1 0 u; let u1 := compS 1 1 u; let v0 := compS 1 0 v; let v1 := compS 1 1 v
  let i10 := CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)
  have hc (i : Fin 2) (w : YSpace) : compS 0 i (inclYX w) = i10 (compS 1 i w) :=
    CircleSobolev.ext <| funext fun _ ↦ by simp [i10]
  have hm {g : CircleSobolev 2 ℂ} (hg : IsRealEvenCoeff g) (x y : CircleSobolev 0 ℂ) :
      inner ℂ y ((1 + mulOpCLM (by norm_num) g) x) =
        inner ℂ ((1 + mulOpCLM (by norm_num) g) y) x := by
    simpa [inner_add_left, inner_add_right] using inner_mulOpCLM_of_realEven hg x y
  have hmPi (w : CircleSobolev 1 ℂ) : i10 ((1 + mulOpCLM (by norm_num) (S.p ε)) w) =
      (1 + mulOpCLM (by norm_num) (S.p ε)) (i10 w) := by
    simp [i10, inclusion_mulOpCLM (by norm_num : (0 : ℝ) ≤ 1)]
  have habs : inner ℂ (i10 v1) (absPlusMuOp μ u1) = inner ℂ (absPlusMuOp μ v1) (i10 u1) := by
    rw [CircleSobolev.inner_eq_tsum, CircleSobolev.inner_eq_tsum]
    exact tsum_congr fun n ↦ by
      simp [i10, CircleSobolev.weight_zero_left, RCLike.inner_apply]; ring
  have hOD1 : inner ℂ (i10 v0) (-((1 + mulOpCLM (by norm_num) (S.p ε)) (derivMuOp μ u1))) =
      inner ℂ (derivMuOp μ ((1 + mulOpCLM (by norm_num) (S.p ε)) v0)) (i10 u1) := by
    rw [inner_neg_right, hm (S.realEven_p ε), ← hmPi v0, ← inner_neg_right, inner_derivMuOp]
  have hOD2 : inner ℂ (i10 v1) (derivMuOp μ ((1 + mulOpCLM (by norm_num) (S.p ε)) u0)) =
      inner ℂ (-((1 + mulOpCLM (by norm_num) (S.p ε)) (derivMuOp μ v1))) (i10 u0) := by
    have hs : inner ℂ (i10 v1) (derivMuOp μ ((1 + mulOpCLM (by norm_num) (S.p ε)) u0)) =
        inner ℂ (-(derivMuOp μ v1)) (i10 ((1 + mulOpCLM (by norm_num) (S.p ε)) u0)) := by
      rw [← inner_conj_symm, ← inner_derivMuOp, inner_conj_symm]
    rw [hs, hmPi u0, hm (S.realEven_p ε), inner_neg_left, map_neg, inner_neg_left]
  have hb0 (w : YSpace) : compS 0 0 (BOp S μ ε w) =
      (1 + mulOpCLM (by norm_num) (S.a ε)) (i10 (compS 1 0 w)) +
        (-((1 + mulOpCLM (by norm_num) (S.p ε)) (derivMuOp μ (compS 1 1 w)))) :=
    CircleSobolev.ext <| funext fun _ ↦ by simp [BOp_def, i10]
  have hb1 (w : YSpace) : compS 0 1 (BOp S μ ε w) =
      derivMuOp μ ((1 + mulOpCLM (by norm_num) (S.p ε)) (compS 1 0 w)) +
        absPlusMuOp μ (compS 1 1 w) := CircleSobolev.ext <| funext fun _ ↦ by simp [BOp_def]
  rw [sesqForm_eq_inner_compS, sesqForm_eq_inner_compS, hc 0 v, hc 1 v, hc 0 u, hc 1 u, hb0 u,
    hb1 u, hb0 v, hb1 v, inner_add_right, inner_add_right, inner_add_left, inner_add_left,
    hm (S.realEven_a ε) (i10 u0) (i10 v0), hOD1, hOD2, habs]; ring

/-- Relation `B(μ, ε) = -J L_{μ,ε}` (`(WW)`). -/
theorem BOp_eq_neg_cJX_comp_LOp (S : StokesWaveFamily) (μ ε : ℝ) :
    BOp S μ ε = (-cJX).comp (LOp S μ ε) := by
  ext1 u; simp [LOp_def]

private theorem coeff_mulOpCLM_star_shift {s : ℝ} (hs : |s| ≤ 1) {g : CircleSobolev 2 ℂ}
    (hg : IsRealEvenCoeff g) {u f : CircleSobolev s ℂ} (k : ℤ) (hk : k = 1 ∨ k = -1)
    (hf : ∀ n : ℤ, f.coeff n = star (u.coeff (k * n))) (n : ℤ) :
    (mulOpCLM hs g f).coeff n = star ((mulOpCLM hs g u).coeff (k * n)) := by
  have hsum := summable_weight_mul_norm_of_le_one hs g
  have h1 : HasSum (fun m : ℤ ↦ g.coeff m * f.coeff (n - m)) ((mulOpCLM hs g f).coeff n) := by
    simpa [mulOpCLM_def, smul_eq_mul] using
      ((CircleSobolev.hasSum_mulFourierSeries_apply hsum f).mapL (CircleSobolev.coeffCLM n))
  have h2 : HasSum (fun m : ℤ ↦ g.coeff m * u.coeff (k * n - m))
      ((mulOpCLM hs g u).coeff (k * n)) := by
    simpa [mulOpCLM_def, smul_eq_mul] using
      ((CircleSobolev.hasSum_mulFourierSeries_apply hsum u).mapL (CircleSobolev.coeffCLM (k * n)))
  have h2c : HasSum (fun m : ℤ ↦ star (g.coeff m * u.coeff (k * n - m)))
      (star ((mulOpCLM hs g u).coeff (k * n))) := h2.mapL (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hidx : HasSum (fun m : ℤ ↦ star (g.coeff (k * m) * u.coeff (k * (n - m))))
      (star ((mulOpCLM hs g u).coeff (k * n))) := by
    rcases hk with rfl | rfl
    · simpa [one_mul, mul_sub] using h2c
    · exact ((Equiv.neg ℤ).hasSum_iff.2 h2c).congr_fun fun m ↦ by
        simp [show -n - -m = -1 * (n - m) by ring]
  refine h1.unique (hidx.congr_fun fun m ↦ ?_)
  have hgm := (isRealEvenCoeff_def g).1 hg m
  have hre : star (g.coeff (k * m)) = g.coeff m := by
    rcases hk with rfl | rfl <;> [rw [one_mul]; rw [neg_one_mul, hgm.2]] <;>
      exact Complex.conj_eq_iff_im.2 hgm.1
  rw [star_mul, hre, hf (n - m), mul_comm]

private theorem BOp_star_shift (S : StokesWaveFamily) (μ ε : ℝ) (k : ℤ) (hk : k = 1 ∨ k = -1)
    (u u' : YSpace) (h0 : ∀ n : ℤ, u'.coeff n 0 = star (u.coeff (k * n) 0))
    (h1 : ∀ n : ℤ, u'.coeff n 1 = -(k : ℂ) * star (u.coeff (k * n) 1)) (n : ℤ) :
    (BOp S ((k : ℝ) * μ) ε u').coeff n 0 = star ((BOp S μ ε u).coeff (k * n) 0) ∧
      (BOp S ((k : ℝ) * μ) ε u').coeff n 1 =
        -(k : ℂ) * star ((BOp S μ ε u).coeff (k * n) 1) := by
  have ha := coeff_mulOpCLM_star_shift (s := 0) (by norm_num) (S.realEven_a ε) k hk
    (u := CircleSobolev.inclusion (by norm_num) (compS 1 0 u))
    (f := CircleSobolev.inclusion (by norm_num) (compS 1 0 u')) (fun m ↦ by simpa using h0 m) n
  have hd (m : ℤ) : (derivMuOp (((k : ℝ) * μ : ℝ) : ℂ) (compS 1 1 u')).coeff m =
      star ((derivMuOp (μ : ℂ) (compS 1 1 u)).coeff (k * m)) := by
    rcases hk with rfl | rfl
    · simp [h1 m]
    · simp [h1 m]; ring
  have hp0 := coeff_mulOpCLM_star_shift (s := 0) (by norm_num) (S.realEven_p ε) k hk
    (u := derivMuOp (μ : ℂ) (compS 1 1 u))
    (f := derivMuOp (((k : ℝ) * μ : ℝ) : ℂ) (compS 1 1 u')) hd n
  have hp1 := coeff_mulOpCLM_star_shift (s := 1) (by norm_num) (S.realEven_p ε) k hk
    (u := compS 1 0 u) (f := compS 1 0 u') (fun m ↦ by simpa using h0 m) n
  constructor
  · simp only [BOp_def, coeff_blockMatOp_zero, ContinuousLinearMap.coe_comp, Function.comp_apply,
      add_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, neg_apply,
      CircleSobolev.coeff_add, CircleSobolev.coeff_neg, CircleSobolev.coeff_inclusion,
      Pi.add_apply, Pi.neg_apply, coeff_compS, ha, hd n, hp0, h0 n, star_add, star_neg]
  · simp only [BOp_def, coeff_blockMatOp_one, ContinuousLinearMap.coe_comp, Function.comp_apply,
      add_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, CircleSobolev.coeff_add,
      Pi.add_apply, coeff_derivMuOp, coeff_absPlusMuOp, coeff_compS]
    rw [hp1]
    rcases hk with rfl | rfl
    · simp only [Int.cast_one, one_mul, h0 n, h1 n, star_add, star_mul, Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal, map_intCast]
      ring
    · rw [show |(n : ℝ) + ((-1 : ℤ) : ℝ) * μ| = |((-1 * n : ℤ) : ℝ) + μ| by
        push_cast; rw [← abs_neg]; congr 1; ring]
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg, Complex.ofReal_neg,
        h0 n, h1 n, star_add, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
        map_intCast, map_neg]
      ring

/-- Reversibility of `B(μ, ε)`: `B(μ, ε) ∘ ρ̄ = ρ̄ ∘ B(μ, ε)` (`(revLB)`). -/
theorem BOp_revRhoY (S : StokesWaveFamily) (μ ε : ℝ) (u : YSpace) :
    BOp S μ ε (revRhoY u) = revRhoX (BOp S μ ε u) :=
  CircleSobolev.ext <| funext fun n ↦ by
    have h := BOp_star_shift S μ ε 1 (Or.inl rfl) u (revRhoY u) (fun _ ↦ by simp)
      (fun _ ↦ by simp) n
    simp only [Int.cast_one, one_mul, neg_one_mul] at h
    exact ext_E2 (by simpa using h.1) (by simpa using h.2)

/-- Reversibility of `L_{μ,ε}`: `L_{μ,ε} ∘ ρ̄ = -ρ̄ ∘ L_{μ,ε}` (`(revLB)`). -/
theorem LOp_revRhoY (S : StokesWaveFamily) (μ ε : ℝ) (u : YSpace) :
    LOp S μ ε (revRhoY u) = -revRhoX (LOp S μ ε u) := by
  rw [LOp_def, ContinuousLinearMap.comp_apply, BOp_revRhoY, cJX_revRhoX,
    ContinuousLinearMap.comp_apply]

/-! ### 3. Complexifications and Brillouin symmetries -/

/-- Complexification of a real-analytic map `ℝ → F` around `0` into a complex Banach space `F`. -/
def complexifyRealAnalytic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ℝ → F) (hf : AnalyticAt ℝ f 0) : ℂ → F :=
  FormalMultilinearSeries.sum fun n ↦
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (hf.choose.coeff n)

theorem analyticAt_complexifyRealAnalytic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (f : ℝ → F) (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℂ (complexifyRealAnalytic f hf) 0 := by
  let pC : FormalMultilinearSeries ℂ ℂ F :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (hf.choose.coeff n)
  exact (pC.hasFPowerSeriesOnBall (lt_of_lt_of_le hf.choose_spec.radius_pos
    (FormalMultilinearSeries.radius_le_of_le fun n ↦ by
      simp [pC, ContinuousMultilinearMap.norm_mkPiRing]))).analyticAt

theorem complexifyRealAnalytic_ofReal_eventually {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (f : ℝ → F) (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ ε : ℝ in 𝓝 0, complexifyRealAnalytic f hf (ε : ℂ) = f ε := by
  obtain ⟨r, hpr⟩ := hf.choose_spec
  let pC : FormalMultilinearSeries ℂ ℂ F :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (hf.choose.coeff n)
  have hrad : r ≤ pC.radius := hpr.r_le.trans (FormalMultilinearSeries.radius_le_of_le fun n ↦ by
    simp [pC, ContinuousMultilinearMap.norm_mkPiRing])
  filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hpr.r_pos] with ε hε
  have hεC : (ε : ℂ) ∈ Metric.eball (0 : ℂ) pC.radius := by
    simp only [Metric.mem_eball, edist_zero_right] at hε ⊢
    exact lt_of_lt_of_le (by simpa [eNorm] using hε) hrad
  have h1 := (pC.hasFPowerSeriesOnBall (lt_of_lt_of_le hpr.r_pos hrad)).sum hεC
  have h2 := hpr.sum hε
  rw [zero_add] at h1 h2; rw [complexifyRealAnalytic, ← h1, h2]
  exact tsum_congr fun n ↦ by simp [pC, ← Complex.ofReal_pow, Complex.coe_smul]

theorem complexifyRealAnalytic_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (f : ℝ → F) (hf : AnalyticAt ℝ f 0) :
    complexifyRealAnalytic f hf 0 = f 0 :=
  (complexifyRealAnalytic_ofReal_eventually f hf).self_of_nhds

private def LOpCWith (S : StokesWaveFamily)
    (absOp : ℂ → CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ) (μ ε : ℂ) : YSpace →L[ℂ] XSpace :=
  let mA0 := (1 : CircleSobolev 0 ℂ →L[ℂ] _) +
    mulOpCLM (by norm_num) (complexifyRealAnalytic S.a S.analytic_a ε)
  let pC := complexifyRealAnalytic S.p S.analytic_p ε
  let mP0 := (1 : CircleSobolev 0 ℂ →L[ℂ] _) + mulOpCLM (by norm_num) pC
  let mP1 := (1 : CircleSobolev 1 ℂ →L[ℂ] _) + mulOpCLM (by norm_num) pC
  let i10 := CircleSobolev.inclusion (E := ℂ) (by norm_num : (0 : ℝ) ≤ 1)
  cJX.comp (blockMatOp (mA0.comp i10) (-(mP0.comp (derivMuOp μ))) ((derivMuOp μ).comp mP1)
    (absOp μ))

private theorem analyticAt_LOpCWith (S : StokesWaveFamily)
    (absOp : ℂ → CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ) {μ₀ : ℂ}
    (habs : AnalyticAt ℂ absOp μ₀) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ LOpCWith S absOp z.1 z.2) (μ₀, 0) := by
  have hm (s : ℝ) (hs : |s| ≤ 1) (f : ℝ → CircleSobolev 2 ℂ) (hf : AnalyticAt ℝ f 0) :
      AnalyticAt ℂ (fun z : ℂ × ℂ ↦ (1 : CircleSobolev s ℂ →L[ℂ] _) +
        mulOpCLM hs (complexifyRealAnalytic f hf z.2)) (μ₀, 0) :=
    analyticAt_const.add (((mulOpCLM hs).analyticAt _).fun_comp
      ((analyticAt_complexifyRealAnalytic f hf).fun_comp_of_eq analyticAt_snd rfl))
  have hdMu : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ derivMuOp z.1) (μ₀, 0) := by
    simp only [derivMuOp_def]
    exact analyticAt_const.add ((analyticAt_const.fun_mul analyticAt_fst).smul analyticAt_const)
  have hc {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
      [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
      {A : ℂ × ℂ → F →L[ℂ] G} {B : ℂ × ℂ → E →L[ℂ] F}
      (hA : AnalyticAt ℂ A (μ₀, 0)) (hB : AnalyticAt ℂ B (μ₀, 0)) :
      AnalyticAt ℂ (fun z ↦ (A z).comp (B z)) (μ₀, 0) :=
    ((ContinuousLinearMap.compL ℂ E F G).analyticAt_bilinear _).comp₂ hA hB
  let i10 : CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ := CircleSobolev.inclusion (by norm_num)
  have h00 := hc (hm 0 (by norm_num) S.a S.analytic_a) (analyticAt_const (v := i10))
  have h01 := (hc (hm 0 (by norm_num) S.p S.analytic_p) hdMu).neg
  have h10 := hc hdMu (hm 1 (by norm_num) S.p S.analytic_p)
  have t0 := hc (analyticAt_const (v := embedS 0 0))
    ((hc h00 (analyticAt_const (v := compS 1 0))).add
      (hc h01 (analyticAt_const (v := compS 1 1))))
  have t1 := hc (analyticAt_const (v := embedS 0 1))
    ((hc h10 (analyticAt_const (v := compS 1 0))).add
      (hc (habs.fun_comp analyticAt_fst) (analyticAt_const (v := compS 1 1))))
  exact (hc (analyticAt_const (v := cJX)) (t0.add t1)).congr (.of_forall fun z ↦ by
    simp only [LOpCWith, blockMatOp_def]; rfl)

/-- Local complexification of `L_{μ,ε}` around `(μ₀, 0)` for `μ₀ ∉ ℤ`. -/
def LOpC_of_notInt (S : StokesWaveFamily) (μ₀ : ℝ) (μ ε : ℂ) : YSpace →L[ℂ] XSpace :=
  LOpCWith S (fun z ↦ absPlusMuOp μ₀ + (z - (μ₀ : ℂ)) • sgnAtOp μ₀) μ ε
/-- Right-sided complexification of `L_{μ,ε}` around `(0, 0)` extending `μ ≥ 0`. -/
def LOpC_right (S : StokesWaveFamily) (μ ε : ℂ) : YSpace →L[ℂ] XSpace :=
  LOpCWith S (fun z ↦ absPlusMuOp 0 + z • sgnPlusOp) μ ε
/-- Left-sided complexification of `L_{μ,ε}` around `(0, 0)` extending `μ ≤ 0`. -/
def LOpC_left (S : StokesWaveFamily) (μ ε : ℂ) : YSpace →L[ℂ] XSpace :=
  LOpCWith S (fun z ↦ absPlusMuOp 0 + z • sgnMinusOp) μ ε

theorem analyticAt_LOpC_of_notInt (S : StokesWaveFamily) (μ₀ : ℝ) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ LOpC_of_notInt S μ₀ z.1 z.2) ((μ₀ : ℂ), 0) :=
  analyticAt_LOpCWith S _ <|
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul analyticAt_const)
theorem analyticAt_LOpC_right (S : StokesWaveFamily) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ LOpC_right S z.1 z.2) (0, 0) :=
  analyticAt_LOpCWith S _ <| analyticAt_const.add (analyticAt_id.smul analyticAt_const)
theorem analyticAt_LOpC_left (S : StokesWaveFamily) :
    AnalyticAt ℂ (fun z : ℂ × ℂ ↦ LOpC_left S z.1 z.2) (0, 0) :=
  analyticAt_LOpCWith S _ <| analyticAt_const.add (analyticAt_id.smul analyticAt_const)

private theorem LOpCWith_eq_LOp_of_eventually (S : StokesWaveFamily)
    {absOp : ℂ → CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ} {μ ε : ℝ}
    (habs : absOp (μ : ℂ) = absPlusMuOp μ)
    (hp : complexifyRealAnalytic S.p S.analytic_p (ε : ℂ) = S.p ε)
    (ha : complexifyRealAnalytic S.a S.analytic_a (ε : ℂ) = S.a ε) :
    LOpCWith S absOp (μ : ℂ) (ε : ℂ) = LOp S μ ε := by
  simp [LOpCWith, LOp_def, BOp_def, habs, hp, ha]

theorem LOpC_of_notInt_eq_LOp (S : StokesWaveFamily) {μ₀ : ℝ}
    (hμ₀ : μ₀ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (μ₀, 0),
      LOpC_of_notInt S μ₀ (p.1 : ℂ) (p.2 : ℂ) = LOp S p.1 p.2 := by
  obtain ⟨r, hr0, hr⟩ := absPlusMuOp_affine_of_not_int hμ₀
  have hmu : ∀ᶠ μ : ℝ in 𝓝 μ₀, absPlusMuOp μ₀ + ((μ : ℂ) - (μ₀ : ℂ)) • sgnAtOp μ₀ =
      absPlusMuOp μ := by
    filter_upwards [Metric.ball_mem_nhds μ₀ hr0] with μ hμ
    rw [← Complex.ofReal_sub, hr μ (by simpa [Real.dist_eq] using hμ)]
  have hp := complexifyRealAnalytic_ofReal_eventually S.p S.analytic_p
  have ha := complexifyRealAnalytic_ofReal_eventually S.a S.analytic_a
  exact ((continuousAt_fst.eventually hmu).and
    ((continuousAt_snd.eventually hp).and (continuousAt_snd.eventually ha))).mono
    fun ⟨μ, ε⟩ h ↦ LOpCWith_eq_LOp_of_eventually S h.1 h.2.1 h.2.2

theorem LOpC_of_notInt_self (S : StokesWaveFamily) (μ₀ : ℝ) :
    LOpC_of_notInt S μ₀ μ₀ 0 = L0 μ₀ := by
  rw [← LOp_zero S μ₀]
  exact LOpCWith_eq_LOp_of_eventually S (by simp)
    (complexifyRealAnalytic_zero S.p S.analytic_p) (complexifyRealAnalytic_zero S.a S.analytic_a)

private theorem LOpCWith_eq_LOp_Icc (S : StokesWaveFamily)
    {absOp : ℂ → CircleSobolev 1 ℂ →L[ℂ] CircleSobolev 0 ℂ} {T : Set ℝ}
    (hT : ∀ μ ∈ T, absOp (μ : ℂ) = absPlusMuOp μ) :
    ∃ ε₀ > 0, ∀ μ ∈ T, ∀ ε : ℝ, |ε| < ε₀ →
      LOpCWith S absOp (μ : ℂ) (ε : ℂ) = LOp S μ ε := by
  obtain ⟨r, hr, hpa⟩ := Metric.eventually_nhds_iff.1
    ((complexifyRealAnalytic_ofReal_eventually S.p S.analytic_p).and
      (complexifyRealAnalytic_ofReal_eventually S.a S.analytic_a))
  exact ⟨r, hr, fun μ hμ ε hε ↦ LOpCWith_eq_LOp_of_eventually S (hT μ hμ)
    (hpa (by simpa [Real.dist_eq] using hε)).1 (hpa (by simpa [Real.dist_eq] using hε)).2⟩

theorem LOpC_right_eq_LOp (S : StokesWaveFamily) :
    ∃ ε₀ > 0, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, |ε| < ε₀ →
      LOpC_right S (μ : ℂ) (ε : ℂ) = LOp S μ ε :=
  LOpCWith_eq_LOp_Icc S fun _ hμ ↦ (grazieStrauss hμ).symm

theorem LOpC_left_eq_LOp (S : StokesWaveFamily) :
    ∃ ε₀ > 0, ∀ μ ∈ Set.Icc (-1 : ℝ) 0, ∀ ε : ℝ, |ε| < ε₀ →
      LOpC_left S (μ : ℂ) (ε : ℂ) = LOp S μ ε :=
  LOpCWith_eq_LOp_Icc S fun _ hμ ↦ (absPlusMuOp_of_Icc_neg hμ).symm

theorem LOpC_right_zero (S : StokesWaveFamily) : LOpC_right S 0 0 = L0 0 := by
  rw [← LOp_zero S 0]
  exact LOpCWith_eq_LOp_of_eventually S (by simp)
    (complexifyRealAnalytic_zero S.p S.analytic_p) (complexifyRealAnalytic_zero S.a S.analytic_a)

theorem LOpC_left_zero (S : StokesWaveFamily) : LOpC_left S 0 0 = L0 0 := by
  rw [← LOp_zero S 0]
  exact LOpCWith_eq_LOp_of_eventually S (by simp)
    (complexifyRealAnalytic_zero S.p S.analytic_p) (complexifyRealAnalytic_zero S.a S.analytic_a)

private def conjVecCLM : E2 →L[ℝ] E2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 ![star (u 0), star (u 1)]
      map_add' := fun _ _ ↦ ext_E2 (by simp) (by simp)
      map_smul' := fun _ _ ↦ ext_E2 (by simp [Complex.conj_ofReal])
        (by simp [Complex.conj_ofReal]) }
    1 fun u ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 <| by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private def conjModeS (s : ℝ) : CircleSobolev s E2 →L[ℝ] CircleSobolev s E2 :=
  (mapCoeffRealCLM conjVecCLM).comp ((CircleSobolev.reflect (s := s)
    (E := E2)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)

@[simp] private theorem coeff_conjModeS (s : ℝ) (u : CircleSobolev s E2) (n : ℤ) (i : Fin 2) :
    (conjModeS s u).coeff n i = star (u.coeff (-n) i) := by
  fin_cases i <;> simp [conjModeS, conjVecCLM]

private theorem conjMode_smul (s : ℝ) (c : ℂ) (u : CircleSobolev s E2) :
    conjModeS s (c • u) = star c • conjModeS s u :=
  CircleSobolev.ext <| funext fun _ ↦ ext_E2 (by simp) (by simp)
private theorem conjMode_conjMode (s : ℝ) (u : CircleSobolev s E2) :
    conjModeS s (conjModeS s u) = u :=
  CircleSobolev.ext <| funext fun _ ↦ ext_E2 (by simp) (by simp)
private theorem conjMode_inclYX (u : YSpace) :
    inclYX (conjModeS 1 u) = conjModeS 0 (inclYX u) :=
  CircleSobolev.ext <| funext fun _ ↦ ext_E2 (by simp) (by simp)

private theorem LOp_conjMode (S : StokesWaveFamily) (μ ε : ℝ) (u : YSpace) :
    LOp S (-μ) ε (conjModeS 1 u) = conjModeS 0 (LOp S μ ε u) :=
  CircleSobolev.ext <| funext fun n ↦ by
    have h := BOp_star_shift S μ ε (-1) (Or.inr rfl) u (conjModeS 1 u) (fun _ ↦ by simp)
      (fun _ ↦ by simp) n
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg, one_mul] at h
    exact ext_E2 (by simpa [LOp_def] using h.2)
      (by simpa [LOp_def] using congrArg Neg.neg h.1)

private theorem LOp_shift_one (S : StokesWaveFamily) (μ ε : ℝ) (u : YSpace) :
    CircleSobolev.shift 1 (LOp S (μ + 1) ε (CircleSobolev.shift (-1) u)) = LOp S μ ε u := by
  have hM {s : ℝ} (hs : |s| ≤ 1) (g : CircleSobolev 2 ℂ) (a : CircleSobolev s ℂ) (n : ℤ) :
      (CircleSobolev.shift 1 (mulOpCLM hs g (CircleSobolev.shift (-1) a))).coeff n =
        (mulOpCLM hs g a).coeff n := by
    simp only [CircleSobolev.coeff_shift, coeff_mulOpCLM, sub_neg_eq_add]
    exact tsum_congr fun m ↦ by congr 2; ring
  refine CircleSobolev.ext <| funext fun n ↦ ext_E2 ?_ ?_
  · have hcomp1 : compS 1 0 (CircleSobolev.shift (-1) u) =
        CircleSobolev.shift (-1) (compS 1 0 u) := CircleSobolev.ext <| funext fun _ ↦ by simp
    have hp := hM (s := 1) (by norm_num) (S.p ε) (compS 1 0 u) n
    simp only [CircleSobolev.coeff_shift] at hp
    rw [LOp_def, LOp_def, BOp_def, BOp_def]
    simp only [CircleSobolev.coeff_shift, ContinuousLinearMap.coe_comp, Function.comp_apply,
      coeff_cJX, cJ2_apply_zero, coeff_blockMatOp_one, add_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, CircleSobolev.coeff_add, Pi.add_apply, coeff_derivMuOp,
      coeff_absPlusMuOp, coeff_compS, hcomp1, hp, sub_neg_eq_add]
    rw [show ((n - 1 : ℤ) : ℂ) + ((μ + 1 : ℝ) : ℂ) = (n : ℂ) + (μ : ℂ) by push_cast; ring,
      show ((n - 1 : ℤ) : ℝ) + (μ + 1) = (n : ℝ) + μ by push_cast; ring, sub_add_cancel]
  · have hcomp0 : CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (compS 1 0 (CircleSobolev.shift (-1) u)) = CircleSobolev.shift (-1)
          (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (compS 1 0 u)) :=
      CircleSobolev.ext <| funext fun _ ↦ by simp
    have ha := hM (s := 0) (by norm_num) (S.a ε)
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (compS 1 0 u)) n
    have hd : CircleSobolev.shift 1 (derivMuOp ((μ + 1 : ℝ) : ℂ)
        (compS 1 1 (CircleSobolev.shift (-1) u))) = derivMuOp (μ : ℂ) (compS 1 1 u) :=
      CircleSobolev.ext <| funext fun _ ↦ by simp [sub_neg_eq_add]
    have hp := hM (s := 0) (by norm_num) (S.p ε) (derivMuOp (μ : ℂ) (compS 1 1 u)) n
    simp only [CircleSobolev.coeff_shift] at ha hp
    have hshiftd : derivMuOp ((μ + 1 : ℝ) : ℂ) (compS 1 1 (CircleSobolev.shift (-1) u)) =
        CircleSobolev.shift (-1) (derivMuOp (μ : ℂ) (compS 1 1 u)) := by rw [← hd]; simp
    rw [LOp_def, LOp_def, BOp_def, BOp_def]
    simp only [CircleSobolev.coeff_shift, ContinuousLinearMap.coe_comp, Function.comp_apply,
      coeff_cJX, cJ2_apply_one, coeff_blockMatOp_zero, add_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, neg_apply, CircleSobolev.coeff_add, CircleSobolev.coeff_neg,
      CircleSobolev.coeff_inclusion, Pi.add_apply, Pi.neg_apply, coeff_compS, hcomp0, ha,
      hshiftd, hp]
    simp [sub_neg_eq_add]

private theorem resolventSet_conj_general (S : StokesWaveFamily) (μ₁ μ₂ ε : ℝ)
    (φ : ℂ →+* ℂ) (hφ : ∀ c : ℂ, φ (φ c) = c)
    (SX SXinv : XSpace →L[ℝ] XSpace) (SY SYinv : YSpace →L[ℝ] YSpace)
    (hSX_smul : ∀ (c : ℂ) (x : XSpace), SX (c • x) = φ c • SX x)
    (hSXinv_smul : ∀ (c : ℂ) (x : XSpace), SXinv (c • x) = φ c • SXinv x)
    (hSX_inv : ∀ x : XSpace, SX (SXinv x) = x)
    (hXY : ∀ u : YSpace, inclYX (SY u) = SX (inclYX u))
    (hXY' : ∀ u : YSpace, inclYX (SYinv u) = SXinv (inclYX u))
    (hL : ∀ u : YSpace, SX (LOp S μ₁ ε u) = LOp S μ₂ ε (SY u))
    (hL' : ∀ u : YSpace, LOp S μ₁ ε (SYinv u) = SXinv (LOp S μ₂ ε u))
    {lam : ℂ} (h : lam ∈ (LUnbounded S μ₁ ε).resolventSet) :
    φ lam ∈ (LUnbounded S μ₂ ε).resolventSet := by
  obtain ⟨R, hR⟩ := (LinearPMap.mem_resolventSet_iff).1 h
  let R' : XSpace →L[ℂ] XSpace := LinearMap.mkContinuous
    { toFun := fun y ↦ SX (R (SXinv y))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun c x ↦ by simp [hSXinv_smul, hSX_smul, hφ] }
    (‖SX‖ * ‖R‖ * ‖SXinv‖) fun y ↦ (SX.le_opNorm _).trans <|
      (mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans <| mul_le_mul_of_nonneg_left
        (SXinv.le_opNorm _) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
  have hR' (y : XSpace) : R' y = SX (R (SXinv y)) := rfl
  refine LinearPMap.mem_resolventSet_iff.2 ⟨R', ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩⟩
  · obtain ⟨u, hu⟩ := (mem_domain_LUnbounded S μ₁ ε _).1 (hR.mem_domain (SXinv y))
    exact (mem_domain_LUnbounded S μ₂ ε _).2 ⟨SY u, by rw [hR', hXY, hu]⟩
  · obtain ⟨u, hu⟩ := (mem_domain_LUnbounded S μ₁ ε _).1 (hR.mem_domain (SXinv y))
    have hru : R' y = inclYX (SY u) := by rw [hR', ← hu, hXY]
    have hsm := hR.smul_sub_apply (SXinv y)
    rw [show (⟨R (SXinv y), hR.mem_domain (SXinv y)⟩ : (LUnbounded S μ₁ ε).domain) =
      ⟨inclYX u, (mem_domain_LUnbounded S μ₁ ε _).2 ⟨u, rfl⟩⟩ from Subtype.ext hu.symm,
      LUnbounded_apply] at hsm
    rw [show (⟨R' y, _⟩ : (LUnbounded S μ₂ ε).domain) =
      ⟨inclYX (SY u), (mem_domain_LUnbounded S μ₂ ε _).2 ⟨SY u, rfl⟩⟩ from Subtype.ext hru,
      LUnbounded_apply, ← hL u, hR', ← hSX_smul, ← map_sub, hsm, hSX_inv]
  · obtain ⟨u, hu⟩ := (mem_domain_LUnbounded S μ₂ ε _).1 x.2
    obtain rfl : x = ⟨inclYX u, (mem_domain_LUnbounded S μ₂ ε _).2 ⟨u, rfl⟩⟩ :=
      Subtype.ext hu.symm
    have hleft := hR.apply_smul_sub
      ⟨inclYX (SYinv u), (mem_domain_LUnbounded S μ₁ ε _).2 ⟨SYinv u, rfl⟩⟩
    rw [LUnbounded_apply] at hleft
    rw [LUnbounded_apply, hR', show SXinv (φ lam • inclYX u - LOp S μ₂ ε u) =
      lam • inclYX (SYinv u) - LOp S μ₁ ε (SYinv u) by
        rw [map_sub, hSXinv_smul, hφ, hXY', hL']]
    exact (congrArg SX hleft).trans (by dsimp; rw [hXY', hSX_inv])

/-- Remark `Brillouin` (conjugation symmetry): `σ(L_{-μ,ε}) = conj(σ(L_{μ,ε}))`. -/
theorem conj_mem_spectrum_neg (S : StokesWaveFamily) (μ ε : ℝ) (lam : ℂ) :
    lam ∈ (LUnbounded S (-μ) ε).spectrum ↔ star lam ∈ (LUnbounded S μ ε).spectrum := by
  simp only [LinearPMap.mem_spectrum_iff, not_iff_not]
  have step (μ' : ℝ) {z : ℂ} (hz : z ∈ (LUnbounded S (-μ') ε).resolventSet) :
      star z ∈ (LUnbounded S μ' ε).resolventSet :=
    resolventSet_conj_general S (-μ') μ' ε (starRingEnd ℂ) star_star
      (conjModeS 0) (conjModeS 0) (conjModeS 1) (conjModeS 1)
      (conjMode_smul 0) (conjMode_smul 0) (conjMode_conjMode 0) conjMode_inclYX conjMode_inclYX
      (fun u ↦ by simpa using (LOp_conjMode S (-μ') ε u).symm)
      (fun u ↦ by simpa using LOp_conjMode S μ' ε u) hz
  refine ⟨step μ, fun h ↦ ?_⟩
  have h' := step (-μ) (by rwa [neg_neg])
  rwa [star_star] at h'

/-- Remark `Brillouin` (1-periodicity): `σ(L_{μ + 1, ε}) = σ(L_{μ, ε})`. -/
theorem spectrum_add_one (S : StokesWaveFamily) (μ ε : ℝ) :
    (LUnbounded S (μ + 1) ε).spectrum = (LUnbounded S μ ε).spectrum := by
  ext lam; simp only [LinearPMap.mem_spectrum_iff, not_iff_not]
  have hXY (k : ℤ) (u : YSpace) : inclYX (CircleSobolev.shift k u) =
      (CircleSobolev.shift k : XSpace →L[ℂ] XSpace) (inclYX u) := by
    simp [inclYX_def, CircleSobolev.inclusion_shift]
  have hL1 (u : YSpace) :
      (CircleSobolev.shift 1 : XSpace →L[ℂ] XSpace) (LOp S (μ + 1) ε u) =
        LOp S μ ε (CircleSobolev.shift 1 u) := by
    simpa only [CircleSobolev.shift_shift, neg_add_cancel, CircleSobolev.shift_zero] using
      LOp_shift_one S μ ε (CircleSobolev.shift 1 u)
  have hL2 (u : YSpace) :
      LOp S (μ + 1) ε (CircleSobolev.shift (-1) u) =
        (CircleSobolev.shift (-1) : XSpace →L[ℂ] XSpace) (LOp S μ ε u) := by
    rw [← LOp_shift_one S μ ε u]; simp
  refine ⟨fun h ↦ resolventSet_conj_general S (μ + 1) μ ε (RingHom.id ℂ) (fun _ ↦ rfl)
    ((CircleSobolev.shift 1).restrictScalars ℝ) ((CircleSobolev.shift (-1)).restrictScalars ℝ)
    ((CircleSobolev.shift 1).restrictScalars ℝ) ((CircleSobolev.shift (-1)).restrictScalars ℝ)
    (fun c x ↦ (CircleSobolev.shift 1).map_smul c x)
    (fun c x ↦ (CircleSobolev.shift (-1)).map_smul c x) (fun x ↦ by simp) (hXY 1) (hXY (-1))
    hL1 hL2 h,
    fun h ↦ resolventSet_conj_general S μ (μ + 1) ε (RingHom.id ℂ) (fun _ ↦ rfl)
    ((CircleSobolev.shift (-1)).restrictScalars ℝ) ((CircleSobolev.shift 1).restrictScalars ℝ)
    ((CircleSobolev.shift (-1)).restrictScalars ℝ) ((CircleSobolev.shift 1).restrictScalars ℝ)
    (fun c x ↦ (CircleSobolev.shift (-1)).map_smul c x)
    (fun c x ↦ (CircleSobolev.shift 1).map_smul c x) (fun x ↦ by simp) (hXY (-1)) (hXY 1)
    (fun u ↦ (hL2 u).symm) (fun u ↦ (hL1 u).symm) h⟩

end Papers.arxiv_2401_14689

end
