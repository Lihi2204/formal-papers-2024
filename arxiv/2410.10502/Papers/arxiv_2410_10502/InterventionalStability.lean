module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10502.Defs
public import Papers.arxiv_2410_10502.VARPoly
public import PaperLib.Combinatorics.Digraph.Acyclic

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interventional Stability of VAR(p): Additive, Inverted Pendulum, and Triangular Cases

Formalizes the interventional stability analysis from `arXiv:2410.10502v1`
(`Sections/04-interventions.tex` §4.2 and `appendices/B-svar-properties.tex` §B.2):

1. **Additive stability preservation**: `VectorAR.isStable_congr_lag`,
   `VectorAR.isStable_with_intercept`, and `AdditiveIntervention.isIntervenedSolution_iff`.
2. **Inverted pendulum**: `pendulumVAR_isStable`, instability under
   forcing `F = 1` on `X^{(1)}` (`not_isStable_forcing_pendulum_zero_one`), and stability under all
   `F ≥ 0` on `X^{(2)}` (`isStable_forcing_pendulum_one`).
3. **Strictly lower-triangular (acyclic) `VAR(p)`**: finite `MA` bound (`irf_eq_zero` for
   `l > p * (|ι| - 1)`), acyclicity, and stability preserved under every forcing intervention.
4. **Sharp lower-triangular `p ≤ 2` forcing stability**:
   `ForcingIntervention.isStable_toIntervenedVAR_of_lowerTriangular_le_two`.

## Main declarations

- `Papers.arxiv_2410_10502.VectorAR.isStable_congr_lag`
- `Papers.arxiv_2410_10502.pendulumVAR`,
  `Papers.arxiv_2410_10502.pendulumVAR_isStable`,
  `Papers.arxiv_2410_10502.not_isStable_forcing_pendulum_zero_one`,
  `Papers.arxiv_2410_10502.isStable_forcing_pendulum_one`
- `Papers.arxiv_2410_10502.ForcingIntervention.toIntervenedVAR_acyclic_stable_finite_irf`
- `Papers.arxiv_2410_10502.ForcingIntervention.isStable_toIntervenedVAR_of_lowerTriangular_le_two`

## Source correspondence

- `Sections/04-interventions.tex`: Section 4.2.
- `appendices/B-svar-properties.tex`: Section B.2.

## Formalization Notes

In `appendices/B-svar-properties.tex` §B.2, the proof
that lower-triangular stable `VAR(p)` models remain stable under forcing interventions treats the
diagonal characteristic polynomials `p_i(z)` as real-valued positive functions on `|z| < |z_{min}|`;
this holds for `p ≤ 2` (`ForcingIntervention.isStable_toIntervenedVAR_of_lowerTriangular_le_two`),
whereas complex roots can cross into the unit disk when `p ≥ 3` (see `Errata.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped BigOperators Matrix

namespace Papers.arxiv_2410_10502

section Additive
variable {ι : Type*}

/-- Stability depends only on the autoregressive lag matrices `V.lag`. -/
theorem VectorAR.isStable_congr_lag [Fintype ι] [DecidableEq ι] {p : ℕ}
    {V W : VectorAR ι p} (hlag : V.lag = W.lag) : V.IsStable ↔ W.IsStable := by
  have heval (z : ℂ) : V.evalLagMatrix z = W.evalLagMatrix z := by ext i j; simp [hlag]
  simp [VectorAR.isStable_iff, heval]

/-- Shifting the intercept of a `VAR(p)` model (as under an additive intervention) preserves
stability. -/
theorem VectorAR.isStable_with_intercept [Fintype ι] [DecidableEq ι] {p : ℕ}
    (V : VectorAR ι p) (ν' : EuclideanSpace ℝ ι) :
    ({ V with intercept := ν' } : VectorAR ι p).IsStable ↔ V.IsStable :=
  VectorAR.isStable_congr_lag rfl

/-- An additive intervention `I_a` on `V` is equivalent to `V` driven by the shifted noise
`u_t + 1_{t ≥ t_I} F`, leaving the lag polynomial `A(z)` unchanged. -/
theorem AdditiveIntervention.isIntervenedSolution_iff [Fintype ι] [DecidableEq ι] {p : ℕ}
    (I : AdditiveIntervention ι) (V : VectorAR ι p) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X u : ℤ → Ω → EuclideanSpace ℝ ι} :
    I.IsIntervenedSolution V P X u ↔
      V.IsSolution P X (fun t ω ↦ u t ω + if I.startTime ≤ t then I.force else 0) :=
  forall_congr' fun _ ↦ eventually_congr (Eventually.of_forall fun _ ↦ by rw [add_assoc])

end Additive

section Pendulum

/-- Transition matrix `A_1 = √2 * [[0, -0.5], [0.5, 1]]` of the inverted pendulum model
(`eq:pendulum_matrix`). -/
def pendulumMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.sqrt 2 • Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else -(1 / 2 : ℝ)) else (if j = 0 then (1 / 2 : ℝ) else 1)

@[simp] lemma pendulumMatrix_apply (i j : Fin 2) :
    pendulumMatrix i j = Real.sqrt 2 * (if i = 0 then (if j = 0 then 0 else -(1 / 2 : ℝ))
      else (if j = 0 then (1 / 2 : ℝ) else 1)) := rfl

/-- Two-dimensional `VAR(1)` model of the inverted pendulum (`eq:pendulum_matrix`). -/
def pendulumVAR : VectorAR (Fin 2) 1 where
  intercept := 0
  lag _ := pendulumMatrix

@[simp] lemma pendulumVAR_lag (k : Fin 1) : pendulumVAR.lag k = pendulumMatrix := rfl

private lemma complex_sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The un-intervened inverted pendulum `VAR(1)` model is stable (`z_{1,2} = √2 > 1`). -/
theorem pendulumVAR_isStable : pendulumVAR.IsStable := by
  intro z hz
  have hdet : (pendulumVAR.evalLagMatrix z).det = (1 - (Real.sqrt 2 / 2 : ℂ) * z) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [VectorAR.evalLagMatrix_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Fin.val_zero, zero_add, pow_one, pendulumVAR_lag, pendulumMatrix_apply]
    norm_num; ring_nf
  rw [hdet]; refine pow_ne_zero 2 fun h0 ↦ ?_
  have hmul : (Real.sqrt 2 / 2 : ℂ) * z = 1 := (sub_eq_zero.mp h0).symm
  have hnorm : ‖(Real.sqrt 2 / 2 : ℂ)‖ * ‖z‖ = 1 := by rw [← norm_mul, hmul, norm_one]
  have hsn : ‖(Real.sqrt 2 / 2 : ℂ)‖ = Real.sqrt 2 / 2 := by
    rw [show (Real.sqrt 2 / 2 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hsn] at hnorm
  have hlt : Real.sqrt 2 / 2 < 1 := by
    have : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  linarith [mul_le_of_le_one_right (show (0 : ℝ) ≤ Real.sqrt 2 / 2 by positivity) hz]

/-- Forcing intervention on coordinate `0` (cart position) of the inverted pendulum with
strength `F = 1`. -/
def forcingPendulumZeroOne : ForcingIntervention (Fin 2) where
  startTime := 0
  force := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 0
  target := 0
  force_nonneg i := by fin_cases i <;> norm_num

@[simp] lemma forcingPendulumZeroOne_force (i : Fin 2) :
    forcingPendulumZeroOne.force i = if i = 0 then 1 else 0 := rfl

private lemma det_toIntervenedVAR_evalLagMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} (I : ForcingIntervention ι) (V : VectorAR ι p) (z : ℂ) :
    ((I.toIntervenedVAR V).evalLagMatrix z).det =
      ((I.diagScale⁻¹).map Complex.ofReal).det *
        (V.evalLagMatrix z + Matrix.diagonal fun i ↦ (I.force i : ℂ)).det := by
  have hlag : ∀ k : Fin p, (I.toIntervenedVAR V).lag k = I.diagScale⁻¹ * V.lag k := fun _ ↦ rfl
  have hinv_c : (I.diagScale⁻¹).map Complex.ofReal =
      Matrix.diagonal fun i ↦ ((1 + (I.force i : ℂ))⁻¹) := by
    ext i j; rw [I.diagScale_inv_eq]; simp [Matrix.diagonal_apply]; split_ifs <;> simp
  have hmat : (I.toIntervenedVAR V).evalLagMatrix z = (I.diagScale⁻¹).map Complex.ofReal *
      (V.evalLagMatrix z + Matrix.diagonal fun i ↦ (I.force i : ℂ)) := by
    ext i j; rw [hinv_c, Matrix.diagonal_mul]
    simp only [VectorAR.evalLagMatrix_apply, hlag, I.diagScale_inv_eq, Matrix.diagonal_mul,
      Matrix.add_apply, Matrix.diagonal_apply, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_one]
    have hpos : (1 + (I.force i : ℂ)) ≠ 0 := by
      exact_mod_cast (by linarith [I.force_nonneg i] : 1 + I.force i ≠ 0)
    have hsum : (∑ k : Fin p, z ^ ((k : ℕ) + 1) * ((1 + (I.force i : ℂ))⁻¹ * (V.lag k i j : ℂ))) =
        (1 + (I.force i : ℂ))⁻¹ * ∑ k : Fin p, z ^ ((k : ℕ) + 1) * (V.lag k i j : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [hsum]; field_simp [hpos]; ring
    · simp only [hij, ↓reduceIte, add_zero]; rw [hsum]; ring
  rw [hmat, Matrix.det_mul]

private lemma isUnit_det_diagScale_inv_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : ForcingIntervention ι) : ((I.diagScale⁻¹).map Complex.ofReal).det ≠ 0 := by
  have h : ((I.diagScale⁻¹).map Complex.ofReal).det = ((I.diagScale⁻¹.det : ℝ) : ℂ) := by
    change (Complex.ofRealHom.mapMatrix I.diagScale⁻¹).det = _; rw [← RingHom.map_det]; rfl
  rw [h]; exact_mod_cast (I.diagScale.isUnit_nonsing_inv_det I.isUnit_det_diagScale).ne_zero

/-- Intervening on coordinate `0` of the inverted pendulum with `F = 1` destabilizes the
system (`z_- = 2√2 - 2 < 1`). -/
theorem not_isStable_forcing_pendulum_zero_one :
    ¬ (forcingPendulumZeroOne.toIntervenedVAR pendulumVAR).IsStable := by
  intro hstab
  let z₀ : ℂ := ((2 * Real.sqrt 2 - 2 : ℝ) : ℂ)
  have h1s : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hnorm : ‖z₀‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hne := hstab z₀ hnorm
  rw [det_toIntervenedVAR_evalLagMatrix] at hne
  have hdet0 : (pendulumVAR.evalLagMatrix z₀ +
      Matrix.diagonal fun i ↦ (forcingPendulumZeroOne.force i : ℂ)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, VectorAR.evalLagMatrix_apply, Matrix.diagonal_apply,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Fin.val_zero,
      zero_add, pow_one, pendulumVAR_lag, pendulumMatrix_apply, forcingPendulumZeroOne_force,
      ↓reduceIte, Complex.ofReal_one]
    norm_num [z₀]; ring_nf
    rw [show (Real.sqrt 2 : ℂ) ^ 4 = ((Real.sqrt 2 : ℂ) ^ 2) ^ 2 by ring,
      show (Real.sqrt 2 : ℂ) ^ 3 = (Real.sqrt 2 : ℂ) ^ 2 * (Real.sqrt 2 : ℂ) by ring,
      complex_sqrt_two_sq]; ring
  exact hne (by rw [hdet0, mul_zero])

/-- Forcing intervention on coordinate `1` (pendulum angle) of the inverted pendulum with
strength `F ≥ 0`. -/
def forcingPendulumOne (F : ℝ) (hF : 0 ≤ F) : ForcingIntervention (Fin 2) where
  startTime := 0
  force := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 1 then F else 0
  target := 0
  force_nonneg i := by fin_cases i <;> simp [hF]

@[simp] lemma forcingPendulumOne_force (F : ℝ) (hF : 0 ≤ F) (i : Fin 2) :
    (forcingPendulumOne F hF).force i = if i = 1 then F else 0 := rfl

/-- Intervening on coordinate `1` of the inverted pendulum preserves stability for every
nonnegative forcing strength `F ≥ 0`. -/
theorem isStable_forcing_pendulum_one (F : ℝ) (hF : 0 ≤ F) :
    ((forcingPendulumOne F hF).toIntervenedVAR pendulumVAR).IsStable := by
  intro z hz; rw [det_toIntervenedVAR_evalLagMatrix]
  refine mul_ne_zero (isUnit_det_diagScale_inv_complex _) ?_
  have hdet : (pendulumVAR.evalLagMatrix z +
      Matrix.diagonal fun i ↦ ((forcingPendulumOne F hF).force i : ℂ)).det =
      ((z - (Real.sqrt 2 : ℂ)) ^ 2 + ((2 * F : ℝ) : ℂ)) / 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, VectorAR.evalLagMatrix_apply, Matrix.diagonal_apply,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Fin.val_zero,
      zero_add, pow_one, pendulumVAR_lag, pendulumMatrix_apply, forcingPendulumOne_force]
    norm_num; ring_nf; rw [complex_sqrt_two_sq]; ring
  rw [hdet]; intro hzero
  have hquad : (z - (Real.sqrt 2 : ℂ)) ^ 2 = -((2 * F : ℝ) : ℂ) :=
    eq_neg_of_add_eq_zero_left (by linear_combination 2 * hzero)
  have him := congrArg Complex.im hquad
  simp only [sq, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, Complex.neg_im, neg_zero] at him
  have hnorm_gt : 1 < ‖z‖ := by
    rcases mul_eq_zero.mp (show 2 * (z.re - Real.sqrt 2) * z.im = 0 by linarith) with h1 | him0
    · rw [Complex.norm_def, Real.lt_sqrt (by norm_num), Complex.normSq_apply,
        show z.re = Real.sqrt 2 by linarith]
      nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num), mul_self_nonneg z.im]
    · have hre_eq := congrArg Complex.re hquad
      simp only [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, him0, mul_zero, Complex.neg_re] at hre_eq
      have hsq0 : (z.re - Real.sqrt 2) * (z.re - Real.sqrt 2) = 0 := by
        linarith [mul_self_nonneg (z.re - Real.sqrt 2)]
      have hre : z.re = Real.sqrt 2 := by rcases mul_eq_zero.mp hsq0 with h | h <;> linarith
      rw [Complex.norm_def, Real.lt_sqrt (by norm_num), Complex.normSq_apply, hre, him0]
      nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  linarith

end Pendulum

section LowerTriangular

/-- Acyclicity of `V.causalGraph` when all lag matrices are strictly lower triangular
(`i ≤ j → V.lag k i j = 0`). -/
theorem VectorAR.causalGraph_isAcyclic_of_strictLowerTriangular {ι : Type*} [LinearOrder ι]
    {p : ℕ} (V : VectorAR ι p)
    (hstrict : ∀ k : Fin p, ∀ i j : ι, i ≤ j → V.lag k i j = 0) : V.causalGraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_linearOrder]
  refine ⟨‹LinearOrder ι›, fun u v huv ↦ ?_⟩
  rw [VectorAR.causalGraph_adj] at huv; obtain ⟨k, hk⟩ := huv
  by_contra hle; push Not at hle; exact hk (hstrict k v u hle)

/-- Every strictly lower-triangular `VAR(p)` model is stable (`det A(z) = 1` for all `z`). -/
theorem VectorAR.isStable_of_strictLowerTriangular {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {p : ℕ} (V : VectorAR ι p)
    (hstrict : ∀ k : Fin p, ∀ i j : ι, i ≤ j → V.lag k i j = 0) : V.IsStable := by
  intro z _
  have hlow : (V.evalLagMatrix z).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    simp only [VectorAR.evalLagMatrix_apply, hij'.ne, ↓reduceIte, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hstrict k i j hij'.le]
  have hdiag : ∀ i : ι, (V.evalLagMatrix z) i i = 1 := fun i ↦ by
    simp only [VectorAR.evalLagMatrix_apply, ↓reduceIte, sub_eq_self]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hstrict k i i le_rfl]
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  simp only [hdiag, Finset.prod_const_one, ne_eq, one_ne_zero, not_false_eq_true]

/-- For `p = 0`, all positive-lag impulse response matrices vanish identically. -/
theorem VectorAR.irf_eq_zero_of_p_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : VectorAR ι 0) {l : ℕ} (hl : 1 ≤ l) : V.irf l = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = m + 1 := ⟨l - 1, by omega⟩
  rw [VectorAR.irf_succ]; simp

private lemma strictLowerTriangular_irf_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {p : ℕ} (V : VectorAR ι p)
    (hstrict : ∀ k : Fin p, ∀ i j : ι, i ≤ j → V.lag k i j = 0) :
    ∀ (l : ℕ) (i j : ι), (V.irf l) i j ≠ 0 →
      j ≤ i ∧ l ≤ p * ((Finset.univ.filter (· < i)).card - (Finset.univ.filter (· < j)).card) := by
  let rank : ι → ℕ := fun i ↦ (Finset.univ.filter (· < i)).card
  have hrank_lt {a b : ι} (hab : a < b) : rank a < rank b := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.trans hab⟩
    · have ha : a ∈ Finset.univ.filter (· < b) := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
      rw [← heq, Finset.mem_filter] at ha; exact lt_irrefl a ha.2
  intro l; induction l using Nat.strong_induction_on with
  | ind l ih =>
    cases l with
    | zero =>
      intro i j hij; rw [VectorAR.irf_zero] at hij
      by_cases hne : i = j
      · subst hne; simp
      · simp [hne] at hij
    | succ m =>
      intro i j hij; rw [VectorAR.irf_succ] at hij; simp only [Matrix.sum_apply, ne_eq] at hij
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
      split_ifs at hk with hk_le
      · simp only [Matrix.mul_apply, ne_eq] at hk
        obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
        obtain ⟨hirf, hlag⟩ := mul_ne_zero_iff.mp hu
        have hlt_ju : j < u := by
          by_contra hle; push Not at hle; exact hlag (hstrict k u j hle)
        obtain ⟨hui, hbound⟩ := ih (m + 1 - ((k : ℕ) + 1)) (by omega) i u hirf
        have hrank_ju : rank j < rank u := hrank_lt hlt_ju
        have hrank_ui : rank u ≤ rank i := hui.eq_or_lt.elim (· ▸ le_rfl) (hrank_lt · |>.le)
        refine ⟨hlt_ju.le.trans hui, ?_⟩
        calc m + 1 = (m + 1 - ((k : ℕ) + 1)) + ((k : ℕ) + 1) := by omega
          _ ≤ p * (rank i - rank u) + p := Nat.add_le_add hbound k.isLt
          _ = p * (rank i - rank u + 1) := by ring
          _ ≤ p * (rank i - rank j) := Nat.mul_le_mul_left p (by omega)
      · contradiction

/-- Finite `MA` representation for strictly lower-triangular `VAR(p)`:
`Φ_l = 0` for every `l > p * (|ι| - 1)`. -/
theorem VectorAR.irf_eq_zero_of_strictLowerTriangular {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {p : ℕ} (V : VectorAR ι p)
    (hstrict : ∀ k : Fin p, ∀ i j : ι, i ≤ j → V.lag k i j = 0)
    {l : ℕ} (hl : p * (Fintype.card ι - 1) < l) : V.irf l = 0 := by
  ext i j; by_contra hne
  simp only [Matrix.zero_apply] at hne
  obtain ⟨_, hbd⟩ := strictLowerTriangular_irf_support V hstrict l i j hne
  have hlt : (Finset.univ.filter (· < i)).card < Fintype.card ι := by
    refine Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun huniv ↦ ?_)
    have hi : i ∈ Finset.univ.filter (· < i) := huniv.symm ▸ Finset.mem_univ i
    exact lt_irrefl i (Finset.mem_filter.mp hi).2
  have hle : p * ((Finset.univ.filter (· < i)).card - (Finset.univ.filter (· < j)).card) ≤
      p * (Fintype.card ι - 1) := Nat.mul_le_mul_left p (by omega)
  omega

/-- Forcing intervention preserves strict lower triangularity of all lag matrices. -/
theorem ForcingIntervention.toIntervenedVAR_strictLowerTriangular {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {p : ℕ} (I : ForcingIntervention ι) (V : VectorAR ι p)
    (hstrict : ∀ k : Fin p, ∀ i j : ι, i ≤ j → V.lag k i j = 0) :
    ∀ k : Fin p, ∀ i j : ι, i ≤ j → (I.toIntervenedVAR V).lag k i j = 0 := fun k i j hij ↦ by
  have hlag : (I.toIntervenedVAR V).lag k = I.diagScale⁻¹ * V.lag k := rfl
  rw [hlag, I.diagScale_inv_eq, Matrix.diagonal_mul]; simp [hstrict k i j hij]

/-- Forcing intervention preserves acyclicity, stability, and finite `MA` length for strictly
lower-triangular `VAR(p)` models. -/
theorem ForcingIntervention.toIntervenedVAR_acyclic_stable_finite_irf {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {p : ℕ} (I : ForcingIntervention ι) (V : VectorAR ι p)
    (hstrict : ∀ k : Fin p, ∀ i j : ι, i ≤ j → V.lag k i j = 0) :
    (I.toIntervenedVAR V).causalGraph.IsAcyclic ∧ (I.toIntervenedVAR V).IsStable ∧
      ∀ l : ℕ, p * (Fintype.card ι - 1) < l → (I.toIntervenedVAR V).irf l = 0 :=
  have hs := I.toIntervenedVAR_strictLowerTriangular V hstrict
  ⟨(I.toIntervenedVAR V).causalGraph_isAcyclic_of_strictLowerTriangular hs,
    (I.toIntervenedVAR V).isStable_of_strictLowerTriangular hs,
    fun _ hl ↦ (I.toIntervenedVAR V).irf_eq_zero_of_strictLowerTriangular hs hl⟩

/-- For any lower-triangular `VAR(p)` (`i < j → V.lag k i j = 0`), the determinantal
polynomial factors as the product of its diagonal polynomials `1 - ∑ k, A_k[i, i] z^k`. -/
theorem VectorAR.det_evalLagMatrix_of_lowerTriangular {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {p : ℕ} (V : VectorAR ι p)
    (hlow : ∀ k : Fin p, ∀ i j : ι, i < j → V.lag k i j = 0) (z : ℂ) :
    (V.evalLagMatrix z).det =
      ∏ i : ι, (1 - ∑ k : Fin p, (V.lag k i i : ℂ) * z ^ ((k : ℕ) + 1)) := by
  have hlt : (V.evalLagMatrix z).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    simp only [VectorAR.evalLagMatrix_apply, hij'.ne, ↓reduceIte, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [hlow k i j hij']
  rw [Matrix.det_of_isLowerTriangular _ hlt]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [VectorAR.evalLagMatrix_apply, ↓reduceIte]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma abs_quad_coeff_lt_one {a₁ a₂ : ℝ}
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 → 1 - (a₁ : ℂ) * w - (a₂ : ℂ) * w ^ 2 ≠ 0) : |a₂| < 1 := by
  by_cases ha₂ : a₂ = 0
  · simp [ha₂]
  let q : Polynomial ℂ := Polynomial.C (-(a₂ : ℂ)) * Polynomial.X ^ 2 +
    Polynomial.C (-(a₁ : ℂ)) * Polynomial.X + Polynomial.C 1
  have ha₂c : -(a₂ : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr ha₂
  have hsplits : q.Splits := IsAlgClosed.splits q
  obtain ⟨r₁, r₂, hr⟩ := Multiset.card_eq_two.mp
    (by rw [Polynomial.splits_iff_card_roots.mp hsplits, Polynomial.natDegree_quadratic ha₂c])
  have hroot_gt (r : ℂ) (hmem : r ∈ q.roots) : 1 < ‖r‖ := by
    by_contra hle; push Not at hle
    have hqr : q.eval r = 0 := Polynomial.isRoot_of_mem_roots hmem
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at hqr
    exact h r hle (by linear_combination hqr)
  have hev0 := hsplits.eval_eq_prod_roots 0
  rw [show q.eval 0 = 1 by simp [q], Polynomial.leadingCoeff_quadratic ha₂c, hr] at hev0
  have hnorm : (1 : ℝ) = |a₂| * ‖r₁‖ * ‖r₂‖ := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc] using congrArg norm hev0
  have hr₁ : 1 < ‖r₁‖ := hroot_gt r₁ (by rw [hr]; simp)
  have hr₂ : 1 < ‖r₂‖ := hroot_gt r₂ (by rw [hr]; simp)
  have ha₂_pos : 0 < |a₂| := abs_pos.mpr ha₂
  nlinarith [lt_mul_of_one_lt_right ha₂_pos hr₁,
    lt_mul_of_one_lt_right (mul_pos ha₂_pos (zero_lt_one.trans hr₁)) hr₂]

private lemma quad_forcing_ne_zero {a₁ a₂ F : ℝ} (hF : 0 ≤ F)
    (h : ∀ w : ℂ, ‖w‖ ≤ 1 → 1 - (a₁ : ℂ) * w - (a₂ : ℂ) * w ^ 2 ≠ 0)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : (1 + (F : ℂ)) - (a₁ : ℂ) * z - (a₂ : ℂ) * z ^ 2 ≠ 0 := by
  intro h0
  have ha₂ : |a₂| < 1 := abs_quad_coeff_lt_one h
  have him := congrArg Complex.im h0
  simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, add_zero,
    Complex.mul_im, Complex.ofReal_re, zero_mul, sq, Complex.mul_re, zero_sub,
    Complex.zero_im] at him
  rcases mul_eq_zero.mp (show z.im * (a₁ + 2 * a₂ * z.re) = 0 by linarith) with him0 | hlin
  · let f : ℝ → ℝ := fun t ↦ 1 - a₁ * t - a₂ * t ^ 2
    have hf_cont : Continuous f := by fun_prop
    have hf_ne (t : ℝ) (ht : |t| ≤ 1) (hft : f t = 0) : False :=
      h (t : ℂ) (by simpa [Complex.norm_real] using ht)
        (by rw [show 1 - (a₁ : ℂ) * (t : ℂ) - (a₂ : ℂ) * (t : ℂ) ^ 2 = ((f t : ℝ) : ℂ) by
              simp [f], hft, Complex.ofReal_zero])
    have hzre_le : |z.re| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (Complex.abs_re_le_norm z).trans hz
    have hf_pos : 0 < f z.re := by
      by_contra hle; push Not at hle
      have hf0 : f 0 = 1 := by simp [f]
      rcases le_total 0 z.re with hzpos | hzneg
      · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hzpos hf_cont.continuousOn ⟨hle, by linarith⟩
        exact hf_ne c (abs_le.mpr ⟨by linarith [hc.1, (abs_le.mp hzre_le).1],
          hc.2.trans (abs_le.mp hzre_le).2⟩) hfc
      · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hzneg hf_cont.continuousOn ⟨hle, by linarith⟩
        exact hf_ne c (abs_le.mpr ⟨(abs_le.mp hzre_le).1.trans hc.1,
          by linarith [hc.2, (abs_le.mp hzre_le).2]⟩) hfc
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero, sq, him0, mul_zero, Complex.zero_re] at hre
    have : f z.re + F = 1 + F - a₁ * z.re - a₂ * (z.re * z.re) := by simp [f]; ring
    linarith
  · have ha₁ : a₁ = -2 * a₂ * z.re := by linarith
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero, sq, Complex.zero_re] at hre
    have hns : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    have hsum : 1 + F + a₂ * ‖z‖ ^ 2 = 0 := by rw [← hns, ha₁] at *; linarith
    have hle1 : -a₂ * ‖z‖ ^ 2 ≤ |a₂| * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_le_abs a₂) (sq_nonneg _)
    have hlt1 : |a₂| * ‖z‖ ^ 2 < 1 :=
      (mul_le_of_le_one_right (abs_nonneg a₂) (by nlinarith [norm_nonneg z])).trans_lt ha₂
    linarith

/-- Repaired sharp forcing-stability theorem (`appendices/B-svar-properties.tex` §B.2):
every stable lower-triangular `VAR(p)` model with `p ≤ 2` remains stable under any forcing
intervention `I`. -/
theorem ForcingIntervention.isStable_toIntervenedVAR_of_lowerTriangular_le_two
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {p : ℕ}
    (I : ForcingIntervention ι) (V : VectorAR ι p)
    (hlow : ∀ k : Fin p, ∀ i j : ι, i < j → V.lag k i j = 0)
    (hV : V.IsStable) (hp : p ≤ 2) : (I.toIntervenedVAR V).IsStable := by
  have hlowI : ∀ k : Fin p, ∀ i j : ι, i < j → (I.toIntervenedVAR V).lag k i j = 0 :=
    fun k i j hij ↦ by
      have hlag : (I.toIntervenedVAR V).lag k = I.diagScale⁻¹ * V.lag k := rfl
      rw [hlag, I.diagScale_inv_eq, Matrix.diagonal_mul]; simp [hlow k i j hij]
  intro z hz
  rw [VectorAR.det_evalLagMatrix_of_lowerTriangular _ hlowI z, Finset.prod_ne_zero_iff]
  intro i _ hzero
  have hlag_diag (k : Fin p) :
      (I.toIntervenedVAR V).lag k i i = (1 + I.force i)⁻¹ * V.lag k i i := by
    have hlag : (I.toIntervenedVAR V).lag k = I.diagScale⁻¹ * V.lag k := rfl
    rw [hlag, I.diagScale_inv_eq, Matrix.diagonal_mul]
  have hscale_ne : (1 + (I.force i : ℂ)) ≠ 0 := by
    exact_mod_cast (by linarith [I.force_nonneg i] : 1 + I.force i ≠ 0)
  have hdiag_obs (w : ℂ) (hw : ‖w‖ ≤ 1) :
      1 - ∑ k : Fin p, (V.lag k i i : ℂ) * w ^ ((k : ℕ) + 1) ≠ 0 := fun h0 ↦
    hV w hw (by rw [VectorAR.det_evalLagMatrix_of_lowerTriangular V hlow w]
                exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hscaled : (1 + (I.force i : ℂ)) -
      ∑ k : Fin p, (V.lag k i i : ℂ) * z ^ ((k : ℕ) + 1) = 0 := by
    have hmul := congrArg ((1 + (I.force i : ℂ)) * ·) hzero
    simp only [mul_sub, mul_one, Finset.mul_sum, hlag_diag, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one, mul_zero] at hmul
    convert hmul using 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hscale_ne, one_mul]
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hscaled
    exact hscale_ne hscaled
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.val_zero, zero_add, pow_one] at hscaled hdiag_obs
    exact quad_forcing_ne_zero (I.force_nonneg i) (a₁ := V.lag 0 i i) (a₂ := 0)
      (fun w hw ↦ by simpa using hdiag_obs w hw) hz (by simpa using hscaled)
  · have hsum2 (f : Fin 2 → ℂ) : ∑ k : Fin 2, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ :=
      Fin.sum_univ_two f
    simp only [hsum2, zero_add, pow_one] at hscaled hdiag_obs
    exact quad_forcing_ne_zero (I.force_nonneg i) (a₁ := V.lag ⟨0, by omega⟩ i i)
      (a₂ := V.lag ⟨1, by omega⟩ i i)
      (fun w hw ↦ by simpa [← sub_sub] using hdiag_obs w hw) hz (by simpa [← sub_sub] using hscaled)

end LowerTriangular

end Papers.arxiv_2410_10502
