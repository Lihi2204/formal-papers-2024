module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sowa, J. Fransson, "Nonlocal coherent
   states in an infinite array of boson sites", arXiv:2412.05991 (v1),
   https://arxiv.org/abs/2412.05991. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.LSeries.Convergence
public import Papers.arxiv_2412_05991.FockBosonArray
public import Papers.arxiv_2412_05991.NonlocalCoherentStates
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Injectivity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

/-!
# Dirichlet-Series Transform, Overcompleteness, Perron Inversion, and Dirichlet Fock Space

Formalizes the Dirichlet-series transform $\Phi_v(s) = e^{P_1(2\sigma)/2}\langle v | s\rangle$,
half-plane analyticity and injectivity, overcompleteness of nonlocal coherent states
(`dense_span_ncs`) alongside the unit-sphere raw-density counterexample, Perron's inversion
formula (`tendsto_perron_dirichletTransform`) and vertical-line totality, and the weighted
Dirichlet-series Fock space `DirichletFock = L²(ℕ₊, x_k²)` with unitary and antiunitary
equivalences and explicit creation, annihilation, and number operators under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Subsections 2.5–2.6 (`\label{S_dense}`, lines 311–367).

## Formalization Notes

- In Subsection 2.5 of `arXiv:2412.05991v1`, Theorem 1 states that for any
  infinite $S \subset \{s : \mathrm{Re}(s) > 1/2\}$ with an accumulation point, the raw set
  $\tilde{S} = \{|s\rangle : s \in S\}$ is dense in $\ell^2(\mathbb{N}_+)$. Because
  $\||s\rangle\| = 1$ for every $s$ with $\mathrm{Re}(s) > 1/2$, $0 \notin
  \overline{\tilde{S}}$, so $\tilde{S}$ itself is never dense (`not_dense_image_ncs_of_subset`,
  witnessed by `not_dense_image_ncs_witness`). The intended statement proved in lines 319–330 is
  density of the linear span $\mathrm{span}_{\mathbb{C}}(\tilde{S})$ (`dense_span_ncs`), with
  the accumulation point lying inside the analyticity half-plane $\{s : \mathrm{Re}(s) > 1/2\}$.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

/-! ### 1. Dirichlet-series transform and half-plane analyticity -/

private def pnatNatEquiv : ℕ+ ≃ {n : ℕ // n ≠ 0} :=
  ⟨fun k ↦ ⟨k.1, k.ne_zero⟩, fun n ↦ ⟨n.1, Nat.pos_of_ne_zero n.2⟩,
    fun _ ↦ PNat.eq rfl, fun _ ↦ Subtype.ext rfl⟩

private lemma pnat_nat_summable {E : Type*} [NormedAddCommGroup E]
    {g : ℕ → E} (hg0 : g 0 = 0) : Summable g ↔ Summable (fun k : ℕ+ ↦ g k) := by
  rw [← (Subtype.val_injective (p := fun n : ℕ ↦ n ≠ 0)).summable_iff (f := g) (fun n hn ↦ by
      by_cases h0 : n = 0
      · exact h0 ▸ hg0
      · exact False.elim (hn ⟨⟨n, h0⟩, rfl⟩)), ← pnatNatEquiv.summable_iff]; rfl

private lemma pnat_nat_tsum {E : Type*} [NormedAddCommGroup E]
    {g : ℕ → E} (hg0 : g 0 = 0) : ∑' n : ℕ, g n = ∑' k : ℕ+, g k := by
  rw [← (Subtype.val_injective (p := fun n : ℕ ↦ n ≠ 0)).tsum_eq (f := g) (fun n hgn ↦
      by_contra fun hn ↦ hgn (by
        have h0 : n = 0 := by_contra fun hne ↦ hn ⟨⟨n, hne⟩, rfl⟩
        exact h0 ▸ hg0)), ← pnatNatEquiv.tsum_eq]; rfl

/-- Arithmetic coefficient sequence $k \mapsto v_k^* / x_k$ supported on $\mathbb{N}_+$. -/
def dirichletTransformSeq (v : BosonFock) : ℕ → ℂ
  | 0 => 0
  | k + 1 => star (v ⟨k + 1, Nat.succ_pos k⟩) / (factWeight ⟨k + 1, Nat.succ_pos k⟩ : ℂ)

theorem dirichletTransformSeq_def (v : BosonFock) :
    dirichletTransformSeq v = fun n : ℕ ↦ match n with
      | 0 => 0
      | k + 1 => star (v ⟨k + 1, Nat.succ_pos k⟩) / (factWeight ⟨k + 1, Nat.succ_pos k⟩ : ℂ) := by
  rfl

@[simp] theorem dirichletTransformSeq_zero (v : BosonFock) :
    dirichletTransformSeq v 0 = 0 := by rfl

@[simp] theorem dirichletTransformSeq_succ (v : BosonFock) (k : ℕ) :
    dirichletTransformSeq v (k + 1) =
      star (v ⟨k + 1, Nat.succ_pos k⟩) / (factWeight ⟨k + 1, Nat.succ_pos k⟩ : ℂ) := by rfl

@[simp] theorem dirichletTransformSeq_pnat (v : BosonFock) (k : ℕ+) :
    dirichletTransformSeq v k = star (v k) / (factWeight k : ℂ) := by
  obtain ⟨n, hn⟩ := k; cases n with
  | zero => exact False.elim (lt_irrefl 0 hn)
  | succ m => rfl

/-- Dirichlet-series transform $\Phi_v(s) = \sum_{k \ge 1} (v_k^* / x_k) k^{-s}$ of $v$. -/
def dirichletTransform (v : BosonFock) (s : ℂ) : ℂ := LSeries (dirichletTransformSeq v) s
theorem dirichletTransform_def (v : BosonFock) :
    dirichletTransform v = LSeries (dirichletTransformSeq v) := by rfl
theorem dirichletTransform_apply (v : BosonFock) (s : ℂ) :
    dirichletTransform v s = LSeries (dirichletTransformSeq v) s := by rfl

private lemma term_dirichletTransformSeq_pnat (v : BosonFock) (s : ℂ) (k : ℕ+) :
    LSeries.term (dirichletTransformSeq v) s k =
      (star (v k) / (factWeight k : ℂ)) * (k : ℂ) ^ (-s) := by
  rw [LSeries.term_def₀ (dirichletTransformSeq_zero v), dirichletTransformSeq_pnat]

private lemma norm_term_dirichletTransformSeq_le (v : BosonFock) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀)
    {s : ℂ} (hs : σ₀ ≤ s.re) (k : ℕ+) :
    ‖LSeries.term (dirichletTransformSeq v) s k‖ ≤ ‖v k‖ * ‖ncsUnnorm (σ₀ : ℂ) k‖ := by
  have hσ₀' : 1 / 2 < (σ₀ : ℂ).re := by simpa using hσ₀
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr k.pos
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast k.pos
  rw [term_dirichletTransformSeq_pnat, ncsUnnorm_apply hσ₀', norm_mul, norm_div, norm_div,
    norm_star, Complex.norm_real, Real.norm_of_nonneg (factWeight_pos k).le]
  simp only [← Complex.ofReal_natCast]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos,
    Complex.neg_re, Complex.neg_re, Complex.ofReal_re, div_mul_eq_mul_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hk_ge (by linarith)) (norm_nonneg _)) (factWeight_pos k).le

private lemma summable_norm_mul_ncsUnnorm (v : BosonFock) (σ₀ : ℝ) :
    Summable (fun k : ℕ+ ↦ ‖v k‖ * ‖ncsUnnorm (σ₀ : ℂ) k‖) :=
  (lp.tsum_mul_le_mul_norm (by simpa using Real.HolderConjugate.two_two) v (ncsUnnorm (σ₀ : ℂ))).1

/-- Absolute L-series summability of `dirichletTransformSeq v` for $\mathrm{Re}(s) > 1/2$. -/
theorem lSeriesSummable_dirichletTransformSeq (v : BosonFock) {s : ℂ} (hs : 1 / 2 < s.re) :
    LSeriesSummable (dirichletTransformSeq v) s := by
  rw [LSeriesSummable, pnat_nat_summable (LSeries.term_zero _ _)]
  exact (summable_norm_mul_ncsUnnorm v s.re).of_norm_bounded fun k ↦
    norm_term_dirichletTransformSeq_le v hs le_rfl k

/-- The abscissa of absolute convergence of $\Phi_v$ is at most $1/2$. -/
theorem abscissaOfAbsConv_dirichletTransformSeq_le (v : BosonFock) :
    LSeries.abscissaOfAbsConv (dirichletTransformSeq v) ≤ (1 / 2 : ℝ) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hy ↦
    lSeriesSummable_dirichletTransformSeq v (by simpa using hy)

/-- Convergent `ℕ+` series formula $\Phi_v(s) = \sum_{k \ge 1} (v_k^* / x_k) k^{-s}$ for
$\mathrm{Re}(s) > 1/2$. -/
theorem dirichletTransform_eq_tsum (v : BosonFock) {s : ℂ} (_hs : 1 / 2 < s.re) :
    dirichletTransform v s =
      ∑' k : ℕ+, (star (v k) / (factWeight k : ℂ)) * (k : ℂ) ^ (-s) := by
  rw [dirichletTransform_apply, LSeries, pnat_nat_tsum (LSeries.term_zero _ _)]
  exact tsum_congr (term_dirichletTransformSeq_pnat v s)

/-- Exact transform identity `\label{v_2_Phi}`:
$\Phi_v(s) = e^{P_1(2\sigma)/2} \langle v | s\rangle$ for $\mathrm{Re}(s) > 1/2$. -/
theorem dirichletTransform_eq_exp_mul_inner (v : BosonFock) {s : ℂ} (hs : 1 / 2 < s.re) :
    dirichletTransform v s = (Real.exp (Real.primeZeta (2 * s.re) / 2) : ℂ) * ⟪v, ncs s⟫_ℂ := by
  rw [ncs_def, inner_smul_right, lp.inner_eq_tsum, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, show Real.primeZeta (2 * s.re) / 2 + -Real.primeZeta (2 * s.re) / 2 = 0 by
      ring,
    Real.exp_zero, Complex.ofReal_one, one_mul, dirichletTransform_eq_tsum v hs]
  exact tsum_congr fun k ↦ by rw [RCLike.inner_apply, ncsUnnorm_apply hs k, starRingEnd_apply]; ring

@[simp] theorem dirichletTransform_zero_vec (s : ℂ) : dirichletTransform 0 s = 0 := by
  rw [dirichletTransform_apply]; refine (LSeries_congr (fun {n} hn ↦ ?_) s).trans (by
    rw [LSeries_zero, Pi.zero_apply])
  obtain ⟨k, rfl⟩ : ∃ k : ℕ+, (k : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  rw [dirichletTransformSeq_pnat, lp.coeFn_zero, Pi.zero_apply, star_zero, zero_div]; rfl

theorem dirichletTransform_add {u v : BosonFock} {s : ℂ} (hs : 1 / 2 < s.re) :
    dirichletTransform (u + v) s = dirichletTransform u s + dirichletTransform v s := by
  simp only [dirichletTransform_eq_exp_mul_inner _ hs, inner_add_left, mul_add]

theorem dirichletTransform_smul (c : ℂ) (v : BosonFock) {s : ℂ} (hs : 1 / 2 < s.re) :
    dirichletTransform (c • v) s = star c * dirichletTransform v s := by
  simp only [dirichletTransform_eq_exp_mul_inner _ hs, inner_smul_left, starRingEnd_apply]; ring

/-- Value of the Dirichlet transform on a basis ket $|k\rangle$. -/
theorem dirichletTransform_ket (k : ℕ+) {s : ℂ} (hs : 1 / 2 < s.re) :
    dirichletTransform (ket k) s = (k : ℂ) ^ (-s) / (factWeight k : ℂ) := by
  rw [dirichletTransform_eq_exp_mul_inner _ hs, inner_ket_left, ncs_apply hs k, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.exp_add,
    show Real.primeZeta (2 * s.re) / 2 + -Real.primeZeta (2 * s.re) / 2 = 0 by ring,
    Real.exp_zero, Complex.ofReal_one, one_mul]

/-- Explicit Cauchy–Schwarz tail bound (lines 324–328) on half-planes $\mathrm{Re}(s) \ge \sigma_0
> 1/2$. -/
theorem norm_dirichletTransform_tail_le (v : BosonFock) (N : ℕ+) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀)
    {s : ℂ} (hs : σ₀ ≤ s.re) :
    (∑' k : ℕ+, if N ≤ k then ‖(star (v k) / (factWeight k : ℂ)) * (k : ℂ) ^ (-s)‖ else 0) ≤
      Real.sqrt (∑' k : ℕ+, if N ≤ k then ‖v k‖ ^ 2 else 0) *
        Real.sqrt (∑' k : ℕ+, if N ≤ k then (k : ℝ) ^ (-2 * σ₀) / (pnatFactSq k : ℝ) else 0) := by
  have hσ₀' : 1 / 2 < (σ₀ : ℂ).re := by simpa using hσ₀
  let vT : BosonFock := ⟨fun k ↦ if N ≤ k then v k else 0, memℓp_gen <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_lp_norm_sq v).of_nonneg_of_le (fun _ ↦ by positivity)
      fun _ ↦ by split_ifs <;> simp⟩
  let wT : BosonFock := ⟨fun k ↦ if N ≤ k then ncsUnnorm (σ₀ : ℂ) k else 0, memℓp_gen <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_lp_norm_sq (ncsUnnorm (σ₀ : ℂ))).of_nonneg_of_le (fun _ ↦ by positivity)
      fun _ ↦ by split_ifs <;> simp⟩
  have hcs := lp.tsum_mul_le_mul_norm (by simpa using Real.HolderConjugate.two_two) vT wT
  have hnv : ‖vT‖ = Real.sqrt (∑' k : ℕ+, if N ≤ k then ‖v k‖ ^ 2 else 0) := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) vT
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [← Real.sqrt_sq (norm_nonneg vT), h]; congr 1
    exact tsum_congr fun _ ↦ by dsimp [vT]; split_ifs <;> simp
  have hnw : ‖wT‖ =
      Real.sqrt (∑' k : ℕ+, if N ≤ k then (k : ℝ) ^ (-2 * σ₀) / (pnatFactSq k : ℝ) else 0) := by
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) wT
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [← Real.sqrt_sq (norm_nonneg wT), h]; congr 1
    refine tsum_congr fun k ↦ ?_; dsimp [wT]; split_ifs with hk
    · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr k.pos
      rw [ncsUnnorm_apply hσ₀', norm_div, Complex.norm_real,
        Real.norm_of_nonneg (factWeight_pos k).le, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, Complex.neg_re, Complex.ofReal_re, div_pow,
        ← pnatFactSq_cast_real, ← Real.rpow_natCast ((k : ℝ) ^ (-σ₀)) 2,
        ← Real.rpow_mul hk_pos.le]; ring_nf
    · simp
  have hle : ∀ k : ℕ+, (if N ≤ k then ‖(star (v k) / (factWeight k : ℂ)) * (k : ℂ) ^ (-s)‖
      else 0) ≤ ‖vT k‖ * ‖wT k‖ := fun k ↦ by
    dsimp [vT, wT]; split_ifs
    · simpa only [term_dirichletTransformSeq_pnat, Complex.star_def] using
        norm_term_dirichletTransformSeq_le v hσ₀ hs k
    · simp
  have hsum : Summable (fun k : ℕ+ ↦
      if N ≤ k then ‖(star (v k) / (factWeight k : ℂ)) * (k : ℂ) ^ (-s)‖ else 0) :=
    hcs.1.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hle
  exact (hsum.tsum_le_tsum hle hcs.1).trans (hcs.2.trans_eq (by rw [hnv, hnw]))

/-- Uniform bound $|\Phi_v(s)| \le \|v\| e^{P_1(2\sigma_0)/2}$ on $\{s : \mathrm{Re}(s) \ge
\sigma_0\}$ for $\sigma_0 > 1/2$. -/
theorem norm_dirichletTransform_le (v : BosonFock) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) {s : ℂ}
    (hs : σ₀ ≤ s.re) :
    ‖dirichletTransform v s‖ ≤ ‖v‖ * Real.exp (Real.primeZeta (2 * σ₀) / 2) := by
  have hs_half : 1 / 2 < s.re := lt_of_lt_of_le hσ₀ hs
  rw [dirichletTransform_eq_exp_mul_inner v hs_half, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hinner : ‖⟪v, ncs s⟫_ℂ‖ ≤ ‖v‖ := by
    simpa [norm_ncs hs_half] using norm_inner_le_norm v (ncs s)
  have hpz : Real.primeZeta (2 * s.re) ≤ Real.primeZeta (2 * σ₀) :=
    Real.primeZeta_strictAntiOn.antitoneOn (Set.mem_Ioi.mpr (by linarith))
      (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  exact (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hinner (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-- Uniform convergence of finite Dirichlet partial sums $\sum_{k=1}^N (v_k^* / x_k) k^{-s}$ to
$\Phi_v(s)$ on every half-plane $\{s : \mathrm{Re}(s) \ge \sigma_0\}$ with $\sigma_0 > 1/2$. -/
theorem tendstoUniformlyOn_dirichletTransform (v : BosonFock) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun s : ℂ ↦
        ∑ k ∈ Finset.Icc 1 N, LSeries.term (dirichletTransformSeq v) s k)
      (dirichletTransform v) atTop {s : ℂ | σ₀ ≤ s.re} := by
  let u : ℕ → ℝ := fun n ↦
    if hn : 0 < n then ‖v ⟨n, hn⟩‖ * ‖ncsUnnorm (σ₀ : ℂ) ⟨n, hn⟩‖ else 0
  have hu : Summable u := by
    rw [pnat_nat_summable (dite_eq_right (lt_irrefl 0))]
    exact (summable_norm_mul_ncsUnnorm v σ₀).congr fun k ↦ by
      dsimp [u]; rw [dite_eq_left k.pos]; rfl
  have hbound : ∀ (n : ℕ) (s : ℂ), s ∈ {w : ℂ | σ₀ ≤ w.re} →
      ‖LSeries.term (dirichletTransformSeq v) s n‖ ≤ u n := fun n s hs ↦ by
    cases n with
    | zero => simp [u]
    | succ m =>
      have hk : ((⟨m + 1, Nat.succ_pos m⟩ : ℕ+) : ℕ) = m + 1 := rfl
      simpa [u, dite_eq_left (Nat.succ_pos m), hk] using
        norm_term_dirichletTransformSeq_le v hσ₀ hs ⟨m + 1, Nat.succ_pos m⟩
  have hfin : Tendsto (fun N : ℕ ↦ Finset.Iic N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun t ↦ ⟨t.sup id, fun N hN k hk ↦
      Finset.mem_Iic.mpr ((Finset.le_sup (f := id) hk).trans hN)⟩
  have hunif : TendstoUniformlyOn
      (fun N s ↦ ∑ k ∈ Finset.Iic N, LSeries.term (dirichletTransformSeq v) s k)
      (fun s ↦ ∑' k : ℕ, LSeries.term (dirichletTransformSeq v) s k) atTop {s : ℂ | σ₀ ≤ s.re} :=
    fun w hw ↦ hfin.eventually (tendstoUniformlyOn_tsum hu hbound w hw)
  rw [show dirichletTransform v = fun s ↦ ∑' k : ℕ, LSeries.term (dirichletTransformSeq v) s k
    from funext (dirichletTransform_apply v)]
  refine hunif.congr (Eventually.of_forall fun N s _ ↦ ?_)
  have hset : Finset.Iic N = insert 0 (Finset.Icc 1 N) := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega
  dsimp only
  rw [hset, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]

/-- Analyticity (`AnalyticOnNhd ℂ`) of $\Phi_v$ on the open half-plane $\mathrm{Re}(s) > 1/2$. -/
theorem analyticOnNhd_dirichletTransform (v : BosonFock) :
    AnalyticOnNhd ℂ (dirichletTransform v) {s : ℂ | 1 / 2 < s.re} :=
  (LSeries_analyticOnNhd (dirichletTransformSeq v)).mono fun _ hs ↦
    lt_of_le_of_lt (abscissaOfAbsConv_dirichletTransformSeq_le v) (by exact_mod_cast hs)

/-- Uniqueness of vanishing Dirichlet transforms: $\Phi_v = 0$ on $\mathrm{Re}(s) > 1/2$ iff
$v = 0$. -/
theorem dirichletTransform_eq_zero_iff (v : BosonFock) :
    (∀ s : ℂ, 1 / 2 < s.re → dirichletTransform v s = 0) ↔ v = 0 := by
  refine ⟨fun h ↦ lp.ext (funext fun k ↦ ?_), fun h s _ ↦ by rw [h, dirichletTransform_zero_vec]⟩
  have hev : (fun x : ℝ ↦ LSeries (dirichletTransformSeq v) (x : ℂ)) =ᶠ[atTop]
      fun x : ℝ ↦ LSeries 0 (x : ℂ) := by
    filter_upwards [eventually_gt_atTop (1 / 2 : ℝ)] with x hx
    rw [LSeries_zero, Pi.zero_apply]; exact h (x : ℂ) (by simpa using hx)
  have hcoef := LSeries.eq_of_LSeries_eventually_eq
    ((abscissaOfAbsConv_dirichletTransformSeq_le v).trans_lt (EReal.coe_lt_top (1 / 2)))
    ((LSeriesSummable_zero (s := (0 : ℂ))).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top 0))
    hev k.ne_zero
  rw [Pi.zero_apply, dirichletTransformSeq_pnat] at hcoef
  exact star_eq_zero.mp ((div_eq_zero_iff.mp hcoef).resolve_right
    (Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k)))

/-- Injectivity of the Dirichlet-series transform $v \mapsto \Phi_v$. -/
theorem dirichletTransform_eq_iff (u v : BosonFock) :
    dirichletTransform u = dirichletTransform v ↔ u = v := by
  refine ⟨fun h ↦ lp.ext (funext fun k ↦ ?_), fun h ↦ h ▸ rfl⟩
  have hev : (fun x : ℝ ↦ LSeries (dirichletTransformSeq u) (x : ℂ)) =ᶠ[atTop]
      fun x : ℝ ↦ LSeries (dirichletTransformSeq v) (x : ℂ) :=
    Eventually.of_forall fun x ↦ congrFun h (x : ℂ)
  have hcoef := LSeries.eq_of_LSeries_eventually_eq
    ((abscissaOfAbsConv_dirichletTransformSeq_le u).trans_lt (EReal.coe_lt_top (1 / 2)))
    ((abscissaOfAbsConv_dirichletTransformSeq_le v).trans_lt (EReal.coe_lt_top (1 / 2)))
    hev k.ne_zero
  rw [dirichletTransformSeq_pnat, dirichletTransformSeq_pnat] at hcoef
  exact star_injective (div_left_inj₀ (Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k)) |>.mp
    hcoef)

/-! ### 2. Overcompleteness and unit-sphere counterexample -/

/-- Orthogonality uniqueness: if $S \subset \{\mathrm{Re}(s) > 1/2\}$ has an accumulation point
$z_0$ in $\{\mathrm{Re}(s) > 1/2\}$ and $\langle v | s\rangle = 0$ for all $s \in S$, then
$v = 0$. -/
theorem eq_zero_of_inner_ncs_eq_zero {S : Set ℂ} (hS : S ⊆ {s : ℂ | 1 / 2 < s.re})
    {z₀ : ℂ} (hz₀_mem : 1 / 2 < z₀.re) (hz₀ : AccPt z₀ (𝓟 S)) {v : BosonFock}
    (hv : ∀ s ∈ S, ⟪v, ncs s⟫_ℂ = 0) : v = 0 := by
  have hpre : IsPreconnected {s : ℂ | 1 / 2 < s.re} :=
    (convex_halfSpace_gt Complex.reLm.isLinear (1 / 2 : ℝ)).isPreconnected
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, dirichletTransform v z = 0 := by
    rw [frequently_nhdsWithin_iff]
    refine (accPt_iff_frequently.mp hz₀).mono fun z ⟨hz_ne, hz_mem⟩ ↦ ⟨?_, hz_ne⟩
    rw [dirichletTransform_eq_exp_mul_inner v (hS hz_mem), hv z hz_mem, mul_zero]
  exact (dirichletTransform_eq_zero_iff v).mp fun s hs ↦
    (analyticOnNhd_dirichletTransform v).eqOn_zero_of_preconnected_of_frequently_eq_zero
      hpre hz₀_mem hfreq hs

/-- Repaired Theorem 1: the linear span of $\{|s\rangle : s \in S\}$ is dense
in `BosonFock` whenever $S \subset \{\mathrm{Re}(s) > 1/2\}$ has an accumulation point in
$\{\mathrm{Re}(s) > 1/2\}$. -/
theorem dense_span_ncs {S : Set ℂ} (hS : S ⊆ {s : ℂ | 1 / 2 < s.re}) {z₀ : ℂ}
    (hz₀_mem : 1 / 2 < z₀.re) (hz₀ : AccPt z₀ (𝓟 S)) :
    Dense (Submodule.span ℂ (ncs '' S) : Set BosonFock) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  exact eq_zero_of_inner_ncs_eq_zero hS hz₀_mem hz₀ fun s hs ↦
    (Submodule.mem_orthogonal' _ v).mp hv (ncs s) (Submodule.subset_span ⟨s, hs, rfl⟩)

/-- Canonical non-vacuity sequence $S = \{1 + (n + 1)^{-1} : n \in \mathbb{N}\}$ accumulating at
$1$ inside $\{\mathrm{Re}(s) > 1/2\}$. -/
def overcompletenessWitnessSet : Set ℂ :=
  Set.range (fun n : ℕ ↦ (1 : ℂ) + 1 / ((n : ℂ) + 1))
theorem overcompletenessWitnessSet_def :
    overcompletenessWitnessSet = Set.range (fun n : ℕ ↦ (1 : ℂ) + 1 / ((n : ℂ) + 1)) := by rfl

theorem overcompletenessWitnessSet_subset :
    overcompletenessWitnessSet ⊆ {s : ℂ | 1 / 2 < s.re} := by
  rintro _ ⟨n, rfl⟩
  have hre : ((1 : ℂ) + 1 / ((n : ℂ) + 1)).re = 1 + ((n : ℝ) + 1)⁻¹ := by
    rw [Complex.add_re, Complex.one_re, one_div, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_add, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [Set.mem_ofPred_eq, hre]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  linarith [inv_pos.mpr hpos]

theorem overcompletenessWitnessSet_infinite : overcompletenessWitnessSet.Infinite := by
  refine Set.infinite_range_of_injective fun m n h ↦ ?_
  have h1 : ((m : ℂ) + 1)⁻¹ = ((n : ℂ) + 1)⁻¹ := by simpa [one_div] using add_left_cancel h
  exact_mod_cast congrArg Complex.re (add_right_cancel (inv_injective h1))

theorem accPt_one_overcompletenessWitnessSet :
    AccPt (1 : ℂ) (𝓟 overcompletenessWitnessSet) := by
  rw [accPt_iff_nhds]; intro U hU
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℂ) + 1 / ((n : ℂ) + 1)) atTop (𝓝 (1 : ℂ)) := by
    have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [one_div] using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp hr)
  obtain ⟨n, hn⟩ := (hinv.eventually hU).exists
  refine ⟨_, ⟨hn, ⟨n, rfl⟩⟩, fun h1 ↦ ?_⟩
  have hinv0 : ((n : ℂ) + 1)⁻¹ = 0 := by simpa [one_div] using sub_eq_zero.mpr h1
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact absurd (inv_eq_zero.mp hinv0) (by exact_mod_cast hpos.ne')

/-- Joint satisfiability witness: `dense_span_ncs` applies on `overcompletenessWitnessSet`. -/
theorem dense_span_ncs_witness :
    Dense (Submodule.span ℂ (ncs '' overcompletenessWitnessSet) : Set BosonFock) :=
  dense_span_ncs overcompletenessWitnessSet_subset (by norm_num)
    accPt_one_overcompletenessWitnessSet

/-- Compiled-source discrepancy: raw set density `Dense (ncs '' S)` fails for
every $S \subset \{\mathrm{Re}(s) > 1/2\}$, because $\||s\rangle\| = 1$ prevents $0$ from lying
in $\overline{\{|s\rangle : s \in S\}}$. -/
theorem not_dense_image_ncs_of_subset {S : Set ℂ} (hS : S ⊆ {s : ℂ | 1 / 2 < s.re}) :
    ¬ Dense (ncs '' S) := by
  intro hdense
  obtain ⟨_, ⟨s, hs, rfl⟩, hy_ball⟩ :=
    Metric.mem_closure_iff.mp (hdense 0) (1 / 2) (by norm_num)
  rw [dist_zero_left, norm_ncs (hS hs)] at hy_ball; norm_num at hy_ball

/-- Concrete infinite witness satisfying all hypotheses of Theorem 1 where
raw set density fails. -/
theorem not_dense_image_ncs_witness :
    overcompletenessWitnessSet ⊆ {s : ℂ | 1 / 2 < s.re} ∧
      overcompletenessWitnessSet.Infinite ∧
      (∃ z₀ ∈ {s : ℂ | 1 / 2 < s.re}, AccPt z₀ (𝓟 overcompletenessWitnessSet)) ∧
      ¬ Dense (ncs '' overcompletenessWitnessSet) :=
  ⟨overcompletenessWitnessSet_subset, overcompletenessWitnessSet_infinite,
    ⟨1, by norm_num, accPt_one_overcompletenessWitnessSet⟩,
    not_dense_image_ncs_of_subset overcompletenessWitnessSet_subset⟩

/-! ### 3. Perron's inversion formula and vertical-line totality -/

private lemma cpow_mul_cpow_neg_eq_div {r : ℝ} (hr : 0 < r) (k : ℕ+) (s : ℂ) :
    (r : ℂ) ^ s * (k : ℂ) ^ (-s) = ((r / (k : ℝ) : ℝ) : ℂ) ^ s := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr k.pos
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hr.le hk_pos.le s,
    Complex.ofReal_natCast, div_eq_mul_inv, ← Complex.cpow_neg]

private lemma norm_truncatedPerronKernel_tail_le {r α T : ℝ} (hr : 1 < r) (hα : 1 / 2 < α)
    (hT : 1 ≤ T) {k : ℕ+} (hk : Nat.ceil (2 * r) < (k : ℕ)) :
    ‖TauCeti.truncatedPerronKernel (r / k) α T‖ ≤
      (r ^ α / (Real.pi * Real.log 2)) * (k : ℝ) ^ (-α) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr k.pos
  have hk_ge : 2 * r ≤ k := (Nat.le_ceil (2 * r)).trans (by exact_mod_cast hk.le)
  have hx_pos : 0 < r / k := div_pos hr_pos hk_pos
  have hx_lt : r / k < 1 := by
    have hhalf : r / k ≤ 1 / 2 := (div_le_iff₀ hk_pos).mpr (by linarith)
    linarith
  have h2kr : (2 : ℝ) ≤ (k : ℝ) / r := (le_div_iff₀ hr_pos).mpr hk_ge
  have hlog_ge : Real.log 2 ≤ |Real.log (r / k)| := by
    rw [abs_of_neg (Real.log_neg hx_pos hx_lt), ← Real.log_inv, inv_div]
    exact Real.log_le_log zero_lt_two h2kr
  have hden : Real.pi * Real.log 2 ≤ Real.pi * T * |Real.log (r / k)| := by
    have h1 : Real.pi * 1 * Real.log 2 ≤ Real.pi * T * |Real.log (r / k)| :=
      mul_le_mul (mul_le_mul_of_nonneg_left hT Real.pi_pos.le) hlog_ge
        (Real.log_pos one_lt_two).le (by positivity)
    linarith
  have hdiv : (r / k) ^ α / (Real.pi * T * |Real.log (r / k)|) ≤
      (r / k) ^ α / (Real.pi * Real.log 2) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le α) (by positivity) hden
  have hpow : (r / k) ^ α = r ^ α * (k : ℝ) ^ (-α) := by
    rw [Real.div_rpow hr_pos.le hk_pos.le, div_eq_mul_inv, Real.rpow_neg hk_pos.le]
  exact (TauCeti.norm_truncatedPerronKernel_le_of_lt_one hx_pos hx_lt (by linarith)
    (by linarith)).trans (hdiv.trans_eq (by rw [hpow]; ring))

/-- Perron's inversion formula: for $\alpha > 1/2$ and non-integer $r > 1$,
$\lim_{T \to \infty} \frac{1}{2\pi} \int_{-T}^T \Phi_v(\alpha + it)
  \frac{r^{\alpha + it}}{\alpha + it} dt =
  \sum_{1 \le k \le \lfloor r \rfloor} \frac{v_k^*}{x_k}$. -/
theorem tendsto_perron_dirichletTransform (v : BosonFock) {α : ℝ} (hα : 1 / 2 < α)
    {r : ℝ} (hr : 1 < r) (hnint : ∀ k : ℕ, r ≠ (k : ℝ)) :
    Tendsto
      (fun T : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, dirichletTransform v ((α : ℂ) + (t : ℂ) * Complex.I) *
          ((r : ℂ) ^ ((α : ℂ) + (t : ℂ) * Complex.I) / ((α : ℂ) + (t : ℂ) * Complex.I)))
      atTop (𝓝 (∑ k ∈ Finset.Icc 1 ⌊r⌋₊, dirichletTransformSeq v k)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hα_pos : 0 < α := by linarith
  have hα' : 1 / 2 < (α : ℂ).re := by simpa using hα
  let c : ℕ+ → ℂ := fun k ↦ star (v k) / (factWeight k : ℂ)
  let term : ℕ+ → ℝ → ℂ := fun k t ↦ c k * TauCeti.perronIntegrand (r / k) α t
  have h_eq : ∀ᶠ T : ℝ in atTop,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, dirichletTransform v ((α : ℂ) + (t : ℂ) * Complex.I) *
          ((r : ℂ) ^ ((α : ℂ) + (t : ℂ) * Complex.I) / ((α : ℂ) + (t : ℂ) * Complex.I)) =
      ∑' k : ℕ+, c k * TauCeti.truncatedPerronKernel (r / k) α T := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hμ_int : ∀ k : ℕ+, Integrable (term k) (volume.restrict (Set.Ioc (-T) T)) := fun k ↦
      ((continuous_const.mul (TauCeti.continuous_perronIntegrand
        (div_ne_zero hr_pos.ne' (Nat.cast_ne_zero.mpr k.ne_zero))
        hα_pos.ne')).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hnorm_sum : Summable fun k : ℕ+ ↦ ∫ t in Set.Ioc (-T) T, ‖term k t‖ := by
      refine ((summable_norm_mul_ncsUnnorm v α).mul_left (2 * T * (r ^ α / α))).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr k.pos
      have hle_t : ∀ t : ℝ, ‖term k t‖ ≤ (r ^ α / α) * (‖v k‖ * ‖ncsUnnorm (α : ℂ) k‖) := fun t ↦ by
        rw [norm_mul, TauCeti.norm_perronIntegrand (div_pos hr_pos hk_pos)]
        have hsqrt : α ≤ Real.sqrt (α ^ 2 + t ^ 2) :=
          (Real.sqrt_sq hα_pos.le).symm.trans_le
            (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg t)))
        have hdiv : (r / k) ^ α / Real.sqrt (α ^ 2 + t ^ 2) ≤ (r / k) ^ α / α :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg (div_pos hr_pos hk_pos).le α) hα_pos hsqrt
        have hfac : ‖c k‖ * ((r / k) ^ α / α) = (r ^ α / α) * (‖v k‖ * ‖ncsUnnorm (α : ℂ) k‖) := by
          dsimp [c]; rw [norm_div, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (factWeight_pos k).le, ncsUnnorm_apply hα', norm_div,
            Complex.norm_real, Real.norm_of_nonneg (factWeight_pos k).le,
            ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, Complex.neg_re,
            Complex.ofReal_re, Real.div_rpow hr_pos.le hk_pos.le, Real.rpow_neg hk_pos.le]; ring
        exact (mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)).trans_eq hfac
      have hconst := setIntegral_const (μ := volume) (s := Set.Ioc (-T) T)
        ((r ^ α / α) * (‖v k‖ * ‖ncsUnnorm (α : ℂ) k‖))
      rw [Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul] at hconst
      refine (integral_mono ((hμ_int k).norm) (integrableOn_const (hs := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) hle_t).trans_eq ?_
      rw [hconst]; ring
    have hpt : ∀ t : ℝ, dirichletTransform v ((α : ℂ) + (t : ℂ) * Complex.I) *
        ((r : ℂ) ^ ((α : ℂ) + (t : ℂ) * Complex.I) / ((α : ℂ) + (t : ℂ) * Complex.I)) =
        ∑' k : ℕ+, term k t := fun t ↦ by
      rw [dirichletTransform_eq_tsum v (by simpa using hα), ← tsum_mul_right]
      exact tsum_congr fun k ↦ by
        dsimp [term, c]; rw [TauCeti.perronIntegrand_def, ← cpow_mul_cpow_neg_eq_div hr_pos k]; ring
    simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), hpt]
    rw [(MeasureTheory.integral_tsum_of_summable_integral_norm hμ_int hnorm_sum).symm,
      ← tsum_mul_left]
    exact tsum_congr fun k ↦ by
      rw [TauCeti.truncatedPerronKernel_def, intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      dsimp [term]; rw [integral_const_mul]; ring
  let N := Nat.ceil (2 * r)
  let tailB : ℕ+ → ℝ := fun k ↦ (r ^ α / (Real.pi * Real.log 2)) * (‖v k‖ * ‖ncsUnnorm (α : ℂ) k‖)
  let corr : ℕ+ → ℝ := fun k ↦
    if (k : ℕ) ≤ N then ‖c k‖ * (1 + (r / k) ^ α / (Real.pi * |Real.log (r / k)|)) - tailB k else 0
  let embN : ↥(Finset.Icc 1 N) ↪ ℕ+ :=
    ⟨fun k ↦ (⟨k.1, (Finset.mem_Icc.mp k.2).1⟩ : ℕ+), fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)⟩
  have hbound_sum : Summable fun k ↦ tailB k + corr k :=
    ((summable_norm_mul_ncsUnnorm v α).mul_left _).add (summable_of_ne_finset_zero
      (s := (Finset.Icc 1 N).attach.map embN) fun k hk ↦ by
      dsimp [corr]; rw [ite_eq_right]; intro hle
      exact hk (Finset.mem_map.mpr ⟨⟨k.1, Finset.mem_Icc.mpr ⟨k.pos, hle⟩⟩,
        Finset.mem_attach _ _, PNat.eq rfl⟩))
  have hlim : Tendsto (fun T : ℝ ↦ ∑' k : ℕ+, c k * TauCeti.truncatedPerronKernel (r / k) α T)
      atTop (𝓝 (∑' k : ℕ+, c k * TauCeti.perronStep (r / k))) := by
    refine tendsto_tsum_of_dominated_convergence (𝓕 := atTop) hbound_sum
      (fun k ↦ (TauCeti.tendsto_truncatedPerronKernel
        (div_pos hr_pos (Nat.cast_pos.mpr k.pos)) hα_pos).const_mul (c k)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT k
    rw [norm_mul]; by_cases hkN : (k : ℕ) ≤ N
    · simp only [corr, ite_eq_left hkN, add_sub_cancel]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hne1 : r / k ≠ 1 := fun h1 ↦
        hnint k ((div_eq_one_iff_eq (Nat.cast_ne_zero.mpr k.ne_zero)).mp h1)
      have hT_inv : (r / k) ^ α / (Real.pi * T * |Real.log (r / k)|) ≤
          (r / k) ^ α / (Real.pi * |Real.log (r / k)|) := by
        refine div_le_div_of_nonneg_left
          (Real.rpow_nonneg (div_pos hr_pos (Nat.cast_pos.mpr k.pos)).le α)
          (mul_pos Real.pi_pos (abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one
            (div_pos hr_pos (Nat.cast_pos.mpr k.pos)) hne1))) ?_
        have := mul_le_mul_of_nonneg_left hT Real.pi_pos.le
        nlinarith [abs_nonneg (Real.log (r / k))]
      exact (norm_le_insert' _ _).trans (add_le_add (TauCeti.norm_perronStep_le_one _)
        ((TauCeti.norm_truncatedPerronKernel_sub_step_le (div_pos hr_pos (Nat.cast_pos.mpr k.pos))
          hne1 hα_pos (by linarith)).trans hT_inv))
    · simp only [corr, ite_eq_right hkN, add_zero, tailB]
      refine (mul_le_mul_of_nonneg_left (norm_truncatedPerronKernel_tail_le hr hα hT
        (lt_of_not_ge hkN)) (norm_nonneg (c k))).trans_eq ?_
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr k.pos
      dsimp [c]; rw [norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (factWeight_pos k).le, ncsUnnorm_apply hα', norm_div, Complex.norm_real,
        Real.norm_of_nonneg (factWeight_pos k).le, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hk_pos, Complex.neg_re, Complex.ofReal_re]; ring
  have hsum_step : ∑' k : ℕ+, c k * TauCeti.perronStep (r / k) =
      ∑ k ∈ Finset.Icc 1 ⌊r⌋₊, dirichletTransformSeq v k := by
    have hstep_eq : ∀ k : ℕ+, c k * TauCeti.perronStep (r / k) =
        if (k : ℕ) ≤ ⌊r⌋₊ then dirichletTransformSeq v k else 0 := fun k ↦ by
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr k.pos
      by_cases hkr : (k : ℕ) ≤ ⌊r⌋₊
      · have hk_lt : (k : ℝ) < r := lt_of_le_of_ne ((Nat.le_floor_iff hr_pos.le).mp hkr)
          (fun h ↦ hnint k h.symm)
        rw [ite_eq_left hkr, TauCeti.perronStep_of_one_lt ((one_lt_div hk_pos).mpr hk_lt), mul_one,
          dirichletTransformSeq_pnat]
      · have hr_lt : r < k := (Nat.floor_lt hr_pos.le).mp (lt_of_not_ge hkr)
        rw [ite_eq_right hkr, TauCeti.perronStep_of_lt_one ((div_lt_one hk_pos).mpr hr_lt),
          mul_zero]
    let embR : ↥(Finset.Icc 1 ⌊r⌋₊) ↪ ℕ+ :=
      ⟨fun k ↦ (⟨k.1, (Finset.mem_Icc.mp k.2).1⟩ : ℕ+),
        fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)⟩
    simp_rw [hstep_eq]
    rw [tsum_eq_sum (s := (Finset.Icc 1 ⌊r⌋₊).attach.map embR)]
    · rw [Finset.sum_map]
      have hsub : (fun x : ↥(Finset.Icc 1 ⌊r⌋₊) ↦
          if ((embR x : ℕ+) : ℕ) ≤ ⌊r⌋₊ then dirichletTransformSeq v (embR x : ℕ+) else 0) =
          fun x ↦ dirichletTransformSeq v x.1 := funext fun x ↦
        ite_eq_left (Finset.mem_Icc.mp x.2).2
      rw [hsub, Finset.sum_attach (Finset.Icc 1 ⌊r⌋₊) (dirichletTransformSeq v)]
    · intro k hk; rw [ite_eq_right]; intro hle
      exact hk (Finset.mem_map.mpr ⟨⟨k.1, Finset.mem_Icc.mpr ⟨k.pos, hle⟩⟩,
        Finset.mem_attach _ _, PNat.eq rfl⟩)
  rw [hsum_step] at hlim; exact hlim.congr' (h_eq.mono fun _ h ↦ h.symm)

/-- Vertical-line completeness corollary from Perron's inversion formula (lines 337–338). -/
theorem eq_zero_of_inner_ncs_vertical_line {v : BosonFock} {α : ℝ} (hα : 1 / 2 < α)
    (hv : ∀ t : ℝ, ⟪v, ncs ((α : ℂ) + (t : ℂ) * Complex.I)⟫_ℂ = 0) : v = 0 := by
  have hS : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Icc 1 m, dirichletTransformSeq v k = 0 := fun m hm ↦ by
    let r : ℝ := (m : ℝ) + 1 / 2
    have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hr : 1 < r := by dsimp [r]; linarith
    have hnint : ∀ k : ℕ, r ≠ (k : ℝ) := fun k h ↦ by
      have : 2 * m + 1 = 2 * k := by
        exact_mod_cast (by dsimp [r] at h; linarith : (2 : ℝ) * m + 1 = 2 * k)
      omega
    have hfl : ⌊r⌋₊ = m := by
      rw [Nat.floor_eq_iff (by dsimp [r]; positivity)]
      dsimp [r]; exact ⟨by linarith, by linarith⟩
    have hperr := tendsto_perron_dirichletTransform v hα hr hnint
    have hzero : (fun T : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, dirichletTransform v ((α : ℂ) + (t : ℂ) * Complex.I) *
          ((r : ℂ) ^ ((α : ℂ) + (t : ℂ) * Complex.I) / ((α : ℂ) + (t : ℂ) * Complex.I))) = 0 := by
      ext T; simp only [Pi.zero_apply]
      have hphi : ∀ t : ℝ, dirichletTransform v ((α : ℂ) + (t : ℂ) * Complex.I) = 0 := fun t ↦ by
        rw [dirichletTransform_eq_exp_mul_inner v (by simpa using hα), hv t, mul_zero]
      simp [hphi]
    rw [hzero, hfl] at hperr
    exact tendsto_nhds_unique hperr (tendsto_const_nhds (x := (0 : ℂ)))
  refine lp.ext (funext fun k ↦ ?_)
  have hk_seq : dirichletTransformSeq v k = 0 := by
    have h1 := hS (k : ℕ) (Nat.succ_le_of_lt k.pos)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt k.pos) with hk1 | hk_gt
    · rw [← hk1, Finset.Icc_self, Finset.sum_singleton] at h1; simpa [← hk1] using h1
    · have h0 := hS ((k : ℕ) - 1) (by omega)
      have hkm : (k : ℕ) = ((k : ℕ) - 1) + 1 := (Nat.sub_add_cancel (le_of_lt hk_gt)).symm
      rw [hkm, Finset.sum_Icc_succ_top (by omega : 1 ≤ ((k : ℕ) - 1) + 1), h0, zero_add,
        ← hkm] at h1
      exact h1
  rw [dirichletTransformSeq_pnat] at hk_seq
  exact star_eq_zero.mp ((div_eq_zero_iff.mp hk_seq).resolve_right
    (Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k)))

/-- Density of the linear span of NCS along any vertical line $\mathrm{Re}(s) = \alpha > 1/2$. -/
theorem dense_span_ncs_vertical_line {α : ℝ} (hα : 1 / 2 < α) :
    Dense (Submodule.span ℂ (ncs '' {s : ℂ | s.re = α}) : Set BosonFock) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  exact eq_zero_of_inner_ncs_vertical_line hα fun t ↦
    (Submodule.mem_orthogonal' _ v).mp hv (ncs ((α : ℂ) + (t : ℂ) * Complex.I))
      (Submodule.subset_span ⟨_, by simp, rfl⟩)

/-! ### 4. Weighted Dirichlet-series Fock space `\label{DirF}` -/

/-- Discrete measurable space on positive integers $\mathbb{N}_+$. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤

/-- Discrete measurable space instance for positive integers $\mathbb{N}_+$. -/
scoped instance instDiscreteMeasurableSpacePNat : DiscreteMeasurableSpace ℕ+ := ⟨fun _ ↦ trivial⟩

/-- Discrete weighted measure $d\mu(k) = x_k^2 = \prod_{p \mid k} a_p(k)!$ on $\mathbb{N}_+$. -/
def dirichletWeightMeasure : MeasureTheory.Measure ℕ+ :=
  MeasureTheory.Measure.count.withDensity (fun k : ℕ+ ↦ ENNReal.ofReal (pnatFactSq k : ℝ))
theorem dirichletWeightMeasure_def :
    dirichletWeightMeasure =
      MeasureTheory.Measure.count.withDensity (fun k : ℕ+ ↦ ENNReal.ofReal (pnatFactSq k : ℝ)) := by
  rfl

@[simp] theorem dirichletWeightMeasure_singleton (k : ℕ+) :
    dirichletWeightMeasure {k} = ENNReal.ofReal (pnatFactSq k : ℝ) := by
  rw [dirichletWeightMeasure_def, MeasureTheory.withDensity_apply _ (MeasurableSet.singleton k),
    MeasureTheory.lintegral_countable, tsum_fintype, Finset.univ_unique]
  · simp
  · exact Set.to_countable _

@[simp] theorem dirichletWeightMeasure_real_singleton (k : ℕ+) :
    dirichletWeightMeasure.real {k} = (pnatFactSq k : ℝ) := by
  rw [MeasureTheory.measureReal_def, dirichletWeightMeasure_singleton,
    ENNReal.toReal_ofReal (Nat.cast_nonneg _)]

theorem ae_eq_dirichletWeightMeasure_iff {β : Type*} (f g : ℕ+ → β) :
    f =ᵐ[dirichletWeightMeasure] g ↔ ∀ k : ℕ+, f k = g k := by
  refine ⟨fun h k ↦ ?_, Filter.Eventually.of_forall⟩
  by_contra hne
  have hle : dirichletWeightMeasure {k} ≤ dirichletWeightMeasure {a : ℕ+ | f a ≠ g a} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [MeasureTheory.ae_iff.mp h, dirichletWeightMeasure_singleton, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at hle
  exact absurd hle (not_le_of_gt (Nat.cast_pos.mpr (pnatFactSq_pos k)))

/-- Weighted Dirichlet-series Fock space $L^2(\mathbb{N}_+, x_k^2)$. -/
abbrev DirichletFock : Type := MeasureTheory.Lp ℂ 2 dirichletWeightMeasure

/-- Canonical pointwise coefficient $d_k$ of $d \in \mathrm{DirichletFock}$. -/
def dirichletCoeff (d : DirichletFock) (k : ℕ+) : ℂ := (d : ℕ+ → ℂ) k
theorem dirichletCoeff_def (d : DirichletFock) (k : ℕ+) :
    dirichletCoeff d k = (d : ℕ+ → ℂ) k := by rfl
theorem dirichletFock_ext {c d : DirichletFock}
    (h : ∀ k : ℕ+, dirichletCoeff c k = dirichletCoeff d k) : c = d :=
  MeasureTheory.Lp.ext ((ae_eq_dirichletWeightMeasure_iff _ _).mpr h)
@[simp] theorem dirichletCoeff_zero (k : ℕ+) : dirichletCoeff 0 k = 0 :=
  ((ae_eq_dirichletWeightMeasure_iff _ _).mp (Lp.coeFn_zero ℂ 2 dirichletWeightMeasure)) k
@[simp] theorem dirichletCoeff_add (c d : DirichletFock) (k : ℕ+) :
    dirichletCoeff (c + d) k = dirichletCoeff c k + dirichletCoeff d k :=
  ((ae_eq_dirichletWeightMeasure_iff _ _).mp (Lp.coeFn_add c d)) k
@[simp] theorem dirichletCoeff_sub (c d : DirichletFock) (k : ℕ+) :
    dirichletCoeff (c - d) k = dirichletCoeff c k - dirichletCoeff d k :=
  ((ae_eq_dirichletWeightMeasure_iff _ _).mp (Lp.coeFn_sub c d)) k
@[simp] theorem dirichletCoeff_neg (d : DirichletFock) (k : ℕ+) :
    dirichletCoeff (-d) k = -dirichletCoeff d k :=
  ((ae_eq_dirichletWeightMeasure_iff _ _).mp (Lp.coeFn_neg d)) k
@[simp] theorem dirichletCoeff_smul (a : ℂ) (d : DirichletFock) (k : ℕ+) :
    dirichletCoeff (a • d) k = a * dirichletCoeff d k :=
  ((ae_eq_dirichletWeightMeasure_iff _ _).mp (Lp.coeFn_smul a d)) k

/-- Membership criterion: $d \in L^2(\mathbb{N}_+, x_k^2) \iff
\sum_k x_k^2 |d_k|^2 < \infty$. -/
theorem memLp_dirichletWeightMeasure_iff (d : ℕ+ → ℂ) :
    MemLp d 2 dirichletWeightMeasure ↔
      Summable (fun k : ℕ+ ↦ (pnatFactSq k : ℝ) * ‖d k‖ ^ 2) := by
  have hae : AEStronglyMeasurable d dirichletWeightMeasure :=
    Measurable.of_discrete.aestronglyMeasurable
  have hae_sq : AEStronglyMeasurable (fun k : ℕ+ ↦ ‖d k‖ ^ 2) dirichletWeightMeasure :=
    Measurable.of_discrete.aestronglyMeasurable
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hae]
  have hint : Integrable (fun k : ℕ+ ↦ ‖d k‖ ^ 2) dirichletWeightMeasure ↔
      HasFiniteIntegral (fun k : ℕ+ ↦ ‖d k‖ ^ 2) dirichletWeightMeasure :=
    ⟨fun h ↦ h.hasFiniteIntegral, fun h ↦ ⟨hae_sq, h⟩⟩
  rw [hint, hasFiniteIntegral_iff_eNorm, MeasureTheory.lintegral_countable']
  let g : ℕ+ → ℝ≥0 := fun k ↦ ⟨(pnatFactSq k : ℝ) * ‖d k‖ ^ 2,
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)⟩
  have hterm : (fun k : ℕ+ ↦ ‖‖d k‖ ^ 2‖ₑ * dirichletWeightMeasure {k}) =
      fun k : ℕ+ ↦ (g k : ℝ≥0∞) := by
    ext k; rw [Real.eNorm_of_nonneg (sq_nonneg _), dirichletWeightMeasure_singleton,
      ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    exact (ENNReal.ofReal_coe_nnreal (p := g k)).symm ▸ rfl
  rw [hterm, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable_coe]
  exact ⟨fun h ↦ h.congr fun _ ↦ rfl, fun h ↦ h.congr fun _ ↦ rfl⟩

theorem summable_dirichletCoeff_sq (d : DirichletFock) :
    Summable (fun k : ℕ+ ↦ (pnatFactSq k : ℝ) * ‖dirichletCoeff d k‖ ^ 2) :=
  (memLp_dirichletWeightMeasure_iff (dirichletCoeff d)).mp (Lp.memLp d)

/-- Inner product formula (line 348):
$\langle c | d\rangle = \sum_{k \ge 1} x_k^2 c_k^* d_k$. -/
theorem inner_dirichletFock (c d : DirichletFock) :
    ⟪c, d⟫_ℂ =
      ∑' k : ℕ+, (pnatFactSq k : ℂ) * (star (dirichletCoeff c k) * dirichletCoeff d k) := by
  rw [MeasureTheory.L2.inner_def,
    MeasureTheory.integral_countable (MeasureTheory.L2.integrable_inner c d)]
  exact tsum_congr fun k ↦ by
    rw [dirichletWeightMeasure_real_singleton, Complex.real_smul, RCLike.inner_apply,
      starRingEnd_apply, Complex.ofReal_natCast]
    change (pnatFactSq k : ℂ) * (dirichletCoeff d k * star (dirichletCoeff c k)) = _
    ring

theorem norm_sq_dirichletFock (d : DirichletFock) :
    ‖d‖ ^ 2 = ∑' k : ℕ+, (pnatFactSq k : ℝ) * ‖dirichletCoeff d k‖ ^ 2 := by
  have h := congrArg Complex.re (inner_dirichletFock d d)
  rw [show (⟪d, d⟫_ℂ).re = RCLike.re ⟪d, d⟫_ℂ from rfl, inner_self_eq_norm_sq (𝕜 := ℂ) d] at h
  have hcongr : (fun k : ℕ+ ↦
      (pnatFactSq k : ℂ) * (star (dirichletCoeff d k) * dirichletCoeff d k)) =
      fun k : ℕ+ ↦ (((pnatFactSq k : ℝ) * ‖dirichletCoeff d k‖ ^ 2 : ℝ) : ℂ) := by
    ext k; rw [mul_comm (star _) _, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rwa [hcongr, ← Complex.ofReal_tsum, Complex.ofReal_re] at h

/-- Construct a `DirichletFock` element from a square-summable coefficient sequence. -/
def ofDirichletSeq (d : ℕ+ → ℂ)
    (hd : Summable (fun k : ℕ+ ↦ (pnatFactSq k : ℝ) * ‖d k‖ ^ 2)) : DirichletFock :=
  ((memLp_dirichletWeightMeasure_iff d).mpr hd).toLp d

@[simp] theorem dirichletCoeff_ofDirichletSeq (d : ℕ+ → ℂ)
    (hd : Summable (fun k : ℕ+ ↦ (pnatFactSq k : ℝ) * ‖d k‖ ^ 2)) (k : ℕ+) :
    dirichletCoeff (ofDirichletSeq d hd) k = d k :=
  ((ae_eq_dirichletWeightMeasure_iff _ _).mp
    ((memLp_dirichletWeightMeasure_iff d).mpr hd).coeFn_toLp) k

private lemma summable_div_factWeight {v : BosonFock} (f : ℕ+ → ℂ → ℂ)
    (hf : ∀ k z, ‖f k z‖ = ‖z‖) :
    Summable (fun k : ℕ+ ↦ (pnatFactSq k : ℝ) * ‖f k (v k) / (factWeight k : ℂ)‖ ^ 2) := by
  refine (summable_lp_norm_sq v).congr fun k ↦ ?_
  rw [norm_div, hf, Complex.norm_real, Real.norm_of_nonneg (factWeight_pos k).le, div_pow,
    ← pnatFactSq_cast_real, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (pnatFactSq_ne_zero k))]

private lemma norm_ofDirichletSeq_div (v : BosonFock) (f : ℕ+ → ℂ → ℂ)
    (hf : ∀ k z, ‖f k z‖ = ‖z‖) :
    ‖ofDirichletSeq (fun k ↦ f k (v k) / (factWeight k : ℂ))
      (summable_div_factWeight f hf)‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_dirichletFock]
  have hv := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hv
  rw [hv]; refine tsum_congr fun k ↦ ?_
  rw [dirichletCoeff_ofDirichletSeq, norm_div, hf, Complex.norm_real,
    Real.norm_of_nonneg (factWeight_pos k).le, div_pow, ← pnatFactSq_cast_real,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (pnatFactSq_ne_zero k))]

/-- Complex-linear unitary equivalence `BosonFock ≃ₗᵢ[ℂ] DirichletFock` sending
$v \mapsto (v_k / x_k)_k$. -/
def bosonToDirichletFock : BosonFock ≃ₗᵢ[ℂ] DirichletFock where
  toFun v := ofDirichletSeq (fun k ↦ v k / (factWeight k : ℂ))
    (summable_div_factWeight (fun _ z ↦ z) fun _ _ ↦ rfl)
  invFun d := ⟨fun k ↦ (factWeight k : ℂ) * dirichletCoeff d k, memℓp_gen <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_dirichletCoeff_sq d).congr fun k ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (factWeight_pos k).le, mul_pow,
        ← pnatFactSq_cast_real]⟩
  map_add' u v := dirichletFock_ext fun k ↦ by simp [add_div]
  map_smul' c v := dirichletFock_ext fun k ↦ by simp [mul_div_assoc]
  left_inv v := lp.ext (funext fun k ↦ by
    simp [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k))])
  right_inv d := dirichletFock_ext fun k ↦ by
    change dirichletCoeff (ofDirichletSeq _ _) k = _; rw [dirichletCoeff_ofDirichletSeq,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k))]
  norm_map' v := norm_ofDirichletSeq_div v (fun _ z ↦ z) (fun _ _ ↦ rfl)

@[simp] theorem dirichletCoeff_bosonToDirichletFock (v : BosonFock) (k : ℕ+) :
    dirichletCoeff (bosonToDirichletFock v) k = v k / (factWeight k : ℂ) := by
  dsimp [bosonToDirichletFock]; exact dirichletCoeff_ofDirichletSeq _ _ k
@[simp] theorem bosonToDirichletFock_symm_apply (d : DirichletFock) (k : ℕ+) :
    bosonToDirichletFock.symm d k = (factWeight k : ℂ) * dirichletCoeff d k := by rfl

/-- Antiunitary equivalence `BosonFock ≃ₗᵢ⋆[ℂ] DirichletFock` sending
$v \mapsto (v_k^* / x_k)_k$, whose Dirichlet evaluation at $s$ equals $\Phi_v(s)$. -/
def bosonToDirichletConj : BosonFock ≃ₗᵢ⋆[ℂ] DirichletFock where
  toFun v := ofDirichletSeq (fun k ↦ star (v k) / (factWeight k : ℂ))
    (summable_div_factWeight (fun _ z ↦ star z) fun _ _ ↦ norm_star _)
  invFun d := ⟨fun k ↦ (factWeight k : ℂ) * star (dirichletCoeff d k), memℓp_gen <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact (summable_dirichletCoeff_sq d).congr fun k ↦ by
      rw [norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (factWeight_pos k).le,
        mul_pow, ← pnatFactSq_cast_real]⟩
  map_add' u v := dirichletFock_ext fun k ↦ by simp [star_add, add_div]
  map_smul' c v := dirichletFock_ext fun k ↦ by
    change dirichletCoeff (ofDirichletSeq _ _) k =
      dirichletCoeff ((starRingEnd ℂ) c • ofDirichletSeq _ _) k
    rw [dirichletCoeff_ofDirichletSeq, dirichletCoeff_smul, dirichletCoeff_ofDirichletSeq,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, star_mul, mul_div_assoc, starRingEnd_apply]
    ring
  left_inv v := lp.ext (funext fun k ↦ by
    change ((factWeight k : ℂ) * star (dirichletCoeff (ofDirichletSeq _ _) k)) = v k
    rw [dirichletCoeff_ofDirichletSeq, star_div₀, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k))])
  right_inv d := dirichletFock_ext fun k ↦ by
    change dirichletCoeff (ofDirichletSeq _ _) k = dirichletCoeff d k
    rw [dirichletCoeff_ofDirichletSeq, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k))]
  norm_map' v := norm_ofDirichletSeq_div v (fun _ z ↦ star z) (fun _ _ ↦ norm_star _)

@[simp] theorem dirichletCoeff_bosonToDirichletConj (v : BosonFock) (k : ℕ+) :
    dirichletCoeff (bosonToDirichletConj v) k = star (v k) / (factWeight k : ℂ) := by
  dsimp [bosonToDirichletConj]; exact dirichletCoeff_ofDirichletSeq _ _ k
@[simp] theorem bosonToDirichletConj_symm_apply (d : DirichletFock) (k : ℕ+) :
    bosonToDirichletConj.symm d k = (factWeight k : ℂ) * star (dirichletCoeff d k) := by rfl

/-- Coefficient sequence of `d : DirichletFock` on `ℕ`, supported on `ℕ+`. -/
def dirichletSeq (d : DirichletFock) : ℕ → ℂ
  | 0 => 0
  | k + 1 => dirichletCoeff d ⟨k + 1, Nat.succ_pos k⟩
@[simp] theorem dirichletSeq_zero (d : DirichletFock) : dirichletSeq d 0 = 0 := by rfl
@[simp] theorem dirichletSeq_pnat (d : DirichletFock) (k : ℕ+) :
    dirichletSeq d k = dirichletCoeff d k := by
  obtain ⟨n, hn⟩ := k; cases n with
  | zero => exact False.elim (lt_irrefl 0 hn)
  | succ m => rfl

/-- Evaluation of $d \in \mathrm{DirichletFock}$ as a Dirichlet series $\sum_k d_k k^{-s}$. -/
def dirichletEval (s : ℂ) (d : DirichletFock) : ℂ := LSeries (dirichletSeq d) s
theorem dirichletEval_def (s : ℂ) (d : DirichletFock) :
    dirichletEval s d = LSeries (dirichletSeq d) s := by rfl

private lemma dirichletSeq_eq_conj (d : DirichletFock) :
    dirichletSeq d = dirichletTransformSeq (bosonToDirichletConj.symm d) := by
  ext n; cases n with
  | zero => rfl
  | succ k =>
    let kp : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    change dirichletCoeff d kp =
      star ((bosonToDirichletConj.symm d : BosonFock) kp) / (factWeight kp : ℂ)
    rw [bosonToDirichletConj_symm_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (factWeight_ne_zero kp))]

theorem dirichletEval_eq_dirichletTransform_conj (s : ℂ) (d : DirichletFock) :
    dirichletEval s d = dirichletTransform (bosonToDirichletConj.symm d) s := by
  rw [dirichletEval_def, dirichletTransform_apply, dirichletSeq_eq_conj]

@[simp] theorem dirichletEval_bosonToDirichletConj (s : ℂ) (v : BosonFock) :
    dirichletEval s (bosonToDirichletConj v) = dirichletTransform v s := by
  rw [dirichletEval_eq_dirichletTransform_conj, bosonToDirichletConj.symm_apply_apply]

theorem dirichletEval_eq_tsum {s : ℂ} (hs : 1 / 2 < s.re) (d : DirichletFock) :
    dirichletEval s d = ∑' k : ℕ+, dirichletCoeff d k * (k : ℂ) ^ (-s) := by
  rw [dirichletEval_eq_dirichletTransform_conj, dirichletTransform_eq_tsum _ hs]
  refine tsum_congr fun k ↦ ?_
  rw [bosonToDirichletConj_symm_apply, star_mul, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_conj, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k))]

/-- Unbounded site creation operator $\hat{a}_p^\dagger$ transported to `DirichletFock`. -/
def dirichletCreateSite (p : Nat.Primes) : DirichletFock →ₗ.[ℂ] DirichletFock :=
  LinearPMap.unitaryConj bosonToDirichletFock (createSite p)
theorem dirichletCreateSite_def (p : Nat.Primes) :
    dirichletCreateSite p = LinearPMap.unitaryConj bosonToDirichletFock (createSite p) := by rfl

theorem mem_dirichletCreateSite_domain_iff (p : Nat.Primes) (d : DirichletFock) :
    d ∈ (dirichletCreateSite p).domain ↔
      Summable (fun k : ℕ+ ↦ (pnatFactSq k : ℝ) * ‖dirichletCoeff d k‖ ^ 2 *
        (primeExp p k : ℝ)) := by
  rw [dirichletCreateSite_def, LinearPMap.mem_unitaryConj_domain_iff, createSite_domain,
    mem_siteDomain_iff]
  exact summable_congr fun k ↦ by
    rw [bosonToDirichletFock_symm_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (factWeight_pos k).le, mul_pow, ← pnatFactSq_cast_real]

/-- Explicit coefficient action of $\hat{a}_p^\dagger$ on `DirichletFock` (line 354):
$(\hat{a}_p^\dagger d)_m = d_{m/p}$ if $p \mid m$ and $0$ otherwise. -/
theorem dirichletCoeff_dirichletCreateSite (p : Nat.Primes)
    (d : (dirichletCreateSite p).domain) (m : ℕ+) :
    dirichletCoeff (dirichletCreateSite p d) m =
      if _ : (p : ℕ+) ∣ m then dirichletCoeff (d : DirichletFock) (PNat.divExact m p) else 0 := by
  change dirichletCoeff
      (LinearPMap.unitaryConj bosonToDirichletFock (createSite p) ⟨d.1, d.2⟩) m = _
  rw [LinearPMap.unitaryConj_apply, dirichletCoeff_bosonToDirichletFock]
  erw [createSite_apply]
  split_ifs with hp
  · rw [bosonToDirichletFock_symm_apply, Subtype.coe_mk, factWeight_div_prime hp]
    have hne1 : (factWeight (PNat.divExact m p) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (factWeight_ne_zero _)
    have hne2 : ((Real.sqrt (primeExp p m : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (primeExp_pos_of_dvd hp))).ne'
    rw [Complex.ofReal_mul]; field_simp [hne1, hne2]
  · exact zero_div _

/-- Dirichlet-series identity $\hat{a}_p^\dagger \sum_k d_k k^{-s} = \sum_k d_k (kp)^{-s}$
(line 354) for $\mathrm{Re}(s) > 1/2$. -/
theorem dirichletEval_dirichletCreateSite (p : Nat.Primes)
    (d : (dirichletCreateSite p).domain) {s : ℂ} (hs : 1 / 2 < s.re) :
    dirichletEval s (dirichletCreateSite p d) =
      (p : ℂ) ^ (-s) * dirichletEval s (d : DirichletFock) := by
  rw [dirichletEval_eq_tsum hs, dirichletEval_eq_tsum hs, ← tsum_mul_left]
  simp_rw [dirichletCoeff_dirichletCreateSite]
  have htsum := ((mul_left_injective (p : ℕ+)).tsum_eq
    (f := fun m : ℕ+ ↦ (if _ : (p : ℕ+) ∣ m then
      dirichletCoeff (d : DirichletFock) (PNat.divExact m p) else 0) * (m : ℂ) ^ (-s))
    fun m hm ↦ by
      by_cases hp : (p : ℕ+) ∣ m
      · exact ⟨PNat.divExact m p, (mul_comm _ _).trans (PNat.mul_div_exact hp)⟩
      · simp only [Function.mem_support, dite_eq_right hp, zero_mul, ne_eq,
          not_true_eq_false] at hm).symm
  refine htsum.trans (tsum_congr fun k ↦ ?_)
  have hdiv : PNat.divExact (k * (p : ℕ+)) p = k := mul_left_cancel (a := (p : ℕ+))
    ((PNat.mul_div_exact (dvd_mul_left (p : ℕ+) k)).trans (mul_comm k (p : ℕ+)))
  rw [dite_eq_left (dvd_mul_left (p : ℕ+) k), hdiv, PNat.mul_coe, Nat.cast_mul,
    Nat.Primes.coe_pnat_nat, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Complex.ofReal_natCast, Complex.ofReal_natCast]; ring

/-- Transform identity $\Phi_{\hat{a}_p^\dagger v}(s) = p^{-s} \Phi_v(s)$ via adjointness with
$|s\rangle$ (line 359). -/
theorem dirichletTransform_createSite (p : Nat.Primes) {v : BosonFock} (hv : v ∈ siteDomain p)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    dirichletTransform (createSite p ⟨v, hv⟩) s = (p : ℂ) ^ (-s) * dirichletTransform v s := by
  have hv' : v ∈ (createSite p).domain := hv
  have hadj : ⟪(annihilSite p ⟨ncs s, ncs_mem_siteDomain hs p⟩ : BosonFock), v⟫_ℂ =
      ⟪ncs s, (createSite p ⟨v, hv'⟩ : BosonFock)⟫_ℂ :=
    inner_annihilSite_eq_inner_createSite p ⟨ncs s, ncs_mem_siteDomain hs p⟩ ⟨v, hv'⟩
  rw [dirichletTransform_eq_exp_mul_inner _ hs, dirichletTransform_eq_exp_mul_inner _ hs]
  change (Real.exp (Real.primeZeta (2 * s.re) / 2) : ℂ) *
      ⟪(createSite p ⟨v, hv'⟩ : BosonFock), ncs s⟫_ℂ = _
  rw [← inner_conj_symm (createSite p ⟨v, hv'⟩ : BosonFock) (ncs s), ← hadj,
    annihilSite_ncs hs p, inner_smul_left, starRingEnd_apply, star_mul,
    ← starRingEnd_apply, ← inner_conj_symm]
  simp only [Complex.star_def, Complex.conj_conj]; ring

/-- Unbounded site annihilation operator $\hat{a}_p$ transported to `DirichletFock`. -/
def dirichletAnnihilSite (p : Nat.Primes) : DirichletFock →ₗ.[ℂ] DirichletFock :=
  LinearPMap.unitaryConj bosonToDirichletFock (annihilSite p)
theorem dirichletAnnihilSite_def (p : Nat.Primes) :
    dirichletAnnihilSite p = LinearPMap.unitaryConj bosonToDirichletFock (annihilSite p) := by rfl

theorem mem_dirichletAnnihilSite_domain_iff (p : Nat.Primes) (d : DirichletFock) :
    d ∈ (dirichletAnnihilSite p).domain ↔
      Summable (fun k : ℕ+ ↦ (pnatFactSq k : ℝ) * ‖dirichletCoeff d k‖ ^ 2 *
        (primeExp p k : ℝ)) := by
  rw [dirichletAnnihilSite_def, LinearPMap.mem_unitaryConj_domain_iff, annihilSite_domain,
    ← createSite_domain p, ← LinearPMap.mem_unitaryConj_domain_iff, ← dirichletCreateSite_def]
  exact mem_dirichletCreateSite_domain_iff p d

/-- Explicit coefficient action of $\hat{a}_p$ on `DirichletFock` (line 357):
$(\hat{a}_p d)_k = (a_p(k) + 1)\, d_{kp}$. -/
theorem dirichletCoeff_dirichletAnnihilSite (p : Nat.Primes)
    (d : (dirichletAnnihilSite p).domain) (k : ℕ+) :
    dirichletCoeff (dirichletAnnihilSite p d) k =
      ((primeExp p k + 1 : ℕ) : ℂ) * dirichletCoeff (d : DirichletFock) (k * (p : ℕ+)) := by
  change dirichletCoeff
      (LinearPMap.unitaryConj bosonToDirichletFock (annihilSite p) ⟨d.1, d.2⟩) k = _
  rw [LinearPMap.unitaryConj_apply, dirichletCoeff_bosonToDirichletFock]
  have ha : (annihilSite p ⟨bosonToDirichletFock.symm (d : DirichletFock),
      (LinearPMap.mem_unitaryConj_domain_iff).mp d.2⟩ : BosonFock) k =
      ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        bosonToDirichletFock.symm (d : DirichletFock) (k * (p : ℕ+)) :=
    annihilSite_apply p _ k
  change (annihilSite p ⟨bosonToDirichletFock.symm (d : DirichletFock), _⟩ : BosonFock) k /
      (factWeight k : ℂ) = _
  rw [ha, bosonToDirichletFock_symm_apply, mul_comm k (p : ℕ+), factWeight_mul_prime p k,
    Complex.ofReal_mul]
  have hsq : ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 =
      ((primeExp p k + 1 : ℕ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hf_ne : (factWeight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k)
  rw [mul_comm (p : ℕ+) k]; field_simp [hf_ne]; rw [hsq]; ring

/-- Dirichlet-series identity $\hat{a}_p \sum_k d_k k^{-s} = \sum_k d_{kp}[a_p(k)+1] k^{-s}$
(line 357) for $\mathrm{Re}(s) > 1/2$. -/
theorem dirichletEval_dirichletAnnihilSite (p : Nat.Primes)
    (d : (dirichletAnnihilSite p).domain) {s : ℂ} (hs : 1 / 2 < s.re) :
    dirichletEval s (dirichletAnnihilSite p d) =
      ∑' k : ℕ+, ((primeExp p k + 1 : ℕ) : ℂ) *
        dirichletCoeff (d : DirichletFock) (k * (p : ℕ+)) * (k : ℂ) ^ (-s) := by
  rw [dirichletEval_eq_tsum hs]
  exact tsum_congr fun k ↦ by rw [dirichletCoeff_dirichletAnnihilSite]

/-- Transform identity for $\Phi_{\hat{a}_p v}(s)$ via conjugate `DirichletFock` coefficients
(line 359). -/
theorem dirichletTransform_annihilSite (p : Nat.Primes) {v : BosonFock} (hv : v ∈ siteDomain p)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    dirichletTransform (annihilSite p ⟨v, hv⟩) s =
      ∑' k : ℕ+, ((primeExp p k + 1 : ℕ) : ℂ) *
        dirichletCoeff (bosonToDirichletConj v) (k * (p : ℕ+)) * (k : ℂ) ^ (-s) := by
  rw [dirichletTransform_eq_tsum _ hs]; refine tsum_congr fun k ↦ ?_
  have ha : (annihilSite p ⟨v, hv⟩ : BosonFock) k =
      ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * v (k * (p : ℕ+)) :=
    annihilSite_apply p ⟨v, hv⟩ k
  rw [ha, star_mul, Complex.star_def, Complex.conj_ofReal, dirichletCoeff_bosonToDirichletConj,
    mul_comm k (p : ℕ+), factWeight_mul_prime p k, Complex.ofReal_mul]
  have hsq : ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 =
      ((primeExp p k + 1 : ℕ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hf_ne : (factWeight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k)
  have hr_ne : ((Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mul_comm (p : ℕ+) k]; field_simp [hf_ne, hr_ne]; rw [hsq, Complex.star_def]; ring

/-- Unbounded site number operator $\hat{N}_p$ transported to `DirichletFock`.
-/
def dirichletSiteNumberOp (p : Nat.Primes) : DirichletFock →ₗ.[ℂ] DirichletFock :=
  LinearPMap.unitaryConj bosonToDirichletFock (siteNumberOp p)
theorem dirichletSiteNumberOp_def (p : Nat.Primes) :
    dirichletSiteNumberOp p = LinearPMap.unitaryConj bosonToDirichletFock (siteNumberOp p) := by rfl

theorem mem_dirichletSiteNumberOp_domain_iff (p : Nat.Primes) (d : DirichletFock) :
    d ∈ (dirichletSiteNumberOp p).domain ↔
      Summable (fun k : ℕ+ ↦ (pnatFactSq k : ℝ) * ‖dirichletCoeff d k‖ ^ 2 *
        (primeExp p k : ℝ) ^ 2) := by
  rw [dirichletSiteNumberOp_def, LinearPMap.mem_unitaryConj_domain_iff, siteNumberOp_domain,
    mem_siteNumberDomain_iff]
  exact summable_congr fun k ↦ by
    rw [bosonToDirichletFock_symm_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (factWeight_pos k).le, mul_pow, ← pnatFactSq_cast_real]

/-- Coefficient action $(\hat{N}_p d)_k = a_p(k) d_k$ on `DirichletFock`. -/
theorem dirichletCoeff_dirichletSiteNumberOp (p : Nat.Primes)
    (d : (dirichletSiteNumberOp p).domain) (k : ℕ+) :
    dirichletCoeff (dirichletSiteNumberOp p d) k =
      (primeExp p k : ℂ) * dirichletCoeff (d : DirichletFock) k := by
  change dirichletCoeff
    (LinearPMap.unitaryConj bosonToDirichletFock (siteNumberOp p) ⟨d.1, d.2⟩) k = _
  rw [LinearPMap.unitaryConj_apply]
  change dirichletCoeff (bosonToDirichletFock (MeasureTheory.lpDiagonalOp
    (fun j : ℕ+ ↦ (primeExp p j : ℂ)) ⟨bosonToDirichletFock.symm d, _⟩)) k = _
  rw [dirichletCoeff_bosonToDirichletFock, MeasureTheory.lpDiagonalOp_apply,
    bosonToDirichletFock_symm_apply]
  have hf_ne : (factWeight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k)
  field_simp [hf_ne]

/-- Dirichlet-series formula `\label{Np_on_Phi}` for $\mathrm{Re}(s) > 1/2$. -/
theorem dirichletEval_dirichletSiteNumberOp (p : Nat.Primes)
    (d : (dirichletSiteNumberOp p).domain) {s : ℂ} (hs : 1 / 2 < s.re) :
    dirichletEval s (dirichletSiteNumberOp p d) =
      ∑' k : ℕ+, (primeExp p k : ℂ) * dirichletCoeff (d : DirichletFock) k * (k : ℂ) ^ (-s) := by
  rw [dirichletEval_eq_tsum hs]
  exact tsum_congr fun k ↦ by rw [dirichletCoeff_dirichletSiteNumberOp]

theorem isSelfAdjoint_dirichletSiteNumberOp (p : Nat.Primes) :
    IsSelfAdjoint (dirichletSiteNumberOp p) :=
  LinearPMap.isSelfAdjoint_unitaryConj (isSelfAdjoint_siteNumberOp p)

/-- Unbounded total number operator $\hat{N}$ transported to `DirichletFock`.
-/
def dirichletTotalNumberOp : DirichletFock →ₗ.[ℂ] DirichletFock :=
  LinearPMap.unitaryConj bosonToDirichletFock totalNumberOp
theorem dirichletTotalNumberOp_def :
    dirichletTotalNumberOp = LinearPMap.unitaryConj bosonToDirichletFock totalNumberOp := by rfl

theorem mem_dirichletTotalNumberOp_domain_iff (d : DirichletFock) :
    d ∈ dirichletTotalNumberOp.domain ↔
      Summable (fun k : ℕ+ ↦ (pnatFactSq k : ℝ) * ‖dirichletCoeff d k‖ ^ 2 *
        (primeOmega k : ℝ) ^ 2) := by
  rw [dirichletTotalNumberOp_def, LinearPMap.mem_unitaryConj_domain_iff, totalNumberOp_domain,
    mem_totalNumberDomain_iff]
  exact summable_congr fun k ↦ by
    rw [bosonToDirichletFock_symm_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (factWeight_pos k).le, mul_pow, ← pnatFactSq_cast_real]

/-- Coefficient action $(\hat{N} d)_k = \Omega(k) d_k$ on `DirichletFock`. -/
theorem dirichletCoeff_dirichletTotalNumberOp (d : dirichletTotalNumberOp.domain) (k : ℕ+) :
    dirichletCoeff (dirichletTotalNumberOp d) k =
      (primeOmega k : ℂ) * dirichletCoeff (d : DirichletFock) k := by
  change dirichletCoeff
    (LinearPMap.unitaryConj bosonToDirichletFock totalNumberOp ⟨d.1, d.2⟩) k = _
  rw [LinearPMap.unitaryConj_apply]
  change dirichletCoeff (bosonToDirichletFock (MeasureTheory.lpDiagonalOp
    (fun j : ℕ+ ↦ (primeOmega j : ℂ)) ⟨bosonToDirichletFock.symm d, _⟩)) k = _
  rw [dirichletCoeff_bosonToDirichletFock, MeasureTheory.lpDiagonalOp_apply,
    bosonToDirichletFock_symm_apply]
  have hf_ne : (factWeight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k)
  field_simp [hf_ne]

/-- Dirichlet-series formula `\label{N_on_Phi}` for $\mathrm{Re}(s) > 1/2$. -/
theorem dirichletEval_dirichletTotalNumberOp (d : dirichletTotalNumberOp.domain) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    dirichletEval s (dirichletTotalNumberOp d) =
      ∑' k : ℕ+, (primeOmega k : ℂ) * dirichletCoeff (d : DirichletFock) k * (k : ℂ) ^ (-s) := by
  rw [dirichletEval_eq_tsum hs]
  exact tsum_congr fun k ↦ by rw [dirichletCoeff_dirichletTotalNumberOp]

theorem isSelfAdjoint_dirichletTotalNumberOp : IsSelfAdjoint dirichletTotalNumberOp :=
  LinearPMap.isSelfAdjoint_unitaryConj isSelfAdjoint_totalNumberOp

end Papers.arxiv_2412_05991

end
