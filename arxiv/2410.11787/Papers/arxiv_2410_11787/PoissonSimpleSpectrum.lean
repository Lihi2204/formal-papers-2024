module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.Basic
public import PaperLib.Dynamics.Ergodic.FockMixing
public import PaperLib.Dynamics.Ergodic.PoissonChaos
public import Papers.arxiv_2410_11787.KatokLimits
public import Papers.arxiv_2410_11787.PoissonSpectrum
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics
public import Papers.arxiv_2410_11787.SpectralProperties
public import Papers.arxiv_2410_11787.UnitarySpectrum

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Simple Spectrum of Poisson Suspensions via Katok-Spacer Stages

Formalizes the Katok-spacer weak-limit argument on symmetric Fock space establishing simple
unitary spectrum for the Poisson suspension over a rank-one automorphism with binary half-identity
and Katok-spacer stages, together with the analysis and counterexample for the literal two-block
parameter formula on `main.tex` line 170.

## Main declarations

- `Papers.«arxiv-2410.11787».tendsto_inner_fockUnitary_katok`: weak operator convergence on
  exponential Fock vectors along multi-block Katok-spacer stages.
- `Papers.«arxiv-2410.11787».hasSimpleUnitarySpectrum_fockZeroMeanOp`,
  `Papers.«arxiv-2410.11787».hasSimpleUnitarySpectrum_poissonZeroMeanOp`,
  `Papers.«arxiv-2410.11787».hasSimpleUnitarySpectrum_poissonAut`: simple unitary spectrum of the
  Poisson suspension on both $L^2_0(\mu_\circ)$ and $L^2(\mu_\circ)$ when `p.HasBinaryHalfStages`
  and `p.HasAllKatokStages`.
- `Papers.«arxiv-2410.11787».RankOneParams.HasTwoBlockKatokStage`,
  `Papers.«arxiv-2410.11787».RankOneParams.height_succ_of_hasTwoBlockKatokStage`,
  `Papers.«arxiv-2410.11787».RankOneParams.katok_twoBlock_not_poly` (with
  `RankOneParams.literal_katok_formula_inconsistent`,
  `RankOneParams.tendsto_inner_koopmanOp_twoBlock`, `twoBlockKatokParams`,
  `twoBlockKatokParams_hasTwoBlockKatokStage`, and `twoBlockKatokParams_not_poly` in
  `KatokTwoBlock.lean`): formalization and counterexample for the literal two-block
  Katok spacer formula.

## Source correspondence

Corresponds to the Katok-spacer modification (`\bf Modification. \rm`, `main.tex` lines 170–171)
and simple spectrum of $\exp(\mathbf{S})$ in Sections 2–3 of `arXiv:2410.11787`.

## Formalization notes

On `main.tex` line 170, the literal two-block specification $r_j = 2j$, $s_j(i) = 0$ for
$i \le j$, $s_j(i) = 1$ for $i \le 2j$ has overlapping bounds
(`KatokTwoBlock.lean`: `RankOneParams.literal_katok_formula_inconsistent`), and on its
piecewise interpretation (`RankOneParams.HasTwoBlockKatokStage`) yields
$h_{j+1} = 2j \cdot h_j + j$ (`height_succ_of_hasTwoBlockKatokStage`) with weak operator limit
$\frac{1}{2} I + \frac{1}{2} U$ along $U^{h_j + 1}$
(`RankOneParams.tendsto_inner_koopmanOp_twoBlock`), rather than approximating arbitrary
polynomials in $U$ (`RankOneParams.katok_twoBlock_not_poly`, `twoBlockKatokParams`,
`twoBlockKatokParams_not_poly`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set PaperLib.SymmetricFock _root_.SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

local notation "fockUnitary" => _root_.SymmetricFock.secondQuantUnitary

namespace Papers.arxiv_2410_11787

/-! ### 1. Fock Weak Operator Limits Along Katok-Spacer Stages -/

section FockKatokLimits

/-- Along Katok-spacer stages, powers of the second-quantized Koopman operator converge weakly
on exponential vectors `expVec f` to `expVec (∑ i, (a i / 2^M) U^{n i} f)`. -/
lemma tendsto_inner_fockUnitary_katok (p : RankOneParams) (hk : p.HasAllKatokStages)
    (K : ℕ) (n a : Fin K → ℕ) (M : ℕ)
    (hK : 1 ≤ K) (ha : ∀ i, 1 ≤ a i) (hsum : ∑ i : Fin K, a i < 2 ^ M)
    (f g : Lp ℂ 2 phaseVol) :
    let j : ℕ → ℕ := fun q₀ ↦ (hk K n a M hK ha hsum q₀).choose
    let D := 2 * Finset.univ.sup n + 1
    Tendsto
      (fun q₀ ↦ ⟪(fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving) ^
          (p.height (j q₀) + D)) (expVec f), expVec g⟫_ℂ)
      atTop
      (𝓝 (Complex.exp (∑ i : Fin K, ((a i : ℂ) / (2 ^ M : ℂ)) *
        ⟪(koopmanL2CLM p.equiv p.measurePreserving ^ n i) f, g⟫_ℂ))) := by
  intro j D
  have heq : ∀ q₀ : ℕ,
      ⟪(fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving) ^
          (p.height (j q₀) + D)) (expVec f), expVec g⟫_ℂ =
        Complex.exp ⟪(koopmanL2CLM p.equiv p.measurePreserving ^
          (p.height (j q₀) + D)) f, g⟫_ℂ := fun q₀ ↦ by
    rw [← fockUnitary_pow_eq, secondQuantUnitary_expVec, baseUnitaryEquiv_pow, inner_expVec]
  refine (tendsto_congr heq).mpr ?_
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    (p.tendsto_inner_koopmanOp_katok hk n a M hK ha hsum f g)

private def baseFockOp (p : RankOneParams) :
    SymFock (Lp ℂ 2 phaseVol) →L[ℂ] SymFock (Lp ℂ 2 phaseVol) :=
  fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving)

private lemma coe_fockUnitary_pow (p : RankOneParams) (m : ℕ) (Ψ₀ : SymFock (Lp ℂ 2 phaseVol)) :
    (baseFockOp p ^ m) Ψ₀ =
      (fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving) ^ m) Ψ₀ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, ih]
    rfl

private lemma tendsto_inner_expVec_katok_all (p : RankOneParams) (hk : p.HasAllKatokStages)
    (K : ℕ) (n a : Fin K → ℕ) (M : ℕ)
    (hK : 1 ≤ K) (ha : ∀ i, 1 ≤ a i) (hsum : ∑ i : Fin K, a i < 2 ^ M)
    (f : Lp ℂ 2 phaseVol) (Φ : SymFock (Lp ℂ 2 phaseVol)) :
    let j : ℕ → ℕ := fun q₀ ↦ (hk K n a M hK ha hsum q₀).choose
    let D := 2 * Finset.univ.sup n + 1
    let h := ∑ i : Fin K, (((a i : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) •
      (koopmanL2CLM p.equiv p.measurePreserving ^ n i) f
    Tendsto
      (fun q₀ ↦ ⟪Φ, (fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving) ^
          (p.height (j q₀) + D)) (expVec f)⟫_ℂ)
      atTop (𝓝 ⟪Φ, expVec h⟫_ℂ) := by
  intro j D h
  let ΓU := baseFockOp p
  have hΓU_pow := coe_fockUnitary_pow p
  have hnorm_ΓU : ∀ m : ℕ, ‖(ΓU ^ m) (expVec f)‖ = ‖expVec f‖ := fun m ↦ by
    rw [hΓU_pow, ← fockUnitary_pow_eq, LinearIsometryEquiv.norm_map]
  have hdense_lim : ∀ Ψ ∈ Submodule.span ℂ (Set.range (expVec (H := Lp ℂ 2 phaseVol))),
      Tendsto (fun q₀ ↦ ⟪Ψ, (ΓU ^ (p.height (j q₀) + D)) (expVec f)⟫_ℂ)
        atTop (𝓝 ⟪Ψ, expVec h⟫_ℂ) := by
    intro Ψ hΨ
    induction hΨ using Submodule.span_induction with
    | mem _ hmem =>
      rcases hmem with ⟨g, rfl⟩
      have hraw := tendsto_inner_fockUnitary_katok p hk K n a M hK ha hsum f g
      have hconj := Complex.continuous_conj.continuousAt.tendsto.comp hraw
      have hinner_h : conj (Complex.exp (∑ i : Fin K, ((a i : ℂ) / (2 ^ M : ℂ)) *
          ⟪(koopmanL2CLM p.equiv p.measurePreserving ^ n i) f, g⟫_ℂ)) =
          ⟪expVec g, expVec h⟫_ℂ := by
        rw [inner_expVec, ← Complex.exp_conj, map_sum]
        congr 1
        rw [inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, map_mul, map_div₀, Complex.conj_natCast, map_pow,
          Complex.conj_ofNat, inner_conj_symm]
        push_cast
        rfl
      rw [hinner_h] at hconj
      refine (tendsto_congr fun q₀ ↦ ?_).mpr hconj
      rw [hΓU_pow]
      exact (inner_conj_symm _ _).symm
    | zero => simp
    | add x y _ _ ihx ihy =>
      simp only [inner_add_left]
      exact ihx.add ihy
    | smul c x _ ihx =>
      simp only [inner_smul_left]
      exact tendsto_const_nhds.mul ihx
  rw [Metric.tendsto_nhds]
  intro ε hε
  let B : ℝ := ‖expVec f‖ + ‖expVec h‖ + 1
  have hB : 0 < B := by positivity
  obtain ⟨Ψ, hΨ_mem, hΨ_dist⟩ := Metric.mem_closure_iff.mp
    (dense_span_range_expVec (H := Lp ℂ 2 phaseVol) Φ) (ε / (2 * B)) (by positivity)
  rw [dist_eq_norm] at hΨ_dist
  have hev := Metric.tendsto_nhds.mp (hdense_lim Ψ hΨ_mem) (ε / 2) (half_pos hε)
  refine hev.mono fun q₀ hq₀ ↦ ?_
  rw [Complex.dist_eq] at hq₀ ⊢
  let x := (ΓU ^ (p.height (j q₀) + D)) (expVec f)
  let y := expVec h
  have hsplit : ⟪Φ, x⟫_ℂ - ⟪Φ, y⟫_ℂ =
      ⟪Φ - Ψ, x - y⟫_ℂ + (⟪Ψ, x⟫_ℂ - ⟪Ψ, y⟫_ℂ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, sub_add_cancel]
  have hdiff_le : ‖(ΓU ^ (p.height (j q₀) + D)) (expVec f) - expVec h‖ ≤ B := by
    calc
      ‖(ΓU ^ (p.height (j q₀) + D)) (expVec f) - expVec h‖
          ≤ ‖(ΓU ^ (p.height (j q₀) + D)) (expVec f)‖ + ‖expVec h‖ := norm_sub_le _ _
      _ = ‖expVec f‖ + ‖expVec h‖ := by rw [hnorm_ΓU]
      _ ≤ B := by linarith
  have hterm1 : ‖⟪Φ - Ψ, (ΓU ^ (p.height (j q₀) + D)) (expVec f) - expVec h⟫_ℂ‖ < ε / 2 := by
    calc
      ‖⟪Φ - Ψ, (ΓU ^ (p.height (j q₀) + D)) (expVec f) - expVec h⟫_ℂ‖
          ≤ ‖Φ - Ψ‖ * ‖(ΓU ^ (p.height (j q₀) + D)) (expVec f) - expVec h‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖Φ - Ψ‖ * B := mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)
      _ < (ε / (2 * B)) * B := mul_lt_mul_of_pos_right hΨ_dist hB
      _ = ε / 2 := by
        rw [div_eq_mul_inv, mul_inv, mul_assoc ε, mul_assoc (2⁻¹ : ℝ),
          inv_mul_cancel₀ hB.ne', mul_one, ← div_eq_mul_inv]
  have hstep : ⟪Φ, (fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving) ^
      (p.height (j q₀) + D)) (expVec f)⟫_ℂ =
      ⟪Φ, (ΓU ^ (p.height (j q₀) + D)) (expVec f)⟫_ℂ := by
    rw [hΓU_pow]
  rw [hstep]
  calc
    ‖⟪Φ, (ΓU ^ (p.height (j q₀) + D)) (expVec f)⟫_ℂ - ⟪Φ, expVec h⟫_ℂ‖
        ≤ ‖⟪Φ - Ψ, (ΓU ^ (p.height (j q₀) + D)) (expVec f) - expVec h⟫_ℂ‖ +
          ‖⟪Ψ, (ΓU ^ (p.height (j q₀) + D)) (expVec f)⟫_ℂ - ⟪Ψ, expVec h⟫_ℂ‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hq₀
    _ = ε := add_halves ε

end FockKatokLimits

/-! ### 2. Analytic Continuation on Coherent Vectors and Simple Spectrum -/

section SimpleSpectrumOfKatok

private lemma norm_dirDerivPurePow_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (n : ℕ) (u v : H) :
    ‖TensorPow.dirDerivPurePow n u v‖ ≤ (n : ℝ) * ‖v‖ * ‖u‖ ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [TensorPow.dirDerivPurePow_succ]
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map, TensorProduct.norm_tmul,
      TensorProduct.norm_tmul, TensorPow.norm_purePow]
    cases m with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel] at ih
      push_cast at ih
      have hmul : ‖u‖ * ‖TensorPow.dirDerivPurePow (k + 1) u v‖ ≤
          (k + 1 : ℝ) * ‖v‖ * ‖u‖ ^ (k + 1) := by
        calc
          ‖u‖ * ‖TensorPow.dirDerivPurePow (k + 1) u v‖
              ≤ ‖u‖ * ((k + 1 : ℝ) * ‖v‖ * ‖u‖ ^ k) :=
            mul_le_mul_of_nonneg_left ih (norm_nonneg _)
          _ = (k + 1 : ℝ) * ‖v‖ * (‖u‖ * ‖u‖ ^ k) := by ring
          _ = (k + 1 : ℝ) * ‖v‖ * ‖u‖ ^ (k + 1) := by rw [← pow_succ']
      push_cast
      linarith

private lemma hasDerivAt_inner_expVec_component {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Φ : SymFock H) (h v : H) (n : ℕ) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
        ⟪Φ n, symPow n (h + w • v)⟫_ℂ)
      ((((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
        ⟪Φ n, dirDerivSymPow n (h + z • v) v⟫_ℂ) z := by
  have hd_pure := TensorPow.hasDerivAt_purePow_line_complex n h v z
  let L : TensorPow H n →L[ℂ] ℂ :=
    (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • innerSL ℂ (Φ n : TensorPow H n)
  have hcomp := (L.hasFDerivAt (x := TensorPow.purePow n (h + z • v))).comp_hasDerivAt z hd_pure
  simpa [L, Function.comp_def, smul_eq_mul] using hcomp

private lemma differentiable_inner_expVec_line {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Φ : SymFock H) (h v : H) :
    Differentiable ℂ (fun z : ℂ ↦ ⟪Φ, expVec (h + z • v)⟫_ℂ) := by
  intro z₀
  let B : ℝ := ‖h‖ + (‖z₀‖ + 1) * ‖v‖ + 1
  have hB_ge : 1 ≤ B := by
    have : 0 ≤ ‖h‖ + (‖z₀‖ + 1) * ‖v‖ := by positivity
    linarith
  let g : ℕ → ℂ → ℂ := fun n w ↦
    (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * ⟪Φ n, symPow n (h + w • v)⟫_ℂ
  let g' : ℕ → ℂ → ℂ := fun n w ↦
    (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * ⟪Φ n, dirDerivSymPow n (h + w • v) v⟫_ℂ
  let u : ℕ → ℝ := fun n ↦
    ((Real.sqrt (n.factorial : ℝ))⁻¹) * ‖Φ n‖ * ((n : ℝ) * ‖v‖ * B ^ (n - 1))
  have hu_sum : Summable u := by
    have hphi : Summable (fun n : ℕ ↦ ‖Φ n‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp Φ).summable (by norm_num)
    have hexp : Summable (fun n : ℕ ↦ ((2 * B) ^ 2) ^ n / (n.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp ((2 * B) ^ 2)).summable
    have hdom : Summable (fun n : ℕ ↦
        ‖v‖ * ((‖Φ n‖ ^ 2 + ((2 * B) ^ 2) ^ n / (n.factorial : ℝ)) / 2)) :=
      ((hphi.add hexp).div_const 2).mul_left ‖v‖
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))
        (by positivity))
      (fun n ↦ ?_) hdom
    cases n with
    | zero =>
      simp only [u, Nat.cast_zero, zero_mul, mul_zero]
      exact mul_nonneg (norm_nonneg _)
        (div_nonneg (add_nonneg (sq_nonneg _) (div_nonneg (by positivity) (Nat.cast_nonneg _)))
          zero_le_two)
    | succ m =>
      have hm1_le : (m + 1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := m + 1)).le
      have hB_pow : B ^ m ≤ B ^ (m + 1) := pow_le_pow_right₀ hB_ge (Nat.le_succ m)
      have h1 : (m + 1 : ℝ) * B ^ m ≤ (2 * B) ^ (m + 1) := by
        rw [mul_pow]
        exact mul_le_mul hm1_le hB_pow (by positivity) (by positivity)
      let termB : ℝ := (2 * B) ^ (m + 1) / Real.sqrt ((m + 1).factorial : ℝ)
      have h2 : u (m + 1) ≤ ‖v‖ * (‖Φ (m + 1)‖ * termB) := by
        dsimp only [u, termB]
        rw [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
        calc
          (Real.sqrt ((m + 1).factorial : ℝ))⁻¹ * ‖Φ (m + 1)‖ *
              ((m + 1 : ℝ) * ‖v‖ * B ^ m)
              = ‖v‖ * (‖Φ (m + 1)‖ *
                  (((m + 1 : ℝ) * B ^ m) / Real.sqrt ((m + 1).factorial : ℝ))) := by
            rw [div_eq_inv_mul]
            ring
          _ ≤ ‖v‖ * (‖Φ (m + 1)‖ *
                ((2 * B) ^ (m + 1) / Real.sqrt ((m + 1).factorial : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
              (norm_nonneg _)
            exact div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _)
      have hcs : ‖Φ (m + 1)‖ * termB ≤
          (‖Φ (m + 1)‖ ^ 2 + ((2 * B) ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ)) / 2 := by
        have hsq : 0 ≤ (‖Φ (m + 1)‖ - termB) ^ 2 := sq_nonneg _
        have htermB_sq : termB ^ 2 = ((2 * B) ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          dsimp only [termB]
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm (m + 1) 2, pow_mul]
        nlinarith
      exact h2.trans (mul_le_mul_of_nonneg_left hcs (norm_nonneg _))
  have hg_eq : ∀ w : ℂ, ⟪Φ, expVec (h + w • v)⟫_ℂ = ∑' n : ℕ, g n w := fun w ↦ by
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    change ⟪Φ n, (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) • symPow n (h + w • v)⟫_ℂ = _
    rw [inner_smul_right]
  have hg_z₀_sum : Summable (fun n : ℕ ↦ g n z₀) := by
    have hphi : Summable (fun n : ℕ ↦ ‖Φ n‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp Φ).summable (by norm_num)
    have hexp : Summable (fun n : ℕ ↦ (B ^ 2) ^ n / (n.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp (B ^ 2)).summable
    have hdom : Summable (fun n : ℕ ↦
        (‖Φ n‖ ^ 2 + (B ^ 2) ^ n / (n.factorial : ℝ)) / 2) :=
      (hphi.add hexp).div_const 2
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hu0 : ‖h + z₀ • v‖ ≤ B := by
      calc
        ‖h + z₀ • v‖ ≤ ‖h‖ + ‖z₀ • v‖ := norm_add_le _ _
        _ = ‖h‖ + ‖z₀‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ ‖h‖ + (‖z₀‖ + 1) * ‖v‖ := by gcongr; linarith
        _ ≤ B := by dsimp only [B]; linarith
    have hpow_le : ‖symPow n (h + z₀ • v)‖ ≤ B ^ n := by
      change ‖TensorPow.purePow n (h + z₀ • v)‖ ≤ B ^ n
      rw [TensorPow.norm_purePow]
      exact pow_le_pow_left₀ (norm_nonneg _) hu0 n
    let tB : ℝ := B ^ n / Real.sqrt (n.factorial : ℝ)
    have h1 : (Real.sqrt (n.factorial : ℝ))⁻¹ * ‖⟪Φ n, symPow n (h + z₀ • v)⟫_ℂ‖ ≤
        ‖Φ n‖ * tB := by
      calc
        (Real.sqrt (n.factorial : ℝ))⁻¹ * ‖⟪Φ n, symPow n (h + z₀ • v)⟫_ℂ‖
            ≤ (Real.sqrt (n.factorial : ℝ))⁻¹ * (‖Φ n‖ * ‖symPow n (h + z₀ • v)‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ ≤ (Real.sqrt (n.factorial : ℝ))⁻¹ * (‖Φ n‖ * B ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _))
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = ‖Φ n‖ * tB := by
          dsimp only [tB]
          rw [div_eq_inv_mul]
          ring
    have hcs : ‖Φ n‖ * tB ≤ (‖Φ n‖ ^ 2 + (B ^ 2) ^ n / (n.factorial : ℝ)) / 2 := by
      have hsq : 0 ≤ (‖Φ n‖ - tB) ^ 2 := sq_nonneg _
      have htB_sq : tB ^ 2 = (B ^ 2) ^ n / (n.factorial : ℝ) := by
        dsimp only [tB]
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm n 2, pow_mul]
      nlinarith
    exact h1.trans hcs
  have hd_ball : HasDerivAt (fun w : ℂ ↦ ∑' n : ℕ, g n w) (∑' n : ℕ, g' n z₀) z₀ :=
    hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
      (convex_ball z₀ 1).isPreconnected
      (fun n w _ ↦ hasDerivAt_inner_expVec_component Φ h v n w)
      (fun n w hw ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have hw_norm : ‖w‖ ≤ ‖z₀‖ + 1 := by
          linarith [norm_le_insert' w z₀]
        have hu_norm : ‖h + w • v‖ ≤ B := by
          calc
            ‖h + w • v‖ ≤ ‖h‖ + ‖w • v‖ := norm_add_le _ _
            _ = ‖h‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
            _ ≤ ‖h‖ + (‖z₀‖ + 1) * ‖v‖ := by gcongr
            _ ≤ B := by dsimp only [B]; linarith
        have hd_bound : ‖dirDerivSymPow n (h + w • v) v‖ ≤ (n : ℝ) * ‖v‖ * B ^ (n - 1) := by
          change ‖TensorPow.dirDerivPurePow n (h + w • v) v‖ ≤ _
          exact (norm_dirDerivPurePow_le n (h + w • v) v).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_norm _)
              (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
        dsimp only [g', u]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        calc
          (Real.sqrt (n.factorial : ℝ))⁻¹ * ‖⟪Φ n, dirDerivSymPow n (h + w • v) v⟫_ℂ‖
              ≤ (Real.sqrt (n.factorial : ℝ))⁻¹ * (‖Φ n‖ * ‖dirDerivSymPow n (h + w • v) v‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _)
              (inv_nonneg.mpr (Real.sqrt_nonneg _))
          _ ≤ (Real.sqrt (n.factorial : ℝ))⁻¹ * (‖Φ n‖ * ((n : ℝ) * ‖v‖ * B ^ (n - 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_bound (norm_nonneg _))
              (inv_nonneg.mpr (Real.sqrt_nonneg _))
          _ = (Real.sqrt (n.factorial : ℝ))⁻¹ * ‖Φ n‖ * ((n : ℝ) * ‖v‖ * B ^ (n - 1)) := by ring)
      (Metric.mem_ball_self zero_lt_one) hg_z₀_sum (Metric.mem_ball_self zero_lt_one)
  have hd_at : HasDerivAt (fun w : ℂ ↦ ⟪Φ, expVec (h + w • v)⟫_ℂ) (∑' n : ℕ, g' n z₀) z₀ := by
    refine hd_ball.congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun w ↦ hg_eq w
  exact hd_at.differentiableAt

private lemma eq_zero_of_differentiable_eq_zero_pos_interval {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ t : ℝ, 0 < t → t < ε → F (t : ℂ) = 0) :
    F = 0 := by
  have hF_an : AnalyticOnNhd ℂ F Set.univ := fun z _ ↦ hF.analyticAt z
  have h0_an : AnalyticOnNhd ℂ (fun _ : ℂ ↦ (0 : ℂ)) Set.univ := analyticOnNhd_const
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = (fun _ : ℂ ↦ (0 : ℂ)) z := by
    let rseq : ℕ → ℝ := fun k ↦ min (ε / 2) (((k : ℝ) + 1)⁻¹)
    let seq : ℕ → ℂ := fun k ↦ (rseq k : ℂ)
    have hr_pos : ∀ k : ℕ, 0 < rseq k := fun k ↦
      lt_min (half_pos hε) (inv_pos.mpr (by positivity))
    have hr_lt : ∀ k : ℕ, rseq k < ε := fun k ↦
      (min_le_left _ _).trans_lt (half_lt_self hε)
    have hseq_tend : Tendsto seq atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
      · have hreal : Tendsto rseq atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
            (Eventually.of_forall fun k ↦ (hr_pos k).le)
            (Eventually.of_forall fun k ↦ by
              change rseq k ≤ ((k + 1 : ℕ) : ℝ)⁻¹
              dsimp only [rseq]
              push_cast
              exact min_le_right _ _)
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      · rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact Complex.ofReal_ne_zero.mpr (hr_pos k).ne'
    have hev : ∀ᶠ k in atTop, F (seq k) = (fun _ : ℂ ↦ (0 : ℂ)) (seq k) :=
      Eventually.of_forall fun k ↦ hpos (rseq k) (hr_pos k) (hr_lt k)
    exact hseq_tend.frequently hev.frequently
  exact hF_an.eq_of_frequently_eq h0_an hfreq

private lemma eq_zero_of_orth_fock_cyclic (p : RankOneParams)
    (hk : p.HasAllKatokStages)
    {Ψ : SymFock (Lp ℂ 2 phaseVol)}
    {f₀ : Lp ℂ 2 phaseVol} (hf₀ : IsCyclicForwardUnitaryVector
      (koopmanL2CLM p.equiv p.measurePreserving) f₀)
    (hΨ : ∀ k : ℕ, ⟪Ψ, (fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving) ^ k)
      (expVec f₀)⟫_ℂ = 0) :
    Ψ = 0 := by
  let U := koopmanL2CLM p.equiv p.measurePreserving
  let ΓU := baseFockOp p
  have hΓU_pow := coe_fockUnitary_pow p
  let G : Set (Lp ℂ 2 phaseVol) := {h | ∀ k : ℕ, ⟪Ψ, (ΓU ^ k) (expVec h)⟫_ℂ = 0}
  have hG_closed : IsClosed G := by
    have heq : G = ⋂ k : ℕ, {h : Lp ℂ 2 phaseVol | ⟪Ψ, (ΓU ^ k) (expVec h)⟫_ℂ = 0} := by
      ext h
      simp [G]
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_eq ?_ continuous_const
    exact (continuous_const.inner ((ΓU ^ k).continuous.comp continuous_expVec))
  have hadj_vec : ∀ k : ℕ, ∃ Φ_k : SymFock (Lp ℂ 2 phaseVol),
      ∀ Φ : SymFock (Lp ℂ 2 phaseVol), ⟪Ψ, (ΓU ^ k) Φ⟫_ℂ = ⟪Φ_k, Φ⟫_ℂ := fun k ↦ by
    induction k with
    | zero => exact ⟨Ψ, fun Φ ↦ by simp⟩
    | succ m ih =>
      rcases ih with ⟨Φ_m, hΦ_m⟩
      refine ⟨(fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving)).symm Φ_m, fun Φ ↦ ?_⟩
      rw [pow_succ, mul_apply_eq_comp, hΦ_m]
      calc
        ⟪Φ_m, ΓU Φ⟫_ℂ
            = ⟪ΓU ((fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving)).symm Φ_m),
                ΓU Φ⟫_ℂ := by
          rw [show ΓU ((fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving)).symm Φ_m) =
            Φ_m from (fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving)).apply_symm_apply
              Φ_m]
        _ = ⟪(fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving)).symm Φ_m, Φ⟫_ℂ :=
          (fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving)).inner_map_map _ _
  have hG_line : ∀ (h v : Lp ℂ 2 phaseVol) (ε : ℝ), 0 < ε →
      (∀ t : ℝ, 0 < t → t < ε → h + (t : ℂ) • v ∈ G) →
      ∀ z : ℂ, h + z • v ∈ G := by
    intro h v ε hε ht z k
    rcases hadj_vec k with ⟨Φ_k, hΦ_k⟩
    rw [hΦ_k]
    have hF0 := eq_zero_of_differentiable_eq_zero_pos_interval
      (differentiable_inner_expVec_line Φ_k h v) hε
      (fun t ht0 htε ↦ by rw [← hΦ_k]; exact ht t ht0 htε k)
    exact congrFun hF0 z
  have hG_dyadic : ∀ (K : ℕ) (n a : Fin K → ℕ) (M : ℕ),
      1 ≤ K → (∀ i, 1 ≤ a i) → ∑ i : Fin K, a i < 2 ^ M →
      (∑ i : Fin K, (((a i : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) • (U ^ n i) f₀) ∈ G := by
    intro K n a M hK ha hsum k
    let j : ℕ → ℕ := fun q₀ ↦ (hk K n a M hK ha hsum q₀).choose
    let D := 2 * Finset.univ.sup n + 1
    rcases hadj_vec k with ⟨Φ_k, hΦ_k⟩
    rw [hΦ_k]
    have hlim := tendsto_inner_expVec_katok_all p hk K n a M hK ha hsum f₀ Φ_k
    have hzero_seq : ∀ q₀ : ℕ,
        ⟪Φ_k, (ΓU ^ (p.height (j q₀) + D)) (expVec f₀)⟫_ℂ = 0 := fun q₀ ↦ by
      rw [← hΦ_k, ← mul_apply_eq_comp, ← pow_add, hΓU_pow]
      exact hΨ (k + (p.height (j q₀) + D))
    have hlim0 : Tendsto (fun q₀ : ℕ ↦ ⟪Φ_k, (ΓU ^ (p.height (j q₀) + D)) (expVec f₀)⟫_ℂ)
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun q₀ ↦ (hzero_seq q₀).symm
    have hlim' : Tendsto (fun q₀ : ℕ ↦ ⟪Φ_k, (ΓU ^ (p.height (j q₀) + D)) (expVec f₀)⟫_ℂ)
        atTop (𝓝 ⟪Φ_k, expVec (∑ i : Fin K, (((a i : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) •
          (U ^ n i) f₀)⟫_ℂ) := by
      refine hlim.congr fun q₀ ↦ ?_
      rw [hΓU_pow]
    exact tendsto_nhds_unique hlim' hlim0
  have hG_submarkov : ∀ (s : Finset ℕ) (c : ℕ → ℝ), (∀ i ∈ s, 0 ≤ c i) →
      ∑ i ∈ s, c i < 1 → (∑ i ∈ s, (c i : ℂ) • (U ^ i) f₀) ∈ G := by
    intro s c hc hsum1
    let sPos := s.filter (fun i ↦ 0 < c i)
    have hsum_eq : ∑ i ∈ s, (c i : ℂ) • (U ^ i) f₀ = ∑ i ∈ sPos, (c i : ℂ) • (U ^ i) f₀ := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ 0 < c i)]
      have hzero_part : ∑ i ∈ s.filter (fun i ↦ ¬ 0 < c i), (c i : ℂ) • (U ^ i) f₀ = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi
        have hci0 : c i = 0 := le_antisymm (not_lt.mp hi.2) (hc i hi.1)
        simp [hci0]
      rw [hzero_part, add_zero]
    rw [hsum_eq]
    by_cases hempty : sPos = ∅
    · rw [hempty, Finset.sum_empty]
      let seq0 : ℕ → Lp ℂ 2 phaseVol := fun M ↦
        ∑ i : Fin 1, ((((1 : ℕ) : ℝ) / (2 ^ (M + 1) : ℝ) : ℝ) : ℂ) • (U ^ (0 : ℕ)) f₀
      have hseq0_mem : ∀ M : ℕ, seq0 M ∈ G := fun M ↦
        hG_dyadic 1 (fun _ ↦ 0) (fun _ ↦ 1) (M + 1) le_rfl (fun _ ↦ le_rfl)
          (by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            exact Nat.one_lt_two_pow (Nat.succ_ne_zero M))
      have hseq0_tend : Tendsto seq0 atTop (𝓝 0) := by
        have hpow : Tendsto (fun M : ℕ ↦ ((1 / 2 : ℝ) ^ (M + 1))) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 1)
        have hsc : Tendsto (fun M : ℕ ↦ ((((1 / 2 : ℝ) ^ (M + 1) : ℝ) : ℂ) • f₀))
            atTop (𝓝 ((0 : ℂ) • f₀)) :=
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hpow).smul_const f₀
        rw [zero_smul] at hsc
        refine hsc.congr fun M ↦ ?_
        simp only [seq0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, pow_zero,
          one_apply_eq_self, Nat.cast_one, one_div, inv_pow]
      exact hG_closed.mem_of_tendsto hseq0_tend (Eventually.of_forall hseq0_mem)
    · have hne : sPos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      let K := sPos.card
      have hK : 1 ≤ K := hne.card_pos
      let e : Fin K ≃ sPos := sPos.equivFin.symm
      let n : Fin K → ℕ := fun i ↦ (e i).1
      let aM : ℕ → Fin K → ℕ := fun M i ↦ max 1 ⌊c (e i).1 * (2 ^ M : ℝ)⌋₊
      let seq : ℕ → Lp ℂ 2 phaseVol := fun M ↦
        ∑ i : Fin K, (((aM M i : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) • (U ^ n i) f₀
      have hsum_pos_eq : ∑ i : Fin K, c (e i).1 = ∑ x ∈ s, c x := by
        calc
          ∑ i : Fin K, c (e i).1 = ∑ x : sPos, c x.1 := Equiv.sum_comp e (fun x : sPos ↦ c x.1)
          _ = ∑ x ∈ sPos, c x := Finset.sum_coe_sort sPos c
          _ = ∑ x ∈ s, c x := by
            rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ 0 < c i)]
            have hz : ∑ i ∈ s.filter (fun i ↦ ¬ 0 < c i), c i = 0 :=
              Finset.sum_eq_zero fun i hi ↦ by
                rw [Finset.mem_filter] at hi
                exact le_antisymm (not_lt.mp hi.2) (hc i hi.1)
            rw [hz, add_zero]
      let δ : ℝ := 1 - ∑ x ∈ s, c x
      have hδ : 0 < δ := sub_pos.mpr hsum1
      let M₀ : ℕ := ⌈(K : ℝ) / δ⌉₊ + 1
      have hseq_mem : ∀ M ≥ M₀, seq M ∈ G := fun M hM ↦ by
        refine hG_dyadic K n (aM M) M hK (fun i ↦ le_max_left 1 _) ?_
        have hsum_real : ((∑ i : Fin K, aM M i : ℕ) : ℝ) < ((2 ^ M : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          have h2M_pos : (0 : ℝ) < (2 ^ M : ℝ) := pow_pos zero_lt_two M
          have hterm_le : ∀ i : Fin K, (aM M i : ℝ) ≤ c (e i).1 * (2 ^ M : ℝ) + 1 := fun i ↦ by
            have hci_nonneg : 0 ≤ c (e i).1 := hc _ (Finset.mem_filter.mp (e i).2).1
            dsimp only [aM]
            rcases le_total 1 ⌊c (e i).1 * (2 ^ M : ℝ)⌋₊ with hle | hge
            · rw [max_eq_right hle]
              linarith [Nat.floor_le (mul_nonneg hci_nonneg h2M_pos.le)]
            · rw [max_eq_left hge]
              push_cast
              linarith [mul_nonneg hci_nonneg h2M_pos.le]
          have hK_lt : (K : ℝ) < δ * (2 ^ M : ℝ) := by
            have hM_ge : (K : ℝ) / δ ≤ (M : ℝ) :=
              (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hM)
            have hM_lt_pow : (M : ℝ) < (2 ^ M : ℝ) := by
              exact_mod_cast Nat.lt_two_pow_self (n := M)
            rw [div_le_iff₀ hδ] at hM_ge
            have hmul := mul_lt_mul_of_pos_right hM_lt_pow hδ
            linarith [hM_ge, hmul]
          calc
            ∑ i : Fin K, (aM M i : ℝ)
                ≤ ∑ i : Fin K, (c (e i).1 * (2 ^ M : ℝ) + 1) :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
            _ = (∑ i : Fin K, c (e i).1) * (2 ^ M : ℝ) + (K : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            _ < (∑ x ∈ s, c x) * (2 ^ M : ℝ) + δ * (2 ^ M : ℝ) := by
              rw [hsum_pos_eq]
              linarith
            _ = ((2 ^ M : ℕ) : ℝ) := by
              dsimp only [δ]
              push_cast
              ring
        exact_mod_cast hsum_real
      have hterm_tend : ∀ i : Fin K, Tendsto (fun M : ℕ ↦
          (((aM M i : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) • (U ^ n i) f₀)
          atTop (𝓝 ((c (e i).1 : ℂ) • (U ^ n i) f₀)) := fun i ↦ by
        have hci_nonneg : 0 ≤ c (e i).1 := hc _ (Finset.mem_filter.mp (e i).2).1
        have hcoeff_tend : Tendsto (fun M : ℕ ↦ ((aM M i : ℝ) / (2 ^ M : ℝ)))
            atTop (𝓝 (c (e i).1)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
            (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
              (by norm_num) (by norm_num))
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun M ↦ ?_)
          rw [Real.norm_eq_abs, abs_le]
          have h2M_pos : (0 : ℝ) < (2 ^ M : ℝ) := pow_pos zero_lt_two M
          have hlo : c (e i).1 * (2 ^ M : ℝ) - 1 ≤ (aM M i : ℝ) := by
            dsimp only [aM]
            exact le_trans (Nat.sub_one_lt_floor _).le (by exact_mod_cast le_max_right 1 _)
          have hhi : (aM M i : ℝ) ≤ c (e i).1 * (2 ^ M : ℝ) + 1 := by
            dsimp only [aM]
            rcases le_total 1 ⌊c (e i).1 * (2 ^ M : ℝ)⌋₊ with hle | hge
            · rw [max_eq_right hle]
              linarith [Nat.floor_le (mul_nonneg hci_nonneg h2M_pos.le)]
            · rw [max_eq_left hge]
              push_cast
              linarith [mul_nonneg hci_nonneg h2M_pos.le]
          have hinv_mul : (2 ^ M : ℝ)⁻¹ * (2 ^ M : ℝ) = 1 := inv_mul_cancel₀ h2M_pos.ne'
          constructor
          · refine le_of_mul_le_mul_right ?_ h2M_pos
            rw [neg_mul, one_div, inv_pow, hinv_mul, sub_mul, div_mul_cancel₀ _ h2M_pos.ne']
            linarith
          · rw [sub_le_iff_le_add, one_div, inv_pow, div_le_iff₀ h2M_pos]
            linarith
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hcoeff_tend).smul_const _
      have hseq_tend : Tendsto seq atTop
          (𝓝 (∑ i : Fin K, (c (e i).1 : ℂ) • (U ^ n i) f₀)) := by
        dsimp only [seq]
        induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hterm_tend a).add ih
      have hmem_fin : (∑ i : Fin K, (c (e i).1 : ℂ) • (U ^ n i) f₀) ∈ G :=
        hG_closed.mem_of_tendsto hseq_tend ((eventually_ge_atTop M₀).mono hseq_mem)
      have heq_sPos : ∑ i : Fin K, (c (e i).1 : ℂ) • (U ^ n i) f₀ =
          ∑ x ∈ sPos, (c x : ℂ) • (U ^ x) f₀ := by
        calc
          ∑ i : Fin K, (c (e i).1 : ℂ) • (U ^ n i) f₀
              = ∑ x : sPos, (c x.1 : ℂ) • (U ^ x.1) f₀ :=
            Equiv.sum_comp e (fun x : sPos ↦ (c x.1 : ℂ) • (U ^ x.1) f₀)
          _ = ∑ x ∈ sPos, (c x : ℂ) • (U ^ x) f₀ :=
            Finset.sum_coe_sort sPos (fun x ↦ (c x : ℂ) • (U ^ x) f₀)
      rwa [heq_sPos] at hmem_fin
  let isGood : ℂ → Prop := fun z ↦ z.im = 0 ∧ 0 ≤ z.re
  let goodPart : ℂ → ℝ := fun z ↦ if z.im = 0 ∧ 0 ≤ z.re then z.re else 0
  have hG_ind : ∀ (r : ℕ) (s : Finset ℕ) (w : ℕ → ℂ),
      (s.filter (fun i ↦ ¬ isGood (w i))).card ≤ r →
      ∑ i ∈ s, goodPart (w i) < 1 →
      (∑ i ∈ s, w i • (U ^ i) f₀) ∈ G := by
    intro r
    induction r with
    | zero =>
      intro s w hcard hsum1
      rw [Nat.le_zero, Finset.card_eq_zero] at hcard
      have hall_good : ∀ i ∈ s, isGood (w i) := fun i hi ↦ by
        by_contra hbad
        have hmem : i ∈ s.filter (fun j ↦ ¬ isGood (w j)) := Finset.mem_filter.mpr ⟨hi, hbad⟩
        rw [hcard] at hmem
        exact Finset.notMem_empty i hmem
      have hsub := hG_submarkov s (fun i ↦ goodPart (w i))
        (fun i hi ↦ by
          have hg := hall_good i hi
          dsimp only [goodPart]
          split_ifs with hcond
          · exact hg.2
          · exfalso; exact hcond hg)
        hsum1
      have heq : ∑ i ∈ s, (goodPart (w i) : ℂ) • (U ^ i) f₀ = ∑ i ∈ s, w i • (U ^ i) f₀ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hg := hall_good i hi
        have hw_eq : ((goodPart (w i) : ℝ) : ℂ) = w i := by
          dsimp only [goodPart]
          split_ifs with hcond
          · exact Complex.ext rfl hg.1.symm
          · exfalso; exact hcond hg
        rw [hw_eq]
      rwa [heq] at hsub
    | succ r ih =>
      intro s w hcard hsum1
      rcases Nat.of_le_succ hcard with hle | heq_card
      · exact ih s w hle hsum1
      · have hpos_card : 0 < (s.filter (fun i ↦ ¬ isGood (w i))).card := by omega
        obtain ⟨m, hm_mem⟩ := Finset.card_pos.mp hpos_card
        rw [Finset.mem_filter] at hm_mem
        let h_base : Lp ℂ 2 phaseVol := ∑ i ∈ s.erase m, w i • (U ^ i) f₀
        have heq_split : ∑ i ∈ s, w i • (U ^ i) f₀ = h_base + w m • (U ^ m) f₀ := by
          rw [add_comm, ← Finset.add_sum_erase s _ hm_mem.1]
        rw [heq_split]
        let δ : ℝ := 1 - ∑ i ∈ s, goodPart (w i)
        have hδ : 0 < δ := sub_pos.mpr hsum1
        refine hG_line h_base ((U ^ m) f₀) δ hδ (fun t ht0 htδ ↦ ?_) (w m)
        let wt : ℕ → ℂ := Function.update w m (t : ℂ)
        have hwt_sum : ∑ i ∈ s, wt i • (U ^ i) f₀ = h_base + (t : ℂ) • (U ^ m) f₀ := by
          rw [add_comm, ← Finset.add_sum_erase s _ hm_mem.1]
          simp only [wt, Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ m := (Finset.mem_erase.mp hi).1
          rw [Function.update_of_ne hne]
        rw [← hwt_sum]
        have hbad_eq : s.filter (fun i ↦ ¬ isGood (wt i)) =
            (s.filter (fun i ↦ ¬ isGood (w i))).erase m := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_erase, wt]
          by_cases him : i = m
          · rw [him]
            simp [isGood, ht0.le]
          · simp [him]
        have hcard_t : (s.filter (fun i ↦ ¬ isGood (wt i))).card ≤ r := by
          rw [hbad_eq, Finset.card_erase_of_mem (Finset.mem_filter.mpr hm_mem), heq_card]
          exact Nat.le_refl r
        have hgood_t : ∑ i ∈ s, goodPart (wt i) < 1 := by
          rw [← Finset.add_sum_erase s _ hm_mem.1]
          have hgood_m : goodPart (wt m) = t := by
            dsimp only [wt, goodPart]
            rw [Function.update_self]
            split_ifs with hcond
            · rfl
            · exfalso; exact hcond ⟨rfl, ht0.le⟩
          have hgood_old_m : goodPart (w m) = 0 := by
            dsimp only [goodPart]
            split_ifs with hcond
            · exfalso; exact hm_mem.2 hcond
            · rfl
          have hrest : ∑ i ∈ s.erase m, goodPart (wt i) = ∑ i ∈ s.erase m, goodPart (w i) :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [wt, Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [hgood_m, hrest]
          have hsum_old : ∑ i ∈ s, goodPart (w i) = ∑ i ∈ s.erase m, goodPart (w i) := by
            rw [← Finset.add_sum_erase s _ hm_mem.1, hgood_old_m, zero_add]
          dsimp only [δ] at htδ
          linarith
        exact ih s wt hcard_t hgood_t
  have hG_all_fin : ∀ (s : Finset ℕ) (w : ℕ → ℂ), (∑ i ∈ s, w i • (U ^ i) f₀) ∈ G := by
    intro s w
    let M_sum : ℝ := (∑ i ∈ s, ‖w i‖) + 1
    have hM_pos : 0 < M_sum := by positivity
    let w' : ℕ → ℂ := fun i ↦ ((M_sum⁻¹ : ℝ) : ℂ) * w i
    have hgood_le : ∀ z : ℂ, goodPart z ≤ ‖z‖ := fun z ↦ by
      dsimp only [goodPart]
      split_ifs with hg
      · exact (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
      · exact norm_nonneg z
    have hsum_w' : ∑ i ∈ s, goodPart (w' i) < 1 := by
      calc
        ∑ i ∈ s, goodPart (w' i) ≤ ∑ i ∈ s, ‖w' i‖ := Finset.sum_le_sum fun i _ ↦ hgood_le _
        _ = (∑ i ∈ s, ‖w i‖) / M_sum := by
          simp only [w', norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), ← Finset.mul_sum, div_eq_inv_mul]
        _ < 1 := by
          rw [div_lt_one hM_pos]
          dsimp only [M_sum]
          linarith
    have hmem_w' : (∑ i ∈ s, w' i • (U ^ i) f₀) ∈ G :=
      hG_ind s.card s w' ((Finset.card_filter_le _ _).trans le_rfl) hsum_w'
    have h0_mem : (0 : Lp ℂ 2 phaseVol) ∈ G := by
      simpa using hG_submarkov ∅ (fun _ ↦ 0) (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
        (by simp)
    have hscaled := hG_line 0 (∑ i ∈ s, w' i • (U ^ i) f₀) 1 zero_lt_one
      (fun t ht0 ht1 ↦ by
        rw [zero_add, Finset.smul_sum]
        have heq_t : ∑ i ∈ s, (t : ℂ) • (w' i • (U ^ i) f₀) =
            ∑ i ∈ s, ((t : ℂ) * w' i) • (U ^ i) f₀ :=
          Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
        rw [heq_t]
        refine hG_ind s.card s (fun i ↦ (t : ℂ) * w' i)
          ((Finset.card_filter_le _ _).trans le_rfl) ?_
        calc
          ∑ i ∈ s, goodPart ((t : ℂ) * w' i)
              ≤ ∑ i ∈ s, ‖(t : ℂ) * w' i‖ := Finset.sum_le_sum fun i _ ↦ hgood_le _
          _ = t * ∑ i ∈ s, ‖w' i‖ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, ← Finset.mul_sum]
          _ ≤ 1 * ∑ i ∈ s, ‖w' i‖ :=
            mul_le_mul_of_nonneg_right ht1.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          _ = (∑ i ∈ s, ‖w i‖) / M_sum := by
            rw [one_mul]
            simp only [w', norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le), ← Finset.mul_sum, div_eq_inv_mul]
          _ < 1 := by
            rw [div_lt_one hM_pos]
            dsimp only [M_sum]
            linarith)
      (M_sum : ℂ)
    rw [zero_add, Finset.smul_sum] at hscaled
    have hback : ∑ i ∈ s, (M_sum : ℂ) • (w' i • (U ^ i) f₀) = ∑ i ∈ s, w i • (U ^ i) f₀ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
      dsimp only [w']
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hM_pos.ne', Complex.ofReal_one,
        one_mul]
    rwa [hback] at hscaled
  have hspan_sub : (Submodule.span ℂ {v : Lp ℂ 2 phaseVol | ∃ i : ℕ, v = (U ^ i) f₀} :
      Set (Lp ℂ 2 phaseVol)) ⊆ G := by
    intro v hv
    have hrange : {v : Lp ℂ 2 phaseVol | ∃ i : ℕ, v = (U ^ i) f₀} =
        Set.range (fun i : ℕ ↦ (U ^ i) f₀) := by
      ext w
      simp [eq_comm]
    rw [SetLike.mem_coe, hrange, Finsupp.mem_span_range_iff_exists_finsupp] at hv
    rcases hv with ⟨c, rfl⟩
    rw [Finsupp.sum]
    exact hG_all_fin c.support c
  have hG_univ : (Set.univ : Set (Lp ℂ 2 phaseVol)) ⊆ G := by
    have hdense : Dense (Submodule.span ℂ {v : Lp ℂ 2 phaseVol | ∃ i : ℕ, v = (U ^ i) f₀} :
        Set (Lp ℂ 2 phaseVol)) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr hf₀
    rw [← hdense.closure_eq]
    exact closure_minimal hspan_sub hG_closed
  exact eq_zero_of_forall_inner_expVec_eq_zero fun h ↦ hG_univ (Set.mem_univ h) 0

private lemma exists_forwardCyclic_base (p : RankOneParams) (hp : p.HasBinaryHalfStages) :
    ∃ f₀ : Lp ℂ 2 phaseVol,
      IsCyclicForwardUnitaryVector (koopmanL2CLM p.equiv p.measurePreserving) f₀ := by
  let U := koopmanL2CLM p.equiv p.measurePreserving
  have hU : U ∈ unitary (Lp ℂ 2 phaseVol →L[ℂ] Lp ℂ 2 phaseVol) :=
    koopmanL2CLM_mem_unitary p.measurePreserving p.measurePreserving_symm
      (Eventually.of_forall p.equiv.apply_symm_apply)
  obtain ⟨f₀, hf₀⟩ := p.hasSimpleUnitarySpectrum_koopmanOp
  refine ⟨f₀, isCyclicForwardUnitaryVector_of_weak_limit U hU hf₀ (1 / 2 : ℂ) (by norm_num)
    (fun k ↦ p.height (hp.choose k))
    (Eventually.of_forall fun k ↦ p.height_pos (hp.choose k)) ?_⟩
  intro x y
  have hinner : ⟪(1 / 2 : ℂ) • x, y⟫_ℂ = (1 / 2 : ℂ) * ⟪x, y⟫_ℂ := by
    simp only [inner_smul_left, map_div₀, map_one, map_ofNat]
  rw [hinner]
  exact p.tendsto_inner_koopmanOp_half hp x y

private lemma isCyclicForwardUnitaryVector_of_orth_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H →L[ℂ] H) (v₀ : H)
    (h : ∀ Ψ : H, (∀ k : ℕ, ⟪(V ^ k) v₀, Ψ⟫_ℂ = 0) → Ψ = 0) :
    IsCyclicForwardUnitaryVector V v₀ := by
  rw [isCyclicForwardUnitaryVector_iff, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro Ψ hΨ
  rw [Submodule.mem_orthogonal] at hΨ
  exact h Ψ fun k ↦ hΨ ((V ^ k) v₀)
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩))

/-- When `p` has both binary half-identity stages and multi-block Katok-spacer stages, the
second-quantized Koopman operator on `fockZeroMeanSubspace` has simple unitary spectrum. -/
theorem hasSimpleUnitarySpectrum_fockZeroMeanOp (p : RankOneParams)
    (hp : p.HasBinaryHalfStages) (hk : p.HasAllKatokStages) :
    HasSimpleUnitarySpectrum (fockZeroMeanOp p.equiv p.measurePreserving)
      (fockZeroMeanOp_mem_unitary p.equiv p.measurePreserving) := by
  obtain ⟨f₀, hf₀⟩ := exists_forwardCyclic_base p hp
  let V := fockZeroMeanOp p.equiv p.measurePreserving
  have hV : V ∈ unitary (fockZeroMeanSubspace →L[ℂ] fockZeroMeanSubspace) :=
    fockZeroMeanOp_mem_unitary p.equiv p.measurePreserving
  let ΓU := baseFockOp p
  have hΓU_pow := coe_fockUnitary_pow p
  have hv₀_mem : expVec f₀ - (vacuum : SymFock (Lp ℂ 2 phaseVol)) ∈ fockZeroMeanSubspace := by
    rw [mem_fockZeroMeanSubspace_iff, lp.coeFn_sub, Pi.sub_apply, expVec_apply, vacuum_zero,
      Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul,
      symPow_zero_eq_const, sub_self]
  let v₀ : fockZeroMeanSubspace := ⟨expVec f₀ - vacuum, hv₀_mem⟩
  have hV_step : ∀ x : fockZeroMeanSubspace, (V x : SymFock (Lp ℂ 2 phaseVol)) = ΓU x.1 :=
    fun x ↦ coe_fockZeroMeanOp_apply p.equiv p.measurePreserving x
  have hVk : ∀ (k : ℕ) (x : fockZeroMeanSubspace),
      ((V ^ k) x : SymFock (Lp ℂ 2 phaseVol)) = (ΓU ^ k) x.1 := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      change (((V ^ m) (V x) : fockZeroMeanSubspace) : SymFock (Lp ℂ 2 phaseVol)) =
        (ΓU ^ m) (ΓU x.1)
      rw [ih (V x), hV_step x]
  have hVk_v₀ : ∀ k : ℕ, ((V ^ k) v₀ : SymFock (Lp ℂ 2 phaseVol)) =
      (ΓU ^ k) (expVec f₀) - vacuum := fun k ↦ by
    rw [hVk k v₀]
    change (ΓU ^ k) (expVec f₀ - vacuum) = (ΓU ^ k) (expVec f₀) - vacuum
    rw [map_sub]
    congr 1
    induction k with
    | zero => rfl
    | succ m ih =>
      change (ΓU ^ m) (fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving) vacuum) = vacuum
      rw [secondQuantUnitary_vacuum, ih]
  have hfwd : IsCyclicForwardUnitaryVector V v₀ := by
    refine isCyclicForwardUnitaryVector_of_orth_eq_zero V v₀ fun Ψ hΨ ↦ ?_
    have horth_k : ∀ k : ℕ, ⟪Ψ.1, (ΓU ^ k) (expVec f₀)⟫_ℂ = 0 := fun k ↦ by
      have h0 : ⟪((V ^ k) v₀ : SymFock (Lp ℂ 2 phaseVol)), Ψ.1⟫_ℂ = 0 := by
        rw [← Submodule.coe_inner]
        exact hΨ k
      have hvac0 : ⟪(vacuum : SymFock (Lp ℂ 2 phaseVol)), Ψ.1⟫_ℂ = 0 := by
        have hmem : Ψ.1 ∈ (Submodule.span ℂ {(vacuum : SymFock (Lp ℂ 2 phaseVol))})ᗮ := Ψ.2
        rw [Submodule.mem_orthogonal] at hmem
        exact hmem vacuum (Submodule.subset_span rfl)
      rw [hVk_v₀ k, inner_sub_left, hvac0, sub_zero] at h0
      rw [← inner_conj_symm, h0, map_zero]
    refine Subtype.ext (eq_zero_of_orth_fock_cyclic p hk hf₀ fun k ↦ ?_)
    rw [← hΓU_pow]
    exact horth_k k
  exact ⟨v₀, isCyclicUnitaryVector_of_isCyclicForwardUnitaryVector V hV hfwd⟩

/-- When `p` has both binary half-identity stages and multi-block Katok-spacer stages, the
Poisson suspension Koopman operator restricted to `poissonZeroMeanSubspace` has simple unitary
spectrum. -/
theorem hasSimpleUnitarySpectrum_poissonZeroMeanOp (p : RankOneParams)
    (hp : p.HasBinaryHalfStages) (hk : p.HasAllKatokStages) :
    HasSimpleUnitarySpectrum (poissonZeroMeanOp p.equiv p.measurePreserving)
      (poissonZeroMeanOp_mem_unitary p.equiv p.measurePreserving) :=
  hasSimpleUnitarySpectrum_conj
    (fockZeroMeanOp p.equiv p.measurePreserving)
    (fockZeroMeanOp_mem_unitary p.equiv p.measurePreserving)
    (poissonZeroMeanOp p.equiv p.measurePreserving)
    (poissonZeroMeanOp_mem_unitary p.equiv p.measurePreserving)
    poissonZeroMeanFockEquiv
    (fun Φ ↦ poissonZeroMean_conj_fock p.equiv p.measurePreserving Φ)
    (hasSimpleUnitarySpectrum_fockZeroMeanOp p hp hk)

/-- When `p` has both binary half-identity stages and multi-block Katok-spacer stages, the full
Koopman operator of the Poisson suspension over `p.equiv` on `Lp ℂ 2 phaseVol.poissonLaw` has
simple unitary spectrum. -/
theorem hasSimpleUnitarySpectrum_poissonAut (p : RankOneParams)
    (hp : p.HasBinaryHalfStages) (hk : p.HasAllKatokStages) :
    HasSimpleUnitarySpectrum
      (koopmanL2CLM (poissonAut p.equiv p.measurePreserving)
        (measurePreserving_poissonAut p.equiv p.measurePreserving))
      (koopmanL2CLM_mem_unitary (measurePreserving_poissonAut p.equiv p.measurePreserving)
        (measurePreserving_poissonAut p.equiv.symm p.measurePreserving_symm)
        (Eventually.of_forall (poissonAut p.equiv p.measurePreserving).apply_symm_apply)) := by
  obtain ⟨f₀, hf₀⟩ := exists_forwardCyclic_base p hp
  let ΓU := baseFockOp p
  have hΓU_pow := coe_fockUnitary_pow p
  have hstar : star ΓU =
      ((fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving)).symm :
        SymFock (Lp ℂ 2 phaseVol) →L[ℂ] SymFock (Lp ℂ 2 phaseVol)) :=
    LinearIsometryEquiv.star_eq_symm _
  have hΓU : ΓU ∈ unitary (SymFock (Lp ℂ 2 phaseVol) →L[ℂ] SymFock (Lp ℂ 2 phaseVol)) := by
    refine ⟨?_, ?_⟩
    · exact ContinuousLinearMap.ext fun Φ ↦ by
        change (star ΓU) (ΓU Φ) = Φ
        rw [hstar]
        exact (fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving)).symm_apply_apply Φ
    · exact ContinuousLinearMap.ext fun Φ ↦ by
        change ΓU ((star ΓU) Φ) = Φ
        rw [hstar]
        exact (fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving)).apply_symm_apply Φ
  have hfwd : IsCyclicForwardUnitaryVector ΓU (expVec f₀) := by
    refine isCyclicForwardUnitaryVector_of_orth_eq_zero ΓU (expVec f₀) fun Ψ hΨ ↦ ?_
    refine eq_zero_of_orth_fock_cyclic p hk hf₀ fun k ↦ ?_
    rw [← hΓU_pow, ← inner_conj_symm, hΨ k, map_zero]
  have hsimple_fock : HasSimpleUnitarySpectrum ΓU hΓU :=
    ⟨expVec f₀, isCyclicUnitaryVector_of_isCyclicForwardUnitaryVector ΓU hΓU hfwd⟩
  exact hasSimpleUnitarySpectrum_conj
    ΓU hΓU
    (koopmanL2CLM (poissonAut p.equiv p.measurePreserving)
      (measurePreserving_poissonAut p.equiv p.measurePreserving))
    (koopmanL2CLM_mem_unitary (measurePreserving_poissonAut p.equiv p.measurePreserving)
      (measurePreserving_poissonAut p.equiv.symm p.measurePreserving_symm)
      (Eventually.of_forall (poissonAut p.equiv p.measurePreserving).apply_symm_apply))
    (poissonFockEquiv phaseVol)
    (fun Φ ↦ poissonFockEquiv_intertwines_aut p.equiv p.measurePreserving Φ)
    hsimple_fock

end SimpleSpectrumOfKatok

/-! ### 3. Literal Two-Block Katok Spacer Formula (`main.tex` Line 170) -/

namespace RankOneParams

/-- Literal two-block Katok spacer condition from `main.tex` line 170 at stage `j`:
`r j = 2 * j`, `s j c = 0` for `c < j`, and `s j c = 1` for `j ≤ c < 2 * j`. -/
def HasTwoBlockKatokStage (p : RankOneParams) (j : ℕ) : Prop :=
  1 ≤ j ∧ p.r j = 2 * j ∧
    ∀ c : Fin (p.r j), p.s j c = if (c : ℕ) < j then 0 else 1

/-- Tower height recursion for a literal two-block Katok stage:
`h_{j+1} = 2 j h_j + j`. -/
lemma height_succ_of_hasTwoBlockKatokStage (p : RankOneParams) {j : ℕ}
    (h : p.HasTwoBlockKatokStage j) :
    p.height (j + 1) = 2 * j * p.height j + j := by
  rcases h with ⟨_hj, hr, hs⟩
  have htop : p.colStart j (p.r j) = p.height (j + 1) := p.colStart_top j
  have hcol : ∀ k ≤ 2 * j, p.colStart j k =
      k * p.height j + (if k ≤ j then 0 else k - j) := by
    intro k hk
    induction k with
    | zero => simp [p.colStart_zero j]
    | succ m ih =>
      have hm_lt : m < p.r j := by omega
      rw [p.colStart_succ j m, dite_eq_left hm_lt, ih (Nat.le_of_succ_le hk),
        hs ⟨m, hm_lt⟩]
      by_cases hmj : m < j
      · have hle1 : m ≤ j := hmj.le
        have hle2 : m + 1 ≤ j := hmj
        simp only [hmj, ↓reduceIte, hle1, hle2, add_zero]
        ring
      · by_cases hmj_eq : m = j
        · subst hmj_eq
          have hnot_lt : ¬ m < m := lt_irrefl m
          have hnot_le : ¬ m + 1 ≤ m := by omega
          have hsub1 : m + 1 - m = 1 := by omega
          simp only [hnot_lt, ↓reduceIte, le_rfl, hnot_le, hsub1, add_zero]
          ring
        · have hnle1 : ¬ m ≤ j := by omega
          have hnle2 : ¬ m + 1 ≤ j := by omega
          have hsub_eq : m + 1 - j = (m - j) + 1 := by omega
          simp only [hmj, ↓reduceIte, hnle1, hnle2]
          rw [hsub_eq]
          ring
  have h2j := hcol (2 * j) le_rfl
  rw [← htop, hr, h2j]
  have hsub2 : 2 * j - j = j := by omega
  split_ifs with hle
  · omega
  · rw [hsub2]

private lemma colStart_le_of_le (p : RankOneParams) (j : ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.colStart j a ≤ p.colStart j b := by
  induction hab with
  | refl => exact le_rfl
  | @step c hle ih =>
    refine ih.trans ?_
    rw [p.colStart_succ j c]
    split_ifs <;> omega

/-- Counterexample showing that if `p` satisfies the literal two-block Katok formula on
`main.tex` line 170 at stage `j` (with `2 ≤ p.s 0 c` at stage `0`), then along stage `j`
the operator `U^{h_j}` averages half of the columns with shift `0` (`I`) and half with
shift `1` (`U`), so on the stage-`0` floor `E₀ = floorSetIoi 0 0` the weak-limit value
`(1 / 2) ⟨f₀, f₀⟩ + (1 / 2) ⟨U f₀, f₀⟩ = 1 / 2` disagrees with `⟨U^2 f₀, f₀⟩ = 0`. -/
theorem katok_twoBlock_not_poly (p : RankOneParams)
    (hs0 : ∀ c : Fin (p.r 0), 2 ≤ p.s 0 c) :
    let U := koopmanL2CLM p.equiv p.measurePreserving
    let f₀ := indicatorConstLp 2 (p.measurableSet_floorSetIoi 0 0)
      (p.volume_floorSetIoi_ne_top 0 0) (1 : ℂ)
    (1 / 2 : ℂ) * ⟪f₀, f₀⟫_ℂ + (1 / 2 : ℂ) * ⟪U f₀, f₀⟫_ℂ ≠ ⟪(U ^ 2) f₀, f₀⟫_ℂ := by
  intro U f₀
  have hdisj : ∀ m ∈ ({1, 2} : Finset ℕ),
      ((p.equiv : PhaseSpace → PhaseSpace)^[m]) ⁻¹' p.floorSetIoi 0 0 ∩ p.floorSetIoi 0 0 = ∅ := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxm hx0
    have h0_eq : p.floorSetIoi 0 0 =
        ⋃ c ∈ Finset.range (p.r 0), p.floorSetIoi 1 (p.colStart 0 c + 0) :=
      p.floorSetIoi_eq_biUnion_cols 0 (p.height_pos 0)
    rw [h0_eq, Set.mem_iUnion₂] at hx0 hxm
    obtain ⟨c, hc, hxc⟩ := hx0
    obtain ⟨c', hc', hxm'⟩ := hxm
    rw [Finset.mem_range] at hc hc'
    have hsc : m ≤ p.s 0 ⟨c, hc⟩ := by
      have h2 := hs0 ⟨c, hc⟩
      omega
    have hlt_top : p.colStart 0 c + m < p.height 1 := by
      have htop := p.colStart_top 0
      have hsucc := p.colStart_succ 0 c
      rw [dite_eq_left hc] at hsucc
      have hle_top : p.colStart 0 (c + 1) ≤ p.colStart 0 (p.r 0) :=
        colStart_le_of_le p 0 (Nat.succ_le_of_lt hc)
      rw [htop, hsucc, p.height_zero] at hle_top
      change p.colStart 0 c + 1 + p.s 0 ⟨c, hc⟩ ≤ p.height 1 at hle_top
      omega
    have himg : ((p.equiv : PhaseSpace → PhaseSpace)^[m]) x ∈
        p.floorSetIoi 1 (p.colStart 0 c + m) := by
      have hmap := p.image_iterate_floorSetIoi 1 (i := p.colStart 0 c) (k := m) hlt_top
      rw [add_zero] at hxc
      exact hmap ▸ ⟨x, hxc, rfl⟩
    have hne_idx : p.colStart 0 c + m ≠ p.colStart 0 c' + 0 := by
      by_cases hcc : c' ≤ c
      · have hle_c : p.colStart 0 c' ≤ p.colStart 0 c := colStart_le_of_le p 0 hcc
        omega
      · have hsucc_le : p.colStart 0 (c + 1) ≤ p.colStart 0 c' :=
          colStart_le_of_le p 0 (by omega)
        have hsucc := p.colStart_succ 0 c
        rw [dite_eq_left hc, p.height_zero] at hsucc
        omega
    exact Set.disjoint_left.mp
      (p.pairwiseDisjoint_floorSetIoi 1 (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt_top))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_of_succ_lt (p.colStart_add_lt_top 0 ⟨c', hc'⟩ (p.height_pos 0))))) hne_idx)
      himg hxm'
  have h00 : ⟪f₀, f₀⟫_ℂ = 1 := by
    change ⟪(U ^ 0) f₀, f₀⟫_ℂ = 1
    dsimp only [U, f₀]
    rw [p.inner_koopman_pow_indicator 0 (p.measurableSet_floorSetIoi 0 0)
      (p.volume_floorSetIoi_ne_top 0 0) (p.measurableSet_floorSetIoi 0 0)
      (p.volume_floorSetIoi_ne_top 0 0),
      Function.iterate_zero, Set.preimage_id, Set.inter_self,
      p.volume_floorSetIoi 0 0, p.floorLen_zero]
    norm_num
  have h10 : ⟪U f₀, f₀⟫_ℂ = 0 := by
    change ⟪(U ^ 1) f₀, f₀⟫_ℂ = 0
    dsimp only [U, f₀]
    rw [p.inner_koopman_pow_indicator 1 (p.measurableSet_floorSetIoi 0 0)
      (p.volume_floorSetIoi_ne_top 0 0) (p.measurableSet_floorSetIoi 0 0)
      (p.volume_floorSetIoi_ne_top 0 0),
      hdisj 1 (by simp), measure_empty]
    norm_num
  have h20 : ⟪(U ^ 2) f₀, f₀⟫_ℂ = 0 := by
    dsimp only [U, f₀]
    rw [p.inner_koopman_pow_indicator 2 (p.measurableSet_floorSetIoi 0 0)
      (p.volume_floorSetIoi_ne_top 0 0) (p.measurableSet_floorSetIoi 0 0)
      (p.volume_floorSetIoi_ne_top 0 0),
      hdisj 2 (by simp), measure_empty]
    norm_num
  rw [h00, h10, h20]
  norm_num

end RankOneParams

end Papers.arxiv_2410_11787
