module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Büşra Demirkol, Oğuz Kucur, "Performance of
   User-Assisted Nonlinear Energy Harvesting NOMA Network with Alamouti/MRC", arXiv:2410.21020
   (v1), https://arxiv.org/abs/2410.21020v1. Original preprint copyright (c) 2024 IEEE,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.PDF
public import TauCeti.Probability.Distributions.Gamma.Sum
public import TauCeti.Probability.Distributions.Nakagami.Basic

/-!
# System Model, Alamouti-MRC Channels, Gamma Distributions, and Nonlinear EH

Formalizes Section II of Demirkol and Kucur (`arXiv:2410.21020v1`) on canonical `Mathlib` and
`TauCeti` probability carriers:
* Duplexing mode `RelayMode`, SINR threshold `sinrThreshold`, and path-loss gain `pathLossGain`;
* The `2 × 2` Alamouti space-time block coding matrix `alamoutiMatrix` and its orthogonality and
  Frobenius-norm preservation identities (`alamoutiMatrix_conjTranspose_mul`,
  `frobeniusNormSq_alamoutiMatrix_mul`);
* I.i.d. Nakagami-`m` matrix channel predicate `IsNakagamiChannel` and derivation of the Gamma
  distribution law of `frobeniusNormSq` via `TauCeti.Probability.nakagamiMeasure_map_sq` and
  `ProbabilityTheory.iIndepFun.hasLaw_sum_gammaMeasure`;
* Gamma CDF `gammaCDF` via `TauCeti.regularizedGamma`, Erlang finite-sum representation
  `gammaCDF_nat_eq`, small-argument sandwich bounds, PDF integration, reciprocal-exponential upper
  incomplete Gamma integrals, and product-measure integral reductions;
* Piecewise-linear saturated energy harvesting power `harvestedPower` (`P_R`), threshold `beta1`,
  and fixed-point equivalence `harvestedPower_eq_fixedPoint`.

## Main declarations

* `RelayMode`, `sinrThreshold`, `pathLossGain`, `alamoutiMatrix`, `frobeniusNormSq`
* `IsNakagamiChannel`, `hasLaw_frobeniusNormSq_of_isNakagamiChannel`, `gammaCDF`, `gammaCDF_nat_eq`,
  `gammaCDF_le_rpow`, `exp_neg_mul_rpow_le_gammaCDF`, `integral_gammaPDFReal`,
  `integral_rpow_mul_exp_neg_div`, `gammaMeasure_prod_lt_integral`, `gammaMeasure_prod3_lt_integral`
* `inputPower`, `beta1`, `harvestedPower`, `harvestedPower_eq_fixedPoint`,
  `continuousOn_harvestedPower`

## Source correspondence

* `Manuscript_ArXiv.tex` (`arXiv:2410.21020v1`), Section II
  (`System Model`, Eqs. (1)–(2), lines 96–132) and Section III threshold `γ_{th_l}` (line 134).

## Formalization Notes

* Line 131 writes generic Erlang sum limit `mN - 1` and PDF shape `2mN` (with `Ω₁`) for all
  `X ∈ {1, 2, 0}`; the true shapes matching antenna counts and Section III are `2m` (`h₂`),
  `2mN` (`h₁`), and `mN` (`h₀`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2410_21020

/-! ### Relay modes, path loss, and Alamouti STBC matrix -/

/-- Duplexing mode of the near relay user `U₂`: half-duplex (`hd`, `ϖ = 0`) or full-duplex
(`fd`, `ϖ = 1`). -/
inductive RelayMode : Type
  | hd
  | fd
  deriving DecidableEq, Repr

/-- Mode indicator `ϖ ∈ {0, 1}` (`0` for half-duplex, `1` for full-duplex). -/
def RelayMode.varpi : RelayMode → ℝ
  | .hd => 0
  | .fd => 1

@[simp]
theorem RelayMode.varpi_hd : RelayMode.hd.varpi = 0 := by rfl

@[simp]
theorem RelayMode.varpi_fd : RelayMode.fd.varpi = 1 := by rfl

/-- Mode indicator satisfies `ϖ = 0 ∨ ϖ = 1`. -/
theorem RelayMode.varpi_zero_or_one (mode : RelayMode) : mode.varpi = 0 ∨ mode.varpi = 1 := by
  cases mode <;> simp

/-- Outage SINR threshold `γ_{th_l}` from target spectral efficiency `R` (BPCU):
`2^R - 1` in FD mode and `2^(2R) - 1` in HD mode. -/
def sinrThreshold (mode : RelayMode) (R : ℝ) : ℝ :=
  match mode with
  | .hd => (2 : ℝ) ^ (2 * R) - 1
  | .fd => (2 : ℝ) ^ R - 1

theorem sinrThreshold_hd (R : ℝ) : sinrThreshold .hd R = (2 : ℝ) ^ (2 * R) - 1 := by rfl

theorem sinrThreshold_fd (R : ℝ) : sinrThreshold .fd R = (2 : ℝ) ^ R - 1 := by rfl

/-- Target rate `R > 0` yields a strictly positive SINR threshold `γ_{th} > 0`. -/
theorem sinrThreshold_pos (mode : RelayMode) {R : ℝ} (hR : 0 < R) :
    0 < sinrThreshold mode R := by
  cases mode
  · rw [sinrThreshold_hd]
    have h : (1 : ℝ) < (2 : ℝ) ^ (2 * R) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  · rw [sinrThreshold_fd]
    have h : (1 : ℝ) < (2 : ℝ) ^ R :=
      Real.one_lt_rpow (by norm_num) hR
    linarith

/-- Average channel power gain `Ω = d ^ (-ε)` from distance `d` and path-loss exponent `ε`. -/
def pathLossGain (d ε : ℝ) : ℝ := d ^ (-ε)

theorem pathLossGain_def (d ε : ℝ) : pathLossGain d ε = d ^ (-ε) := by rfl

theorem pathLossGain_pos {d : ℝ} (hd : 0 < d) (ε : ℝ) : 0 < pathLossGain d ε := by
  rw [pathLossGain_def]
  exact Real.rpow_pos_of_pos hd (-ε)

/-- The `2 × 2` Alamouti space-time block coding matrix
`[[s₁, s₂], [-star s₂, star s₁]]`. -/
def alamoutiMatrix (s₁ s₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => s₁
    | 0, 1 => s₂
    | 1, 0 => -star s₂
    | 1, 1 => star s₁

theorem alamoutiMatrix_apply (s₁ s₂ : ℂ) (i j : Fin 2) :
    alamoutiMatrix s₁ s₂ i j =
      match i, j with
      | 0, 0 => s₁
      | 0, 1 => s₂
      | 1, 0 => -star s₂
      | 1, 1 => star s₁ := by rfl

/-- Alamouti orthogonality: `G₂ᴴ * G₂ = (‖s₁‖² + ‖s₂‖²) • I₂`. -/
theorem alamoutiMatrix_conjTranspose_mul (s₁ s₂ : ℂ) :
    (alamoutiMatrix s₁ s₂)ᴴ * alamoutiMatrix s₁ s₂ =
      ((‖s₁‖ ^ 2 + ‖s₂‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [alamoutiMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.conj_mul'] <;>
    ring

/-- Alamouti combining preserves total squared symbol-times-channel norm for a `2`-element
channel vector `h : Fin 2 → ℂ`. -/
theorem alamoutiMatrix_mulVec_normSq (s₁ s₂ : ℂ) (h : Fin 2 → ℂ) :
    ∑ i : Fin 2, ‖(alamoutiMatrix s₁ s₂ *ᵥ h) i‖ ^ 2 =
      (‖s₁‖ ^ 2 + ‖s₂‖ ^ 2) * ∑ j : Fin 2, ‖h j‖ ^ 2 := by
  have h0 : (alamoutiMatrix s₁ s₂ *ᵥ h) 0 = s₁ * h 0 + s₂ * h 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, alamoutiMatrix_apply]
  have h1 : (alamoutiMatrix s₁ s₂ *ᵥ h) 1 = -star s₂ * h 0 + star s₁ * h 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, alamoutiMatrix_apply]
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z ↦ (Complex.normSq_eq_norm_sq z).symm
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h0, h1, hnorm, hnorm, hnorm, hnorm, hnorm, hnorm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Squared Frobenius norm `‖A‖_F² = ∑ i j, ‖A i j‖²` of a complex matrix. -/
def frobeniusNormSq {r c : Type*} [Fintype r] [Fintype c] (A : Matrix r c ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem frobeniusNormSq_def {r c : Type*} [Fintype r] [Fintype c] (A : Matrix r c ℂ) :
    frobeniusNormSq A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by rfl

theorem frobeniusNormSq_nonneg {r c : Type*} [Fintype r] [Fintype c] (A : Matrix r c ℂ) :
    0 ≤ frobeniusNormSq A := by
  rw [frobeniusNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Agreement of `frobeniusNormSq A` with `‖A‖ ^ 2` under `Matrix.frobeniusNormedAddCommGroup`. -/
theorem frobeniusNormSq_eq_frobenius_norm_sq {r c : Type*} [Fintype r] [Fintype c]
    (A : Matrix r c ℂ) :
    frobeniusNormSq A =
      @norm (Matrix r c ℂ) (Matrix.frobeniusNormedAddCommGroup (m := r) (n := c) (α := ℂ)).toNorm
        A ^ 2 := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := r) (n := c) (α := ℂ)
  change frobeniusNormSq A = ‖A‖ ^ 2
  rw [Matrix.frobenius_norm_def, frobeniusNormSq_def]
  have hnonneg : 0 ≤ ∑ i : r, ∑ j : c, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
  norm_num [Real.rpow_two]

@[fun_prop]
theorem measurable_frobeniusNormSq {r c : Type*} [Fintype r] [Fintype c] :
    Measurable (frobeniusNormSq (r := r) (c := c)) := by
  unfold frobeniusNormSq
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact ((Matrix.measurable_apply (i := i) (j := j)).norm).pow_const 2

/-- Alamouti matrix multiplication scales squared Frobenius norm of a `2 × N` channel matrix by
`‖s₁‖² + ‖s₂‖²`. -/
theorem frobeniusNormSq_alamoutiMatrix_mul {N : ℕ} (s₁ s₂ : ℂ) (H : Matrix (Fin 2) (Fin N) ℂ) :
    frobeniusNormSq (alamoutiMatrix s₁ s₂ * H) = (‖s₁‖ ^ 2 + ‖s₂‖ ^ 2) * frobeniusNormSq H := by
  have hcol : ∀ j : Fin N,
      ∑ i : Fin 2, ‖(alamoutiMatrix s₁ s₂ * H) i j‖ ^ 2 =
        (‖s₁‖ ^ 2 + ‖s₂‖ ^ 2) * ∑ i : Fin 2, ‖H i j‖ ^ 2 := by
    intro j
    have hv := alamoutiMatrix_mulVec_normSq s₁ s₂ (fun i ↦ H i j)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hv
  rw [frobeniusNormSq_def, frobeniusNormSq_def]
  calc
    ∑ i : Fin 2, ∑ j : Fin N, ‖(alamoutiMatrix s₁ s₂ * H) i j‖ ^ 2
        = ∑ j : Fin N, ∑ i : Fin 2, ‖(alamoutiMatrix s₁ s₂ * H) i j‖ ^ 2 := Finset.sum_comm
    _ = ∑ j : Fin N, (‖s₁‖ ^ 2 + ‖s₂‖ ^ 2) * ∑ i : Fin 2, ‖H i j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ hcol j
    _ = (‖s₁‖ ^ 2 + ‖s₂‖ ^ 2) * ∑ j : Fin N, ∑ i : Fin 2, ‖H i j‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = (‖s₁‖ ^ 2 + ‖s₂‖ ^ 2) * ∑ i : Fin 2, ∑ j : Fin N, ‖H i j‖ ^ 2 := by rw [Finset.sum_comm]

/-! ### Nakagami-m channel law and Gamma CDF -/

/-- A complex `r × c` fading matrix follows an i.i.d. Nakagami-`m` channel law with shape `m` and
spread `Ωc` when its entries are measurable, their magnitudes are mutually independent, and each
magnitude follows `TauCeti.Probability.nakagamiMeasure m Ωc`. -/
def IsNakagamiChannel {Ω r c : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (m Ωc : ℝ) (h : Ω → Matrix r c ℂ) : Prop :=
  (∀ i j, Measurable fun ω ↦ h ω i j) ∧
    iIndepFun (fun p : r × c ↦ fun ω ↦ ‖h ω p.1 p.2‖) P ∧
      ∀ i j, HasLaw (fun ω ↦ ‖h ω i j‖) (TauCeti.Probability.nakagamiMeasure m Ωc) P

theorem isNakagamiChannel_def {Ω r c : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (m Ωc : ℝ) (h : Ω → Matrix r c ℂ) :
    IsNakagamiChannel P m Ωc h ↔
      (∀ i j, Measurable fun ω ↦ h ω i j) ∧
        iIndepFun (fun p : r × c ↦ fun ω ↦ ‖h ω p.1 p.2‖) P ∧
          ∀ i j, HasLaw (fun ω ↦ ‖h ω i j‖) (TauCeti.Probability.nakagamiMeasure m Ωc) P := by
  rfl

/-- The squared Frobenius norm of an i.i.d. Nakagami-`(m, Ωc)` `r × c` channel matrix follows a
Gamma distribution with shape `(card r * card c) * m` and rate `m / Ωc`. -/
theorem hasLaw_frobeniusNormSq_of_isNakagamiChannel {Ω r c : Type*} [MeasurableSpace Ω]
    [Fintype r] [Fintype c] [Nonempty r] [Nonempty c] {P : Measure Ω} {m Ωc : ℝ}
    (hm : 0 < m) (hΩc : 0 < Ωc) {h : Ω → Matrix r c ℂ} (hh : IsNakagamiChannel P m Ωc h) :
    HasLaw (fun ω ↦ frobeniusNormSq (h ω))
      (gammaMeasure (((Fintype.card r * Fintype.card c : ℕ) : ℝ) * m) (m / Ωc)) P := by
  rw [isNakagamiChannel_def] at hh
  rcases hh with ⟨_, hind, hlaw⟩
  let g : (r × c) → Ω → ℝ := fun p ω ↦ ‖h ω p.1 p.2‖ ^ 2
  have hg_ind : iIndepFun g P :=
    hind.comp (fun _ x ↦ x ^ 2) fun _ ↦ measurable_id.pow_const 2
  have hg_law : ∀ p ∈ (Finset.univ : Finset (r × c)),
      HasLaw (g p) (gammaMeasure m (m / Ωc)) P := fun p _ ↦ by
    simpa [g] using
      TauCeti.Probability.hasLaw_gammaMeasure_of_hasLaw_nakagamiMeasure hm hΩc (hlaw p.1 p.2)
  have hsum := hg_ind.hasLaw_sum_gammaMeasure (div_pos hm hΩc) Finset.univ_nonempty
    (fun _ _ ↦ hm) hg_law
  have hshape : (∑ _p : r × c, m) = ((Fintype.card r * Fintype.card c : ℕ) : ℝ) * m := by
    simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod]
  have hfun : (fun ω ↦ ∑ p : r × c, g p ω) = fun ω ↦ frobeniusNormSq (h ω) := by
    ext ω
    simp only [g, frobeniusNormSq_def]
    exact Fintype.sum_prod_type (fun p : r × c ↦ ‖h ω p.1 p.2‖ ^ 2)
  rw [hshape, hfun] at hsum
  exact hsum

/-- Gamma CDF `F(x) = P(a, r * x)` expressed via `TauCeti.regularizedGamma`. -/
def gammaCDF (a r x : ℝ) : ℝ := TauCeti.regularizedGamma a (r * x)

theorem gammaCDF_def (a r x : ℝ) : gammaCDF a r x = TauCeti.regularizedGamma a (r * x) := by rfl

@[simp]
theorem gammaCDF_of_nonpos {a r x : ℝ} (hr : 0 ≤ r) (hx : x ≤ 0) : gammaCDF a r x = 0 := by
  rw [gammaCDF_def]
  exact TauCeti.regularizedGamma_eq_zero_of_nonpos_right a (mul_nonpos_of_nonneg_of_nonpos hr hx)

theorem gammaCDF_nonneg (a r x : ℝ) : 0 ≤ gammaCDF a r x := by
  rw [gammaCDF_def]
  exact TauCeti.regularizedGamma_nonneg a (r * x)

theorem gammaCDF_lt_one (a r x : ℝ) : gammaCDF a r x < 1 := by
  rw [gammaCDF_def]
  exact TauCeti.regularizedGamma_lt_one a (r * x)

theorem gammaCDF_monotone (a : ℝ) {r : ℝ} (hr : 0 ≤ r) : Monotone (gammaCDF a r) := by
  intro x y hxy
  rw [gammaCDF_def, gammaCDF_def]
  exact TauCeti.regularizedGamma_monotone a (mul_le_mul_of_nonneg_left hxy hr)

@[fun_prop]
theorem continuous_gammaCDF (a r : ℝ) : Continuous (gammaCDF a r) := by
  have heq : gammaCDF a r = fun x ↦ TauCeti.regularizedGamma a (r * x) := by
    ext x; exact gammaCDF_def a r x
  rw [heq]
  exact (TauCeti.continuous_regularizedGamma a).comp (continuous_const.mul continuous_id)

/-- Erlang finite-sum representation of the Gamma CDF at positive integer shape `k : ℕ`:
`F(x) = 1 - exp (-r * x) * ∑ n < k, (r * x)^n / n!` for `x ≥ 0`. -/
theorem gammaCDF_nat_eq {k : ℕ} (hk : 1 ≤ k) {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    gammaCDF k r x =
      1 - Real.exp (-(r * x)) * ∑ n ∈ Finset.range k, (r * x) ^ n / (n.factorial : ℝ) := by
  rw [gammaCDF_def, TauCeti.regularizedGamma_natCast (Nat.pos_iff_ne_zero.mp hk)
    (mul_nonneg hr hx)]

/-- Exact identification of `cdf (gammaMeasure a r)` with `gammaCDF a r`. -/
theorem cdf_gammaMeasure_eq_gammaCDF {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    cdf (gammaMeasure a r) x = gammaCDF a r x := by
  rw [gammaCDF_def]
  exact TauCeti.Probability.cdf_gammaMeasure_eq ha hr x

/-- For a Gamma random variable, `P(X < x) = gammaCDF a r x` (since Gamma laws have no atoms). -/
theorem measureReal_lt_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hX : HasLaw X (gammaMeasure a r) P)
    (x : ℝ) :
    P.real {ω | X ω < x} = gammaCDF a r x := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y < x) measurableSet_Iio]
  have _ : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  have hIio : (gammaMeasure a r).real (Set.Iio x) = (gammaMeasure a r).real (Set.Iic x) := by
    have hdisj : Disjoint (Set.Iio x) ({x} : Set ℝ) :=
      Set.disjoint_singleton_right.mpr (lt_irrefl x)
    have hunion : Set.Iio x ∪ {x} = Set.Iic x := by
      ext y; simp [le_iff_lt_or_eq]
    have hsing : (gammaMeasure a r).real ({x} : Set ℝ) = 0 := by simp [measureReal_def]
    rw [← hunion, measureReal_union hdisj (measurableSet_singleton x), hsing, add_zero]
  change (gammaMeasure a r).real (Set.Iio x) = gammaCDF a r x
  rw [hIio, TauCeti.Probability.measureReal_Iic_gammaMeasure ha hr x, gammaCDF_def]

/-- For a Gamma random variable, `P(X ≤ x) = gammaCDF a r x`. -/
theorem measureReal_le_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hX : HasLaw X (gammaMeasure a r) P)
    (x : ℝ) :
    P.real {ω | X ω ≤ x} = gammaCDF a r x := by
  rw [gammaCDF_def]
  exact TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure ha hr hX x

/-- For a Gamma random variable, `P(a < X) = 1 - gammaCDF k r a`. -/
theorem measureReal_gt_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (hX : HasLaw X (gammaMeasure k r) P)
    (a : ℝ) :
    P.real {ω | a < X ω} = 1 - gammaCDF k r a := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ a < y) measurableSet_Ioi, gammaCDF_def]
  exact TauCeti.Probability.measureReal_Ioi_gammaMeasure hk hr a

/-- For a Gamma random variable and `a ≤ b`, `P(a < X < b) = gammaCDF k r b - gammaCDF k r a`. -/
theorem measureReal_Ioo_of_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {k r : ℝ} (hk : 0 < k) (hr : 0 < r) (hX : HasLaw X (gammaMeasure k r) P)
    {a b : ℝ} (hab : a ≤ b) :
    P.real {ω | a < X ω ∧ X ω < b} = gammaCDF k r b - gammaCDF k r a := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ a < y ∧ y < b) measurableSet_Ioo]
  have _ : IsProbabilityMeasure (gammaMeasure k r) := isProbabilityMeasure_gammaMeasure hk hr
  have hIoo : (gammaMeasure k r).real (Set.Ioo a b) = (gammaMeasure k r).real (Set.Ioc a b) := by
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · have hdisj : Disjoint (Set.Ioo a b) ({b} : Set ℝ) :=
        Set.disjoint_singleton_right.mpr (fun hb ↦ lt_irrefl b hb.2)
      have hunion : Set.Ioo a b ∪ {b} = Set.Ioc a b := by
        ext y
        simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_Ioc]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨h1, h2.le⟩
          · exact ⟨hlt, le_rfl⟩
        · rintro ⟨h1, h2⟩
          rcases h2.eq_or_lt with rfl | hlt2
          · exact Or.inr rfl
          · exact Or.inl ⟨h1, hlt2⟩
      have hsing : (gammaMeasure k r).real ({b} : Set ℝ) = 0 := by simp [measureReal_def]
      rw [← hunion, measureReal_union hdisj (measurableSet_singleton b), hsing, add_zero]
  change (gammaMeasure k r).real (Set.Ioo a b) = gammaCDF k r b - gammaCDF k r a
  rw [hIoo, TauCeti.Probability.measureReal_Ioc_gammaMeasure hk hr hab, gammaCDF_def, gammaCDF_def]

/-- Probability of `a < X < b` under `b ≤ a` is `0`. -/
theorem measureReal_Ioo_eq_zero_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} (hba : b ≤ a) :
    P.real {ω | a < X ω ∧ X ω < b} = 0 := by
  have hempty : {ω | a < X ω ∧ X ω < b} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    linarith
  rw [hempty, measureReal_empty]

/-! ### Nonlinear EH harvested power and fixed-point characterization -/

/-- Total RF power `P_in = ρ * (P_S * x₂ + ϖ * P_R * σ_SI²)` incident at the energy harvester. -/
def inputPower (ρ P_S ϖ σSI2 x2 pR : ℝ) : ℝ :=
  ρ * (P_S * x2 + ϖ * pR * σSI2)

theorem inputPower_def (ρ P_S ϖ σSI2 x2 pR : ℝ) :
    inputPower ρ P_S ϖ σSI2 x2 pR = ρ * (P_S * x2 + ϖ * pR * σSI2) := by rfl

/-- Saturation threshold `β₁ = P_th * (1 - η * ρ * ϖ * σ_SI²) / (ρ * P_S)` on `‖h₂‖_F²`. -/
def beta1 (η ρ ϖ σSI2 P_S P_th : ℝ) : ℝ :=
  P_th * (1 - η * ρ * ϖ * σSI2) / (ρ * P_S)

theorem beta1_def (η ρ ϖ σSI2 P_S P_th : ℝ) :
    beta1 η ρ ϖ σSI2 P_S P_th = P_th * (1 - η * ρ * ϖ * σSI2) / (ρ * P_S) := by rfl

theorem beta1_pos {η ρ ϖ σSI2 P_S P_th : ℝ} (hρ : 0 < ρ) (hPS : 0 < P_S) (hPth : 0 < P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) :
    0 < beta1 η ρ ϖ σSI2 P_S P_th := by
  rw [beta1_def]
  exact div_pos (mul_pos hPth (sub_pos.mpr hloop)) (mul_pos hρ hPS)

/-- Piecewise-linear harvested power `P_R` at the near user `U₂` as a function of `x₂ = ‖h₂‖_F²`. -/
def harvestedPower (η ρ ϖ σSI2 P_S P_th x2 : ℝ) : ℝ :=
  if x2 ≤ beta1 η ρ ϖ σSI2 P_S P_th then
    max 0 (η * ρ * P_S * x2 / (1 - η * ρ * ϖ * σSI2))
  else
    η * P_th

theorem harvestedPower_def (η ρ ϖ σSI2 P_S P_th x2 : ℝ) :
    harvestedPower η ρ ϖ σSI2 P_S P_th x2 =
      if x2 ≤ beta1 η ρ ϖ σSI2 P_S P_th then
        max 0 (η * ρ * P_S * x2 / (1 - η * ρ * ϖ * σSI2))
      else
        η * P_th := by rfl

theorem harvestedPower_of_le {η ρ ϖ σSI2 P_S P_th x2 : ℝ}
    (hx2 : x2 ≤ beta1 η ρ ϖ σSI2 P_S P_th) :
    harvestedPower η ρ ϖ σSI2 P_S P_th x2 =
      max 0 (η * ρ * P_S * x2 / (1 - η * ρ * ϖ * σSI2)) := by
  rw [harvestedPower_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx2 h

theorem harvestedPower_of_gt {η ρ ϖ σSI2 P_S P_th x2 : ℝ}
    (hx2 : beta1 η ρ ϖ σSI2 P_S P_th < x2) :
    harvestedPower η ρ ϖ σSI2 P_S P_th x2 = η * P_th := by
  rw [harvestedPower_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le.mpr hx2)

theorem harvestedPower_nonneg {η ρ ϖ σSI2 P_S P_th x2 : ℝ} (hη : 0 ≤ η) (hPth : 0 ≤ P_th) :
    0 ≤ harvestedPower η ρ ϖ σSI2 P_S P_th x2 := by
  rw [harvestedPower_def]
  split_ifs
  · exact le_max_left 0 _
  · exact mul_nonneg hη hPth

theorem harvestedPower_le_sat {η ρ ϖ σSI2 P_S P_th x2 : ℝ} (hη : 0 ≤ η) (hρ : 0 < ρ)
    (hPS : 0 < P_S) (hPth : 0 ≤ P_th) (hloop : η * ρ * ϖ * σSI2 < 1) :
    harvestedPower η ρ ϖ σSI2 P_S P_th x2 ≤ η * P_th := by
  rw [harvestedPower_def]
  split_ifs with hx2
  · refine max_le (mul_nonneg hη hPth) ?_
    have hden : 0 < 1 - η * ρ * ϖ * σSI2 := sub_pos.mpr hloop
    rw [div_le_iff₀ hden]
    have hx2' : ρ * P_S * x2 ≤ P_th * (1 - η * ρ * ϖ * σSI2) := by
      rw [beta1_def, le_div_iff₀ (mul_pos hρ hPS)] at hx2
      linarith
    calc
      η * ρ * P_S * x2 = η * (ρ * P_S * x2) := by ring
      _ ≤ η * (P_th * (1 - η * ρ * ϖ * σSI2)) := mul_le_mul_of_nonneg_left hx2' hη
      _ = η * P_th * (1 - η * ρ * ϖ * σSI2) := by ring
  · exact le_rfl

/-- Fixed-point equivalence for the self-referential nonlinear energy harvesting equation:
under `η * ρ * ϖ * σ_SI² < 1` and `0 ≤ x₂`, `pR = harvestedPower ... x₂` satisfies the exact
piecewise relation `pR = if P_in ≤ P_th then max 0 (η * P_in) else η * P_th`, and
`P_in ≤ P_th ↔ x₂ ≤ β₁`. -/
theorem harvestedPower_eq_fixedPoint {η ρ ϖ σSI2 P_S P_th x2 : ℝ}
    (hη : 0 ≤ η) (hρ : 0 < ρ) (hPS : 0 < P_S)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hx2 : 0 ≤ x2) :
    let pR := harvestedPower η ρ ϖ σSI2 P_S P_th x2
    let pIn := inputPower ρ P_S ϖ σSI2 x2 pR
    (pIn ≤ P_th ↔ x2 ≤ beta1 η ρ ϖ σSI2 P_S P_th) ∧
      pR = if pIn ≤ P_th then max 0 (η * pIn) else η * P_th := by
  have hden : 0 < 1 - η * ρ * ϖ * σSI2 := sub_pos.mpr hloop
  have hden0 : 1 - η * ρ * ϖ * σSI2 ≠ 0 := hden.ne'
  by_cases hle : x2 ≤ beta1 η ρ ϖ σSI2 P_S P_th
  · have hpR : harvestedPower η ρ ϖ σSI2 P_S P_th x2 =
        η * ρ * P_S * x2 / (1 - η * ρ * ϖ * σSI2) := by
      rw [harvestedPower_of_le hle, max_eq_right (div_nonneg (by positivity) hden.le)]
    have hpIn : inputPower ρ P_S ϖ σSI2 x2 (harvestedPower η ρ ϖ σSI2 P_S P_th x2) =
        ρ * P_S * x2 / (1 - η * ρ * ϖ * σSI2) := by
      rw [inputPower_def, hpR]
      calc
        ρ * (P_S * x2 + ϖ * (η * ρ * P_S * x2 / (1 - η * ρ * ϖ * σSI2)) * σSI2)
            = ρ * P_S * x2 * (1 + η * ρ * ϖ * σSI2 / (1 - η * ρ * ϖ * σSI2)) := by ring
        _ = ρ * P_S * x2 * ((1 - η * ρ * ϖ * σSI2 + η * ρ * ϖ * σSI2) /
              (1 - η * ρ * ϖ * σSI2)) := by rw [one_add_div hden0]
        _ = ρ * P_S * x2 / (1 - η * ρ * ϖ * σSI2) := by ring
    have hpIn_le : inputPower ρ P_S ϖ σSI2 x2 (harvestedPower η ρ ϖ σSI2 P_S P_th x2) ≤ P_th := by
      rw [hpIn, div_le_iff₀ hden]
      rw [beta1_def, le_div_iff₀ (mul_pos hρ hPS)] at hle
      linarith
    refine ⟨iff_of_true hpIn_le hle, ?_⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpIn_le h), hpIn, hpR,
      max_eq_right (by positivity)]
    ring
  · have hgt : beta1 η ρ ϖ σSI2 P_S P_th < x2 := lt_of_not_ge hle
    have hpR : harvestedPower η ρ ϖ σSI2 P_S P_th x2 = η * P_th := harvestedPower_of_gt hgt
    have hgt' : P_th * (1 - η * ρ * ϖ * σSI2) < ρ * P_S * x2 := by
      rw [beta1_def, div_lt_iff₀ (mul_pos hρ hPS)] at hgt
      linarith
    have hpIn_gt :
        P_th < inputPower ρ P_S ϖ σSI2 x2 (harvestedPower η ρ ϖ σSI2 P_S P_th x2) := by
      rw [inputPower_def, hpR]
      linarith
    refine ⟨iff_of_false (not_le.mpr hpIn_gt) hle, ?_⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hpIn_gt)), hpR]

@[fun_prop]
theorem measurable_harvestedPower (η ρ ϖ σSI2 P_S P_th : ℝ) :
    Measurable (harvestedPower η ρ ϖ σSI2 P_S P_th) := by
  unfold harvestedPower
  exact Measurable.ite measurableSet_Iic (measurable_const.max (by fun_prop)) measurable_const

theorem continuousOn_harvestedPower {η ρ ϖ σSI2 P_S P_th : ℝ} (hη : 0 ≤ η) (hρ : 0 < ρ)
    (hPS : 0 < P_S) (hPth : 0 ≤ P_th) (hloop : η * ρ * ϖ * σSI2 < 1) :
    ContinuousOn (harvestedPower η ρ ϖ σSI2 P_S P_th) (Ici 0) := by
  have hden : 0 < 1 - η * ρ * ϖ * σSI2 := sub_pos.mpr hloop
  let b := beta1 η ρ ϖ σSI2 P_S P_th
  have hval : max 0 (η * ρ * P_S * b / (1 - η * ρ * ϖ * σSI2)) = η * P_th := by
    have h1 : η * ρ * P_S * b / (1 - η * ρ * ϖ * σSI2) = η * P_th := by
      dsimp [b]
      rw [beta1_def]
      field_simp [hρ.ne', hPS.ne', hden.ne']
    rw [h1, max_eq_right (mul_nonneg hη hPth)]
  have hcont_lin : Continuous fun x : ℝ ↦
      max 0 (η * ρ * P_S * x / (1 - η * ρ * ϖ * σSI2)) := by fun_prop
  intro x _
  rcases lt_trichotomy x b with hlt | rfl | hgt
  · have hev : harvestedPower η ρ ϖ σSI2 P_S P_th =ᶠ[𝓝 x]
        fun t ↦ max 0 (η * ρ * P_S * t / (1 - η * ρ * ϖ * σSI2)) := by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      exact harvestedPower_of_le ht.le
    exact (hcont_lin.continuousAt.congr hev.symm).continuousWithinAt
  · have hleft : ContinuousWithinAt (harvestedPower η ρ ϖ σSI2 P_S P_th) (Iic b) b :=
      hcont_lin.continuousWithinAt.congr (fun _ ht ↦ harvestedPower_of_le ht)
        (harvestedPower_of_le le_rfl)
    have hright : ContinuousWithinAt (harvestedPower η ρ ϖ σSI2 P_S P_th) (Ici b) b := by
      refine continuous_const.continuousWithinAt.congr (fun t (ht : b ≤ t) ↦ ?_)
        (by rw [harvestedPower_of_le le_rfl, hval])
      rcases ht.eq_or_lt with rfl | hbt
      · rw [harvestedPower_of_le le_rfl, hval]
      · exact harvestedPower_of_gt hbt
    have hfull : ContinuousAt (harvestedPower η ρ ϖ σSI2 P_S P_th) b := by
      rw [continuousAt_iff_continuous_left_right]
      exact ⟨hleft, hright⟩
    exact hfull.continuousWithinAt
  · have hev : harvestedPower η ρ ϖ σSI2 P_S P_th =ᶠ[𝓝 x] fun _ ↦ η * P_th := by
      filter_upwards [eventually_gt_nhds hgt] with t ht
      exact harvestedPower_of_gt ht
    exact (continuousAt_const.congr hev.symm).continuousWithinAt

/-! ### Gamma integrals, CDF bounds, and product-measure reductions -/

/-- Integral of `gammaPDFReal k r` over `[a, b]` equals `gammaCDF k r b - gammaCDF k r a`. -/
theorem integral_gammaPDFReal {k r a b : ℝ} (hk : 0 < k) (hr : 0 < r) (hab : a ≤ b) :
    ∫ x in a..b, gammaPDFReal k r x = gammaCDF k r b - gammaCDF k r a := by
  have hint : IntegrableOn (gammaPDFReal k r) (Ioc a b) :=
    (TauCeti.Probability.integrable_gammaPDFReal hk hr).integrableOn
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] gammaPDFReal k r :=
    ae_of_all _ (gammaPDFReal_nonneg hk hr)
  have hof := ofReal_integral_eq_lintegral_ofReal hint hnn
  have hmeas : (gammaMeasure k r) (Ioc a b) =
      ∫⁻ x in Ioc a b, ENNReal.ofReal (gammaPDFReal k r x) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ measurableSet_Ioc]
  have hnonneg : 0 ≤ ∫ x in Ioc a b, gammaPDFReal k r x :=
    setIntegral_nonneg measurableSet_Ioc fun x _ ↦ gammaPDFReal_nonneg hk hr x
  rw [intervalIntegral.integral_of_le hab, ← ENNReal.toReal_ofReal hnonneg, hof, ← hmeas]
  change (gammaMeasure k r).real (Ioc a b) = _
  rw [TauCeti.Probability.measureReal_Ioc_gammaMeasure hk hr hab, gammaCDF_def, gammaCDF_def]

/-- Upper small-argument sandwich bound for `gammaCDF`: `F(x) ≤ (r * x) ^ a / Γ(a + 1)`
for `0 < a`, `0 < r`, and `0 ≤ x`. -/
theorem gammaCDF_le_rpow {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 ≤ x) :
    gammaCDF a r x ≤ (r * x) ^ a / Real.Gamma (a + 1) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [gammaCDF_of_nonpos hr.le le_rfl, Real.zero_rpow ha.ne']
  · have hu : 0 < r * x := mul_pos hr hxpos
    rw [gammaCDF_def, TauCeti.regularizedGamma_eq_div,
      TauCeti.lowerIncompleteGamma_eq_integral hu.le, Real.Gamma_add_one ha.ne']
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t)) volume 0 (r * x) :=
      TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 (r * x)
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1)) volume 0 (r * x) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hmono : ∫ t in (0 : ℝ)..(r * x), t ^ (a - 1) * Real.exp (-t) ≤
        ∫ t in (0 : ℝ)..(r * x), t ^ (a - 1) := by
      refine intervalIntegral.integral_mono_on hu.le hint1 hint2 fun t ht ↦ ?_
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _)
        (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
    have hrpow : ∫ t in (0 : ℝ)..(r * x), t ^ (a - 1) = (r * x) ^ a / a := by
      rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]
    rw [hrpow] at hmono
    have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    calc
      (∫ t in (0 : ℝ)..(r * x), t ^ (a - 1) * Real.exp (-t)) / Real.Gamma a
          ≤ ((r * x) ^ a / a) / Real.Gamma a := div_le_div_of_nonneg_right hmono hGa.le
      _ = (r * x) ^ a / (a * Real.Gamma a) := by ring

/-- Lower small-argument sandwich bound for `gammaCDF`:
`exp (-(r * x)) * (r * x) ^ a / Γ(a + 1) ≤ F(x)` for `0 < a`, `0 < r`, and `0 ≤ x`. -/
theorem exp_neg_mul_rpow_le_gammaCDF {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 ≤ x) :
    Real.exp (-(r * x)) * (r * x) ^ a / Real.Gamma (a + 1) ≤ gammaCDF a r x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [gammaCDF_of_nonpos hr.le le_rfl, Real.zero_rpow ha.ne']
  · have hu : 0 < r * x := mul_pos hr hxpos
    rw [gammaCDF_def, TauCeti.regularizedGamma_eq_div,
      TauCeti.lowerIncompleteGamma_eq_integral hu.le, Real.Gamma_add_one ha.ne']
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t)) volume 0 (r * x) :=
      TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 (r * x)
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-(r * x)) * t ^ (a - 1)) volume
        0 (r * x) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    have hmono : ∫ t in (0 : ℝ)..(r * x), Real.exp (-(r * x)) * t ^ (a - 1) ≤
        ∫ t in (0 : ℝ)..(r * x), t ^ (a - 1) * Real.exp (-t) := by
      refine intervalIntegral.integral_mono_on hu.le hint2 hint1 fun t ht ↦ ?_
      rw [mul_comm (Real.exp (-(r * x))) _]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ht.2))
        (Real.rpow_nonneg ht.1 _)
    have hrpow : ∫ t in (0 : ℝ)..(r * x), Real.exp (-(r * x)) * t ^ (a - 1) =
        Real.exp (-(r * x)) * ((r * x) ^ a / a) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]
    rw [hrpow] at hmono
    have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
    calc
      Real.exp (-(r * x)) * (r * x) ^ a / (a * Real.Gamma a)
          = (Real.exp (-(r * x)) * ((r * x) ^ a / a)) / Real.Gamma a := by ring
      _ ≤ (∫ t in (0 : ℝ)..(r * x), t ^ (a - 1) * Real.exp (-t)) / Real.Gamma a :=
          div_le_div_of_nonneg_right hmono hGa.le

/-- Upper-incomplete-Gamma integral for reciprocal-exponential kernels: for `0 < a ≤ b`, `0 < c`,
and arbitrary real exponent `α : ℝ`,
`∫ x in a..b, x ^ (α - 1) * exp (-c / x) = c ^ α * (Γ(-α, c / b) - Γ(-α, c / a))`. -/
theorem integral_rpow_mul_exp_neg_div (α : ℝ) {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) :
    ∫ x in a..b, x ^ (α - 1) * Real.exp (-c / x) =
      c ^ α * (Real.upperIncompleteGamma (-α) (c / b) -
        Real.upperIncompleteGamma (-α) (c / a)) := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ c ^ α * Real.upperIncompleteGamma (-α) (c / t))
        (x ^ (α - 1) * Real.exp (-c / x)) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hxpos : 0 < x := ha.trans_le hx.1
    have hdiv : HasDerivAt (fun t : ℝ ↦ c / t) (-c / x ^ 2) x := by
      have hd := (hasDerivAt_const x c).div (hasDerivAt_id x) hxpos.ne'
      have hfn : ((fun _ : ℝ ↦ c) / id) = (fun t : ℝ ↦ c / t) := rfl
      rw [hfn] at hd
      convert hd using 1
      simp only [id_eq]
      ring
    have hg : HasDerivAt (Real.upperIncompleteGamma (-α))
        (-((c / x) ^ (-α - 1) * Real.exp (-(c / x)))) (c / x) :=
      Real.hasDerivAt_upperIncompleteGamma (-α) (div_pos hc hxpos)
    have hcomp : HasDerivAt (fun t : ℝ ↦ c ^ α * Real.upperIncompleteGamma (-α) (c / t))
        (c ^ α * (-((c / x) ^ (-α - 1) * Real.exp (-(c / x))) * (-c / x ^ 2))) x := by
      simpa only [Function.comp_def] using (hg.comp x hdiv).const_mul (c ^ α)
    convert hcomp using 1
    have h1 : (c / x) ^ (-α - 1) = c ^ (-α - 1) * x ^ (α + 1) := by
      rw [Real.div_rpow hc.le hxpos.le, div_eq_mul_inv, ← Real.rpow_neg hxpos.le]
      congr 1; ring_nf
    have hpowc : c ^ α * c ^ (-α - 1) * c = 1 := by
      calc c ^ α * c ^ (-α - 1) * c = c ^ (α + (-α - 1)) * c ^ (1 : ℝ) := by
            rw [Real.rpow_add hc, Real.rpow_one]
        _ = c ^ (α + (-α - 1) + 1) := (Real.rpow_add hc (α + (-α - 1)) 1).symm
        _ = c ^ (0 : ℝ) := by ring_nf
        _ = 1 := Real.rpow_zero c
    have hpowx : x ^ (α + 1) / x ^ 2 = x ^ (α - 1) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_sub hxpos]
      congr 1; ring
    rw [h1, show -(c / x) = -c / x by ring]
    calc x ^ (α - 1) * Real.exp (-c / x)
        = (c ^ α * c ^ (-α - 1) * c) * (x ^ (α + 1) / x ^ 2) * Real.exp (-c / x) := by
          rw [hpowc, hpowx, one_mul]
      _ = c ^ α * (-(c ^ (-α - 1) * x ^ (α + 1) * Real.exp (-c / x)) * (-c / x ^ 2)) := by ring
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (α - 1) * Real.exp (-c / x)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx
    have hxpos : 0 < x := ha.trans_le hx.1
    exact ((continuousAt_rpow_const x (α - 1) (Or.inl hxpos.ne')).mul
      ((continuousAt_const.div continuousAt_id hxpos.ne').rexp)).continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  linarith

private lemma lintegral_ofReal_indicator_Ioo_gammaMeasure {k r a b : ℝ}
    (hk : 0 < k) (hr : 0 < r) (ha : 0 ≤ a) (hab : a ≤ b) {f : ℝ → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, ENNReal.ofReal ((Ioo a b).indicator f x) ∂gammaMeasure k r =
      ENNReal.ofReal (∫ x in a..b, gammaPDFReal k r x * f x) := by
  have _ : IsProbabilityMeasure (gammaMeasure k r) := isProbabilityMeasure_gammaMeasure hk hr
  let F : ℝ → ℝ := (Ioo a b).indicator f
  have hFm : Measurable F := hf.indicator measurableSet_Ioo
  have hFb : ∀ x, ‖F x‖ ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ Ioo a b
    · rw [Real.norm_of_nonneg (by simp [F, hx, hf0 x])]
      simpa [F, hx] using hf1 x
    · simp [F, hx]
  have hFint : Integrable F (gammaMeasure k r) :=
    Integrable.of_bound hFm.aestronglyMeasurable 1 (ae_of_all _ hFb)
  have hFnn : 0 ≤ᵐ[gammaMeasure k r] F := ae_of_all _ fun x ↦ by
    by_cases hx : x ∈ Ioo a b <;> simp [F, hx, hf0 x]
  rw [← ofReal_integral_eq_lintegral_ofReal hFint hFnn]
  congr 1
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hk hr]
  simp only [smul_eq_mul, F]
  have hset : ∀ x ∈ Ioi (0 : ℝ),
      (r ^ k / Real.Gamma k * x ^ (k - 1) * Real.exp (-(r * x))) *
        (Ioo a b).indicator f x =
        (Ioo a b).indicator (fun x ↦ gammaPDFReal k r x * f x) x := by
    intro x hx
    by_cases hmem : x ∈ Ioo a b
    · simp only [Set.indicator_of_mem hmem]
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
    · simp [Set.indicator_of_notMem hmem]
  have hinter : Ioi (0 : ℝ) ∩ Ioo a b = Ioo a b :=
    inter_eq_right.mpr (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha))
  rw [setIntegral_congr_fun measurableSet_Ioi hset,
    setIntegral_indicator measurableSet_Ioo, hinter,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]

/-- Product-measure reduction for two independent Gamma random variables: for `0 ≤ a ≤ b` and
measurable `g : ℝ → ℝ`,
`P.real {ω | a < X ω ∧ X ω < b ∧ Y ω < g (X ω)} = ∫ x in a..b, gammaPDFReal kX rX x * F_Y (g x)`.
-/
theorem gammaMeasure_prod_lt_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {kX rX kY rY a b : ℝ}
    (hkX : 0 < kX) (hrX : 0 < rX) (hkY : 0 < kY) (hrY : 0 < rY)
    (hX : HasLaw X (gammaMeasure kX rX) P) (hY : HasLaw Y (gammaMeasure kY rY) P)
    (hXY : IndepFun X Y P) (ha : 0 ≤ a) (hab : a ≤ b) {g : ℝ → ℝ} (hg : Measurable g) :
    P.real {ω | a < X ω ∧ X ω < b ∧ Y ω < g (X ω)} =
      ∫ x in a..b, gammaPDFReal kX rX x * gammaCDF kY rY (g x) := by
  have _ : IsProbabilityMeasure (gammaMeasure kX rX) := isProbabilityMeasure_gammaMeasure hkX hrX
  have _ : IsProbabilityMeasure (gammaMeasure kY rY) := isProbabilityMeasure_gammaMeasure hkY hrY
  have hlaw : HasLaw (fun ω ↦ (X ω, Y ω)) ((gammaMeasure kX rX).prod (gammaMeasure kY rY)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  let S : Set (ℝ × ℝ) := ({p | a < p.1} ∩ {p | p.1 < b}) ∩ {p | p.2 < g p.1}
  have hSm : MeasurableSet S := by
    have h1 : MeasurableSet {p : ℝ × ℝ | a < p.1} :=
      measurableSet_lt measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | p.1 < b} :=
      measurableSet_lt measurable_fst measurable_const
    have h3 : MeasurableSet {p : ℝ × ℝ | p.2 < g p.1} :=
      measurableSet_lt measurable_snd (hg.comp measurable_fst)
    exact (h1.inter h2).inter h3
  have hmeas_eq := hlaw.measureReal_eq (p := fun p : ℝ × ℝ ↦ p ∈ S) hSm
  have hset_eq : {ω | a < X ω ∧ X ω < b ∧ Y ω < g (X ω)} = {ω | (X ω, Y ω) ∈ S} := by
    ext ω; simp [S, and_assoc]
  rw [hset_eq, hmeas_eq]
  change ((gammaMeasure kX rX).prod (gammaMeasure kY rY)).real S = _
  rw [measureReal_def, Measure.prod_apply hSm]
  have hfun : ∀ x, (gammaMeasure kY rY) (Prod.mk x ⁻¹' S) =
      ENNReal.ofReal ((Ioo a b).indicator (fun x ↦ gammaCDF kY rY (g x)) x) := by
    intro x
    by_cases hx : x ∈ Ioo a b
    · have hslice : Prod.mk x ⁻¹' S = Iio (g x) := by
        ext y
        simp [S, hx.1, hx.2]
      rw [hslice, Set.indicator_of_mem hx, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
        ← measureReal_def]
      congr 1
      have hid : HasLaw (fun y : ℝ ↦ y) (gammaMeasure kY rY) (gammaMeasure kY rY) := HasLaw.id
      exact measureReal_lt_of_hasLaw_gammaMeasure hkY hrY hid (g x)
    · have hslice : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, S]
        rintro ⟨⟨h1, h2⟩, _⟩
        exact hx ⟨h1, h2⟩
      rw [hslice, Set.indicator_of_notMem hx, measure_empty, ENNReal.ofReal_zero]
  simp_rw [hfun]
  have hcdf_meas : Measurable (fun x ↦ gammaCDF kY rY (g x)) :=
    ((continuous_gammaCDF kY rY).measurable).comp hg
  rw [lintegral_ofReal_indicator_Ioo_gammaMeasure hkX hrX ha hab hcdf_meas
    (fun x ↦ gammaCDF_nonneg kY rY (g x)) (fun x ↦ (gammaCDF_lt_one kY rY (g x)).le),
    ENNReal.toReal_ofReal]
  refine intervalIntegral.integral_nonneg hab fun x _ ↦
    mul_nonneg (gammaPDFReal_nonneg hkX hrX x) (gammaCDF_nonneg kY rY (g x))

/-- Triple product-measure reduction for three mutually independent Gamma random variables:
for `0 ≤ a ≤ b`, `0 ≤ c ≤ d`, and measurable `g : ℝ → ℝ → ℝ`,
`P.real {ω | a < X ω ∧ X ω < b ∧ c < Y ω ∧ Y ω < d ∧ Z ω < g (X ω) (Y ω)}` equals
`∫ x in a..b, gammaPDFReal kX rX x * ∫ y in c..d, gammaPDFReal kY rY y * F_Z (g x y)`. -/
theorem gammaMeasure_prod3_lt_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ} {kX rX kY rY kZ rZ a b c d : ℝ}
    (hkX : 0 < kX) (hrX : 0 < rX) (hkY : 0 < kY) (hrY : 0 < rY) (hkZ : 0 < kZ) (hrZ : 0 < rZ)
    (hX : HasLaw X (gammaMeasure kX rX) P) (hY : HasLaw Y (gammaMeasure kY rY) P)
    (hZ : HasLaw Z (gammaMeasure kZ rZ) P)
    (hXY : IndepFun X Y P) (hXYZ : IndepFun (fun ω ↦ (X ω, Y ω)) Z P)
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d)
    {g : ℝ → ℝ → ℝ} (hg : Measurable (Function.uncurry g)) :
    P.real {ω | a < X ω ∧ X ω < b ∧ c < Y ω ∧ Y ω < d ∧ Z ω < g (X ω) (Y ω)} =
      ∫ x in a..b, gammaPDFReal kX rX x *
        ∫ y in c..d, gammaPDFReal kY rY y * gammaCDF kZ rZ (g x y) := by
  have _ : IsProbabilityMeasure (gammaMeasure kX rX) := isProbabilityMeasure_gammaMeasure hkX hrX
  have _ : IsProbabilityMeasure (gammaMeasure kY rY) := isProbabilityMeasure_gammaMeasure hkY hrY
  have _ : IsProbabilityMeasure (gammaMeasure kZ rZ) := isProbabilityMeasure_gammaMeasure hkZ hrZ
  have hlawXY : HasLaw (fun ω ↦ (X ω, Y ω)) ((gammaMeasure kX rX).prod (gammaMeasure kY rY)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  have hlaw : HasLaw (fun ω ↦ ((X ω, Y ω), Z ω))
      (((gammaMeasure kX rX).prod (gammaMeasure kY rY)).prod (gammaMeasure kZ rZ)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hlawXY hZ).mp hXYZ
  let T : Set ((ℝ × ℝ) × ℝ) :=
    ((({q | a < q.1.1} ∩ {q | q.1.1 < b}) ∩ {q | c < q.1.2}) ∩ {q | q.1.2 < d}) ∩
      {q | q.2 < g q.1.1 q.1.2}
  have hTm : MeasurableSet T := by
    have h1 : MeasurableSet {q : (ℝ × ℝ) × ℝ | a < q.1.1} :=
      measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)
    have h2 : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 < b} :=
      measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const
    have h3 : MeasurableSet {q : (ℝ × ℝ) × ℝ | c < q.1.2} :=
      measurableSet_lt measurable_const (measurable_snd.comp measurable_fst)
    have h4 : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.2 < d} :=
      measurableSet_lt (measurable_snd.comp measurable_fst) measurable_const
    have h5 : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 < g q.1.1 q.1.2} :=
      measurableSet_lt measurable_snd (hg.comp measurable_fst)
    exact (((h1.inter h2).inter h3).inter h4).inter h5
  have hmeas_eq := hlaw.measureReal_eq (p := fun q : (ℝ × ℝ) × ℝ ↦ q ∈ T) hTm
  have hset_eq : {ω | a < X ω ∧ X ω < b ∧ c < Y ω ∧ Y ω < d ∧ Z ω < g (X ω) (Y ω)} =
      {ω | ((X ω, Y ω), Z ω) ∈ T} := by
    ext ω; simp [T, and_assoc]
  rw [hset_eq, hmeas_eq]
  change (((gammaMeasure kX rX).prod (gammaMeasure kY rY)).prod (gammaMeasure kZ rZ)).real T = _
  rw [measureReal_def, Measure.prod_apply hTm]
  let f : ℝ × ℝ → ℝ≥0∞ :=
    ((Ioo a b).prod (Ioo c d)).indicator fun p ↦ ENNReal.ofReal (gammaCDF kZ rZ (g p.1 p.2))
  have hfun : ∀ p : ℝ × ℝ, (gammaMeasure kZ rZ) (Prod.mk p ⁻¹' T) = f p := by
    intro p
    dsimp [f]
    by_cases hp : p ∈ (Ioo a b).prod (Ioo c d)
    · have hslice : Prod.mk p ⁻¹' T = Iio (g p.1 p.2) := by
        ext z
        simp [T, hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      rw [hslice, Set.indicator_of_mem hp, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
        ← measureReal_def]
      congr 1
      have hid : HasLaw (fun z : ℝ ↦ z) (gammaMeasure kZ rZ) (gammaMeasure kZ rZ) := HasLaw.id
      exact measureReal_lt_of_hasLaw_gammaMeasure hkZ hrZ hid (g p.1 p.2)
    · have hslice : Prod.mk p ⁻¹' T = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, T]
        rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩
        exact hp ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      rw [hslice, Set.indicator_of_notMem hp, measure_empty]
  simp_rw [hfun]
  have hf_meas : Measurable f :=
    (ENNReal.measurable_ofReal.comp ((continuous_gammaCDF kZ rZ).measurable.comp hg)).indicator
      (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [lintegral_prod f hf_meas.aemeasurable]
  let inner : ℝ → ℝ := fun x ↦ ∫ y in c..d, gammaPDFReal kY rY y * gammaCDF kZ rZ (g x y)
  have hinner_eq : ∀ x,
      (∫⁻ y, f (x, y) ∂gammaMeasure kY rY) = ENNReal.ofReal ((Ioo a b).indicator inner x) := by
    intro x
    by_cases hx : x ∈ Ioo a b
    · have hsub : (fun y ↦ f (x, y)) = fun y ↦
          ENNReal.ofReal ((Ioo c d).indicator (fun y ↦ gammaCDF kZ rZ (g x y)) y) := by
        ext y
        dsimp [f]
        by_cases hy : y ∈ Ioo c d
        · have hmem : (x, y) ∈ (Ioo a b).prod (Ioo c d) := ⟨hx, hy⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
        · have hmem : (x, y) ∉ (Ioo a b).prod (Ioo c d) := fun h ↦ hy h.2
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
      have hgx : Measurable (fun y : ℝ ↦ gammaCDF kZ rZ (g x y)) := by
        have hslice_m : Measurable (fun y : ℝ ↦ (x, y)) := measurable_const.prodMk measurable_id
        exact ((continuous_gammaCDF kZ rZ).measurable).comp (hg.comp hslice_m)
      rw [hsub, Set.indicator_of_mem hx, lintegral_ofReal_indicator_Ioo_gammaMeasure hkY hrY hc hcd
        hgx (fun y ↦ gammaCDF_nonneg kZ rZ (g x y))
        (fun y ↦ (gammaCDF_lt_one kZ rZ (g x y)).le)]
    · have hsub : ∀ y, f (x, y) = 0 := by
        intro y
        dsimp [f]
        have hmem : (x, y) ∉ (Ioo a b).prod (Ioo c d) := fun h ↦ hx h.1
        exact Set.indicator_of_notMem hmem _
      simp_rw [hsub, lintegral_zero, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
  simp_rw [hinner_eq]
  have hinner_meas : Measurable inner := by
    let K : ℝ → ℝ → ℝ := fun y x ↦ gammaPDFReal kY rY y * gammaCDF kZ rZ (g x y)
    have hsm : StronglyMeasurable (Function.uncurry K) := by
      have hm : Measurable (Function.uncurry K) :=
        ((measurable_gammaPDFReal kY rY).comp measurable_fst).mul
          (((continuous_gammaCDF kZ rZ).measurable).comp
            (hg.comp (measurable_snd.prodMk measurable_fst)))
      exact hm.stronglyMeasurable
    have hsi := hsm.integral_prod_left (μ := volume.restrict (Ioc c d))
    have heq : inner = fun x ↦ ∫ y in Ioc c d, K y x := by
      ext x; exact intervalIntegral.integral_of_le hcd
    rw [heq]
    exact hsi.measurable
  have hinner_nonneg : ∀ x, 0 ≤ inner x := fun x ↦
    intervalIntegral.integral_nonneg hcd fun y _ ↦
      mul_nonneg (gammaPDFReal_nonneg hkY hrY y) (gammaCDF_nonneg kZ rZ (g x y))
  have hinner_le_one : ∀ x, inner x ≤ 1 := fun x ↦ by
    have hgx : Measurable (fun y : ℝ ↦ gammaCDF kZ rZ (g x y)) := by
      have hslice_m : Measurable (fun y : ℝ ↦ (x, y)) := measurable_const.prodMk measurable_id
      exact ((continuous_gammaCDF kZ rZ).measurable).comp (hg.comp hslice_m)
    have hint1 :
        IntegrableOn (fun y ↦ gammaPDFReal kY rY y * gammaCDF kZ rZ (g x y)) (Ioc c d) := by
      refine (TauCeti.Probability.integrable_gammaPDFReal hkY hrY).integrableOn.mono'
        (((measurable_gammaPDFReal kY rY).mul hgx).aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (mul_nonneg (gammaPDFReal_nonneg hkY hrY y)
        (gammaCDF_nonneg kZ rZ (g x y)))]
      exact mul_le_of_le_one_right (gammaPDFReal_nonneg hkY hrY y)
        (gammaCDF_lt_one kZ rZ (g x y)).le
    have hle : inner x ≤ ∫ y in c..d, gammaPDFReal kY rY y := by
      refine intervalIntegral.integral_mono_on hcd
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr hint1)
        (TauCeti.Probability.integrable_gammaPDFReal hkY hrY).intervalIntegrable fun y _ ↦ ?_
      exact mul_le_of_le_one_right (gammaPDFReal_nonneg hkY hrY y)
        (gammaCDF_lt_one kZ rZ (g x y)).le
    rw [integral_gammaPDFReal hkY hrY hcd] at hle
    linarith [gammaCDF_lt_one kY rY d, gammaCDF_nonneg kY rY c]
  rw [lintegral_ofReal_indicator_Ioo_gammaMeasure hkX hrX ha hab hinner_meas
    hinner_nonneg hinner_le_one, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg hab fun x _ ↦
    mul_nonneg (gammaPDFReal_nonneg hkX hrX x) (hinner_nonneg x)

end Papers.arxiv_2410_21020

end
