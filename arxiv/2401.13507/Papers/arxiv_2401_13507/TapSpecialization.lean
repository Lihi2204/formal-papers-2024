module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sebastiani, Marius Alexander
   Schmidt, "On the GREM approximation of TAP free energies", arXiv:2401.13507 (v1),
   https://arxiv.org/abs/2401.13507v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13507.ParisiPrinciple

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# SK/TAP Specialization of the Parisi Principle

Specialization of Theorems 2.1 and 2.2 (`boltzmannGibbsPrinciple`, `parisiPrinciple`,
`gremFreeEnergy_tendsto_parisiPrinciple`) to the Sherrington–Kirkpatrick TAP nonlinearity
(`tapPhiSK`, `tapVarphiSK`, `tapFSK`) via compact truncation (`tapFSKTrunc`) and compactly
supported disorder (`main.tex:304-306`, `319-333`, `355` fn. 2).

## Main declarations

* `hasDerivAt_tapPhiSK`, `deriv_tapPhiSK`, `hasDerivAt_deriv_tapPhiSK`, `deriv2_tapPhiSK_neg`,
  `continuous_tapPhiSK`, `continuous_tapVarphiSK`, `abs_tapVarphiSK_le_one`,
  `continuous_tapFSK`: regularity and strict concavity of the SK/TAP functions
  (`main.tex:324-328`).
* `tapFunctionalSK_gremEmpirical_eq`: identity equating `tapFunctionalSK β h (gremEmpirical ...)`
  to the empirical TAP expression on GREM local fields `\eqref{grem_fields}` (`main.tex:329-333`).
* `tapFSKTrunc`, `parisiPrinciple_tapTrunc`, `parisiPrinciple_tapSK_of_compactSupport`:
  compactly truncated and compactly supported SK/TAP specializations of Theorem 2.2
  (`main.tex:355` fn. 2).
* `gremFreeEnergy_tapTrunc_tendsto_parisi`, `gremFreeEnergy_tapSK_tendsto_of_compactSupport`,
  `exists_tapSK_compactSupport_witness`: limiting GREM-TAP free energy formula
  `\eqref{GREM_TAP_free_energy}` and non-vacuity witness (`main.tex:304-306`, `319-333`, `355`
  fn. 2).

## Source correspondence

* `main.tex` (`arXiv:2401.13507v1`):
  - Equations `\eqref{GREM_TAP_free_energy}`, `\eqref{TAP_SK_functional}`,
    `\eqref{specific_SK}`, `\eqref{grem_fields}` (`main.tex:304-306`, `319-333`) and Footnote 2
    (`main.tex:355`).

## Formalization Notes

See `ErrataCounterexamples.lean` and `README.md#formalization-notes` for why `tapFSK` requires
truncation or compact
support (`main.tex:319,355`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Finset Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_13507

section TapSpecialization

private lemma continuous_tanh : Continuous Real.tanh := by
  have heq : Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x ↦ (Real.cosh_pos x).ne')

/-- First derivative of `tapPhiSK β`. -/
theorem hasDerivAt_tapPhiSK (β x : ℝ) :
    HasDerivAt (tapPhiSK β) (-(β ^ 2 / 2) * x) x := by
  have heq : tapPhiSK β = fun t : ℝ ↦ (β ^ 2 / 4) * (1 - t ^ 2) := funext (tapPhiSK_apply β)
  rw [heq]
  have hpow := hasDerivAt_pow 2 x
  convert ((hasDerivAt_const x (1 : ℝ)).sub hpow).const_mul (β ^ 2 / 4) using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- `deriv (tapPhiSK β) x = -(β ^ 2 / 2) * x`. -/
theorem deriv_tapPhiSK (β x : ℝ) : deriv (tapPhiSK β) x = -(β ^ 2 / 2) * x :=
  (hasDerivAt_tapPhiSK β x).deriv

/-- Second derivative of `tapPhiSK β`. -/
theorem hasDerivAt_deriv_tapPhiSK (β x : ℝ) :
    HasDerivAt (deriv (tapPhiSK β)) (-(β ^ 2 / 2)) x := by
  have hfun : deriv (tapPhiSK β) = fun t ↦ -(β ^ 2 / 2) * t := funext (deriv_tapPhiSK β)
  rw [hfun]
  simpa using (hasDerivAt_id x).const_mul (-(β ^ 2 / 2))

/-- For `β ≠ 0`, `tapPhiSK β` has strictly negative second derivative everywhere. -/
theorem deriv2_tapPhiSK_neg {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    deriv (deriv (tapPhiSK β)) x < 0 := by
  rw [(hasDerivAt_deriv_tapPhiSK β x).deriv]
  have hpos : 0 < β ^ 2 := sq_pos_of_ne_zero hβ
  linarith

/-- Continuity of `tapPhiSK β`. -/
theorem continuous_tapPhiSK (β : ℝ) : Continuous (tapPhiSK β) := by
  have heq : tapPhiSK β = fun x : ℝ ↦ (β ^ 2 / 4) * (1 - x ^ 2) := funext (tapPhiSK_apply β)
  rw [heq]
  fun_prop

/-- Continuity of `tapVarphiSK β h`. -/
theorem continuous_tapVarphiSK (β h : ℝ) : Continuous (tapVarphiSK β h) := by
  have heq : tapVarphiSK β h = fun x : ℝ ↦ Real.tanh (h + β * x) ^ 2 :=
    funext (tapVarphiSK_apply β h)
  rw [heq]
  exact (continuous_tanh.comp (continuous_const.add (continuous_const.mul continuous_id))).pow 2

/-- Uniform bound `|tapVarphiSK β h x| ≤ 1` (`main.tex:326`). -/
theorem abs_tapVarphiSK_le_one (β h x : ℝ) : |tapVarphiSK β h x| ≤ 1 := by
  rw [tapVarphiSK_apply, abs_of_nonneg (sq_nonneg _)]
  exact (Real.tanh_sq_lt_one _).le

/-- Continuity of `tapFSK β h`. -/
theorem continuous_tapFSK (β h : ℝ) : Continuous (tapFSK β h) := by
  have heq : tapFSK β h = fun x : ℝ ↦
      -(β / 2) * x * Real.tanh (h + β * x) + Real.log (Real.cosh (h + β * x)) :=
    funext (tapFSK_apply β h)
  rw [heq]
  have htanh : Continuous (fun x : ℝ ↦ Real.tanh (h + β * x)) :=
    continuous_tanh.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hlog : Continuous (fun x : ℝ ↦ Real.log (Real.cosh (h + β * x))) :=
    Continuous.log (Real.continuous_cosh.comp (continuous_const.add (continuous_const.mul
      continuous_id))) fun x ↦ (Real.cosh_pos _).ne'
  exact ((continuous_const.mul continuous_id).mul htanh).add hlog

/-- Evaluating `tapFunctionalSK β h` at `gremEmpirical` recovers the normalized TAP function
with local fields replaced by the GREM sums `∑ k, X ⟨k, gremPrefix k α, i⟩ ω`
(`main.tex:329-333`, `\eqref{grem_fields}`). -/
theorem tapFunctionalSK_gremEmpirical_eq {n : ℕ} {Ω : Type*} (γ : Fin n → ℝ) (Θ : ℝ)
    (X : GremNode n → Ω → ℝ) {N : ℕ} [NeZero N] (α : GremIndex γ Θ N) (ω : Ω) (β h : ℝ) :
    tapFunctionalSK β h (gremEmpirical γ Θ X N α ω) =
      tapPhiSK β ((N : ℝ)⁻¹ * ∑ i : Fin N,
          tapVarphiSK β h (∑ k : Fin n, X ⟨k, gremPrefix k α, i.1⟩ ω)) +
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          tapFSK β h (∑ k : Fin n, X ⟨k, gremPrefix k α, i.1⟩ ω) := by
  rw [tapFunctionalSK_def, gremEmpirical_def]
  have h1 : (∫ x : Fin n → ℝ, tapVarphiSK β h (∑ k : Fin n, x k)
      ∂(TauCeti.Probability.empiricalMeasureOfFintype
        (fun i : Fin N ↦ gremVec γ Θ X N α i.1 ω) : Measure (Fin n → ℝ))) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, tapVarphiSK β h (∑ k : Fin n, X ⟨k, gremPrefix k α, i.1⟩ ω) := by
    have hsm : StronglyMeasurable (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k)) :=
      ((continuous_tapVarphiSK β h).comp
        (continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply k)).stronglyMeasurable
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hsm, Fintype.card_fin, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp [gremVec_apply]
  have h2 : (∫ x : Fin n → ℝ, tapFSK β h (∑ k : Fin n, x k)
      ∂(TauCeti.Probability.empiricalMeasureOfFintype
        (fun i : Fin N ↦ gremVec γ Θ X N α i.1 ω) : Measure (Fin n → ℝ))) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, tapFSK β h (∑ k : Fin n, X ⟨k, gremPrefix k α, i.1⟩ ω) := by
    have hsm : StronglyMeasurable (fun x : Fin n → ℝ ↦ tapFSK β h (∑ k : Fin n, x k)) :=
      ((continuous_tapFSK β h).comp
        (continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply k)).stronglyMeasurable
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hsm, Fintype.card_fin, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp [gremVec_apply]
  rw [h1, h2]

/-- Compactly truncated SK field function `tapFSK β h (max (-R) (min R y))`, bounded and
continuous on `ℝ` for every cutoff `R ≥ 0`. -/
def tapFSKTrunc (β h R y : ℝ) : ℝ :=
  tapFSK β h (max (-R) (min R y))

/-- Definitional unfolding of `tapFSKTrunc`. -/
theorem tapFSKTrunc_def (β h R y : ℝ) :
    tapFSKTrunc β h R y = tapFSK β h (max (-R) (min R y)) := by rfl

/-- Evaluation simp lemma for `tapFSKTrunc`. -/
@[simp]
theorem tapFSKTrunc_apply (β h R y : ℝ) :
    tapFSKTrunc β h R y = tapFSK β h (max (-R) (min R y)) := by rfl

/-- `tapFSKTrunc` agrees with `tapFSK` on `[-R, R]`. -/
theorem tapFSKTrunc_eq_of_abs_le {β h R y : ℝ} (hy : |y| ≤ R) :
    tapFSKTrunc β h R y = tapFSK β h y := by
  have hy' := abs_le.mp hy
  rw [tapFSKTrunc_apply, min_eq_right hy'.2, max_eq_right hy'.1]

/-- Continuity of `tapFSKTrunc β h R`. -/
theorem continuous_tapFSKTrunc (β h R : ℝ) : Continuous (tapFSKTrunc β h R) := by
  have heq : tapFSKTrunc β h R = fun y : ℝ ↦ tapFSK β h (max (-R) (min R y)) :=
    funext (tapFSKTrunc_apply β h R)
  rw [heq]
  exact (continuous_tapFSK β h).comp
    (continuous_const.max (continuous_const.min continuous_id))

/-- Uniform bound on `tapFSKTrunc β h R`. -/
theorem abs_tapFSKTrunc_le (β h : ℝ) {R : ℝ} (hR : 0 ≤ R) (y : ℝ) :
    |tapFSKTrunc β h R y| ≤ (|β| / 2) * R + Real.log (Real.cosh (|h| + |β| * R)) := by
  set z : ℝ := max (-R) (min R y)
  have hz_abs : |z| ≤ R := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have h1 : |-(β / 2) * z * Real.tanh (h + β * z)| ≤ (|β| / 2) * R := by
    rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (|β| / 2) * |z| * |Real.tanh (h + β * z)|
        ≤ (|β| / 2) * R * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hz_abs (by positivity))
            (Real.abs_tanh_lt_one _).le (abs_nonneg _) (by positivity)
      _ = (|β| / 2) * R := mul_one _
  have h2 : |Real.log (Real.cosh (h + β * z))| ≤ Real.log (Real.cosh (|h| + |β| * R)) := by
    have hcosh_ge1 : 1 ≤ Real.cosh (h + β * z) := Real.one_le_cosh _
    rw [abs_of_nonneg (Real.log_nonneg hcosh_ge1)]
    refine Real.log_le_log (Real.cosh_pos _) ?_
    have habs_arg : |h + β * z| ≤ |h| + |β| * R :=
      (abs_add_le _ _).trans (add_le_add le_rfl (by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz_abs (abs_nonneg _)))
    rw [Real.cosh_le_cosh]
    exact habs_arg.trans (le_abs_self _)
  rw [tapFSKTrunc_apply, tapFSK_apply]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Parisi variational principle for the truncated SK/TAP functional (`main.tex:355` fn. 2). -/
theorem parisiPrinciple_tapTrunc {n : ℕ} {β : ℝ} (hβ : β ≠ 0) (h : ℝ) {R : ℝ} (hR : 0 ≤ R)
    {γ : Fin n → ℝ} (hγ_pos : ∀ k : Fin n, 0 < γ k) (hγ_sum : ∑ k : Fin n, γ k = 1)
    {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin n → ProbabilityMeasure ℝ) :
    sSup ((fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
        tapPhiSK β (∫ x : Fin n → ℝ, tapVarphiSK β h (∑ k : Fin n, x k)
            ∂(ν : Measure (Fin n → ℝ))) +
          ∫ x : Fin n → ℝ, tapFSKTrunc β h R (∑ k : Fin n, x k) ∂(ν : Measure (Fin n → ℝ)) -
          (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal) ''
        entropicSet γ Θ μ) =
      sInf ((fun p : ℝ × (Fin n → ℝ) ↦
        parisiValue (tapPhiSK β) (fun x ↦ tapVarphiSK β h (∑ k : Fin n, x k))
          (fun x ↦ tapFSKTrunc β h R (∑ k : Fin n, x k)) γ Θ μ p.1 p.2) ''
        (Set.Icc (sInf (Set.range (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k))))
            (sSup (Set.range (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k)))) ×ˢ
          parisiSimplex n)) := by
  have hsum_cont : Continuous (fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k) :=
    continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply k
  refine parisiPrinciple_of_continuous (tapPhiSK β) ((continuous_tapVarphiSK β h).comp hsum_cont)
    ((continuous_tapFSKTrunc β h R).comp hsum_cont) (fun x ↦ abs_tapVarphiSK_le_one β h _)
    (fun x ↦ abs_tapFSKTrunc_le β h hR _) hγ_pos hγ_sum hΘ μ ?_ ?_ ?_
  · intro x _; exact (hasDerivAt_tapPhiSK β x).differentiableAt
  · intro x _; exact (hasDerivAt_deriv_tapPhiSK β x).differentiableAt
  · intro x _; exact deriv2_tapPhiSK_neg hβ x

private lemma parisiValue_tapSK_rhs_eq_tapTrunc {n : ℕ} (β h : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ)
    (hμ_supp : ∀ k : Fin n, (μ k : Measure ℝ) (Set.Icc (-r) r)ᶜ = 0) :
    ((fun p : ℝ × (Fin n → ℝ) ↦
        parisiValue (tapPhiSK β) (fun x ↦ tapVarphiSK β h (∑ k : Fin n, x k))
          (fun x ↦ tapFSK β h (∑ k : Fin n, x k)) γ Θ μ p.1 p.2) ''
        (Set.Icc (sInf (Set.range (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k))))
            (sSup (Set.range (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k)))) ×ˢ
          parisiSimplex n)) =
      ((fun p : ℝ × (Fin n → ℝ) ↦
        parisiValue (tapPhiSK β) (fun x ↦ tapVarphiSK β h (∑ k : Fin n, x k))
          (fun x ↦ tapFSKTrunc β h ((n : ℝ) * r) (∑ k : Fin n, x k)) γ Θ μ p.1 p.2) ''
        (Set.Icc (sInf (Set.range (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k))))
            (sSup (Set.range (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k)))) ×ˢ
          parisiSimplex n)) := by
  let R : ℝ := (n : ℝ) * r
  let box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-r) r
  have htrunc_eq : ∀ x ∈ box,
      tapFSKTrunc β h R (∑ k : Fin n, x k) = tapFSK β h (∑ k : Fin n, x k) := fun x hx ↦ by
    refine tapFSKTrunc_eq_of_abs_le ?_
    have hsum_abs : |∑ k : Fin n, x k| ≤ ∑ k : Fin n, |x k| := Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ k : Fin n, |x k| ≤ r := fun k ↦ abs_le.mpr (hx k (Set.mem_univ k))
    calc |∑ k : Fin n, x k|
        ≤ ∑ _k : Fin n, r := hsum_abs.trans (Finset.sum_le_sum fun k _ ↦ hterm k)
      _ = R := by simp [R]
  have haux_eq : ∀ (q : ℝ) (m : Fin n → ℝ) (d k : ℕ), n - k = d →
      ∀ x ∈ box,
        parisiAux (tapPhiSK β) (fun x ↦ tapVarphiSK β h (∑ j : Fin n, x j))
          (fun x ↦ tapFSK β h (∑ j : Fin n, x j)) μ q m k x =
        parisiAux (tapPhiSK β) (fun x ↦ tapVarphiSK β h (∑ j : Fin n, x j))
          (fun x ↦ tapFSKTrunc β h R (∑ j : Fin n, x j)) μ q m k x := by
    intro q m d
    induction d with
    | zero =>
      intro k hk x hx
      have hnk : n ≤ k := Nat.sub_eq_zero_iff_le.mp hk
      rw [parisiAux_of_le _ _ _ _ _ _ hnk x, parisiAux_of_le _ _ _ _ _ _ hnk x, htrunc_eq x hx]
    | succ d ih =>
      intro k hk x hx
      have hkn : k < n := by omega
      rw [parisiAux_lt _ _ _ _ _ _ hkn x, parisiAux_lt _ _ _ _ _ _ hkn x]
      refine congrArg (fun z ↦ (m ⟨k, hkn⟩)⁻¹ * Real.log z)
        (integral_congr_ae ?_)
      have hae_k : ∀ᵐ y ∂(μ ⟨k, hkn⟩ : Measure ℝ), y ∈ Set.Icc (-r) r := by
        rw [ae_iff]
        exact hμ_supp ⟨k, hkn⟩
      refine hae_k.mono fun y hy ↦ ?_
      have hupd : Function.update x ⟨k, hkn⟩ y ∈ box := fun j _ ↦ by
        by_cases hjk : j = ⟨k, hkn⟩
        · subst hjk; simpa using hy
        · simp only [Function.update_of_ne hjk]; exact hx j (Set.mem_univ j)
      exact congrArg (fun z ↦ Real.exp (m ⟨k, hkn⟩ * z))
        (ih (k + 1) (by omega) _ hupd)
  have h0_box : (0 : Fin n → ℝ) ∈ box := fun _ _ ↦ by
    change (0 : ℝ) ∈ Set.Icc (-r) r
    exact ⟨by linarith, hr⟩
  refine Set.image_congr fun p _ ↦ ?_
  simp only [parisiValue_apply]
  rw [haux_eq p.1 p.2 n 0 (Nat.sub_zero n) 0 h0_box]

/-- Exact SK/TAP Parisi variational principle (`main.tex:319-328, 355` fn. 2) whenever each
coordinate law `μ k` is compactly supported on `[-r, r]`. -/
theorem parisiPrinciple_tapSK_of_compactSupport {n : ℕ} {β : ℝ} (hβ : β ≠ 0) (h : ℝ)
    {r : ℝ} (hr : 0 ≤ r) {γ : Fin n → ℝ} (hγ_pos : ∀ k : Fin n, 0 < γ k)
    (hγ_sum : ∑ k : Fin n, γ k = 1) {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin n → ProbabilityMeasure ℝ)
    (hμ_supp : ∀ k : Fin n, (μ k : Measure ℝ) (Set.Icc (-r) r)ᶜ = 0) :
    sSup ((fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
        tapFunctionalSK β h ν -
          (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal) ''
        entropicSet γ Θ μ) =
      sInf ((fun p : ℝ × (Fin n → ℝ) ↦
        parisiValue (tapPhiSK β) (fun x ↦ tapVarphiSK β h (∑ k : Fin n, x k))
          (fun x ↦ tapFSK β h (∑ k : Fin n, x k)) γ Θ μ p.1 p.2) ''
        (Set.Icc (sInf (Set.range (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k))))
            (sSup (Set.range (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k)))) ×ˢ
          parisiSimplex n)) := by
  let R : ℝ := (n : ℝ) * r
  have hR : 0 ≤ R := mul_nonneg (Nat.cast_nonneg n) hr
  let box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-r) r
  have hμ_box : (prodMeasure μ : Measure (Fin n → ℝ)) boxᶜ = 0 := by
    have hcomp : boxᶜ = ⋃ k : Fin n, (fun x : Fin n → ℝ ↦ x k) ⁻¹' (Set.Icc (-r) r)ᶜ := by
      ext x
      simp only [box, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_imp_iff,
        Set.mem_iUnion, Set.mem_preimage]
      push Not
      rfl
    rw [hcomp, measure_iUnion_null_iff]
    intro k
    have hmap : ((prodMeasure μ : Measure (Fin n → ℝ)).map (fun x : Fin n → ℝ ↦ x k)) =
        (μ k : Measure ℝ) := by
      rw [prodMeasure_toMeasure]
      exact (measurePreserving_eval (fun j : Fin n ↦ (μ j : Measure ℝ)) k).map_eq
    have hk := hμ_supp k
    rwa [← hmap, Measure.map_apply (measurable_pi_apply k) measurableSet_Icc.compl] at hk
  have hae_box_of_mem : ∀ ν ∈ entropicSet γ Θ μ, ∀ᵐ x ∂(ν : Measure (Fin n → ℝ)), x ∈ box :=
    fun ν hν ↦ by
      have hne := klDiv_ne_top_of_mem_entropicSet hγ_sum hν
      have hac : (ν : Measure (Fin n → ℝ)) ≪ (prodMeasure μ : Measure (Fin n → ℝ)) :=
        (klDiv_ne_top_iff.mp hne).1
      rw [ae_iff]
      exact hac hμ_box
  have htrunc_eq : ∀ x ∈ box,
      tapFSKTrunc β h R (∑ k : Fin n, x k) = tapFSK β h (∑ k : Fin n, x k) := fun x hx ↦ by
    refine tapFSKTrunc_eq_of_abs_le ?_
    have hsum_abs : |∑ k : Fin n, x k| ≤ ∑ k : Fin n, |x k| := Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ k : Fin n, |x k| ≤ r := fun k ↦ abs_le.mpr (hx k (Set.mem_univ k))
    calc |∑ k : Fin n, x k|
        ≤ ∑ _k : Fin n, r := hsum_abs.trans (Finset.sum_le_sum fun k _ ↦ hterm k)
      _ = R := by simp [R]
  have hlhs_eq :
      ((fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
          tapFunctionalSK β h ν -
            (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal) ''
          entropicSet γ Θ μ) =
        ((fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
          tapPhiSK β (∫ x : Fin n → ℝ, tapVarphiSK β h (∑ k : Fin n, x k)
              ∂(ν : Measure (Fin n → ℝ))) +
            ∫ x : Fin n → ℝ, tapFSKTrunc β h R (∑ k : Fin n, x k) ∂(ν : Measure (Fin n → ℝ)) -
            (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal) ''
          entropicSet γ Θ μ) := by
    refine Set.image_congr fun ν hν ↦ ?_
    rw [tapFunctionalSK_def]
    have hae : ∀ᵐ x ∂(ν : Measure (Fin n → ℝ)),
        tapFSKTrunc β h R (∑ k : Fin n, x k) = tapFSK β h (∑ k : Fin n, x k) :=
      (hae_box_of_mem ν hν).mono htrunc_eq
    rw [integral_congr_ae hae]
  rw [hlhs_eq, parisiValue_tapSK_rhs_eq_tapTrunc β h hr γ Θ μ hμ_supp]
  exact parisiPrinciple_tapTrunc hβ h hR hγ_pos hγ_sum hΘ μ

/-- Limiting GREM-TAP free energy for the compactly truncated SK/TAP functional
(`main.tex:304-306, 355` fn. 2). -/
theorem gremFreeEnergy_tapTrunc_tendsto_parisi {n : ℕ} {β : ℝ} (hβ : β ≠ 0) (h : ℝ)
    {R : ℝ} (hR : 0 ≤ R) {γ : Fin n → ℝ} (hγ_pos : ∀ k : Fin n, 0 < γ k)
    (hγ_sum : ∑ k : Fin n, γ k = 1) {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin n → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : GremNode n → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ gremFreeEnergy γ Θ
        (fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
          tapPhiSK β (∫ x : Fin n → ℝ, tapVarphiSK β h (∑ k : Fin n, x k)
              ∂(ν : Measure (Fin n → ℝ))) +
            ∫ x : Fin n → ℝ, tapFSKTrunc β h R (∑ k : Fin n, x k) ∂(ν : Measure (Fin n → ℝ)))
        X N ω) atTop
      (𝓝 (sInf ((fun p : ℝ × (Fin n → ℝ) ↦
        parisiValue (tapPhiSK β) (fun x ↦ tapVarphiSK β h (∑ k : Fin n, x k))
          (fun x ↦ tapFSKTrunc β h R (∑ k : Fin n, x k)) γ Θ μ p.1 p.2) ''
        (Set.Icc (sInf (Set.range (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k))))
            (sSup (Set.range (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k)))) ×ˢ
          parisiSimplex n)) + Θ * Real.log 2)) := by
  have hsum_cont : Continuous (fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k) :=
    continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply k
  exact gremFreeEnergy_tendsto_parisiPrinciple (tapPhiSK β)
    ((continuous_tapVarphiSK β h).comp hsum_cont)
    ((continuous_tapFSKTrunc β h R).comp hsum_cont)
    (fun x ↦ abs_tapVarphiSK_le_one β h _) (fun x ↦ abs_tapFSKTrunc_le β h hR _)
    hγ_pos hγ_sum hΘ μ hX_ind hX_law
    (fun x _ ↦ (hasDerivAt_tapPhiSK β x).differentiableAt)
    (fun x _ ↦ (hasDerivAt_deriv_tapPhiSK β x).differentiableAt)
    (fun x _ ↦ deriv2_tapPhiSK_neg hβ x)

/-- Exact limiting GREM-TAP free energy `\eqref{GREM_TAP_free_energy}` (`main.tex:304-306`,
`319-333`, `355` fn. 2) for `tapFunctionalSK β h` whenever each coordinate law `μ k` is compactly
supported on `[-r, r]`. -/
theorem gremFreeEnergy_tapSK_tendsto_of_compactSupport {n : ℕ} {β : ℝ} (hβ : β ≠ 0) (h : ℝ)
    {r : ℝ} (hr : 0 ≤ r) {γ : Fin n → ℝ} (hγ_pos : ∀ k : Fin n, 0 < γ k)
    (hγ_sum : ∑ k : Fin n, γ k = 1) {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin n → ProbabilityMeasure ℝ)
    (hμ_supp : ∀ k : Fin n, (μ k : Measure ℝ) (Set.Icc (-r) r)ᶜ = 0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : GremNode n → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ gremFreeEnergy γ Θ (tapFunctionalSK β h) X N ω) atTop
      (𝓝 (sInf ((fun p : ℝ × (Fin n → ℝ) ↦
        parisiValue (tapPhiSK β) (fun x ↦ tapVarphiSK β h (∑ k : Fin n, x k))
          (fun x ↦ tapFSK β h (∑ k : Fin n, x k)) γ Θ μ p.1 p.2) ''
        (Set.Icc (sInf (Set.range (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k))))
            (sSup (Set.range (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k)))) ×ˢ
          parisiSimplex n)) + Θ * Real.log 2)) := by
  let R : ℝ := (n : ℝ) * r
  have hR : 0 ≤ R := mul_nonneg (Nat.cast_nonneg n) hr
  let Φ_trunc : ProbabilityMeasure (Fin n → ℝ) → ℝ := fun ν ↦
    tapPhiSK β (∫ x : Fin n → ℝ, tapVarphiSK β h (∑ k : Fin n, x k) ∂(ν : Measure (Fin n → ℝ))) +
      ∫ x : Fin n → ℝ, tapFSKTrunc β h R (∑ k : Fin n, x k) ∂(ν : Measure (Fin n → ℝ))
  have hnode_ae : ∀ node : GremNode n, ∀ᵐ ω ∂P, X node ω ∈ Set.Icc (-r) r := fun node ↦ by
    rw [ae_iff]
    have hpre : P (X node ⁻¹' (Set.Icc (-r) r)ᶜ) = (μ node.1 : Measure ℝ) (Set.Icc (-r) r)ᶜ := by
      rw [← (hX_law node).map_eq,
        Measure.map_apply_of_aemeasurable (hX_law node).aemeasurable
          measurableSet_Icc.compl]
    exact hpre.trans (hμ_supp node.1)
  have hall_ae : ∀ᵐ ω ∂P, ∀ node : GremNode n, X node ω ∈ Set.Icc (-r) r :=
    ae_all_iff.mpr hnode_ae
  have hlim := gremFreeEnergy_tapTrunc_tendsto_parisi hβ h hR hγ_pos hγ_sum hΘ μ hX_ind hX_law
  have hrhs_eq := parisiValue_tapSK_rhs_eq_tapTrunc β h hr γ Θ μ hμ_supp
  filter_upwards [hall_ae, hlim] with ω hω_box hω_lim
  have hev : (fun N : ℕ ↦ gremFreeEnergy γ Θ Φ_trunc X N ω) =ᶠ[atTop]
      fun N : ℕ ↦ gremFreeEnergy γ Θ (tapFunctionalSK β h) X N ω := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    dsimp only
    have hN0 : 0 < N := hN
    let _ : NeZero N := ⟨hN0.ne'⟩
    rw [gremFreeEnergy_pos γ Θ Φ_trunc X hN0 ω,
      gremFreeEnergy_pos γ Θ (tapFunctionalSK β h) X hN0 ω]
    congr 2
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hΦ_eq : tapFunctionalSK β h (gremEmpirical γ Θ X N α ω) =
        Φ_trunc (gremEmpirical γ Θ X N α ω) := by
      rw [tapFunctionalSK_gremEmpirical_eq]
      dsimp only [Φ_trunc]
      have hsum_cont : Continuous (fun x : Fin n → ℝ ↦ ∑ k : Fin n, x k) :=
        continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply k
      have hsm1 : StronglyMeasurable
          (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k)) :=
        ((continuous_tapVarphiSK β h).comp hsum_cont).stronglyMeasurable
      have h1 : (∫ x : Fin n → ℝ, tapVarphiSK β h (∑ k : Fin n, x k)
          ∂(gremEmpirical γ Θ X N α ω : Measure (Fin n → ℝ))) =
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            tapVarphiSK β h (∑ k : Fin n, X ⟨k, gremPrefix k α, i.1⟩ ω) := by
        rw [gremEmpirical_def, TauCeti.Probability.integral_empiricalMeasureOfFintype hsm1,
          Fintype.card_fin, smul_eq_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by simp [gremVec_apply]
      have hsm2 : StronglyMeasurable
          (fun x : Fin n → ℝ ↦ tapFSKTrunc β h R (∑ k : Fin n, x k)) :=
        ((continuous_tapFSKTrunc β h R).comp hsum_cont).stronglyMeasurable
      have h2 : (∫ x : Fin n → ℝ, tapFSKTrunc β h R (∑ k : Fin n, x k)
          ∂(gremEmpirical γ Θ X N α ω : Measure (Fin n → ℝ))) =
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            tapFSKTrunc β h R (∑ k : Fin n, X ⟨k, gremPrefix k α, i.1⟩ ω) := by
        rw [gremEmpirical_def, TauCeti.Probability.integral_empiricalMeasureOfFintype hsm2,
          Fintype.card_fin, smul_eq_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by simp [gremVec_apply]
      rw [h1, h2]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine (tapFSKTrunc_eq_of_abs_le ?_).symm
      have hsum_abs : |∑ k : Fin n, X ⟨k, gremPrefix k α, i.1⟩ ω| ≤
          ∑ k : Fin n, |X ⟨k, gremPrefix k α, i.1⟩ ω| := Finset.abs_sum_le_sum_abs _ _
      have hterm : ∀ k : Fin n, |X ⟨k, gremPrefix k α, i.1⟩ ω| ≤ r := fun k ↦
        abs_le.mpr (hω_box ⟨k, gremPrefix k α, i.1⟩)
      calc |∑ k : Fin n, X ⟨k, gremPrefix k α, i.1⟩ ω|
          ≤ ∑ _k : Fin n, r := hsum_abs.trans (Finset.sum_le_sum fun k _ ↦ hterm k)
        _ = R := by simp [R]
    exact congrArg (fun t ↦ Real.exp ((N : ℝ) * t)) hΦ_eq.symm
  rw [hrhs_eq]
  exact hω_lim.congr' hev

/-- Joint non-vacuity witness for `parisiPrinciple_tapSK_of_compactSupport` and
`gremFreeEnergy_tapSK_tendsto_of_compactSupport` on `n = 2`, `β = 1`, `h = 0`, `r = 1` with
symmetric Rademacher disorder on `GremNode 2 → ℝ`. -/
theorem exists_tapSK_compactSupport_witness :
    ∃ (n : ℕ) (β h r : ℝ) (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : GremNode n → Ω → ℝ),
      n = 2 ∧ β ≠ 0 ∧ 0 ≤ r ∧ (∀ k : Fin n, 0 < γ k) ∧ (∑ k : Fin n, γ k = 1) ∧ 0 < Θ ∧
        (∀ k : Fin n, (μ k : Measure ℝ) (Set.Icc (-r) r)ᶜ = 0) ∧
        iIndepFun X P ∧ (∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P) ∧
        ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ gremFreeEnergy γ Θ (tapFunctionalSK β h) X N ω) atTop
          (𝓝 (sInf ((fun p : ℝ × (Fin n → ℝ) ↦
            parisiValue (tapPhiSK β) (fun x ↦ tapVarphiSK β h (∑ k : Fin n, x k))
              (fun x ↦ tapFSK β h (∑ k : Fin n, x k)) γ Θ μ p.1 p.2) ''
            (Set.Icc (sInf (Set.range (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k))))
                (sSup (Set.range (fun x : Fin n → ℝ ↦ tapVarphiSK β h (∑ k : Fin n, x k)))) ×ˢ
              parisiSimplex n)) + Θ * Real.log 2)) := by
  let γ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hγ_pos : ∀ k : Fin 2, 0 < γ k := fun k ↦ by fin_cases k <;> norm_num [γ]
  have hγ_sum : ∑ k : Fin 2, γ k = 1 := by norm_num [γ, Fin.sum_univ_two]
  let μ₀ : ProbabilityMeasure ℝ := mixProbMeasure (1 / 2) (by norm_num) (by norm_num)
    (Measure.dirac (-1 : ℝ)).toProbabilityMeasure (Measure.dirac (1 : ℝ)).toProbabilityMeasure
  let μ : Fin 2 → ProbabilityMeasure ℝ := fun _ ↦ μ₀
  have hμ_supp : ∀ k : Fin 2, (μ k : Measure ℝ) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := fun _ ↦ by
    dsimp only [μ, μ₀]
    rw [mixProbMeasure_toMeasure]
    simp only [Measure.coe_toProbabilityMeasure, add_apply, smul_apply, ENNReal.smul_def,
      smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc.compl]
    norm_num
  let P : Measure (GremNode 2 → ℝ) := Measure.infinitePi fun _ : GremNode 2 ↦ (μ₀ : Measure ℝ)
  let X : GremNode 2 → (GremNode 2 → ℝ) → ℝ := fun node ω ↦ ω node
  have hX_ind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun (_ : GremNode 2) (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hX_law : ∀ node : GremNode 2, HasLaw (X node) (μ node.1 : Measure ℝ) P := fun node ↦
    ⟨(measurable_pi_apply node).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : GremNode 2 ↦ (μ₀ : Measure ℝ)) node⟩
  exact ⟨2, 1, 0, 1, γ, 1, μ, (GremNode 2 → ℝ), inferInstance, P, inferInstance, X,
    rfl, one_ne_zero, zero_le_one, hγ_pos, hγ_sum, one_pos, hμ_supp, hX_ind, hX_law,
    gremFreeEnergy_tapSK_tendsto_of_compactSupport one_ne_zero 0 zero_le_one hγ_pos hγ_sum
      one_pos μ hμ_supp hX_ind hX_law⟩

end TapSpecialization

end Papers.arxiv_2401_13507
