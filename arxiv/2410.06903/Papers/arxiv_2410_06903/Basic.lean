module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Jawecki, "On the restriction to
   unitarity for rational approximations to the exponential function", arXiv:2410.06903v1,
   https://arxiv.org/abs/2410.06903v1. Original paper copyright (c) 2024 Tobias Jawecki, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.FieldTheory.RatFunc.Degree

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Foundations of Rational Chebyshev and Unitary Best Approximation on the Imaginary Axis

Core definitions and algebraic properties of rational evaluation, linear scaling, imaginary/real
intervals, the bounded-degree rational class $\mathcal{R}_n$, pole-freeness, extended `ℝ≥0∞`
uniform approximation error, Chebyshev error $E_{n,\omega}^c$, para-conjugate $p^\dag$, and the
unitary class $\mathcal{U}_n$ with unitary error $E_{n,\omega}^u$ on `RatFunc ℂ`, formalized in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_06903.ratEval`, `Papers.arxiv_2410_06903.ratScale`: point evaluation and
  linear variable scaling $z \mapsto c z$ on `RatFunc ℂ`.
* `Papers.arxiv_2410_06903.imagUnitIcc`, `Papers.arxiv_2410_06903.imagScaledIcc`,
  `Papers.arxiv_2410_06903.realUnitIcc`, `Papers.arxiv_2410_06903.imagAxis`,
  `Papers.arxiv_2410_06903.expScaled`, `Papers.arxiv_2410_06903.imagUniformNorm`: domains on
  the imaginary and real axes, scaled exponential target, and uniform norm on $\mathrm{i}[-1, 1]$.
* `Papers.arxiv_2410_06903.ratApproxClass`, `Papers.arxiv_2410_06903.IsPoleFreeOn`,
  `Papers.arxiv_2410_06903.ratEnnormErrorOn`: bounded-degree rational class $\mathcal{R}_n$,
  pole-freeness predicate, and extended `ℝ≥0∞` uniform error with puncture equivalence
  `ratEnnormErrorOn_eq_punctured_iSup`.
* `Papers.arxiv_2410_06903.chebyshevError`, `Papers.arxiv_2410_06903.IsChebyshevApproximant`,
  `Papers.arxiv_2410_06903.realRatBestError`,
  `Papers.arxiv_2410_06903.chebyshevError_eq_scaled`,
  `Papers.arxiv_2410_06903.chebyshevError_mono`: Chebyshev uniform error $E_{n,\omega}^c$,
  real-interval transfer, and scaled-domain monotonicity.
* `Papers.arxiv_2410_06903.paraConj`, `Papers.arxiv_2410_06903.unitaryApproxClass`,
  `Papers.arxiv_2410_06903.mem_unitaryApproxClass_iff_exists_paraConj`,
  `Papers.arxiv_2410_06903.unitaryError`, `Papers.arxiv_2410_06903.IsUnitaryBestApproximant`:
  para-conjugate polynomial $p^\dag$, unitary rational class $\mathcal{U}_n$, coprime $p^\dag / p$
  representation, and unitary best approximation error $E_{n,\omega}^u$.

## Source correspondence

`unitarityrestriction.tex`:
* Section 1 (`\label{eq:defapprox}`, `\label{eq:uniformerror}`, `\label{eq:bestrat}`, lines 29–84):
  `ratEval`, `imagUnitIcc`, `expScaled`, `imagUniformNorm`, `ratApproxClass`, `chebyshevError`,
  `IsChebyshevApproximant`, `unitaryApproxClass`, `unitaryError`, `IsUnitaryBestApproximant`,
  `chebyshevError_le_unitaryError`.
* Section 2 (`\label{rmk:approxeixonscaleddomain}`, `\label{eq:EcasKeps}`, lines 114–120):
  `chebyshevError_eq_scaled`, `chebyshevError_mono`.
* Section 3 (`[JS23u, Proposition 2.1]`, lines 226–232): `paraConj`,
  `mem_unitaryApproxClass_iff_exists_paraConj`, `paraConj_div_mem_unitaryApproxClass`.
-/

public section

open scoped Polynomial ENNReal Topology

namespace Papers.arxiv_2410_06903

/-! ### Rational evaluation, linear scaling, domains, and uniform norm -/

/-- Point evaluation of a complex rational function `r : RatFunc ℂ` at `z : ℂ` via reduced
numerator and denominator polynomials. -/
noncomputable def ratEval (r : RatFunc ℂ) (z : ℂ) : ℂ :=
  RatFunc.eval (RingHom.id ℂ) z r

theorem ratEval_def (r : RatFunc ℂ) (z : ℂ) :
    ratEval r z = RatFunc.eval (RingHom.id ℂ) z r := by rfl

theorem ratEval_eq_eval_div (r : RatFunc ℂ) (z : ℂ) :
    ratEval r z = r.num.eval z / r.denom.eval z := by simp [ratEval, RatFunc.eval]

@[simp, grind =] theorem ratEval_zero (z : ℂ) : ratEval 0 z = 0 := by simp [ratEval]
@[simp, grind =] theorem ratEval_one (z : ℂ) : ratEval 1 z = 1 := by simp [ratEval]
@[simp, grind =] theorem ratEval_C (c z : ℂ) : ratEval (RatFunc.C c) z = c := by simp [ratEval]
@[simp, grind =] theorem ratEval_X (z : ℂ) : ratEval RatFunc.X z = z := by simp [ratEval]
@[simp, grind =] theorem ratEval_algebraMap (p : ℂ[X]) (z : ℂ) :
    ratEval (algebraMap ℂ[X] (RatFunc ℂ) p) z = p.eval z := by simp [ratEval]

private lemma denom_neg_eq (r : RatFunc ℂ) : (-r).denom = r.denom := by
  have hdvd1 : (-r).denom ∣ r.denom := by
    rw [RatFunc.denom_dvd r.denom_ne_zero]
    exact ⟨-r.num, by rw [map_neg, neg_div, RatFunc.num_div_denom]⟩
  have hdvd2 : r.denom ∣ (-r).denom := by
    rw [RatFunc.denom_dvd (-r).denom_ne_zero]
    exact ⟨-(-r).num, by rw [map_neg, neg_div, RatFunc.num_div_denom, neg_neg]⟩
  exact Polynomial.eq_of_monic_of_associated (-r).monic_denom r.monic_denom
    (associated_of_dvd_dvd hdvd1 hdvd2)

private lemma num_neg_eq (r : RatFunc ℂ) : (-r).num = -r.num := by
  have hmul := RatFunc.num_denom_neg r
  rw [denom_neg_eq] at hmul
  exact mul_right_cancel₀ r.denom_ne_zero hmul

@[simp, grind =]
theorem ratEval_neg (r : RatFunc ℂ) (z : ℂ) : ratEval (-r) z = -ratEval r z := by
  rw [ratEval_eq_eval_div, ratEval_eq_eval_div, num_neg_eq, denom_neg_eq,
    Polynomial.eval_neg, neg_div]

theorem ratEval_add {r₁ r₂ : RatFunc ℂ} {z : ℂ}
    (h₁ : r₁.denom.eval z ≠ 0) (h₂ : r₂.denom.eval z ≠ 0) :
    ratEval (r₁ + r₂) z = ratEval r₁ z + ratEval r₂ z := by
  apply RatFunc.eval_add <;> simpa

theorem ratEval_sub {r₁ r₂ : RatFunc ℂ} {z : ℂ}
    (h₁ : r₁.denom.eval z ≠ 0) (h₂ : r₂.denom.eval z ≠ 0) :
    ratEval (r₁ - r₂) z = ratEval r₁ z - ratEval r₂ z := by
  rw [sub_eq_add_neg, ratEval_add h₁ (by rwa [denom_neg_eq]), ratEval_neg, sub_eq_add_neg]

theorem ratEval_mul {r₁ r₂ : RatFunc ℂ} {z : ℂ}
    (h₁ : r₁.denom.eval z ≠ 0) (h₂ : r₂.denom.eval z ≠ 0) :
    ratEval (r₁ * r₂) z = ratEval r₁ z * ratEval r₂ z := by
  apply RatFunc.eval_mul <;> simpa

@[simp, grind =]
theorem ratEval_C_mul (c : ℂ) (r : RatFunc ℂ) (z : ℂ) :
    ratEval (RatFunc.C c * r) z = c * ratEval r z := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hz : r.denom.eval z = 0
    · have hden : (RatFunc.C c * r).denom = r.denom := by
        have hdvd1 : (RatFunc.C c * r).denom ∣ r.denom := by
          simpa using RatFunc.denom_mul_dvd (RatFunc.C c) r
        have hdvd2 : r.denom ∣ (RatFunc.C c * r).denom := by
          have h := RatFunc.denom_mul_dvd (RatFunc.C c⁻¹) (RatFunc.C c * r)
          have hcancel : RatFunc.C c⁻¹ * (RatFunc.C c * r) = r := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
          rwa [hcancel, RatFunc.denom_C, one_mul] at h
        exact Polynomial.eq_of_monic_of_associated (RatFunc.C c * r).monic_denom r.monic_denom
          (associated_of_dvd_dvd hdvd1 hdvd2)
      rw [ratEval_eq_eval_div, ratEval_eq_eval_div, hden, hz, div_zero, div_zero, mul_zero]
    · rw [ratEval_mul (by simp) hz, ratEval_C]

@[simp, grind =]
theorem ratEval_smul (c : ℂ) (r : RatFunc ℂ) (z : ℂ) :
    ratEval (c • r) z = c * ratEval r z := by
  rw [RatFunc.smul_eq_C_mul, ratEval_C_mul]

/-- Evaluating an unreduced fraction `p / q` at a point `z` where `q.eval z ≠ 0` agrees with
`p.eval z / q.eval z`. -/
theorem ratEval_div_algebraMap_of_eval_ne_zero {p q : ℂ[X]} {z : ℂ} (hq : q.eval z ≠ 0) :
    ratEval (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) z =
      p.eval z / q.eval z := by
  have hq0 : q ≠ 0 := fun h ↦ hq (by simp [h])
  set r := algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q
  have hr_ne : r.denom.eval z ≠ 0 := fun h0 ↦
    hq (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h0)
  have hrel : r.num * q = p * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq0).mpr rfl
  have heval := congrArg (Polynomial.eval z) hrel
  simp only [Polynomial.eval_mul] at heval
  rw [ratEval_eq_eval_div, div_eq_div_iff hr_ne hq]
  exact heval

/-- Linear variable scaling `(ratScale c r)(z) = r(c z)` on `RatFunc ℂ`, defined via polynomial
composition of reduced numerator and denominator with `c * X`. -/
noncomputable def ratScale (c : ℂ) (r : RatFunc ℂ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (r.num.comp (Polynomial.C c * Polynomial.X)) /
    algebraMap ℂ[X] (RatFunc ℂ) (r.denom.comp (Polynomial.C c * Polynomial.X))

theorem ratScale_def (c : ℂ) (r : RatFunc ℂ) :
    ratScale c r =
      algebraMap ℂ[X] (RatFunc ℂ) (r.num.comp (Polynomial.C c * Polynomial.X)) /
        algebraMap ℂ[X] (RatFunc ℂ) (r.denom.comp (Polynomial.C c * Polynomial.X)) := by rfl

private lemma mul_X_comp_mul_X (a b : ℂ) :
    (Polynomial.C a * Polynomial.X).comp (Polynomial.C b * Polynomial.X) =
      Polynomial.C (a * b) * Polynomial.X := by
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul]

private lemma comp_C_mul_X_inv {c : ℂ} (hc : c ≠ 0) (p : ℂ[X]) :
    (p.comp (Polynomial.C c * Polynomial.X)).comp (Polynomial.C c⁻¹ * Polynomial.X) = p := by
  rw [Polynomial.comp_assoc, mul_X_comp_mul_X, mul_inv_cancel₀ hc, map_one, one_mul,
    Polynomial.comp_X]

private lemma isCoprime_comp_C_mul_X {c : ℂ} {p q : ℂ[X]} (h : IsCoprime p q) :
    IsCoprime (p.comp (Polynomial.C c * Polynomial.X))
      (q.comp (Polynomial.C c * Polynomial.X)) := by
  rcases h with ⟨a, b, hab⟩
  refine ⟨a.comp (Polynomial.C c * Polynomial.X), b.comp (Polynomial.C c * Polynomial.X), ?_⟩
  have := congrArg (fun f : ℂ[X] ↦ f.comp (Polynomial.C c * Polynomial.X)) hab
  simpa [Polynomial.add_comp, Polynomial.mul_comp] using this

private lemma comp_C_mul_X_ne_zero {c : ℂ} (hc : c ≠ 0) {p : ℂ[X]} (hp : p ≠ 0) :
    p.comp (Polynomial.C c * Polynomial.X) ≠ 0 := fun h0 ↦ by
  have := congrArg (fun f : ℂ[X] ↦ f.comp (Polynomial.C c⁻¹ * Polynomial.X)) h0
  rw [comp_C_mul_X_inv hc p, Polynomial.zero_comp] at this; exact hp this

private lemma num_denom_ratScale_associated {c : ℂ} (hc : c ≠ 0) (r : RatFunc ℂ) :
    Associated (ratScale c r).denom (r.denom.comp (Polynomial.C c * Polynomial.X)) ∧
      (ratScale c r).num.natDegree = r.num.natDegree ∧
      (ratScale c r).denom.natDegree = r.denom.natDegree := by
  set P := r.num.comp (Polynomial.C c * Polynomial.X)
  set Q := r.denom.comp (Polynomial.C c * Polynomial.X)
  have hQ0 : Q ≠ 0 := comp_C_mul_X_ne_zero hc r.denom_ne_zero
  have hcop : IsCoprime P Q := isCoprime_comp_C_mul_X (RatFunc.isCoprime_num_denom r)
  have hrel : (ratScale c r).num * Q = P * (ratScale c r).denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hQ0).mpr rfl
  have hdvd1 : (ratScale c r).denom ∣ Q := RatFunc.denom_div_dvd P Q
  have hdvd2 : Q ∣ (ratScale c r).denom := by
    refine hcop.symm.dvd_of_dvd_mul_left ⟨(ratScale c r).num, ?_⟩
    rw [mul_comm Q, hrel, mul_comm P]
  have hdeg_lin : (Polynomial.C c * Polynomial.X).natDegree = 1 := by compute_degree!
  have hQdeg : Q.natDegree = r.denom.natDegree := by
    rw [Polynomial.natDegree_comp, hdeg_lin, mul_one]
  have hPdeg : P.natDegree = r.num.natDegree := by
    rw [Polynomial.natDegree_comp, hdeg_lin, mul_one]
  have hden_deg : (ratScale c r).denom.natDegree = r.denom.natDegree := by
    have hle1 := Polynomial.natDegree_le_of_dvd hdvd1 hQ0
    have hle2 := Polynomial.natDegree_le_of_dvd hdvd2 (ratScale c r).denom_ne_zero
    omega
  have hnum_deg : (ratScale c r).num.natDegree = r.num.natDegree := by
    by_cases hr : r = 0
    · subst hr; simp [ratScale]
    · have hP0 : P ≠ 0 := comp_C_mul_X_ne_zero hc (RatFunc.num_ne_zero hr)
      have hrs0 : (ratScale c r).num ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hrel; exact mul_ne_zero hP0 (ratScale c r).denom_ne_zero hrel.symm
      have hmul_deg := congrArg Polynomial.natDegree hrel
      rw [Polynomial.natDegree_mul hrs0 hQ0,
        Polynomial.natDegree_mul hP0 (ratScale c r).denom_ne_zero,
        hQdeg, hPdeg, hden_deg] at hmul_deg
      omega
  exact ⟨associated_of_dvd_dvd hdvd1 hdvd2, hnum_deg, hden_deg⟩

theorem denom_ratScale_eval_eq_zero_iff {c : ℂ} (hc : c ≠ 0) (r : RatFunc ℂ) (z : ℂ) :
    (ratScale c r).denom.eval z = 0 ↔ r.denom.eval (c * z) = 0 := by
  obtain ⟨⟨u, hu⟩, -, -⟩ := num_denom_ratScale_associated hc r
  have hu0 : (u : ℂ[X]).eval z ≠ 0 := by
    have hdeg : (u : ℂ[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.eval_C]
    intro hc0; apply u.ne_zero; rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc0, map_zero]
  have hev := congrArg (Polynomial.eval z) hu
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X] at hev
  rw [← hev, mul_eq_zero]
  exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right hu0⟩

@[simp, grind =] theorem ratScale_one (r : RatFunc ℂ) : ratScale 1 r = r := by simp [ratScale]

theorem ratScale_div_algebraMap {c : ℂ} (hc : c ≠ 0) (p q : ℂ[X]) :
    ratScale c (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) =
      algebraMap ℂ[X] (RatFunc ℂ) (p.comp (Polynomial.C c * Polynomial.X)) /
        algebraMap ℂ[X] (RatFunc ℂ) (q.comp (Polynomial.C c * Polynomial.X)) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [ratScale]
  set r := algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q
  have hrel : r.num * q = p * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  have hcomp := congrArg (fun f : ℂ[X] ↦ f.comp (Polynomial.C c * Polynomial.X)) hrel
  simp only [Polynomial.mul_comp] at hcomp
  have hQ0 := comp_C_mul_X_ne_zero hc r.denom_ne_zero
  have hq0 := comp_C_mul_X_ne_zero hc hq
  rw [ratScale_def, div_eq_div_iff (RatFunc.algebraMap_ne_zero hQ0)
    (RatFunc.algebraMap_ne_zero hq0), ← map_mul, ← map_mul, hcomp]

theorem ratScale_ratScale {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (_hc₂ : c₂ ≠ 0) (r : RatFunc ℂ) :
    ratScale c₁ (ratScale c₂ r) = ratScale (c₂ * c₁) r := by
  rw [ratScale_def c₂ r, ratScale_div_algebraMap hc₁, ratScale_def,
    Polynomial.comp_assoc, Polynomial.comp_assoc, mul_X_comp_mul_X]

@[simp, grind =]
theorem ratEval_ratScale {c : ℂ} (hc : c ≠ 0) (r : RatFunc ℂ) (z : ℂ) :
    ratEval (ratScale c r) z = ratEval r (c * z) := by
  by_cases hz : r.denom.eval (c * z) = 0
  · have hz' := (denom_ratScale_eval_eq_zero_iff hc r z).mpr hz
    rw [ratEval_eq_eval_div, ratEval_eq_eval_div, hz, hz', div_zero, div_zero]
  · rw [ratScale_def, ratEval_div_algebraMap_of_eval_ne_zero (by simpa using hz)]
    simp [ratEval_eq_eval_div]

theorem natDegree_num_ratScale_le (c : ℂ) (r : RatFunc ℂ) :
    (ratScale c r).num.natDegree ≤ r.num.natDegree := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [ratScale, map_zero, zero_mul, Polynomial.comp_zero, RatFunc.algebraMap_C,
      ← map_div₀, RatFunc.num_C, Polynomial.natDegree_C]; exact Nat.zero_le _
  · exact (num_denom_ratScale_associated hc r).2.1.le

theorem natDegree_denom_ratScale_le (c : ℂ) (r : RatFunc ℂ) :
    (ratScale c r).denom.natDegree ≤ r.denom.natDegree := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [ratScale, map_zero, zero_mul, Polynomial.comp_zero, RatFunc.algebraMap_C,
      ← map_div₀, RatFunc.denom_C, Polynomial.natDegree_one]; exact Nat.zero_le _
  · exact (num_denom_ratScale_associated hc r).2.2.le

/-- The compact unit segment $\mathrm{i}[-1, 1] \subset \mathbb{C}$ on the imaginary axis. -/
def imagUnitIcc : Set ℂ :=
  (fun x : ℝ ↦ Complex.I * (x : ℂ)) '' Set.Icc (-1 : ℝ) 1

theorem imagUnitIcc_def :
    imagUnitIcc = (fun x : ℝ ↦ Complex.I * (x : ℂ)) '' Set.Icc (-1 : ℝ) 1 := by rfl

@[simp, grind =]
theorem mem_imagUnitIcc_iff {z : ℂ} :
    z ∈ imagUnitIcc ↔ ∃ x ∈ Set.Icc (-1 : ℝ) 1, Complex.I * (x : ℂ) = z := Iff.rfl

/-- The scaled imaginary segment $\mathrm{i}[-\omega, \omega] \subset \mathbb{C}$. -/
def imagScaledIcc (ω : ℝ) : Set ℂ :=
  (fun x : ℝ ↦ Complex.I * (x : ℂ)) '' Set.Icc (-ω) ω

theorem imagScaledIcc_def (ω : ℝ) :
    imagScaledIcc ω = (fun x : ℝ ↦ Complex.I * (x : ℂ)) '' Set.Icc (-ω) ω := by rfl

@[simp, grind =]
theorem mem_imagScaledIcc_iff {ω : ℝ} {z : ℂ} :
    z ∈ imagScaledIcc ω ↔ ∃ x ∈ Set.Icc (-ω) ω, Complex.I * (x : ℂ) = z := Iff.rfl

@[simp] theorem imagScaledIcc_one : imagScaledIcc 1 = imagUnitIcc := by rfl

theorem imagScaledIcc_mono {ω₁ ω₂ : ℝ} (h : ω₁ ≤ ω₂) :
    imagScaledIcc ω₁ ⊆ imagScaledIcc ω₂ :=
  Set.image_mono (Set.Icc_subset_Icc (neg_le_neg h) h)

/-- The compact real unit segment $[-1, 1] \subset \mathbb{C}$. -/
def realUnitIcc : Set ℂ :=
  (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-1 : ℝ) 1

theorem realUnitIcc_def :
    realUnitIcc = (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-1 : ℝ) 1 := by rfl

@[simp, grind =]
theorem mem_realUnitIcc_iff {z : ℂ} :
    z ∈ realUnitIcc ↔ ∃ x ∈ Set.Icc (-1 : ℝ) 1, (x : ℂ) = z := Iff.rfl

/-- The full imaginary axis $\mathrm{i}\mathbb{R} \subset \mathbb{C}$. -/
def imagAxis : Set ℂ :=
  Set.range (fun x : ℝ ↦ Complex.I * (x : ℂ))

theorem imagAxis_def : imagAxis = Set.range (fun x : ℝ ↦ Complex.I * (x : ℂ)) := by rfl

@[simp, grind =]
theorem mem_imagAxis_iff {z : ℂ} :
    z ∈ imagAxis ↔ ∃ x : ℝ, Complex.I * (x : ℂ) = z := Iff.rfl

theorem imagUnitIcc_subset_imagAxis : imagUnitIcc ⊆ imagAxis := by
  rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩

/-- The scaled complex exponential target $z \mapsto \mathrm{e}^{\omega z}$. -/
noncomputable def expScaled (ω : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((ω : ℂ) * z)

theorem expScaled_def (ω : ℝ) (z : ℂ) :
    expScaled ω z = Complex.exp ((ω : ℂ) * z) := by rfl

@[grind =]
theorem expScaled_apply (ω : ℝ) (z : ℂ) :
    expScaled ω z = Complex.exp ((ω : ℂ) * z) := by rfl

@[simp] theorem expScaled_zero (z : ℂ) : expScaled 0 z = 1 := by simp [expScaled]

theorem expScaled_imag (ω x : ℝ) :
    expScaled ω (Complex.I * (x : ℂ)) = Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := by
  rw [expScaled_apply]; ring_nf

@[simp]
theorem norm_expScaled_imag (ω x : ℝ) :
    ‖expScaled ω (Complex.I * (x : ℂ))‖ = 1 := by
  have h : (ω : ℂ) * (Complex.I * (x : ℂ)) = ((ω * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [expScaled_apply, h, Complex.norm_exp_ofReal_mul_I]

/-- The uniform norm $\|g\| = \sup_{x \in [-1, 1]} |g(\mathrm{i} x)|$ on $\mathrm{i}[-1, 1]$. -/
noncomputable def imagUniformNorm (g : ℂ → ℂ) : ℝ :=
  sSup ((fun x : ℝ ↦ ‖g (Complex.I * (x : ℂ))‖) '' Set.Icc (-1 : ℝ) 1)

theorem imagUniformNorm_def (g : ℂ → ℂ) :
    imagUniformNorm g =
      sSup ((fun x : ℝ ↦ ‖g (Complex.I * (x : ℂ))‖) '' Set.Icc (-1 : ℝ) 1) := by rfl

theorem imagUniformNorm_nonneg (g : ℂ → ℂ) : 0 ≤ imagUniformNorm g :=
  Real.sSup_nonneg' ⟨‖g (Complex.I * (0 : ℝ))‖, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩,
    norm_nonneg _⟩

theorem norm_le_imagUniformNorm {g : ℂ → ℂ}
    (hg : ContinuousOn (fun x : ℝ ↦ g (Complex.I * (x : ℂ))) (Set.Icc (-1 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖g (Complex.I * (x : ℂ))‖ ≤ imagUniformNorm g :=
  le_csSup (isCompact_Icc.bddAbove_image hg.norm) ⟨x, hx, rfl⟩

theorem exists_mem_Icc_norm_eq_imagUniformNorm {g : ℂ → ℂ}
    (hg : ContinuousOn (fun x : ℝ ↦ g (Complex.I * (x : ℂ))) (Set.Icc (-1 : ℝ) 1)) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, ‖g (Complex.I * (x : ℂ))‖ = imagUniformNorm g := by
  obtain ⟨x, hx, hxeq⟩ :=
    isCompact_Icc.exists_sSup_image_eq (Set.nonempty_Icc.mpr (by norm_num)) hg.norm
  exact ⟨x, hx, hxeq.symm⟩

theorem imagUniformNorm_le_iff {g : ℂ → ℂ}
    (hg : ContinuousOn (fun x : ℝ ↦ g (Complex.I * (x : ℂ))) (Set.Icc (-1 : ℝ) 1)) {M : ℝ} :
    imagUniformNorm g ≤ M ↔ ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖g (Complex.I * (x : ℂ))‖ ≤ M := by
  constructor
  · exact fun hM x hx ↦ (norm_le_imagUniformNorm hg hx).trans hM
  · intro h; obtain ⟨x, hx, hxeq⟩ := exists_mem_Icc_norm_eq_imagUniformNorm hg; exact hxeq ▸ h x hx

/-! ### Bounded-degree rational class $\mathcal{R}_n$, pole-freeness, and extended error -/

/-- The class $\mathcal{R}_n$ of complex rational functions representable as $p / q$ with
$\deg p \le n$, $\deg q \le n$, and $q \neq 0$. -/
def ratApproxClass (n : ℕ) : Set (RatFunc ℂ) :=
  { r : RatFunc ℂ | ∃ p q : ℂ[X], p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
      r = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q }

theorem ratApproxClass_def (n : ℕ) :
    ratApproxClass n =
      { r : RatFunc ℂ | ∃ p q : ℂ[X], p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ q ≠ 0 ∧
          r = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q } := by rfl

@[grind =]
theorem mem_ratApproxClass_iff {n : ℕ} {r : RatFunc ℂ} :
    r ∈ ratApproxClass n ↔ r.num.natDegree ≤ n ∧ r.denom.natDegree ≤ n := by
  constructor
  · rintro ⟨p, q, hp, hq, hq0, rfl⟩
    refine ⟨?_, (Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd p q) hq0).trans hq⟩
    by_cases hp0 : p = 0
    · simp [hp0]
    · exact (Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd p hq0) hp0).trans hp
  · rintro ⟨hnum, hden⟩
    exact ⟨r.num, r.denom, hnum, hden, r.denom_ne_zero, (RatFunc.num_div_denom r).symm⟩

@[simp] theorem zero_mem_ratApproxClass (n : ℕ) : (0 : RatFunc ℂ) ∈ ratApproxClass n := by
  rw [mem_ratApproxClass_iff]; simp
@[simp] theorem one_mem_ratApproxClass (n : ℕ) : (1 : RatFunc ℂ) ∈ ratApproxClass n := by
  rw [mem_ratApproxClass_iff]; simp
@[simp] theorem C_mem_ratApproxClass (n : ℕ) (c : ℂ) :
    RatFunc.C c ∈ ratApproxClass n := by
  rw [mem_ratApproxClass_iff]; simp

theorem ratApproxClass_mono {m n : ℕ} (hmn : m ≤ n) :
    ratApproxClass m ⊆ ratApproxClass n := fun _ hr ↦
  let ⟨h1, h2⟩ := mem_ratApproxClass_iff.mp hr
  mem_ratApproxClass_iff.mpr ⟨h1.trans hmn, h2.trans hmn⟩

theorem neg_mem_ratApproxClass {n : ℕ} {r : RatFunc ℂ} (hr : r ∈ ratApproxClass n) :
    -r ∈ ratApproxClass n := by
  rw [mem_ratApproxClass_iff] at hr ⊢
  rw [num_neg_eq, denom_neg_eq, Polynomial.natDegree_neg]; exact hr

theorem C_mul_mem_ratApproxClass {n : ℕ} (c : ℂ) {r : RatFunc ℂ} (hr : r ∈ ratApproxClass n) :
    RatFunc.C c * r ∈ ratApproxClass n := by
  rw [mem_ratApproxClass_iff] at hr
  refine ⟨Polynomial.C c * r.num, r.denom, (Polynomial.natDegree_C_mul_le c r.num).trans hr.1,
    hr.2, r.denom_ne_zero, ?_⟩
  rw [map_mul, RatFunc.algebraMap_C, mul_div_assoc, RatFunc.num_div_denom]

theorem smul_mem_ratApproxClass {n : ℕ} (c : ℂ) {r : RatFunc ℂ} (hr : r ∈ ratApproxClass n) :
    c • r ∈ ratApproxClass n := by
  rw [RatFunc.smul_eq_C_mul]; exact C_mul_mem_ratApproxClass c hr

theorem ratScale_mem_ratApproxClass {n : ℕ} (c : ℂ) {r : RatFunc ℂ} (hr : r ∈ ratApproxClass n) :
    ratScale c r ∈ ratApproxClass n := by
  rw [mem_ratApproxClass_iff] at hr ⊢
  exact ⟨(natDegree_num_ratScale_le c r).trans hr.1, (natDegree_denom_ratScale_le c r).trans hr.2⟩

theorem ratScale_mem_ratApproxClass_iff {n : ℕ} {c : ℂ} (hc : c ≠ 0) {r : RatFunc ℂ} :
    ratScale c r ∈ ratApproxClass n ↔ r ∈ ratApproxClass n := by
  refine ⟨fun h ↦ ?_, ratScale_mem_ratApproxClass c⟩
  have hinv := ratScale_mem_ratApproxClass c⁻¹ h
  rwa [ratScale_ratScale (inv_ne_zero hc) hc, mul_inv_cancel₀ hc, ratScale_one] at hinv

theorem add_mem_ratApproxClass {m n : ℕ} {r₁ r₂ : RatFunc ℂ}
    (hr₁ : r₁ ∈ ratApproxClass m) (hr₂ : r₂ ∈ ratApproxClass n) :
    r₁ + r₂ ∈ ratApproxClass (m + n) := by
  rw [mem_ratApproxClass_iff] at hr₁ hr₂
  refine ⟨r₁.num * r₂.denom + r₁.denom * r₂.num, r₁.denom * r₂.denom, ?_, ?_,
    mul_ne_zero r₁.denom_ne_zero r₂.denom_ne_zero, ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hr₁.1 hr₂.2)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
  · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hr₁.2 hr₂.2)
  · rw [map_add, map_mul, map_mul, map_mul, ← div_add_div _ _
      (RatFunc.algebraMap_ne_zero r₁.denom_ne_zero)
      (RatFunc.algebraMap_ne_zero r₂.denom_ne_zero),
      RatFunc.num_div_denom, RatFunc.num_div_denom]

theorem sub_mem_ratApproxClass {m n : ℕ} {r₁ r₂ : RatFunc ℂ}
    (hr₁ : r₁ ∈ ratApproxClass m) (hr₂ : r₂ ∈ ratApproxClass n) :
    r₁ - r₂ ∈ ratApproxClass (m + n) := by
  rw [sub_eq_add_neg]; exact add_mem_ratApproxClass hr₁ (neg_mem_ratApproxClass hr₂)

/-- Predicate stating that the reduced denominator of `r : RatFunc ℂ` has no zeros on `K`. -/
def IsPoleFreeOn (r : RatFunc ℂ) (K : Set ℂ) : Prop :=
  ∀ z ∈ K, r.denom.eval z ≠ 0

theorem isPoleFreeOn_def (r : RatFunc ℂ) (K : Set ℂ) :
    IsPoleFreeOn r K = (∀ z ∈ K, r.denom.eval z ≠ 0) := by rfl

@[grind =]
theorem isPoleFreeOn_iff {r : RatFunc ℂ} {K : Set ℂ} :
    IsPoleFreeOn r K ↔ ∀ z ∈ K, r.denom.eval z ≠ 0 := Iff.rfl

theorem IsPoleFreeOn.mono {r : RatFunc ℂ} {K₁ K₂ : Set ℂ}
    (h : IsPoleFreeOn r K₂) (hsub : K₁ ⊆ K₂) : IsPoleFreeOn r K₁ :=
  fun z hz ↦ h z (hsub hz)

@[simp] theorem isPoleFreeOn_zero (K : Set ℂ) : IsPoleFreeOn 0 K := by simp [IsPoleFreeOn]
@[simp] theorem isPoleFreeOn_one (K : Set ℂ) : IsPoleFreeOn 1 K := by simp [IsPoleFreeOn]
@[simp] theorem isPoleFreeOn_C (c : ℂ) (K : Set ℂ) :
    IsPoleFreeOn (RatFunc.C c) K := by simp [IsPoleFreeOn]
@[simp] theorem isPoleFreeOn_algebraMap (p : ℂ[X]) (K : Set ℂ) :
    IsPoleFreeOn (algebraMap ℂ[X] (RatFunc ℂ) p) K := by simp [IsPoleFreeOn]

theorem IsPoleFreeOn.continuousOn_ratEval {r : RatFunc ℂ} {K : Set ℂ} (h : IsPoleFreeOn r K) :
    ContinuousOn (ratEval r) K := by
  have heq : Set.EqOn (ratEval r) (fun z ↦ r.num.eval z / r.denom.eval z) K :=
    fun z _ ↦ ratEval_eq_eval_div r z
  exact (r.num.continuous.continuousOn.div r.denom.continuous.continuousOn h).congr heq

/-- Extended `ℝ≥0∞`-valued uniform approximation error of `r : RatFunc ℂ` to `f : ℂ → ℂ` on `K`,
equal to `⊤` if `r` has a pole on `K` and to $\sup_{z \in K} |r(z) - f(z)|$ otherwise. -/
noncomputable def ratEnnormErrorOn (K : Set ℂ) (f : ℂ → ℂ) (r : RatFunc ℂ) : ℝ≥0∞ := by
  classical
  exact if IsPoleFreeOn r K then ⨆ z ∈ K, ENNReal.ofReal ‖ratEval r z - f z‖ else ⊤

theorem ratEnnormErrorOn_def (K : Set ℂ) (f : ℂ → ℂ) (r : RatFunc ℂ)
    [Decidable (IsPoleFreeOn r K)] :
    ratEnnormErrorOn K f r =
      if IsPoleFreeOn r K then ⨆ z ∈ K, ENNReal.ofReal ‖ratEval r z - f z‖ else ⊤ := by
  unfold ratEnnormErrorOn
  split_ifs <;> rfl

theorem ratEnnormErrorOn_of_isPoleFreeOn {K : Set ℂ} {f : ℂ → ℂ} {r : RatFunc ℂ}
    (h : IsPoleFreeOn r K) :
    ratEnnormErrorOn K f r = ⨆ z ∈ K, ENNReal.ofReal ‖ratEval r z - f z‖ := by
  unfold ratEnnormErrorOn; rw [ite_eq_left h]

theorem ratEnnormErrorOn_of_not_isPoleFreeOn {K : Set ℂ} {f : ℂ → ℂ} {r : RatFunc ℂ}
    (h : ¬ IsPoleFreeOn r K) :
    ratEnnormErrorOn K f r = ⊤ := by
  unfold ratEnnormErrorOn; rw [ite_eq_right h]

theorem ratEnnormErrorOn_eq_ofReal_imagUniformNorm {f : ℂ → ℂ} (hf : ContinuousOn f imagUnitIcc)
    {r : RatFunc ℂ} (hr : IsPoleFreeOn r imagUnitIcc) :
    ratEnnormErrorOn imagUnitIcc f r =
      ENNReal.ofReal (imagUniformNorm (fun z ↦ ratEval r z - f z)) := by
  rw [ratEnnormErrorOn_of_isPoleFreeOn hr]
  set g : ℂ → ℂ := fun z ↦ ratEval r z - f z
  have hcont_x : ContinuousOn (fun x : ℝ ↦ g (Complex.I * (x : ℂ))) (Set.Icc (-1 : ℝ) 1) :=
    (hr.continuousOn_ratEval.sub hf).comp
      (continuous_const.mul Complex.continuous_ofReal).continuousOn (fun x hx ↦ ⟨x, hx, rfl⟩)
  apply le_antisymm
  · refine iSup₂_le fun z ⟨x, hx, hzx⟩ ↦ ?_
    rw [← hzx]; exact ENNReal.ofReal_le_ofReal (norm_le_imagUniformNorm (g := g) hcont_x hx)
  · obtain ⟨x, hx, hxeq⟩ := exists_mem_Icc_norm_eq_imagUniformNorm (g := g) hcont_x
    rw [← hxeq]; exact le_iSup₂_of_le (Complex.I * (x : ℂ)) ⟨x, hx, rfl⟩ le_rfl

private lemma accPt_imagScaledIcc {ω : ℝ} (hω : 0 < ω) {z : ℂ} (hz : z ∈ imagScaledIcc ω) :
    AccPt z (Filter.principal (imagScaledIcc ω)) := by
  rcases hz with ⟨x, hx, rfl⟩
  rw [accPt_iff_nhds]; intro U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  set δ := min (ε / 2) ω
  have hδ : 0 < δ := lt_min (half_pos hε) hω
  by_cases hle : x ≤ 0
  · refine ⟨Complex.I * ((x + δ : ℝ) : ℂ), ⟨hball ?_, ⟨x + δ, ⟨by linarith [hx.1],
      by linarith [min_le_right (ε / 2) ω]⟩, rfl⟩⟩,
      fun heq ↦ by linarith [Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero heq)]⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : Complex.I * ((x + δ : ℝ) : ℂ) - Complex.I * (x : ℂ) =
        Complex.I * (δ : ℂ) := by push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  · refine ⟨Complex.I * ((x - δ : ℝ) : ℂ), ⟨hball ?_, ⟨x - δ, ⟨by linarith [min_le_right (ε / 2) ω],
      by linarith [hx.2]⟩, rfl⟩⟩,
      fun heq ↦ by linarith [Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero heq)]⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : Complex.I * ((x - δ : ℝ) : ℂ) - Complex.I * (x : ℂ) =
        -(Complex.I * (δ : ℂ)) := by push_cast; ring
    rw [hdiff, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

theorem accPt_imagUnitIcc {z : ℂ} (hz : z ∈ imagUnitIcc) :
    AccPt z (Filter.principal imagUnitIcc) :=
  accPt_imagScaledIcc one_pos hz

theorem accPt_realUnitIcc {z : ℂ} (hz : z ∈ realUnitIcc) :
    AccPt z (Filter.principal realUnitIcc) := by
  rcases hz with ⟨x, hx, rfl⟩
  rw [accPt_iff_nhds]; intro U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  set δ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hε) one_pos
  by_cases hle : x ≤ 0
  · refine ⟨((x + δ : ℝ) : ℂ), ⟨hball ?_, ⟨x + δ, ⟨by linarith [hx.1],
      by linarith [min_le_right (ε / 2) 1]⟩, rfl⟩⟩,
      fun heq ↦ by linarith [Complex.ofReal_injective heq]⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : ((x + δ : ℝ) : ℂ) - (x : ℂ) = (δ : ℂ) := by push_cast; ring
    rw [hdiff, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  · refine ⟨((x - δ : ℝ) : ℂ), ⟨hball ?_, ⟨x - δ, ⟨by linarith [min_le_right (ε / 2) 1],
      by linarith [hx.2]⟩, rfl⟩⟩, fun heq ↦ by linarith [Complex.ofReal_injective heq]⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : ((x - δ : ℝ) : ℂ) - (x : ℂ) = -(δ : ℂ) := by push_cast; ring
    rw [hdiff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

/-- On any domain `K` without isolated points on which `f` is continuous, the pole-guarded error
`ratEnnormErrorOn K f r` coincides with the punctured supremum over pole-free points of `K`,
because reduced coprimality forces $|r(z) - f(z)| \to \infty$ near any pole on `K`. -/
theorem ratEnnormErrorOn_eq_punctured_iSup {K : Set ℂ}
    (hacc : ∀ z ∈ K, AccPt z (Filter.principal K)) {f : ℂ → ℂ} (hf : ContinuousOn f K)
    (r : RatFunc ℂ) :
    ratEnnormErrorOn K f r =
      ⨆ z ∈ {z ∈ K | r.denom.eval z ≠ 0}, ENNReal.ofReal ‖ratEval r z - f z‖ := by
  by_cases hp : IsPoleFreeOn r K
  · rw [ratEnnormErrorOn_of_isPoleFreeOn hp]
    rw [Set.sep_eq_self_iff_mem_true.mpr fun z hz ↦ hp z hz]
  · rw [ratEnnormErrorOn_of_not_isPoleFreeOn hp, eq_comm]
    rw [IsPoleFreeOn] at hp; push Not at hp
    rcases hp with ⟨z₀, hz₀K, hz₀0⟩
    have hnum_ne : r.num.eval z₀ ≠ 0 := fun hnum0 ↦ by
      rcases RatFunc.isCoprime_num_denom r with ⟨a, b, hab⟩
      have hev := congrArg (Polynomial.eval z₀) hab; simp [hnum0, hz₀0] at hev
    have hnebot : (𝓝[K \ {z₀}] z₀).NeBot := (accPt_principal_iff_nhdsWithin).mp (hacc z₀ hz₀K)
    have hroots_fin : {w : ℂ | r.denom.eval w = 0 ∧ w ≠ z₀}.Finite :=
      (Finset.finite_toSet r.denom.roots.toFinset).subset fun w ⟨hw0, _⟩ ↦ by
        simpa [Polynomial.mem_roots r.denom_ne_zero] using hw0
    have hev_denom_ne : ∀ᶠ z in 𝓝[K \ {z₀}] z₀, r.denom.eval z ≠ 0 := by
      have hopen : IsOpen ({w : ℂ | r.denom.eval w = 0 ∧ w ≠ z₀}ᶜ) :=
        hroots_fin.isClosed.isOpen_compl
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (by simp)), self_mem_nhdsWithin]
        with z hz_not_root hz_mem hzero
      exact hz_not_root ⟨hzero, hz_mem.2⟩
    have hev_num : ∀ᶠ z in 𝓝[K \ {z₀}] z₀, ‖r.num.eval z₀‖ / 2 ≤ ‖r.num.eval z‖ :=
      Filter.Eventually.mono (nhdsWithin_le_nhds (r.num.continuous.norm.continuousAt.eventually
        (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hnum_ne))))) fun _ hz ↦ le_of_lt hz
    have hev_f : ∀ᶠ z in 𝓝[K \ {z₀}] z₀, ‖f z‖ ≤ ‖f z₀‖ + 1 :=
      (((hf z₀ hz₀K).norm.mono_left (nhdsWithin_mono z₀ Set.sdiff_subset)).eventually
        (Iio_mem_nhds (lt_add_one ‖f z₀‖))).mono fun _ hz ↦ le_of_lt hz
    refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
    set B : ℝ := (M : ℝ) + ‖f z₀‖ + 1
    have hB_pos : 0 < B := by positivity
    have hev_den_small : ∀ᶠ z in 𝓝[K \ {z₀}] z₀,
        ‖r.denom.eval z‖ < (‖r.num.eval z₀‖ / 2) / B := by
      have hd0 : Filter.Tendsto (fun z ↦ ‖r.denom.eval z‖) (𝓝 z₀) (𝓝 0) := by
        simpa [hz₀0] using r.denom.continuous.norm.continuousAt (x := z₀).tendsto
      exact nhdsWithin_le_nhds
        (hd0.eventually (Iio_mem_nhds (div_pos (half_pos (norm_pos_iff.mpr hnum_ne)) hB_pos)))
    have hall : ∀ᶠ z in 𝓝[K \ {z₀}] z₀,
        z ∈ K \ {z₀} ∧ r.denom.eval z ≠ 0 ∧ ‖r.num.eval z₀‖ / 2 ≤ ‖r.num.eval z‖ ∧
          ‖f z‖ ≤ ‖f z₀‖ + 1 ∧ ‖r.denom.eval z‖ < (‖r.num.eval z₀‖ / 2) / B := by
      filter_upwards [self_mem_nhdsWithin, hev_denom_ne, hev_num, hev_f, hev_den_small] with
        z h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨z, hz_mem, hz_den_ne, hz_num, hz_f, hz_den_lt⟩ := hall.exists
    have hrat_gt : B < ‖ratEval r z‖ := by
      rw [ratEval_eq_eval_div, norm_div, lt_div_iff₀ (norm_pos_iff.mpr hz_den_ne)]
      have h1 : B * ‖r.denom.eval z‖ < ‖r.num.eval z₀‖ / 2 := by
        rw [mul_comm]; exact (lt_div_iff₀ hB_pos).mp hz_den_lt
      linarith
    have herr_ge : (M : ℝ) ≤ ‖ratEval r z - f z‖ := by
      have htri := norm_sub_norm_le (ratEval r z) (f z)
      dsimp [B] at hrat_gt; linarith
    refine le_iSup₂_of_le z ⟨hz_mem.1, hz_den_ne⟩ ?_
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal herr_ge

/-! ### Chebyshev uniform error $E_{n,\omega}^c$, real-interval transfer, and scaling -/

/-- The Chebyshev rational uniform approximation error $E_{n,\omega}^c$ to $\mathrm{e}^{\omega z}$
on $\mathrm{i}[-1, 1]$. -/
noncomputable def chebyshevError (n : ℕ) (ω : ℝ) : ℝ :=
  (⨅ r ∈ ratApproxClass n, ratEnnormErrorOn imagUnitIcc (expScaled ω) r).toReal

theorem chebyshevError_def (n : ℕ) (ω : ℝ) :
    chebyshevError n ω =
      (⨅ r ∈ ratApproxClass n, ratEnnormErrorOn imagUnitIcc (expScaled ω) r).toReal := by rfl

/-- Predicate stating that `r` is a Chebyshev best rational approximant of degree at most `n` to
$\mathrm{e}^{\omega z}$ on $\mathrm{i}[-1, 1]$. -/
def IsChebyshevApproximant (n : ℕ) (ω : ℝ) (r : RatFunc ℂ) : Prop :=
  r ∈ ratApproxClass n ∧ IsPoleFreeOn r imagUnitIcc ∧
    imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) = chebyshevError n ω

theorem isChebyshevApproximant_def (n : ℕ) (ω : ℝ) (r : RatFunc ℂ) :
    IsChebyshevApproximant n ω r =
      (r ∈ ratApproxClass n ∧ IsPoleFreeOn r imagUnitIcc ∧
        imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) = chebyshevError n ω) := by rfl

@[simp, grind =]
theorem isChebyshevApproximant_iff {n : ℕ} {ω : ℝ} {r : RatFunc ℂ} :
    IsChebyshevApproximant n ω r ↔
      r ∈ ratApproxClass n ∧ IsPoleFreeOn r imagUnitIcc ∧
        imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) = chebyshevError n ω := Iff.rfl

private lemma continuousOn_expScaled (ω : ℝ) (K : Set ℂ) : ContinuousOn (expScaled ω) K :=
  (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

private lemma continuousOn_imag_sub {r : RatFunc ℂ} (hp : IsPoleFreeOn r imagUnitIcc) (ω : ℝ) :
    ContinuousOn (fun x : ℝ ↦ ratEval r (Complex.I * (x : ℂ)) - expScaled ω (Complex.I * (x : ℂ)))
      (Set.Icc (-1 : ℝ) 1) :=
  (hp.continuousOn_ratEval.sub (continuousOn_expScaled ω imagUnitIcc)).comp
    (continuous_const.mul Complex.continuous_ofReal).continuousOn (fun x hx ↦ ⟨x, hx, rfl⟩)

private lemma iInf_chebyshev_lt_top (n : ℕ) (ω : ℝ) :
    (⨅ r ∈ ratApproxClass n, ratEnnormErrorOn imagUnitIcc (expScaled ω) r) < ⊤ := by
  refine lt_of_le_of_lt (iInf₂_le (0 : RatFunc ℂ) (zero_mem_ratApproxClass n)) ?_
  rw [ratEnnormErrorOn_eq_ofReal_imagUniformNorm (continuousOn_expScaled ω imagUnitIcc)
    (isPoleFreeOn_zero imagUnitIcc)]
  exact ENNReal.ofReal_lt_top

@[simp]
theorem ofReal_chebyshevError (n : ℕ) (ω : ℝ) :
    ENNReal.ofReal (chebyshevError n ω) =
      ⨅ r ∈ ratApproxClass n, ratEnnormErrorOn imagUnitIcc (expScaled ω) r :=
  ENNReal.ofReal_toReal (iInf_chebyshev_lt_top n ω).ne

theorem chebyshevError_nonneg (n : ℕ) (ω : ℝ) : 0 ≤ chebyshevError n ω := ENNReal.toReal_nonneg

theorem chebyshevError_le_of_isPoleFreeOn {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    (hr : r ∈ ratApproxClass n) (hp : IsPoleFreeOn r imagUnitIcc) :
    chebyshevError n ω ≤ imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) := by
  have hle : (⨅ q ∈ ratApproxClass n, ratEnnormErrorOn imagUnitIcc (expScaled ω) q) ≤
      ENNReal.ofReal (imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z)) := by
    rw [← ratEnnormErrorOn_eq_ofReal_imagUniformNorm (continuousOn_expScaled ω imagUnitIcc) hp]
    exact iInf₂_le r hr
  exact ENNReal.toReal_le_of_le_ofReal
    (imagUniformNorm_nonneg (fun z ↦ ratEval r z - expScaled ω z)) hle

theorem chebyshevError_le_one (n : ℕ) (ω : ℝ) : chebyshevError n ω ≤ 1 := by
  refine (chebyshevError_le_of_isPoleFreeOn (zero_mem_ratApproxClass n)
    (isPoleFreeOn_zero imagUnitIcc)).trans ?_
  rw [imagUniformNorm_le_iff (g := fun z ↦ ratEval 0 z - expScaled ω z)
    (continuousOn_imag_sub (isPoleFreeOn_zero imagUnitIcc) ω)]
  intro x _; rw [ratEval_zero, zero_sub, norm_neg, norm_expScaled_imag]

theorem le_chebyshevError_iff {n : ℕ} {ω c : ℝ} :
    c ≤ chebyshevError n ω ↔
      ∀ r ∈ ratApproxClass n, IsPoleFreeOn r imagUnitIcc →
        c ≤ imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) := by
  constructor
  · exact fun hc r hr hp ↦ hc.trans (chebyshevError_le_of_isPoleFreeOn hr hp)
  · intro h
    by_cases hc : c ≤ 0
    · exact hc.trans (chebyshevError_nonneg n ω)
    · rw [chebyshevError_def, ← ENNReal.ofReal_le_iff_le_toReal (iInf_chebyshev_lt_top n ω).ne]
      refine le_iInf₂ fun r hr ↦ ?_
      by_cases hp : IsPoleFreeOn r imagUnitIcc
      · rw [ratEnnormErrorOn_eq_ofReal_imagUniformNorm (continuousOn_expScaled ω imagUnitIcc) hp]
        exact ENNReal.ofReal_le_ofReal (h r hr hp)
      · rw [ratEnnormErrorOn_of_not_isPoleFreeOn hp]; exact le_top

theorem chebyshevError_eq_sInf (n : ℕ) (ω : ℝ) :
    chebyshevError n ω =
      sInf ((fun r ↦ imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z)) ''
        {r ∈ ratApproxClass n | IsPoleFreeOn r imagUnitIcc}) := by
  have hne : ({r ∈ ratApproxClass n | IsPoleFreeOn r imagUnitIcc}).Nonempty :=
    ⟨0, zero_mem_ratApproxClass n, isPoleFreeOn_zero imagUnitIcc⟩
  have hbdd : BddBelow ((fun r ↦ imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z)) ''
      {r ∈ ratApproxClass n | IsPoleFreeOn r imagUnitIcc}) :=
    ⟨0, by rintro _ ⟨r, _, rfl⟩; exact imagUniformNorm_nonneg _⟩
  apply le_antisymm
  · refine le_csInf (hne.image _) ?_; rintro _ ⟨r, ⟨hr, hp⟩, rfl⟩
    exact chebyshevError_le_of_isPoleFreeOn hr hp
  · rw [le_chebyshevError_iff]; intro r hr hp; exact csInf_le hbdd ⟨r, ⟨hr, hp⟩, rfl⟩

theorem isChebyshevApproximant_iff_ennorm {n : ℕ} {ω : ℝ} {r : RatFunc ℂ} :
    IsChebyshevApproximant n ω r ↔
      r ∈ ratApproxClass n ∧
        ratEnnormErrorOn imagUnitIcc (expScaled ω) r = ENNReal.ofReal (chebyshevError n ω) := by
  constructor
  · rintro ⟨hr, hp, heq⟩; refine ⟨hr, ?_⟩
    rw [ratEnnormErrorOn_eq_ofReal_imagUniformNorm (continuousOn_expScaled ω imagUnitIcc) hp, heq]
  · rintro ⟨hr, heq⟩
    have hp : IsPoleFreeOn r imagUnitIcc := fun z hz h0 ↦ by
      have hnp : ¬ IsPoleFreeOn r imagUnitIcc := fun hp ↦ hp z hz h0
      rw [ratEnnormErrorOn_of_not_isPoleFreeOn hnp] at heq; exact ENNReal.top_ne_ofReal heq
    refine ⟨hr, hp, ?_⟩
    rw [ratEnnormErrorOn_eq_ofReal_imagUniformNorm (continuousOn_expScaled ω imagUnitIcc) hp] at heq
    have h1 := ENNReal.toReal_ofReal (imagUniformNorm_nonneg (fun z ↦ ratEval r z - expScaled ω z))
    have h2 := ENNReal.toReal_ofReal (chebyshevError_nonneg n ω)
    have := congrArg ENNReal.toReal heq; rwa [h1, h2] at this

/-- Best rational uniform approximation error on the real interval $[-1, 1] \subset \mathbb{C}$ to
a target `f : ℝ → ℂ`. -/
noncomputable def realRatBestError (n : ℕ) (f : ℝ → ℂ) : ℝ :=
  (⨅ r ∈ ratApproxClass n, ratEnnormErrorOn realUnitIcc (fun z ↦ f z.re) r).toReal

theorem realRatBestError_def (n : ℕ) (f : ℝ → ℂ) :
    realRatBestError n f =
      (⨅ r ∈ ratApproxClass n, ratEnnormErrorOn realUnitIcc (fun z ↦ f z.re) r).toReal := by rfl

theorem realRatBestError_nonneg (n : ℕ) (f : ℝ → ℂ) : 0 ≤ realRatBestError n f :=
  ENNReal.toReal_nonneg

private lemma ratEnnormErrorOn_realUnitIcc_eq_ofReal_sSup {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) {r : RatFunc ℂ} (hr : IsPoleFreeOn r realUnitIcc) :
    ratEnnormErrorOn realUnitIcc (fun z ↦ f z.re) r =
      ENNReal.ofReal (sSup ((fun x : ℝ ↦ ‖ratEval r (x : ℂ) - f x‖) '' Set.Icc (-1 : ℝ) 1)) := by
  rw [ratEnnormErrorOn_of_isPoleFreeOn hr]
  have hcont_x : ContinuousOn (fun x : ℝ ↦ ratEval r (x : ℂ) - f x) (Set.Icc (-1 : ℝ) 1) :=
    (hr.continuousOn_ratEval.comp Complex.continuous_ofReal.continuousOn
      (fun x hx ↦ ⟨x, hx, rfl⟩)).sub hf
  apply le_antisymm
  · refine iSup₂_le fun z ⟨x, hx, hzx⟩ ↦ ?_; rw [← hzx, Complex.ofReal_re]
    exact ENNReal.ofReal_le_ofReal
      (le_csSup (isCompact_Icc.bddAbove_image hcont_x.norm) ⟨x, hx, rfl⟩)
  · obtain ⟨x, hx, hxeq⟩ :=
      isCompact_Icc.exists_sSup_image_eq (Set.nonempty_Icc.mpr (by norm_num)) hcont_x.norm
    rw [hxeq]; refine le_iSup₂_of_le (x : ℂ) ⟨x, hx, rfl⟩ ?_; rw [Complex.ofReal_re]

private lemma iInf_realRatBestError_lt_top (n : ℕ) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    (⨅ r ∈ ratApproxClass n, ratEnnormErrorOn realUnitIcc (fun z ↦ f z.re) r) < ⊤ := by
  refine lt_of_le_of_lt (iInf₂_le (0 : RatFunc ℂ) (zero_mem_ratApproxClass n)) ?_
  rw [ratEnnormErrorOn_realUnitIcc_eq_ofReal_sSup hf (isPoleFreeOn_zero realUnitIcc)]
  exact ENNReal.ofReal_lt_top

theorem le_realRatBestError_iff {n : ℕ} {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    {c : ℝ} :
    c ≤ realRatBestError n f ↔
      ∀ r ∈ ratApproxClass n, IsPoleFreeOn r realUnitIcc →
        c ≤ sSup ((fun x : ℝ ↦ ‖ratEval r (x : ℂ) - f x‖) '' Set.Icc (-1 : ℝ) 1) := by
  constructor
  · intro hc r hr hp; refine hc.trans ?_
    have hle : (⨅ q ∈ ratApproxClass n, ratEnnormErrorOn realUnitIcc (fun z ↦ f z.re) q) ≤
        ENNReal.ofReal (sSup ((fun x : ℝ ↦ ‖ratEval r (x : ℂ) - f x‖) '' Set.Icc (-1 : ℝ) 1)) := by
      rw [← ratEnnormErrorOn_realUnitIcc_eq_ofReal_sSup hf hp]; exact iInf₂_le r hr
    have hnn : 0 ≤ sSup ((fun x : ℝ ↦ ‖ratEval r (x : ℂ) - f x‖) '' Set.Icc (-1 : ℝ) 1) :=
      Real.sSup_nonneg' ⟨‖ratEval r (0 : ℂ) - f 0‖, ⟨0, ⟨by norm_num, by norm_num⟩,
        by simp⟩, norm_nonneg _⟩
    exact ENNReal.toReal_le_of_le_ofReal hnn hle
  · intro h
    by_cases hc : c ≤ 0
    · exact hc.trans (realRatBestError_nonneg n f)
    · rw [realRatBestError_def,
        ← ENNReal.ofReal_le_iff_le_toReal (iInf_realRatBestError_lt_top n hf).ne]
      refine le_iInf₂ fun r hr ↦ ?_
      by_cases hp : IsPoleFreeOn r realUnitIcc
      · rw [ratEnnormErrorOn_realUnitIcc_eq_ofReal_sSup hf hp]
        exact ENNReal.ofReal_le_ofReal (h r hr hp)
      · rw [ratEnnormErrorOn_of_not_isPoleFreeOn hp]; exact le_top

/-- Variable rotation $z \mapsto \mathrm{i} z$ identifies rational Chebyshev approximation to
$x \mapsto \mathrm{e}^{\mathrm{i} \omega x}$ on $[-1, 1]$ with `chebyshevError n ω` on
$\mathrm{i}[-1, 1]$. -/
theorem realRatBestError_exp_eq_chebyshevError (n : ℕ) (ω : ℝ) :
    realRatBestError n (fun x ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ))) =
      chebyshevError n ω := by
  have hf : ContinuousOn (fun x : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)))
      (Set.Icc (-1 : ℝ) 1) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  apply le_antisymm
  · rw [le_chebyshevError_iff]; intro r hr hp
    have hp' : IsPoleFreeOn (ratScale Complex.I r) realUnitIcc := by
      rintro _ ⟨x, hx, rfl⟩ h0
      rw [denom_ratScale_eval_eq_zero_iff Complex.I_ne_zero] at h0
      exact hp (Complex.I * (x : ℂ)) ⟨x, hx, rfl⟩ h0
    have hle := (le_realRatBestError_iff hf).mp le_rfl _
      (ratScale_mem_ratApproxClass Complex.I hr) hp'
    refine hle.trans (le_of_eq ?_); rw [imagUniformNorm_def]
    congr 1; ext y; constructor <;> rintro ⟨x, hx, hxy⟩ <;> refine ⟨x, hx, ?_⟩
    · rw [← hxy]; dsimp only; rw [ratEval_ratScale Complex.I_ne_zero, expScaled_imag]
    · rw [← hxy]; dsimp only; rw [ratEval_ratScale Complex.I_ne_zero, expScaled_imag]
  · rw [le_realRatBestError_iff hf]; intro r hr hp
    have hp' : IsPoleFreeOn (ratScale (-Complex.I) r) imagUnitIcc := by
      rintro _ ⟨x, hx, rfl⟩ h0
      rw [denom_ratScale_eval_eq_zero_iff (neg_ne_zero.mpr Complex.I_ne_zero)] at h0
      have hmul : -Complex.I * (Complex.I * (x : ℂ)) = (x : ℂ) := by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      rw [hmul] at h0; exact hp (x : ℂ) ⟨x, hx, rfl⟩ h0
    have hle := chebyshevError_le_of_isPoleFreeOn (ω := ω)
      (ratScale_mem_ratApproxClass (-Complex.I) hr) hp'
    refine hle.trans (le_of_eq ?_); rw [imagUniformNorm_def]
    congr 1; ext y; constructor <;> rintro ⟨x, hx, hxy⟩ <;> refine ⟨x, hx, ?_⟩
    · rw [← hxy]; dsimp only
      rw [ratEval_ratScale (neg_ne_zero.mpr Complex.I_ne_zero), expScaled_imag]
      have hmul : -Complex.I * (Complex.I * (x : ℂ)) = (x : ℂ) := by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      rw [hmul]
    · rw [← hxy]; dsimp only
      rw [ratEval_ratScale (neg_ne_zero.mpr Complex.I_ne_zero), expScaled_imag]
      have hmul : -Complex.I * (Complex.I * (x : ℂ)) = (x : ℂ) := by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      rw [hmul]

/-- For $\omega \ge 0$, Chebyshev rational approximation to $\mathrm{e}^{\omega z}$ on
$\mathrm{i}[-1, 1]$ coincides with Chebyshev rational approximation to $\mathrm{e}^z$ on the
scaled imaginary interval $\mathrm{i}[-\omega, \omega]$. -/
theorem chebyshevError_eq_scaled (n : ℕ) {ω : ℝ} (hω : 0 ≤ ω) :
    chebyshevError n ω =
      (⨅ r ∈ ratApproxClass n, ratEnnormErrorOn (imagScaledIcc ω) Complex.exp r).toReal := by
  rcases eq_or_lt_of_le hω with rfl | hω_pos
  · have hIcc0 : imagScaledIcc 0 = {(0 : ℂ)} := by ext z; simp [imagScaledIcc]
    have h1 : ⨅ r ∈ ratApproxClass n, ratEnnormErrorOn imagUnitIcc (expScaled 0) r = 0 :=
      le_antisymm (le_trans (iInf₂_le (1 : RatFunc ℂ) (one_mem_ratApproxClass n)) (by
        rw [ratEnnormErrorOn_of_isPoleFreeOn (isPoleFreeOn_one imagUnitIcc)]; simp)) bot_le
    have h2 : ⨅ r ∈ ratApproxClass n, ratEnnormErrorOn (imagScaledIcc 0) Complex.exp r = 0 :=
      le_antisymm (le_trans (iInf₂_le (1 : RatFunc ℂ) (one_mem_ratApproxClass n)) (by
        rw [ratEnnormErrorOn_of_isPoleFreeOn (isPoleFreeOn_one _), hIcc0]; simp)) bot_le
    rw [chebyshevError_def, h1, h2]
  · have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
    have herr_scale : ∀ r : RatFunc ℂ,
        ratEnnormErrorOn imagUnitIcc (expScaled ω) (ratScale (ω : ℂ) r) =
          ratEnnormErrorOn (imagScaledIcc ω) Complex.exp r := fun r ↦ by
      have hp_iff : IsPoleFreeOn (ratScale (ω : ℂ) r) imagUnitIcc ↔
          IsPoleFreeOn r (imagScaledIcc ω) := by
        constructor
        · intro hp z ⟨y, hy, hzy⟩
          have hx : y / ω ∈ Set.Icc (-1 : ℝ) 1 := by
            rw [Set.mem_Icc] at hy ⊢
            exact ⟨(le_div_iff₀ hω_pos).mpr (by linarith), (div_le_iff₀ hω_pos).mpr (by linarith)⟩
          have hne := hp (Complex.I * ((y / ω : ℝ) : ℂ)) ⟨y / ω, hx, rfl⟩
          rw [Ne, denom_ratScale_eval_eq_zero_iff hωc] at hne
          have hmul : (ω : ℂ) * (Complex.I * ((y / ω : ℝ) : ℂ)) = Complex.I * (y : ℂ) := by
            push_cast; field_simp [hωc]
          rw [hmul] at hne; rwa [← hzy]
        · intro hp z ⟨x, hx, hzx⟩
          rw [← hzx, Ne, denom_ratScale_eval_eq_zero_iff hωc]
          have hmul : (ω : ℂ) * (Complex.I * (x : ℂ)) = Complex.I * ((ω * x : ℝ) : ℂ) := by
            push_cast; ring
          rw [hmul]; refine hp _ ⟨ω * x, ?_, rfl⟩
          rw [Set.mem_Icc] at hx ⊢; exact ⟨by nlinarith, by nlinarith⟩
      by_cases hp : IsPoleFreeOn r (imagScaledIcc ω)
      · rw [ratEnnormErrorOn_of_isPoleFreeOn (hp_iff.mpr hp), ratEnnormErrorOn_of_isPoleFreeOn hp]
        apply le_antisymm
        · refine iSup₂_le fun z ⟨x, hx, hzx⟩ ↦ ?_
          have hxω : ω * x ∈ Set.Icc (-ω) ω := by
            rw [Set.mem_Icc] at hx ⊢; exact ⟨by nlinarith, by nlinarith⟩
          have hmul : Complex.I * ((ω * x : ℝ) : ℂ) = (ω : ℂ) * (Complex.I * (x : ℂ)) := by
            push_cast; ring
          refine le_iSup₂_of_le ((ω : ℂ) * (Complex.I * (x : ℂ))) ⟨ω * x, hxω, hmul⟩ ?_
          rw [← hzx, ratEval_ratScale hωc, expScaled_apply]
        · refine iSup₂_le fun w ⟨y, hy, hwy⟩ ↦ ?_
          have hx : y / ω ∈ Set.Icc (-1 : ℝ) 1 := by
            rw [Set.mem_Icc] at hy ⊢
            exact ⟨(le_div_iff₀ hω_pos).mpr (by linarith), (div_le_iff₀ hω_pos).mpr (by linarith)⟩
          have hmul : (ω : ℂ) * (Complex.I * ((y / ω : ℝ) : ℂ)) = Complex.I * (y : ℂ) := by
            push_cast; field_simp [hωc]
          refine le_iSup₂_of_le (Complex.I * ((y / ω : ℝ) : ℂ)) ⟨y / ω, hx, rfl⟩ ?_
          rw [← hwy, ratEval_ratScale hωc, expScaled_apply, hmul]
      · rw [ratEnnormErrorOn_of_not_isPoleFreeOn (mt hp_iff.mp hp),
          ratEnnormErrorOn_of_not_isPoleFreeOn hp]
    rw [chebyshevError_def]; congr 1
    apply le_antisymm
    · refine le_iInf₂ fun r hr ↦ ?_; rw [← herr_scale r]
      exact iInf₂_le (ratScale (ω : ℂ) r) (ratScale_mem_ratApproxClass (ω : ℂ) hr)
    · refine le_iInf₂ fun r hr ↦ ?_
      have hinv : r = ratScale (ω : ℂ) (ratScale (ω : ℂ)⁻¹ r) := by
        rw [ratScale_ratScale hωc (inv_ne_zero hωc), inv_mul_cancel₀ hωc, ratScale_one]
      rw [hinv, herr_scale]; exact iInf₂_le _ (ratScale_mem_ratApproxClass (ω : ℂ)⁻¹ hr)

/-- Monotonicity of the Chebyshev rational error $E_{n,\omega}^c$ with respect to frequency
$0 \le \omega_1 \le \omega_2$. -/
theorem chebyshevError_mono (n : ℕ) {ω₁ ω₂ : ℝ} (h₀ : 0 ≤ ω₁) (h₁₂ : ω₁ ≤ ω₂) :
    chebyshevError n ω₁ ≤ chebyshevError n ω₂ := by
  rw [chebyshevError_eq_scaled n h₀, chebyshevError_eq_scaled n (h₀.trans h₁₂)]
  have hle_iInf : (⨅ r ∈ ratApproxClass n, ratEnnormErrorOn (imagScaledIcc ω₁) Complex.exp r) ≤
      ⨅ r ∈ ratApproxClass n, ratEnnormErrorOn (imagScaledIcc ω₂) Complex.exp r := by
    refine le_iInf₂ fun r hr ↦ (iInf₂_le r hr).trans ?_
    by_cases hp₂ : IsPoleFreeOn r (imagScaledIcc ω₂)
    · have hp₁ : IsPoleFreeOn r (imagScaledIcc ω₁) := hp₂.mono (imagScaledIcc_mono h₁₂)
      rw [ratEnnormErrorOn_of_isPoleFreeOn hp₁, ratEnnormErrorOn_of_isPoleFreeOn hp₂]
      exact iSup₂_le fun z hz ↦ le_iSup₂_of_le z (imagScaledIcc_mono h₁₂ hz) le_rfl
    · rw [ratEnnormErrorOn_of_not_isPoleFreeOn hp₂]; exact le_top
  have hlt2 : (⨅ r ∈ ratApproxClass n, ratEnnormErrorOn (imagScaledIcc ω₂) Complex.exp r) < ⊤ := by
    refine lt_of_le_of_lt (iInf₂_le (0 : RatFunc ℂ) (zero_mem_ratApproxClass n)) ?_
    rw [ratEnnormErrorOn_of_isPoleFreeOn (isPoleFreeOn_zero _)]
    refine lt_of_le_of_lt (iSup₂_le (a := ENNReal.ofReal 1) fun z ⟨x, _, hzx⟩ ↦ ?_)
      ENNReal.ofReal_lt_top
    rw [← hzx, ratEval_zero, zero_sub, norm_neg]; dsimp only
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt hle_iInf hlt2).ne hlt2.ne).mpr hle_iInf

/-! ### Para-conjugate $p^\dag$, unitary class $\mathcal{U}_n$, and $E_{n,\omega}^u$ -/

/-- The para-conjugate polynomial $p^\dag(z) = \sum_j \overline{a_j} (-z)^j$ satisfying
$p^\dag(\mathrm{i} x) = \overline{p(\mathrm{i} x)}$ for $x \in \mathbb{R}$. -/
noncomputable def paraConj (p : ℂ[X]) : ℂ[X] :=
  (p.map (starRingEnd ℂ)).comp (-Polynomial.X)

theorem paraConj_def (p : ℂ[X]) :
    paraConj p = (p.map (starRingEnd ℂ)).comp (-Polynomial.X) := by rfl

theorem coeff_paraConj (p : ℂ[X]) (k : ℕ) :
    (paraConj p).coeff k = (-1 : ℂ) ^ k * star (p.coeff k) := by
  have hneg : (-Polynomial.X : ℂ[X]) = Polynomial.C (-1 : ℂ) * Polynomial.X := by simp
  rw [paraConj_def, hneg, Polynomial.comp_C_mul_X_coeff]; simp [mul_comm]

@[simp] theorem paraConj_zero : paraConj 0 = 0 := by simp [paraConj]
@[simp] theorem paraConj_one : paraConj 1 = 1 := by simp [paraConj]
@[simp] theorem paraConj_C (c : ℂ) : paraConj (Polynomial.C c) = Polynomial.C (star c) := by
  simp [paraConj]
@[simp] theorem paraConj_X : paraConj Polynomial.X = -Polynomial.X := by simp [paraConj]
@[simp] theorem paraConj_add (p q : ℂ[X]) : paraConj (p + q) = paraConj p + paraConj q := by
  simp [paraConj, Polynomial.add_comp]
@[simp] theorem paraConj_sub (p q : ℂ[X]) : paraConj (p - q) = paraConj p - paraConj q := by
  simp [paraConj, Polynomial.sub_comp]
@[simp] theorem paraConj_neg (p : ℂ[X]) : paraConj (-p) = -paraConj p := by
  simp [paraConj, Polynomial.neg_comp]
@[simp] theorem paraConj_mul (p q : ℂ[X]) : paraConj (p * q) = paraConj p * paraConj q := by
  simp [paraConj, Polynomial.mul_comp]

@[simp]
theorem paraConj_paraConj (p : ℂ[X]) : paraConj (paraConj p) = p := by
  ext k; rw [coeff_paraConj, coeff_paraConj, star_mul', star_pow, star_neg, star_one]
  simp only [RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [← mul_assoc, ← mul_pow]; norm_num

@[simp]
theorem paraConj_eq_zero_iff {p : ℂ[X]} : paraConj p = 0 ↔ p = 0 :=
  ⟨fun h ↦ by have := congrArg paraConj h; simpa using this, fun h ↦ by simp [h]⟩

@[simp]
theorem natDegree_paraConj (p : ℂ[X]) : (paraConj p).natDegree = p.natDegree := by
  rw [paraConj_def, Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X,
    mul_one, Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective]

@[simp]
theorem eval_paraConj_imag (p : ℂ[X]) (x : ℝ) :
    (paraConj p).eval (Complex.I * (x : ℂ)) = star (p.eval (Complex.I * (x : ℂ))) := by
  rw [paraConj_def, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
    Polynomial.eval_map]
  have hconj : -(Complex.I * (x : ℂ)) = (starRingEnd ℂ) (Complex.I * (x : ℂ)) := by
    simp [Complex.conj_I]
  rw [hconj, Polynomial.eval₂_hom]; rfl

theorem isCoprime_paraConj_iff {p q : ℂ[X]} :
    IsCoprime (paraConj p) (paraConj q) ↔ IsCoprime p q := by
  constructor <;> rintro ⟨a, b, hab⟩ <;> exact ⟨paraConj a, paraConj b, by
    simpa using congrArg paraConj hab⟩

/-- The class $\mathcal{U}_n$ of unitary rational functions in $\mathcal{R}_n$ satisfying
$|r(\mathrm{i} x)| = 1$ for all $x \in \mathbb{R}$. -/
def unitaryApproxClass (n : ℕ) : Set (RatFunc ℂ) :=
  { r ∈ ratApproxClass n | ∀ x : ℝ, ‖ratEval r (Complex.I * (x : ℂ))‖ = 1 }

theorem unitaryApproxClass_def (n : ℕ) :
    unitaryApproxClass n =
      { r ∈ ratApproxClass n | ∀ x : ℝ, ‖ratEval r (Complex.I * (x : ℂ))‖ = 1 } := by rfl

@[grind =]
theorem mem_unitaryApproxClass_iff {n : ℕ} {r : RatFunc ℂ} :
    r ∈ unitaryApproxClass n ↔
      r ∈ ratApproxClass n ∧ ∀ x : ℝ, ‖ratEval r (Complex.I * (x : ℂ))‖ = 1 := Iff.rfl

theorem unitaryApproxClass_subset_ratApproxClass (n : ℕ) :
    unitaryApproxClass n ⊆ ratApproxClass n := fun _ h ↦ h.1

theorem unitaryApproxClass_mono {m n : ℕ} (hmn : m ≤ n) :
    unitaryApproxClass m ⊆ unitaryApproxClass n := fun _ hr ↦
  ⟨ratApproxClass_mono hmn hr.1, hr.2⟩

@[simp] theorem one_mem_unitaryApproxClass (n : ℕ) : (1 : RatFunc ℂ) ∈ unitaryApproxClass n :=
  ⟨one_mem_ratApproxClass n, fun _ ↦ by simp⟩

@[simp] theorem neg_one_mem_unitaryApproxClass (n : ℕ) :
    (-1 : RatFunc ℂ) ∈ unitaryApproxClass n :=
  ⟨neg_mem_ratApproxClass (one_mem_ratApproxClass n), fun _ ↦ by simp⟩

theorem neg_one_pow_mem_unitaryApproxClass (n k : ℕ) :
    ((-1 : RatFunc ℂ) ^ k) ∈ unitaryApproxClass n := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have : (-1 : RatFunc ℂ) ^ k = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
    rw [this]; exact one_mem_unitaryApproxClass n
  · have : (-1 : RatFunc ℂ) ^ k = -1 := by
      rw [hm, pow_add, pow_one, pow_mul]; norm_num
    rw [this]; exact neg_one_mem_unitaryApproxClass n

theorem isPoleFreeOn_imagAxis_of_mem_unitaryApproxClass {n : ℕ} {r : RatFunc ℂ}
    (hr : r ∈ unitaryApproxClass n) : IsPoleFreeOn r imagAxis := by
  rintro _ ⟨x, rfl⟩
  apply RatFunc.eval₂_denom_ne_zero (f := RingHom.id ℂ)
  intro h0; have h1 := hr.2 x; rw [ratEval_def, h0, norm_zero] at h1; norm_num at h1

theorem isPoleFreeOn_imagUnitIcc_of_mem_unitaryApproxClass {n : ℕ} {r : RatFunc ℂ}
    (hr : r ∈ unitaryApproxClass n) : IsPoleFreeOn r imagUnitIcc :=
  (isPoleFreeOn_imagAxis_of_mem_unitaryApproxClass hr).mono imagUnitIcc_subset_imagAxis

private lemma paraConj_linear_imag (x : ℝ) :
    paraConj (Polynomial.X - Polynomial.C (Complex.I * (x : ℂ))) =
      -(Polynomial.X - Polynomial.C (Complex.I * (x : ℂ))) := by
  rw [paraConj_sub, paraConj_X, paraConj_C, RCLike.star_def, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  have hneg : Polynomial.C ((-Complex.I) * (x : ℂ)) = -Polynomial.C (Complex.I * (x : ℂ)) := by
    rw [← map_neg, neg_mul]
  rw [hneg]; ring

theorem paraConj_div_mem_unitaryApproxClass {n : ℕ} {p : ℂ[X]} (hpdeg : p.natDegree ≤ n)
    (hp0 : p ≠ 0) :
    algebraMap ℂ[X] (RatFunc ℂ) (paraConj p) / algebraMap ℂ[X] (RatFunc ℂ) p ∈
      unitaryApproxClass n := by
  suffices h : ∀ k : ℕ, ∀ p : ℂ[X], p.natDegree ≤ k → p.natDegree ≤ n → p ≠ 0 →
      algebraMap ℂ[X] (RatFunc ℂ) (paraConj p) / algebraMap ℂ[X] (RatFunc ℂ) p ∈
        unitaryApproxClass n from h p.natDegree p le_rfl hpdeg hp0
  intro k; induction k with
  | zero =>
    intro p hpk hpdeg hp0
    have hno : ∀ x : ℝ, p.eval (Complex.I * (x : ℂ)) ≠ 0 := fun x hx ↦ by
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (Nat.le_zero.mp hpk)
      rw [← hc, Polynomial.eval_C] at hx; exact hp0 (by rw [← hc, hx, map_zero])
    refine ⟨⟨paraConj p, p, by simpa, hpdeg, hp0, rfl⟩, fun x ↦ ?_⟩
    rw [ratEval_div_algebraMap_of_eval_ne_zero (hno x), eval_paraConj_imag, norm_div,
      RCLike.star_def, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (hno x))]
  | succ k ih =>
    intro p hpk hpdeg hp0
    by_cases himag : ∃ x : ℝ, p.eval (Complex.I * (x : ℂ)) = 0
    · rcases himag with ⟨x₀, hx₀⟩
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hx₀
      have hq0 : q ≠ 0 := fun h ↦ hp0 (by rw [hq, h, mul_zero])
      have hp_deg : p.natDegree = q.natDegree + 1 := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hq0,
          Polynomial.natDegree_X_sub_C, add_comm]
      have hfrac : algebraMap ℂ[X] (RatFunc ℂ) (paraConj p) / algebraMap ℂ[X] (RatFunc ℂ) p =
          -(algebraMap ℂ[X] (RatFunc ℂ) (paraConj q) / algebraMap ℂ[X] (RatFunc ℂ) q) := by
        set L : ℂ[X] := Polynomial.X - Polynomial.C (Complex.I * (x₀ : ℂ))
        have hL0 : algebraMap ℂ[X] (RatFunc ℂ) L ≠ 0 :=
          RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
        rw [hq, paraConj_mul, paraConj_linear_imag]
        change algebraMap ℂ[X] (RatFunc ℂ) (-L * paraConj q) /
            algebraMap ℂ[X] (RatFunc ℂ) (L * q) =
          -(algebraMap ℂ[X] (RatFunc ℂ) (paraConj q) / algebraMap ℂ[X] (RatFunc ℂ) q)
        rw [map_mul, map_neg, map_mul, neg_mul, neg_div, mul_div_mul_left _ _ hL0]
      have hmem := ih q (by omega) (by omega) hq0
      rw [hfrac]; refine ⟨neg_mem_ratApproxClass hmem.1, fun x ↦ ?_⟩
      rw [ratEval_neg, norm_neg, hmem.2 x]
    · push Not at himag
      refine ⟨⟨paraConj p, p, by simpa, hpdeg, hp0, rfl⟩, fun x ↦ ?_⟩
      rw [ratEval_div_algebraMap_of_eval_ne_zero (himag x), eval_paraConj_imag, norm_div,
        RCLike.star_def, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (himag x))]

/-- Representation of unitary rational functions in $\mathcal{U}_n$: $r \in \mathcal{U}_n$ if and
only if $r = p^\dag / p$ with $\deg p \le n$, $p \neq 0$, $p$ zero-free on $\mathrm{i}\mathbb{R}$,
and $\mathrm{gcd}(p^\dag, p) = 1$. -/
theorem mem_unitaryApproxClass_iff_exists_paraConj {n : ℕ} {r : RatFunc ℂ} :
    r ∈ unitaryApproxClass n ↔
      ∃ p : ℂ[X], p.natDegree ≤ n ∧ p ≠ 0 ∧ (∀ x : ℝ, p.eval (Complex.I * (x : ℂ)) ≠ 0) ∧
        IsCoprime (paraConj p) p ∧
        r = algebraMap ℂ[X] (RatFunc ℂ) (paraConj p) / algebraMap ℂ[X] (RatFunc ℂ) p := by
  constructor
  · intro hr
    have hrn := (mem_ratApproxClass_iff).mp hr.1
    set a := r.num; set b := r.denom; have hb0 : b ≠ 0 := r.denom_ne_zero
    have hcop : IsCoprime a b := RatFunc.isCoprime_num_denom r
    have hbin : ∀ x : ℝ, b.eval (Complex.I * (x : ℂ)) ≠ 0 := fun x h0 ↦
      isPoleFreeOn_imagAxis_of_mem_unitaryApproxClass hr (Complex.I * (x : ℂ)) ⟨x, rfl⟩ h0
    have hnorm : ∀ x : ℝ, (a * paraConj a).eval (Complex.I * (x : ℂ)) =
        (b * paraConj b).eval (Complex.I * (x : ℂ)) := fun x ↦ by
      have hx := hr.2 x
      rw [ratEval_eq_eval_div, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hbin x))] at hx
      have hsqc : ((‖a.eval (Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
          ((‖b.eval (Complex.I * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast congrArg (· ^ (2 : ℕ)) hx
      simp only [Polynomial.eval_mul, eval_paraConj_imag]
      have hc : ∀ w : ℂ, w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w ↦ by
        rw [RCLike.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
      rw [hc, hc]; exact hsqc
    have hpoly_eq : a * paraConj a = b * paraConj b := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
      have hinj : Function.Injective (fun x : ℝ ↦ Complex.I * (x : ℂ)) := fun x y hxy ↦
        Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hxy)
      refine (Set.infinite_univ.image hinj.injOn).mono ?_
      rintro z ⟨x, _, rfl⟩; exact hnorm x
    have hcop_dag : IsCoprime (paraConj a) (paraConj b) := isCoprime_paraConj_iff.mpr hcop
    have hb_dvd : b ∣ paraConj a := by
      refine hcop.symm.dvd_of_dvd_mul_left ⟨paraConj b, ?_⟩
      rw [mul_comm b, mul_comm (paraConj b), mul_comm a] at *; exact hpoly_eq
    have ha_dvd : paraConj a ∣ b := by
      have hmul : paraConj a ∣ paraConj b * b :=
        ⟨a, by rw [mul_comm (paraConj b), ← hpoly_eq, mul_comm]⟩
      exact hcop_dag.dvd_of_dvd_mul_left hmul
    rcases associated_of_dvd_dvd ha_dvd hb_dvd with ⟨u, hu⟩
    obtain ⟨u₁, hu₁⟩ := Polynomial.natDegree_eq_zero.mp
      (Polynomial.natDegree_eq_zero_of_isUnit u.isUnit)
    have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hu₁, h0, map_zero])
    set u₀ : ℂ := u₁⁻¹
    have hu₀_ne : u₀ ≠ 0 := inv_ne_zero hu₁_ne
    have hu_rel : paraConj a = Polynomial.C u₀ * b := by
      have h1 : Polynomial.C u₁ * paraConj a = b := by rw [hu₁, mul_comm]; exact hu
      have h2 := congrArg (Polynomial.C u₀ * ·) h1
      rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hu₁_ne, map_one, one_mul] at h2
    have hnorm_u : ‖u₀‖ = 1 := by
      have hx0 := congrArg (Polynomial.eval (Complex.I * (0 : ℝ))) hu_rel
      have ha_norm : ‖a.eval (Complex.I * (0 : ℝ))‖ = ‖b.eval (Complex.I * (0 : ℝ))‖ := by
        have hx := hr.2 0
        rw [ratEval_eq_eval_div, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hbin 0))] at hx
        exact hx
      simp only [Complex.ofReal_zero, mul_zero, Polynomial.eval_mul, Polynomial.eval_C]
        at hx0 ha_norm
      have ha_dag_norm : ‖(paraConj a).eval 0‖ = ‖b.eval 0‖ := by
        rw [← mul_zero Complex.I, ← Complex.ofReal_zero, eval_paraConj_imag, RCLike.star_def,
          Complex.norm_conj]
        simpa using ha_norm
      rw [hx0, norm_mul] at ha_dag_norm
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr (by simpa using hbin 0))
        (by simpa using ha_dag_norm)
    set θ := Complex.arg u₀; set c : ℂ := Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
    have hc_norm : ‖c‖ = 1 := by dsimp [c]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
    have hc_sq : c ^ 2 = u₀ := by
      have hu_exp : Complex.exp ((θ : ℂ) * Complex.I) = u₀ := by
        simpa [hnorm_u] using Complex.norm_mul_exp_arg_mul_I u₀
      calc c ^ 2 = Complex.exp (2 * (Complex.I * ((θ / 2 : ℝ) : ℂ))) := by
              rw [sq, ← Complex.exp_add, two_mul]
        _ = Complex.exp ((θ : ℂ) * Complex.I) := by congr 1; push_cast; ring
        _ = u₀ := hu_exp
    have hc_star : star c = c⁻¹ := eq_inv_of_mul_eq_one_right (by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]; norm_num)
    have hc_ratio : star c / c = u₀⁻¹ := by
      rw [hc_star, div_eq_mul_inv, ← sq, inv_pow, hc_sq]
    have ha_eq : a = Polynomial.C (star u₀) * paraConj b := by
      have h2 := congrArg paraConj hu_rel
      rwa [paraConj_paraConj, paraConj_mul, paraConj_C] at h2
    have hstar_u : star u₀ = u₀⁻¹ := eq_inv_of_mul_eq_one_right (by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_u]; norm_num)
    have hc_prod_one : star c * u₀ = c := by
      have h := congrArg (· * u₀) hc_ratio
      rw [div_mul_eq_mul_div, div_eq_iff hc_ne, inv_mul_cancel₀ hu₀_ne, one_mul] at h
      exact h
    set p : ℂ[X] := Polynomial.C c * b
    have hp_deg : p.natDegree ≤ n := (Polynomial.natDegree_C_mul_le c b).trans hrn.2
    have hp0 : p ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) hb0
    have hp_imag : ∀ x : ℝ, p.eval (Complex.I * (x : ℂ)) ≠ 0 := fun x h0 ↦ by
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero] at h0
      exact h0.elim hc_ne (hbin x)
    have hpara_p' : paraConj p = Polynomial.C c * a := by
      have hc_eq : star c = c * star u₀ := by
        calc star c = star c * (u₀ * star u₀) := by rw [hstar_u, mul_inv_cancel₀ hu₀_ne, mul_one]
          _ = (star c * u₀) * star u₀ := by ring
          _ = c * star u₀ := by rw [hc_prod_one]
      calc paraConj p = Polynomial.C (star c) * paraConj b := by simp [p, paraConj_mul, paraConj_C]
        _ = Polynomial.C c * (Polynomial.C (star u₀) * paraConj b) := by
          rw [hc_eq, Polynomial.C_mul, mul_assoc]
        _ = Polynomial.C c * a := by rw [← ha_eq]
    have hcop_p : IsCoprime (paraConj p) p := by
      rw [hpara_p']
      exact (isCoprime_mul_unit_left_left (Polynomial.isUnit_C.mpr hc_ne.isUnit) a p).mpr
        ((isCoprime_mul_unit_left_right (Polynomial.isUnit_C.mpr hc_ne.isUnit) a b).mpr hcop)
    have hr_eq : r = algebraMap ℂ[X] (RatFunc ℂ) (paraConj p) / algebraMap ℂ[X] (RatFunc ℂ) p := by
      have hc_rat_ne : RatFunc.C c ≠ (0 : RatFunc ℂ) := fun h0 ↦ by
        have := congrArg (ratEval · 0) h0; simp [hc_ne] at this
      rw [hpara_p']
      change r = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c * a) /
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c * b)
      rw [map_mul, map_mul, RatFunc.algebraMap_C, mul_div_mul_left _ _ hc_rat_ne,
        RatFunc.num_div_denom]
    exact ⟨p, hp_deg, hp0, hp_imag, hcop_p, hr_eq⟩
  · rintro ⟨p, hp_deg, hp0, -, -, rfl⟩; exact paraConj_div_mem_unitaryApproxClass hp_deg hp0

/-- The unitary best rational approximation error $E_{n,\omega}^u$ on $\mathrm{i}[-1, 1]$. -/
noncomputable def unitaryError (n : ℕ) (ω : ℝ) : ℝ :=
  sInf ((fun r ↦ imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z)) '' unitaryApproxClass n)

theorem unitaryError_def (n : ℕ) (ω : ℝ) :
    unitaryError n ω =
      sInf ((fun r ↦ imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z)) ''
        unitaryApproxClass n) := by rfl

/-- Predicate stating that `r` is a unitary best approximant of degree at most `n` to
$\mathrm{e}^{\omega z}$ on $\mathrm{i}[-1, 1]$. -/
def IsUnitaryBestApproximant (n : ℕ) (ω : ℝ) (r : RatFunc ℂ) : Prop :=
  r ∈ unitaryApproxClass n ∧
    imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) = unitaryError n ω

theorem isUnitaryBestApproximant_def (n : ℕ) (ω : ℝ) (r : RatFunc ℂ) :
    IsUnitaryBestApproximant n ω r =
      (r ∈ unitaryApproxClass n ∧
        imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) = unitaryError n ω) := by rfl

@[simp, grind =]
theorem isUnitaryBestApproximant_iff {n : ℕ} {ω : ℝ} {r : RatFunc ℂ} :
    IsUnitaryBestApproximant n ω r ↔
      r ∈ unitaryApproxClass n ∧
        imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) = unitaryError n ω := Iff.rfl

theorem unitaryError_nonneg (n : ℕ) (ω : ℝ) : 0 ≤ unitaryError n ω :=
  Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ imagUniformNorm_nonneg _

theorem unitaryError_le_of_mem {n : ℕ} {ω : ℝ} {r : RatFunc ℂ} (hr : r ∈ unitaryApproxClass n) :
    unitaryError n ω ≤ imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) :=
  csInf_le ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ imagUniformNorm_nonneg _⟩ ⟨r, hr, rfl⟩

theorem le_unitaryError_iff {n : ℕ} {ω c : ℝ} :
    c ≤ unitaryError n ω ↔
      ∀ r ∈ unitaryApproxClass n, c ≤ imagUniformNorm (fun z ↦ ratEval r z - expScaled ω z) := by
  constructor
  · exact fun hc r hr ↦ hc.trans (unitaryError_le_of_mem hr)
  · intro h; refine le_csInf ⟨_, ⟨1, one_mem_unitaryApproxClass n, rfl⟩⟩ ?_
    rintro _ ⟨r, hr, rfl⟩; exact h r hr

theorem unitaryError_le_two (n : ℕ) (ω : ℝ) : unitaryError n ω ≤ 2 := by
  refine (unitaryError_le_of_mem (one_mem_unitaryApproxClass n)).trans ?_
  rw [imagUniformNorm_le_iff (g := fun z ↦ ratEval 1 z - expScaled ω z)
    (continuousOn_imag_sub (isPoleFreeOn_one imagUnitIcc) ω)]
  intro x _
  calc ‖ratEval 1 (Complex.I * (x : ℂ)) - expScaled ω (Complex.I * (x : ℂ))‖
      ≤ ‖ratEval 1 (Complex.I * (x : ℂ))‖ + ‖expScaled ω (Complex.I * (x : ℂ))‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [ratEval_one, norm_one, norm_expScaled_imag]
    _ = 2 := by norm_num

theorem chebyshevError_le_unitaryError (n : ℕ) (ω : ℝ) :
    chebyshevError n ω ≤ unitaryError n ω := by
  rw [le_unitaryError_iff]; intro r hr
  exact chebyshevError_le_of_isPoleFreeOn hr.1
    (isPoleFreeOn_imagUnitIcc_of_mem_unitaryApproxClass hr)

end Papers.arxiv_2410_06903
