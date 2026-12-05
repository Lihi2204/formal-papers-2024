module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević, César M. Silva, Helder
   Vilarinho, "Admissibility and generalized nonuniform dichotomies for nonautonomous random
   dynamical systems", arXiv:2410.13697, https://arxiv.org/abs/2410.13697, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129441. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13697.DichotomyExamples
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Relation with Random Nonuniform $(\mu, \nu)$-Dichotomy

Formalizes Section 5 (`\label{se:mu_vs_munu}`, `main.tex` lines 1447--1674) of `arXiv:2410.13697`:
random and strong random nonuniform $(\mu, \nu)$-dichotomies, the shifted backward-estimate
equivalence of Remark 4, Example 5.1 specializations and prescribed-rate cocycles, equivalence
between strong random nonuniform $(\mu, \nu)$-dichotomies and $\mu$-dichotomies with respect to a
$\nu$-tempered Lyapunov random norm (Theorem 5.2), and an explicit two-dimensional witness under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_13697.HasRandomMuNuDichotomyOn`,
  `Papers.arxiv_2410_13697.HasRandomMuNuDichotomy`: concrete and existential predicates for
  random nonuniform $(\mu, \nu)$-dichotomies.
- `Papers.arxiv_2410_13697.muNu_unstable_est_iff_shifted`: shifted backward-estimate equivalence.
- `Papers.arxiv_2410_13697.HasStrongRandomMuNuDichotomyOn`,
  `Papers.arxiv_2410_13697.HasStrongRandomMuNuDichotomy`: strong random nonuniform
  $(\mu, \nu)$-dichotomies with forward unstable growth.
- `Papers.arxiv_2410_13697.exp_muNuDichotomy_bounds`,
  `Papers.arxiv_2410_13697.poly_muNuDichotomy_bounds`,
  `Papers.arxiv_2410_13697.log_muNuDichotomy_bounds`,
  `Papers.arxiv_2410_13697.hasStrongRandomMuNuDichotomy_prescribedCocycle`: Example 5.1
  specializations and prescribed-rate strong $(\mu, \nu)$-dichotomy cocycle.
- `Papers.arxiv_2410_13697.hasStrongRandomMuNuDichotomy_iff_muDichotomy`: bidirectional
  equivalence between strong random nonuniform $(\mu, \nu)$-dichotomies and $\mu$-dichotomies wrt
  a $\nu$-tempered random norm (`Theorem 5.2`).
- `Papers.arxiv_2410_13697.twoDim_strongRandomMuNuDichotomy_witness`: explicit two-dimensional
  witness inhabiting `HasStrongRandomMuNuDichotomy`.

## Source correspondence

- `main.tex`, lines 1447--1469 (`\label{eq:dich-mu-nu-1}`, Remark 4):
  `HasRandomMuNuDichotomyOn`, `HasRandomMuNuDichotomy`,
  `muNu_unstable_est_iff_shifted`.
- `main.tex`, lines 1495--1528 (`\label{eq:nonunif-strong-dich}`,
  Example 5.1): `HasStrongRandomMuNuDichotomyOn`, `HasStrongRandomMuNuDichotomy`,
  `exp_muNuDichotomy_bounds`, `poly_muNuDichotomy_bounds`, `log_muNuDichotomy_bounds`,
  `hasStrongRandomMuNuDichotomy_prescribedCocycle`.
- `main.tex`, lines 1529--1674 (Theorem 5.2): `hasStrongRandomMuNuDichotomy_iff_muDichotomy`.

## Formalization Notes

In Remark 4 (`main.tex` lines 1463--1469), substituting $(\ell + n, \theta^n \omega)$ removes
$n \le \ell$ and shifts $\nu_\ell^\varepsilon$ to $\nu_{\ell + n}^{\varepsilon(\ell, \omega)}$.
In Example 5.1 (`main.tex` lines 1519--1521), the backward exponential exponent is
$-\lambda(\ell, \omega) n + \ell \varepsilon(\ell, \omega)$ and the logarithmic rate with
$\nu_n \ge 1$ uses $\log(n + 3)$. See `README.md#formalization-notes` and
`Papers/arxiv_2410_13697/Errata.lean`.
-/

public section
namespace Papers.arxiv_2410_13697
open Filter MeasureTheory Set TopologicalSpace Dynamics

section Definitions
variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {θ : ℤ → Ω → Ω} {μ_meas : Measure Ω} {s : Set Ω} {hs : IsZActionInvariant θ s}
  {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)} {μ_rate ν_rate : ℕ → ℝ} {P : ℕ → ↥s → (X →L[ℝ] X)}
  {lam D eps K b gam : ℕ → ↥s → ℝ}

/-- Concrete witness predicate for a random nonuniform `(μ, ν)`-dichotomy of a linear NRDS `Φ` on a
`θ`-invariant set `s ⊆ Ω`. -/
structure HasRandomMuNuDichotomyOn [CompleteSpace X] (hs : IsZActionInvariant θ s)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate ν_rate : ℕ → ℝ) (P : ℕ → ↥s → (X →L[ℝ] X))
    (lam D eps : ℕ → ↥s → ℝ) : Prop where
  /-- Each `P ℓ ω` is a bounded linear projection on `X`. -/
  isProj : ∀ (ℓ : ℕ) (ω : ↥s), IsIdempotentElem (P ℓ ω)
  /-- Strong measurability of `ω ↦ P ℓ ω v` on `s` for every `ℓ` and `v`. -/
  stronglyMeasurable_proj : ∀ (ℓ : ℕ) (v : X), StronglyMeasurable (fun ω : ↥s ↦ P ℓ ω v)
  /-- Commutation `P_{Θ^n(ℓ, ω)} ∘ Φ(n, ℓ, ω) = Φ(n, ℓ, ω) ∘ P_{(ℓ, ω)}`. -/
  comm_proj : ∀ (n ℓ : ℕ) (ω : ↥s),
    (P (ℓ + n) (zActionRestrict hs (n : ℤ) ω)).comp (Φ n ℓ ω.1) = (Φ n ℓ ω.1).comp (P ℓ ω)
  /-- Invertibility of `Φ(n, ℓ, ω)|_{ker P_{(ℓ, ω)}}` onto `ker P_{Θ^n(ℓ, ω)}`. -/
  unstable_bij : ∀ (n ℓ : ℕ) (ω : ↥s),
    IsUnstableBijective (Φ n ℓ ω.1) (P ℓ ω) (P (ℓ + n) (zActionRestrict hs (n : ℤ) ω))
  /-- Strong measurability of `(ℓ, ω) ↦ Φ(-n, ℓ+n, θ^n ω) Q_{Θ^n(ℓ, ω)} v`. -/
  stronglyMeasurable_back : ∀ (n : ℕ) (v : X),
    StronglyMeasurable (fun p : ℕ × ↥s ↦ cocycleBack Φ hs P n p.1 p.2 v)
  /-- Forward `Θ`-invariance and measurability of `lam`. -/ rv_lam : IsSkewShiftRV hs lam
  /-- Positivity `0 < lam ℓ ω`. -/ lam_pos : ∀ (ℓ : ℕ) (ω : ↥s), 0 < lam ℓ ω
  /-- Forward `Θ`-invariance and measurability of `D`. -/ rv_D : IsSkewShiftRV hs D
  /-- Positivity `0 < D ℓ ω`. -/ D_pos : ∀ (ℓ : ℕ) (ω : ↥s), 0 < D ℓ ω
  /-- Forward `Θ`-invariance and measurability of `eps`. -/ rv_eps : IsSkewShiftRV hs eps
  /-- Positivity `0 < eps ℓ ω`. -/ eps_pos : ∀ (ℓ : ℕ) (ω : ↥s), 0 < eps ℓ ω
  /-- Forward stable operator-norm bound with nonuniform factor `(ν_rate ℓ) ^ (eps ℓ ω)`. -/
  stable_est : ∀ (n ℓ : ℕ) (ω : ↥s), ‖(Φ n ℓ ω.1).comp (P ℓ ω)‖ ≤
    D ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * (ν_rate ℓ) ^ (eps ℓ ω)
  /-- Backward unstable operator-norm bound for `n ≤ ℓ` with factor `(ν_rate ℓ) ^ (eps ℓ ω)`. -/
  unstable_est : ∀ (ℓ n : ℕ), n ≤ ℓ → ∀ (ω : ↥s), ‖cocycleBackFrom Φ hs P n ℓ ω‖ ≤
    D ℓ ω * (μ_rate ℓ / μ_rate (ℓ - n)) ^ (-lam ℓ ω) * (ν_rate ℓ) ^ (eps ℓ ω)

/-- A linear NRDS `Φ` admits a random nonuniform `(μ, ν)`-dichotomy over `(Ω, ℱ, μ_meas, θ)` if
`HasRandomMuNuDichotomyOn` holds on a `θ`-invariant set `s ⊆ Ω` of full measure. -/
def HasRandomMuNuDichotomy [CompleteSpace X] (θ : ℤ → Ω → Ω) (μ_meas : Measure Ω)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate ν_rate : ℕ → ℝ) : Prop :=
  ∃ (s : Set Ω) (hs : IsZActionInvariant θ s), μ_meas sᶜ = 0 ∧ ∃ (P : ℕ → ↥s → (X →L[ℝ] X))
    (lam D eps : ℕ → ↥s → ℝ), HasRandomMuNuDichotomyOn hs Φ μ_rate ν_rate P lam D eps
lemma hasRandomMuNuDichotomy_def [CompleteSpace X] (θ : ℤ → Ω → Ω) (μ_meas : Measure Ω)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate ν_rate : ℕ → ℝ) :
    HasRandomMuNuDichotomy θ μ_meas Φ μ_rate ν_rate ↔ ∃ (s : Set Ω) (hs : IsZActionInvariant θ s),
      μ_meas sᶜ = 0 ∧ ∃ (P : ℕ → ↥s → (X →L[ℝ] X)) (lam D eps : ℕ → ↥s → ℝ),
        HasRandomMuNuDichotomyOn hs Φ μ_rate ν_rate P lam D eps := Iff.rfl
@[simp, grind =] lemma hasRandomMuNuDichotomy_iff [CompleteSpace X] :
    HasRandomMuNuDichotomy θ μ_meas Φ μ_rate ν_rate ↔ ∃ (s : Set Ω) (hs : IsZActionInvariant θ s),
      μ_meas sᶜ = 0 ∧ ∃ (P : ℕ → ↥s → (X →L[ℝ] X)) (lam D eps : ℕ → ↥s → ℝ),
        HasRandomMuNuDichotomyOn hs Φ μ_rate ν_rate P lam D eps := Iff.rfl

/-- For forward `Θ`-invariant `lam`, `D`, and `eps`, the backward `(μ, ν)`-dichotomy bound for
`n ≤ ℓ` is equivalent to the shifted bound for all `n, ℓ : ℕ` with nonuniform factor
`(ν_rate (ℓ + n)) ^ (eps ℓ ω)`. -/
theorem muNu_unstable_est_iff_shifted (hθ : IsMeasurePreservingZAction θ μ_meas)
    (hs : IsZActionInvariant θ s) (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate ν_rate : ℕ → ℝ)
    (P : ℕ → ↥s → (X →L[ℝ] X)) (hlam : IsSkewShiftInvariant hs lam)
    (hD : IsSkewShiftInvariant hs D) (heps : IsSkewShiftInvariant hs eps) :
    (∀ (ℓ n : ℕ), n ≤ ℓ → ∀ (ω : ↥s), ‖cocycleBackFrom Φ hs P n ℓ ω‖ ≤
        D ℓ ω * (μ_rate ℓ / μ_rate (ℓ - n)) ^ (-lam ℓ ω) * (ν_rate ℓ) ^ (eps ℓ ω)) ↔
      ∀ (n ℓ : ℕ) (ω : ↥s), ‖cocycleBack Φ hs P n ℓ ω‖ ≤
        D ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * (ν_rate (ℓ + n)) ^ (eps ℓ ω) := by
  refine ⟨fun h n ℓ ω ↦ ?_, fun h ℓ n hn ω ↦ ?_⟩
  · simpa only [cocycleBackFrom_add hθ hs Φ P n ℓ ω, Nat.add_sub_cancel, hD.shift_add hθ n ℓ ω,
      hlam.shift_add hθ n ℓ ω, heps.shift_add hθ n ℓ ω] using
      h (ℓ + n) n (Nat.le_add_left n ℓ) (zActionRestrict hs (n : ℤ) ω)
  · simpa only [cocycleBack_sub hθ hs Φ P hn ω, Nat.sub_add_cancel hn, hD.shift_sub hθ hn ω,
      hlam.shift_sub hθ hn ω, heps.shift_sub hθ hn ω] using
      h n (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω)

/-- Concrete witness predicate for a strong random nonuniform `(μ, ν)`-dichotomy on `s ⊆ Ω`,
augmenting `HasRandomMuNuDichotomyOn` with positive forward `Θ`-invariant `K, b, gam` (`lam ≤ b`)
and forward unstable growth bounds. -/
structure HasStrongRandomMuNuDichotomyOn [CompleteSpace X] (hs : IsZActionInvariant θ s)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate ν_rate : ℕ → ℝ) (P : ℕ → ↥s → (X →L[ℝ] X))
    (lam D eps K b gam : ℕ → ↥s → ℝ) : Prop
    extends HasRandomMuNuDichotomyOn hs Φ μ_rate ν_rate P lam D eps where
  /-- Forward `Θ`-invariance and measurability of `K`. -/ rv_K : IsSkewShiftRV hs K
  /-- Positivity `0 < K ℓ ω`. -/ K_pos : ∀ (ℓ : ℕ) (ω : ↥s), 0 < K ℓ ω
  /-- Forward `Θ`-invariance and measurability of `b`. -/ rv_b : IsSkewShiftRV hs b
  /-- Exponent dominance `lam ℓ ω ≤ b ℓ ω`. -/ lam_le_b : ∀ (ℓ : ℕ) (ω : ↥s), lam ℓ ω ≤ b ℓ ω
  /-- Forward `Θ`-invariance and measurability of `gam`. -/ rv_gam : IsSkewShiftRV hs gam
  /-- Positivity `0 < gam ℓ ω`. -/ gam_pos : ∀ (ℓ : ℕ) (ω : ↥s), 0 < gam ℓ ω
  /-- Forward unstable operator-norm growth bound. -/
  unstable_growth_est : ∀ (n ℓ : ℕ) (ω : ↥s),
    ‖(Φ n ℓ ω.1).comp (ContinuousLinearMap.id ℝ X - P ℓ ω)‖ ≤
      K ℓ ω * (μ_rate (ℓ + n) / μ_rate ℓ) ^ (b ℓ ω) * (ν_rate ℓ) ^ (gam ℓ ω)
lemma HasStrongRandomMuNuDichotomyOn.b_pos [CompleteSpace X]
    (hd : HasStrongRandomMuNuDichotomyOn hs Φ μ_rate ν_rate P lam D eps K b gam) (ℓ : ℕ) (ω : ↥s) :
    0 < b ℓ ω := (hd.lam_pos ℓ ω).trans_le (hd.lam_le_b ℓ ω)

/-- A linear NRDS `Φ` admits a strong random nonuniform `(μ, ν)`-dichotomy over `(Ω, ℱ, μ_meas, θ)`
if `HasStrongRandomMuNuDichotomyOn` holds on a `θ`-invariant set `s ⊆ Ω` of full measure. -/
def HasStrongRandomMuNuDichotomy [CompleteSpace X] (θ : ℤ → Ω → Ω) (μ_meas : Measure Ω)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate ν_rate : ℕ → ℝ) : Prop :=
  ∃ (s : Set Ω) (hs : IsZActionInvariant θ s), μ_meas sᶜ = 0 ∧ ∃ (P : ℕ → ↥s → (X →L[ℝ] X))
    (lam D eps K b gam : ℕ → ↥s → ℝ),
      HasStrongRandomMuNuDichotomyOn hs Φ μ_rate ν_rate P lam D eps K b gam
lemma hasStrongRandomMuNuDichotomy_def [CompleteSpace X] (θ : ℤ → Ω → Ω) (μ_meas : Measure Ω)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μ_rate ν_rate : ℕ → ℝ) :
    HasStrongRandomMuNuDichotomy θ μ_meas Φ μ_rate ν_rate ↔ ∃ (s : Set Ω)
      (hs : IsZActionInvariant θ s), μ_meas sᶜ = 0 ∧ ∃ (P : ℕ → ↥s → (X →L[ℝ] X))
        (lam D eps K b gam : ℕ → ↥s → ℝ),
          HasStrongRandomMuNuDichotomyOn hs Φ μ_rate ν_rate P lam D eps K b gam := Iff.rfl
@[simp, grind =] lemma hasStrongRandomMuNuDichotomy_iff [CompleteSpace X] :
    HasStrongRandomMuNuDichotomy θ μ_meas Φ μ_rate ν_rate ↔ ∃ (s : Set Ω)
      (hs : IsZActionInvariant θ s), μ_meas sᶜ = 0 ∧ ∃ (P : ℕ → ↥s → (X →L[ℝ] X))
        (lam D eps K b gam : ℕ → ↥s → ℝ),
          HasStrongRandomMuNuDichotomyOn hs Φ μ_rate ν_rate P lam D eps K b gam := Iff.rfl
/-- Every strong random nonuniform `(μ, ν)`-dichotomy induces a random nonuniform
`(μ, ν)`-dichotomy. -/
theorem HasStrongRandomMuNuDichotomy.hasRandomMuNuDichotomy [CompleteSpace X] :
    HasStrongRandomMuNuDichotomy θ μ_meas Φ μ_rate ν_rate →
      HasRandomMuNuDichotomy θ μ_meas Φ μ_rate ν_rate :=
  fun ⟨s, hs, hnull, P, lam, D, eps, _, _, _, hd⟩ ↦ ⟨s, hs, hnull, P, lam, D, eps, hd.1⟩
/-- Exponential random nonuniform dichotomy specialization: taking `μ_n = ν_n = exp n` yields factor
`D(ℓ, ω) * exp (-λ(ℓ, ω) n + ℓ ε(ℓ, ω))` in both bounds. -/
theorem exp_muNuDichotomy_bounds [CompleteSpace X]
    (hd : HasRandomMuNuDichotomyOn hs Φ discreteExpRate discreteExpRate P lam D eps) :
    (∀ (n ℓ : ℕ) (ω : ↥s), ‖(Φ n ℓ ω.1).comp (P ℓ ω)‖ ≤
      D ℓ ω * Real.exp (-lam ℓ ω * (n : ℝ) + (ℓ : ℝ) * eps ℓ ω)) ∧
    ∀ (ℓ n : ℕ), n ≤ ℓ → ∀ (ω : ↥s), ‖cocycleBackFrom Φ hs P n ℓ ω‖ ≤
      D ℓ ω * Real.exp (-lam ℓ ω * (n : ℝ) + (ℓ : ℝ) * eps ℓ ω) := by
  have hexp (a b ℓ : ℕ) (l e : ℝ) : (discreteExpRate a / discreteExpRate b) ^ (-l) *
      (discreteExpRate ℓ) ^ e = Real.exp (-l * ((a : ℝ) - (b : ℝ)) + (ℓ : ℝ) * e) := by
    simp only [discreteExpRate_apply, ← Real.exp_sub, ← Real.exp_mul, ← Real.exp_add]; ring_nf
  refine ⟨fun n ℓ ω ↦ ?_, fun ℓ n hn ω ↦ ?_⟩
  · have h := hexp (ℓ + n) ℓ ℓ (lam ℓ ω) (eps ℓ ω); rw [Nat.cast_add, add_sub_cancel_left] at h
    simpa only [mul_assoc, h] using hd.stable_est n ℓ ω
  · have h := hexp ℓ (ℓ - n) ℓ (lam ℓ ω) (eps ℓ ω); rw [Nat.cast_sub hn, sub_sub_cancel] at h
    simpa only [mul_assoc, h] using hd.unstable_est ℓ n hn ω
/-- Polynomial random nonuniform dichotomy specialization with `μ_n = ν_n = n + 1`. -/
theorem poly_muNuDichotomy_bounds [CompleteSpace X]
    (hd : HasRandomMuNuDichotomyOn hs Φ discretePolyRate discretePolyRate P lam D eps) :
    (∀ (n ℓ : ℕ) (ω : ↥s), ‖(Φ n ℓ ω.1).comp (P ℓ ω)‖ ≤
      D ℓ ω * (((ℓ : ℝ) + (n : ℝ) + 1) / ((ℓ : ℝ) + 1)) ^ (-lam ℓ ω) * ((ℓ : ℝ) + 1) ^ (eps ℓ ω)) ∧
    ∀ (ℓ n : ℕ), n ≤ ℓ → ∀ (ω : ↥s), ‖cocycleBackFrom Φ hs P n ℓ ω‖ ≤ D ℓ ω *
      (((ℓ : ℝ) + 1) / (((ℓ - n : ℕ) : ℝ) + 1)) ^ (-lam ℓ ω) * ((ℓ : ℝ) + 1) ^ (eps ℓ ω) :=
  ⟨fun n ℓ ω ↦ by simpa [discretePolyRate_apply, Nat.cast_add] using hd.stable_est n ℓ ω,
   fun ℓ n hn ω ↦ by simpa [discretePolyRate_apply] using hd.unstable_est ℓ n hn ω⟩
/-- Shifted logarithmic random nonuniform dichotomy specialization with `μ_n = ν_n = log (n + 3)`
(`logShiftThreeRate`, satisfying `1 ≤ logShiftThreeRate n`). -/
theorem log_muNuDichotomy_bounds [CompleteSpace X]
    (hd : HasRandomMuNuDichotomyOn hs Φ logShiftThreeRate logShiftThreeRate P lam D eps) :
    (∀ (n ℓ : ℕ) (ω : ↥s), ‖(Φ n ℓ ω.1).comp (P ℓ ω)‖ ≤ D ℓ ω *
      (Real.log ((ℓ : ℝ) + (n : ℝ) + 3) / Real.log ((ℓ : ℝ) + 3)) ^ (-lam ℓ ω) *
        (Real.log ((ℓ : ℝ) + 3)) ^ (eps ℓ ω)) ∧
    ∀ (ℓ n : ℕ), n ≤ ℓ → ∀ (ω : ↥s), ‖cocycleBackFrom Φ hs P n ℓ ω‖ ≤ D ℓ ω *
      (Real.log ((ℓ : ℝ) + 3) / Real.log (((ℓ - n : ℕ) : ℝ) + 3)) ^ (-lam ℓ ω) *
        (Real.log ((ℓ : ℝ) + 3)) ^ (eps ℓ ω) :=
  ⟨fun n ℓ ω ↦ by simpa [logShiftThreeRate_apply, Nat.cast_add] using hd.stable_est n ℓ ω,
   fun ℓ n hn ω ↦ by simpa [logShiftThreeRate_apply] using hd.unstable_est ℓ n hn ω⟩
end Definitions

section EquivalenceTheorem
private noncomputable def diteSubtype {Ω : Type*} (s : Set Ω) (g : ↥s → ℝ) (c : ℝ) (ω : Ω) : ℝ := by
  classical exact if hω : ω ∈ s then g ⟨ω, hω⟩ else c
private lemma measurable_diteSubtype {Ω : Type*} [MeasurableSpace Ω] {s : Set Ω}
    (hs : MeasurableSet s) {g : ↥s → ℝ} (hg : Measurable g) (c : ℝ) :
    Measurable (diteSubtype s g c) := by
  classical intro t ht
  suffices diteSubtype s g c ⁻¹' t =
      ((Subtype.val : ↥s → Ω) '' (g ⁻¹' t)) ∪ (sᶜ ∩ (fun _ : Ω ↦ c) ⁻¹' t) by
    rw [this]; exact (hs.subtype_image (hg ht)).union (hs.compl.inter (measurable_const ht))
  ext ω; by_cases hω : ω ∈ s <;> simp only [diteSubtype, mem_preimage, mem_union, mem_image,
    mem_inter_iff, mem_compl_iff, hω, not_true_eq_false, not_false_eq_true, false_and, true_and,
    or_false, dite_true, dite_false]
  exacts [⟨fun h ↦ ⟨⟨ω, hω⟩, h, rfl⟩, fun ⟨⟨_, _⟩, hx, hv⟩ ↦ by subst hv; exact hx⟩,
    ⟨Or.inr, fun h ↦ h.elim (fun ⟨x, _, hx⟩ ↦ (hω (hx ▸ x.2)).elim) id⟩]
private lemma div_rpow_split {μr : ℕ → ℝ} (hμ : IsGrowthRate μr) (a b c : ℕ) (x : ℝ) :
    (μr a / μr c) ^ x = (μr a / μr b) ^ x * (μr b / μr c) ^ x := by
  rw [← Real.mul_rpow (hμ.div_pos a b).le (hμ.div_pos b c).le, div_mul_div_cancel₀ (hμ.ne_zero b)]
private lemma op_mul_rpow_le {A d r e f : ℝ} (hr : 0 < r) (h : A ≤ d * r ^ (-e) * f) :
    A * r ^ e ≤ d * f := by
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr.le _)).trans_eq ?_
  rw [show (d * r ^ (-e) * f) * r ^ e = (d * f) * (r ^ (-e) * r ^ e) by ring, ← Real.rpow_add hr,
    neg_add_cancel, Real.rpow_zero, mul_one]
private lemma norm_mul_le_mul {X : Type*} [SeminormedAddCommGroup X] {v : X} {c₁ R c₂ : ℝ}
    (h : c₁ ≤ R * c₂) : ‖v‖ * c₁ ≤ R * (‖v‖ * c₂) := by
  rw [← mul_assoc, mul_comm R, mul_assoc]; exact mul_le_mul_of_nonneg_left h (norm_nonneg v)
private noncomputable def uWt {α : Type*} (μr : ℕ → ℝ) (lam b : ℕ → α → ℝ) (t ℓ : ℕ) (ω : α) : ℝ :=
  if t ≤ ℓ then (μr ℓ / μr t) ^ (lam ℓ ω) else (μr t / μr ℓ) ^ (-b ℓ ω)
private lemma restrict_skewShiftRV {Ω : Type*} [MeasurableSpace Ω] {θ : ℤ → Ω → Ω} {s s' : Set Ω}
    {hs : IsZActionInvariant θ s} {hs' : IsZActionInvariant θ s'} (hsub : s ⊆ s')
    {f : ℕ → ↥s' → ℝ} (hf : IsSkewShiftRV hs' f) :
    IsSkewShiftRV hs (fun ℓ ω ↦ f ℓ ⟨ω.1, hsub ω.2⟩) :=
  isSkewShiftRV_iff.mpr ⟨hf.measurable_uncurry.comp (Measurable.prodMk measurable_fst
    measurable_snd.subtype_val.subtype_mk), isSkewShiftInvariant_iff.mpr fun ℓ ω ↦ by
      have h := isSkewShiftInvariant_iff.mp hf.invariant ℓ ⟨ω.1, hsub ω.2⟩
      rwa [show zActionRestrict hs' (ℓ : ℤ) ⟨ω.1, hsub ω.2⟩ =
        ⟨(zActionRestrict hs (ℓ : ℤ) ω).1, hsub (zActionRestrict hs (ℓ : ℤ) ω).2⟩ from
        Subtype.ext (by simp [coe_zActionRestrict])] at h⟩

section NormedHelpers
variable {Ω X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
private noncomputable def sLyap {s : Set Ω} (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μr : ℕ → ℝ)
    (P : ℕ → ↥s → (X →L[ℝ] X)) (lam : ℕ → ↥s → ℝ) (ℓ : ℕ) (ω : ↥s) (v : X) : ℝ :=
  ⨆ n : ℕ, ‖((Φ n ℓ ω.1).comp (P ℓ ω)) v‖ * (μr (ℓ + n) / μr ℓ) ^ (lam ℓ ω)
private structure SupSeminorm {ι : Type*} (T : ι → (X →L[ℝ] X)) (c : ι → ℝ) (B : ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ ⨆ i, ‖T i v‖ * c i
  bdd : ∀ v, BddAbove (range fun i ↦ ‖T i v‖ * c i)
  sup_le : ∀ v, (⨆ i, ‖T i v‖ * c i) ≤ B * ‖v‖
  add_le : ∀ u v, (⨆ i, ‖T i (u + v)‖ * c i) ≤ (⨆ i, ‖T i u‖ * c i) + ⨆ i, ‖T i v‖ * c i
  smul_eq : ∀ (a : ℝ) (v : X), (⨆ i, ‖T i (a • v)‖ * c i) = ‖a‖ * ⨆ i, ‖T i v‖ * c i
private lemma supSeminorm_of_opNorm {ι : Type*} [Nonempty ι] (T : ι → (X →L[ℝ] X)) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) {B : ℝ} (hB : ∀ i, ‖T i‖ * c i ≤ B) : SupSeminorm T c B := by
  have hterm (i : ι) (v : X) : ‖T i v‖ * c i ≤ B * ‖v‖ :=
    (mul_le_mul_of_nonneg_right ((T i).le_opNorm v) (hc i)).trans
      (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (hB i) (norm_nonneg v))
  have hbdd (v : X) : BddAbove (range fun i ↦ ‖T i v‖ * c i) :=
    ⟨B * ‖v‖, by rintro _ ⟨i, rfl⟩; exact hterm i v⟩
  refine ⟨fun _ ↦ Real.iSup_nonneg fun i ↦ mul_nonneg (norm_nonneg _) (hc i), hbdd,
    fun v ↦ ciSup_le (fun i ↦ hterm i v), fun u v ↦ ciSup_le fun i ↦ ?_, fun a v ↦ by
      simp only [map_smul, norm_smul, mul_assoc, ← Real.mul_iSup_of_nonneg (norm_nonneg a)]⟩
  calc ‖T i (u + v)‖ * c i ≤ (‖T i u‖ + ‖T i v‖) * c i :=
        mul_le_mul_of_nonneg_right (by rw [map_add]; exact norm_add_le _ _) (hc i)
    _ ≤ _ := by rw [add_mul]; exact add_le_add (le_ciSup (hbdd u) i) (le_ciSup (hbdd v) i)
private lemma opNorm_of_norm_sandwich {T : X →L[ℝ] X} {N₁ N₂ : X → ℝ} {c K₁ : ℝ} (hc : 0 ≤ c)
    (hK₁ : 0 ≤ K₁) (hlow : ∀ v, ‖T v‖ ≤ N₂ (T v)) (hest : ∀ v, N₂ (T v) ≤ c * N₁ v)
    (hhigh : ∀ v, N₁ v ≤ K₁ * ‖v‖) : ‖T‖ ≤ c * K₁ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc hK₁) fun v ↦ ((hlow v).trans (hest v)).trans
    ((mul_le_mul_of_nonneg_left (hhigh v) hc).trans_eq (mul_assoc c K₁ ‖v‖).symm)
private lemma isProj_apply {P : X →L[ℝ] X} (hP : IsIdempotentElem P) (v : X) : P (P v) = P v :=
  DFunLike.congr_fun hP.eq v
variable [MeasurableSpace Ω]
private noncomputable def diteRandomNorm {s : Set Ω} (hs : MeasurableSet s) (f : ℕ → ↥s → X → ℝ)
    (hf_add : ∀ ℓ ω u v, f ℓ ω (u + v) ≤ f ℓ ω u + f ℓ ω v)
    (hf_smul : ∀ ℓ ω (a : ℝ) v, f ℓ ω (a • v) = ‖a‖ * f ℓ ω v) {B : ℕ → ↥s → ℝ}
    (hB_pos : ∀ ℓ ω, 0 < B ℓ ω) (hf_bds : ∀ ℓ ω v, ‖v‖ ≤ f ℓ ω v ∧ f ℓ ω v ≤ B ℓ ω * ‖v‖)
    (hf_meas : ∀ ℓ v, Measurable fun ω : ↥s ↦ f ℓ ω v) : RandomNorm ℝ Ω X := by
  classical refine ⟨fun ℓ ω v ↦ diteSubtype s (fun ωs ↦ f ℓ ωs v) ‖v‖ ω, isRandomNorm_iff.mpr
    ⟨fun ℓ ω v ↦ ?_, fun ℓ ω u v ↦ ?_, fun ℓ ω a v ↦ ?_, fun ℓ ω ↦ ?_, fun v ↦
      measurable_from_prod_countable_right fun ℓ ↦ measurable_diteSubtype hs (hf_meas ℓ v) ‖v‖⟩⟩
  · by_cases hω : ω ∈ s <;> simp only [diteSubtype, hω, dite_true, dite_false]
    exacts [(norm_nonneg v).trans (hf_bds ℓ ⟨ω, hω⟩ v).1, norm_nonneg v]
  · by_cases hω : ω ∈ s <;> simp only [diteSubtype, hω, dite_true, dite_false]
    exacts [hf_add ℓ ⟨ω, hω⟩ u v, norm_add_le u v]
  · by_cases hω : ω ∈ s <;> simp only [diteSubtype, hω, dite_true, dite_false]
    exacts [hf_smul ℓ ⟨ω, hω⟩ a v, norm_smul a v]
  · by_cases hω : ω ∈ s
    · refine ⟨1, zero_lt_one, B ℓ ⟨ω, hω⟩, hB_pos ℓ ⟨ω, hω⟩, fun v ↦ ?_⟩
      simp only [diteSubtype, hω, dite_true, one_mul]; exact hf_bds ℓ ⟨ω, hω⟩ v
    · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun v ↦ by simp [diteSubtype, hω]⟩
private noncomputable def uOp {θ : ℤ → Ω → Ω} {s : Set Ω} (hs : IsZActionInvariant θ s)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (P : ℕ → ↥s → (X →L[ℝ] X)) (t ℓ : ℕ) (ω : ↥s) : X →L[ℝ] X :=
  if t ≤ ℓ then cocycleBackFrom Φ hs P (ℓ - t) ℓ ω
  else (Φ (t - ℓ) ℓ ω.1).comp (ContinuousLinearMap.id ℝ X - P ℓ ω)
private noncomputable def uLyap {θ : ℤ → Ω → Ω} {s : Set Ω} (hs : IsZActionInvariant θ s)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μr : ℕ → ℝ) (P : ℕ → ↥s → (X →L[ℝ] X)) (lam b : ℕ → ↥s → ℝ)
    (ℓ : ℕ) (ω : ↥s) (v : X) : ℝ := ⨆ t : ℕ, ‖uOp hs Φ P t ℓ ω v‖ * uWt μr lam b t ℓ ω
private noncomputable def lyapOn {θ : ℤ → Ω → Ω} {s : Set Ω} (hs : IsZActionInvariant θ s)
    (Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)) (μr : ℕ → ℝ) (P : ℕ → ↥s → (X →L[ℝ] X)) (lam b : ℕ → ↥s → ℝ)
    (ℓ : ℕ) (ω : ↥s) (v : X) : ℝ := sLyap Φ μr P lam ℓ ω v + uLyap hs Φ μr P lam b ℓ ω v

/-- Equivalence between strong random nonuniform `(μ, ν)`-dichotomies and `μ`-dichotomies: a
linear NRDS `Φ` admits a strong random nonuniform `(μ, ν)`-dichotomy if and only if it admits a
`μ`-dichotomy with respect to a random norm `N` tempered by `ν` (`‖v‖ ≤ N ℓ ω v ≤ K̄ ν_ℓ^{ε̄} ‖v‖`)
together with bounded `μ`-growth (`HasBoundedGrowthOn`) on a `θ`-invariant set of full measure. -/
theorem hasStrongRandomMuNuDichotomy_iff_muDichotomy [CompleteSpace X] {θ : ℤ → Ω → Ω}
    {μ_meas : Measure Ω} (hMDS : IsMetricDynamicalSystem θ μ_meas) {Φ : ℕ → ℕ → Ω → (X →L[ℝ] X)}
    (hΦ : IsLinearNRDS θ Φ) {μ_rate ν_rate : ℕ → ℝ} (hμ : IsGrowthRate μ_rate)
    (hν : IsGrowthRate ν_rate) (hν_ge_one : ∀ n : ℕ, 1 ≤ ν_rate n) :
    HasStrongRandomMuNuDichotomy θ μ_meas Φ μ_rate ν_rate ↔
      ∃ N : RandomNorm ℝ Ω X, HasMuDichotomy θ μ_meas Φ μ_rate N ∧
        ∃ (s : Set Ω) (hs : IsZActionInvariant θ s), μ_meas sᶜ = 0 ∧
          (∃ barK barEps : ℕ → ↥s → ℝ, IsSkewShiftRV hs barK ∧ (∀ (ℓ : ℕ) (ω : ↥s), 0 < barK ℓ ω) ∧
            IsSkewShiftRV hs barEps ∧ (∀ (ℓ : ℕ) (ω : ↥s), 0 < barEps ℓ ω) ∧
            ∀ (ℓ : ℕ) (ω : ↥s) (v : X),
              ‖v‖ ≤ N ℓ ω.1 v ∧ N ℓ ω.1 v ≤ barK ℓ ω * (ν_rate ℓ) ^ (barEps ℓ ω) * ‖v‖) ∧
          ∃ barLam M : ℕ → ↥s → ℝ, HasBoundedGrowthOn hs Φ μ_rate N barLam M := by
  have hθ := hMDS.zAction; have hμ0 (a b : ℕ) (e : ℝ) : 0 ≤ (μ_rate a / μ_rate b) ^ e :=
    Real.rpow_nonneg (hμ.div_pos a b).le e
  refine ⟨fun ⟨s, hs, hs_null, P, lam, D, eps, K, b, gam, hd⟩ ↦ ?_,
    fun ⟨N, hmu_dich, s₁, hs₁, hs₁_null, hLN1, hbg⟩ ↦ ?_⟩
  · have hbij {n ℓ : ℕ} (hn : n ≤ ℓ) (ω : ↥s) : IsUnstableBijective
        (Φ n (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω).1)
        (P (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω)) (P ℓ ω) := by
      simpa only [Nat.sub_add_cancel hn, zActionRestrict_self_neg hθ] using
        hd.unstable_bij n (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω)
    have huO_P (t ℓ : ℕ) (ω : ↥s) (v : X) : uOp hs Φ P t ℓ ω (P ℓ ω v) = 0 := by
      by_cases ht : t ≤ ℓ <;> simp only [uOp, ht, ↓reduceIte, cocycleBackFrom_def]
      exacts [unstableBackOp_comp_proj (hd.isProj ℓ ω) (hbij (Nat.sub_le ℓ t) ω) v,
        by simp [isProj_apply (hd.isProj ℓ ω) v]]
    have huO_f (t n ℓ : ℕ) (ω : ↥s) (v : X) : uOp hs Φ P t (ℓ + n)
        (zActionRestrict hs (n : ℤ) ω) (Φ n ℓ ω.1 (v - P ℓ ω v)) = uOp hs Φ P t ℓ ω v := by
      set ω' := zActionRestrict hs (n : ℤ) ω; set u := v - P ℓ ω v; set z := Φ n ℓ ω.1 u
      have hPu : P ℓ ω u = 0 := by dsimp [u]; rw [map_sub, isProj_apply (hd.isProj ℓ ω) v, sub_self]
      have hzP : P (ℓ + n) ω' z = 0 := by
        simpa [z, ω', hPu] using DFunLike.congr_fun (hd.comm_proj n ℓ ω) u
      by_cases htn : t ≤ ℓ + n
      · symm; simp only [uOp, htn, ↓reduceIte, cocycleBackFrom_def]
        rw [eq_unstableBackOp_iff (hd.isProj (ℓ + n) ω') (hbij (Nat.sub_le _ _) ω'),
          show (ℓ + n) - ((ℓ + n) - t) = t by omega, hzP, sub_zero]
        set ω_t := zActionRestrict hs (-(((ℓ + n) - t : ℕ) : ℤ)) ω'
        have hωt (k : ℤ) (hk : -(((ℓ + n) - t : ℕ) : ℤ) + (n : ℤ) = k) :
            ω_t = zActionRestrict hs k ω :=
          Subtype.ext (by simp [ω_t, ω', coe_zActionRestrict, ← hθ.add_apply, hk])
        by_cases ht : t ≤ ℓ
        · rw [hωt (-((ℓ - t : ℕ) : ℤ)) (by omega)]; simp only [ht, ↓reduceIte, Nat.sub_sub_self ht]
          have hp := proj_unstableBackOp (hd.isProj ℓ ω) (hbij (Nat.sub_le ℓ t) ω) v
          have ha := apply_unstableBackOp (hd.isProj ℓ ω) (hbij (Nat.sub_le ℓ t) ω) v
          rw [Nat.sub_sub_self ht] at hp ha; refine ⟨hp, ?_⟩
          rw [show (ℓ + n) - t = n + (ℓ - t) by omega, hΦ.add_apply n (ℓ - t) t,
            show t + (ℓ - t) = ℓ by omega, ha, coe_zActionRestrict, hθ.apply_neg_self]
        · simp only [ht, ↓reduceIte]; have hωt' := hωt ((t - ℓ : ℕ) : ℤ) (by omega)
          change P t ω_t (Φ (t - ℓ) ℓ ω.1 u) = 0 ∧ Φ ((ℓ + n) - t) t ω_t.1 (Φ (t - ℓ) ℓ ω.1 u) = z
          refine ⟨by have hc := DFunLike.congr_fun (hd.comm_proj (t - ℓ) ℓ ω) u
                     rw [hωt', show t = ℓ + (t - ℓ) by omega]; simpa [hPu] using hc, ?_⟩
          have hc := hΦ.add_apply ((ℓ + n) - t) (t - ℓ) ℓ ω.1 u
          rw [show ((ℓ + n) - t) + (t - ℓ) = n by omega, show ℓ + (t - ℓ) = t by omega,
            ← coe_zActionRestrict hs ((t - ℓ : ℕ) : ℤ) ω, ← hωt'] at hc; exact hc.symm
      · have ht : ¬ t ≤ ℓ := by omega
        simp only [uOp, htn, ht, ↓reduceIte]
        change Φ (t - (ℓ + n)) (ℓ + n) ω'.1 (z - P (ℓ + n) ω' z) = Φ (t - ℓ) ℓ ω.1 u
        rw [hzP, sub_zero]; dsimp [z, ω']; rw [coe_zActionRestrict, ← hΦ.add_apply,
          show (t - (ℓ + n)) + n = t - ℓ by omega]
    have huO_b {n ℓ : ℕ} (hn : n ≤ ℓ) (t : ℕ) (ω : ↥s) (v : X) : uOp hs Φ P t (ℓ - n)
        (zActionRestrict hs (-(n : ℤ)) ω) (cocycleBackFrom Φ hs P n ℓ ω v) =
          uOp hs Φ P t ℓ ω v := by
      set ωm := zActionRestrict hs (-(n : ℤ)) ω; set w := cocycleBackFrom Φ hs P n ℓ ω v
      have hwP : P (ℓ - n) ωm w = 0 := by
        simpa [w, ωm, cocycleBackFrom_def] using proj_unstableBackOp (hd.isProj ℓ ω) (hbij hn ω) v
      have hf := huO_f t n (ℓ - n) ωm w
      rw [Nat.sub_add_cancel hn, zActionRestrict_self_neg hθ, hwP, sub_zero] at hf
      have hTw : Φ n (ℓ - n) ωm.1 w = v - P ℓ ω v := by
        simpa [w, ωm, cocycleBackFrom_def] using apply_unstableBackOp (hd.isProj ℓ ω) (hbij hn ω) v
      rw [← hf, hTw, map_sub, huO_P, sub_zero]
    have huW_f (t n ℓ : ℕ) (ω : ↥s) : uWt μ_rate lam b t (ℓ + n) (zActionRestrict hs (n : ℤ) ω) ≤
        (μ_rate (ℓ + n) / μ_rate ℓ) ^ (b ℓ ω) * uWt μ_rate lam b t ℓ ω := by
      simp only [uWt, hd.rv_lam.shift_add hθ n ℓ ω, hd.rv_b.shift_add hθ n ℓ ω]
      by_cases htn : t ≤ ℓ + n
      · by_cases ht : t ≤ ℓ <;> simp only [htn, ht, ↓reduceIte]
        · rw [div_rpow_split hμ (ℓ + n) ℓ t (lam ℓ ω)]; exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div_of_le (Nat.le_add_right ℓ n))
              (hd.lam_le_b ℓ ω)) (hμ0 _ _ _)
        · refine (Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div_of_le htn)
            (hd.lam_le_b ℓ ω)).trans_eq ?_; rw [div_rpow_split hμ (ℓ + n) ℓ t (b ℓ ω),
            ← inv_div (μ_rate t) (μ_rate ℓ), Real.inv_rpow (hμ.div_pos t ℓ).le,
            ← Real.rpow_neg (hμ.div_pos t ℓ).le]
      · have ht : ¬ t ≤ ℓ := by omega
        simp only [htn, ht, ↓reduceIte]; rw [div_rpow_split hμ t (ℓ + n) ℓ (-b ℓ ω),
          mul_comm ((μ_rate t / μ_rate (ℓ + n)) ^ _), ← mul_assoc,
          ← Real.rpow_add (hμ.div_pos (ℓ + n) ℓ), add_neg_cancel, Real.rpow_zero, one_mul]
    have huW_b {n ℓ : ℕ} (hn : n ≤ ℓ) (t : ℕ) (ω : ↥s) :
        uWt μ_rate lam b t (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω) ≤
          (μ_rate ℓ / μ_rate (ℓ - n)) ^ (-lam ℓ ω) * uWt μ_rate lam b t ℓ ω := by
      simp only [uWt, hd.rv_lam.shift_sub hθ hn ω, hd.rv_b.shift_sub hθ hn ω]
      by_cases htn : t ≤ ℓ - n
      · have ht : t ≤ ℓ := by omega
        simp only [htn, ht, ↓reduceIte]; rw [div_rpow_split hμ ℓ (ℓ - n) t (lam ℓ ω), ← mul_assoc,
          ← Real.rpow_add (hμ.div_pos ℓ (ℓ - n)), neg_add_cancel, Real.rpow_zero, one_mul]
      · by_cases ht : t ≤ ℓ <;> simp only [htn, ht, ↓reduceIte]
        · refine (Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div_of_le (by omega))
            (neg_le_neg (hd.lam_le_b ℓ ω))).trans_eq ?_
          rw [div_rpow_split hμ ℓ t (ℓ - n) (-lam ℓ ω), mul_assoc,
            mul_comm _ ((μ_rate ℓ / μ_rate t) ^ _), ← mul_assoc,
            ← Real.rpow_add (hμ.div_pos ℓ t), neg_add_cancel, Real.rpow_zero, one_mul]
        · rw [div_rpow_split hμ t ℓ (ℓ - n) (-b ℓ ω), mul_comm]; exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div_of_le (Nat.sub_le ℓ n))
              (neg_le_neg (hd.lam_le_b ℓ ω))) (hμ0 _ _ _)
    have hsP (ℓ : ℕ) (ω : ↥s) : SupSeminorm (fun n : ℕ ↦ (Φ n ℓ ω.1).comp (P ℓ ω))
        (fun n ↦ (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ω)) (D ℓ ω * (ν_rate ℓ) ^ (eps ℓ ω)) :=
      supSeminorm_of_opNorm _ (fun _ ↦ hμ0 _ _ _) fun n ↦
        op_mul_rpow_le (hμ.div_pos _ _) (hd.stable_est n ℓ ω)
    have huP (ℓ : ℕ) (ω : ↥s) : SupSeminorm (fun t : ℕ ↦ uOp hs Φ P t ℓ ω)
        (fun t ↦ uWt μ_rate lam b t ℓ ω)
        ((D ℓ ω + K ℓ ω) * (ν_rate ℓ) ^ (max (eps ℓ ω) (gam ℓ ω))) := by
      have hcap {c e : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ D ℓ ω + K ℓ ω)
          (he : e ≤ max (eps ℓ ω) (gam ℓ ω)) :
          c * (ν_rate ℓ) ^ e ≤ (D ℓ ω + K ℓ ω) * (ν_rate ℓ) ^ (max (eps ℓ ω) (gam ℓ ω)) :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hν_ge_one ℓ) he) hc0).trans
          (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (zero_le_one.trans (hν_ge_one ℓ)) _))
      refine supSeminorm_of_opNorm _ (fun t ↦ by by_cases ht : t ≤ ℓ <;> simp [uWt, ht, hμ0])
        fun t ↦ ?_
      by_cases ht : t ≤ ℓ <;> simp only [uOp, uWt, ht, ↓reduceIte]
      · have hg := hd.unstable_est ℓ (ℓ - t) (Nat.sub_le ℓ t) ω; rw [Nat.sub_sub_self ht] at hg
        exact (op_mul_rpow_le (hμ.div_pos ℓ t) hg).trans
          (hcap (hd.D_pos ℓ ω).le (by linarith [hd.K_pos ℓ ω]) (le_max_left _ _))
      · have hg := hd.unstable_growth_est (t - ℓ) ℓ ω
        rw [show ℓ + (t - ℓ) = t by omega, ← neg_neg (b ℓ ω)] at hg
        exact (op_mul_rpow_le (hμ.div_pos t ℓ) hg).trans
          (hcap (hd.K_pos ℓ ω).le (by linarith [hd.D_pos ℓ ω]) (le_max_right _ _))
    have hBds (ℓ : ℕ) (ω : ↥s) (v : X) : ‖v‖ ≤ lyapOn hs Φ μ_rate P lam b ℓ ω v ∧
        lyapOn hs Φ μ_rate P lam b ℓ ω v ≤
          (2 * D ℓ ω + K ℓ ω) * (ν_rate ℓ) ^ (max (eps ℓ ω) (gam ℓ ω)) * ‖v‖ := by
      have hPv : ‖P ℓ ω v‖ ≤ sLyap Φ μ_rate P lam ℓ ω v := by
        simpa [sLyap, hΦ.zero_apply, div_self (hμ.ne_zero ℓ)] using le_ciSup ((hsP ℓ ω).bdd v) 0
      have hQv : ‖v - P ℓ ω v‖ ≤ uLyap hs Φ μ_rate P lam b ℓ ω v := by
        have hc0 : uOp hs Φ P ℓ ℓ ω v = v - P ℓ ω v := by
          simp only [uOp, le_refl, ↓reduceIte, Nat.sub_self, cocycleBackFrom_def, Int.natCast_zero,
            neg_zero, zActionRestrict_zero hθ, hΦ.zero_eq_id]
          exact unstableBackOp_id (hd.isProj ℓ ω) v
        simpa [uLyap, hc0, uWt, div_self (hμ.ne_zero ℓ)] using le_ciSup ((huP ℓ ω).bdd v) ℓ
      refine ⟨calc ‖v‖ = ‖P ℓ ω v + (v - P ℓ ω v)‖ := by rw [add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add hPv hQv), ?_⟩
      have hν_e := Real.rpow_le_rpow_of_exponent_le (hν_ge_one ℓ) (le_max_left (eps ℓ ω) (gam ℓ ω))
      have h1 := ((hsP ℓ ω).sup_le v).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hν_e (hd.D_pos ℓ ω).le) (norm_nonneg v))
      have h2 := (huP ℓ ω).sup_le v; dsimp only [lyapOn, sLyap, uLyap]; linarith
    have hfM (ℓ : ℕ) (v : X) : Measurable (fun ω : ↥s ↦ lyapOn hs Φ μ_rate P lam b ℓ ω v) := by
      refine Measurable.add (Measurable.iSup fun n ↦ (hΦ.stronglyMeasurable_comp_apply
        measurable_const measurable_const measurable_subtype_coe
        (hd.stronglyMeasurable_proj ℓ v)).norm.measurable.mul
        (measurable_const.pow (hd.rv_lam.measurable_omega ℓ))) (Measurable.iSup fun t ↦ ?_)
      by_cases ht : t ≤ ℓ <;> simp only [uOp, uWt, ht, ↓reduceIte]
      · have heq : (fun a : ↥s ↦ cocycleBackFrom Φ hs P (ℓ - t) ℓ a v) = fun a ↦ cocycleBack Φ hs P
            (ℓ - t) (ℓ - (ℓ - t)) (zActionRestrict hs (-((ℓ - t : ℕ) : ℤ)) a) v :=
          funext fun a ↦ (cocycleBack_sub hθ hs Φ P (Nat.sub_le ℓ t) a ▸ rfl)
        have hsm : StronglyMeasurable (fun a : ↥s ↦ cocycleBackFrom Φ hs P (ℓ - t) ℓ a v) := by
          rw [heq]; exact (hd.stronglyMeasurable_back (ℓ - t) v).comp_measurable
            (Measurable.prodMk measurable_const (measurable_zActionRestrict hθ hs _))
        exact hsm.norm.measurable.mul (measurable_const.pow (hd.rv_lam.measurable_omega ℓ))
      · exact (hΦ.stronglyMeasurable_comp_apply measurable_const measurable_const
          measurable_subtype_coe (stronglyMeasurable_const.sub
            (hd.stronglyMeasurable_proj ℓ v))).norm.measurable.mul
          (measurable_const.pow (hd.rv_b.measurable_omega ℓ).neg)
    let N := diteRandomNorm hs.measurableSet (lyapOn hs Φ μ_rate P lam b)
      (fun ℓ ω u v ↦ by dsimp only [lyapOn, sLyap, uLyap]
                        linarith [(hsP ℓ ω).add_le u v, (huP ℓ ω).add_le u v])
      (fun ℓ ω a v ↦ by dsimp only [lyapOn, sLyap, uLyap]
                        rw [(hsP ℓ ω).smul_eq a v, (huP ℓ ω).smul_eq a v, ← mul_add])
      (fun ℓ ω ↦ mul_pos (by linarith [hd.D_pos ℓ ω, hd.K_pos ℓ ω])
        (Real.rpow_pos_of_pos (hν.pos ℓ) _)) hBds hfM
    have hN_on (ℓ : ℕ) (ω : ↥s) (v : X) : N ℓ ω.1 v = lyapOn hs Φ μ_rate P lam b ℓ ω v := by
      change diteSubtype s (fun ωs ↦ lyapOn hs Φ μ_rate P lam b ℓ ωs v) ‖v‖ ω.1 = _
      classical simp [diteSubtype, ω.2]
    have hSt (n ℓ : ℕ) (ω : ↥s) (v : X) :
        lyapOn hs Φ μ_rate P lam b (ℓ + n) (zActionRestrict hs (n : ℤ) ω) (Φ n ℓ ω.1 (P ℓ ω v)) ≤
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) * lyapOn hs Φ μ_rate P lam b ℓ ω v := by
      set ω' := zActionRestrict hs (n : ℤ) ω; set w := Φ n ℓ ω.1 (P ℓ ω v)
      have hwP : P (ℓ + n) ω' w = w := by
        simpa [w, ω', isProj_apply (hd.isProj ℓ ω) v] using
          DFunLike.congr_fun (hd.comm_proj n ℓ ω) (P ℓ ω v)
      have hu0 : uLyap hs Φ μ_rate P lam b (ℓ + n) ω' w = 0 := by
        simp [uLyap, fun t ↦ hwP ▸ huO_P t (ℓ + n) ω' w]
      have hu_nn := (huP ℓ ω).nonneg v; rw [show lyapOn hs Φ μ_rate P lam b (ℓ + n) ω' w =
        sLyap Φ μ_rate P lam (ℓ + n) ω' w by simp [lyapOn, hu0]]; refine ciSup_le fun m ↦ ?_
      have hcomp : ((Φ m (ℓ + n) ω'.1).comp (P (ℓ + n) ω')) w =
          ((Φ (m + n) ℓ ω.1).comp (P ℓ ω)) v := by
        change Φ m (ℓ + n) ω'.1 (P (ℓ + n) ω' w) = _; rw [hwP, coe_zActionRestrict]
        exact (hΦ.add_apply m n ℓ ω.1 (P ℓ ω v)).symm
      have hrat : (μ_rate ((ℓ + n) + m) / μ_rate (ℓ + n)) ^ (lam ℓ ω) ≤
          (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω) *
            (μ_rate (ℓ + (m + n)) / μ_rate ℓ) ^ (lam ℓ ω) := by
        rw [show ℓ + (m + n) = (ℓ + n) + m by omega, div_rpow_split hμ ((ℓ + n) + m) (ℓ + n) ℓ,
          mul_comm ((μ_rate ((ℓ + n) + m) / μ_rate (ℓ + n)) ^ _) _, ← mul_assoc,
          Real.rpow_neg (hμ.div_pos _ _).le,
          inv_mul_cancel₀ (Real.rpow_pos_of_pos (hμ.div_pos _ _) _).ne', one_mul]
      rw [hcomp, hd.rv_lam.shift_add hθ n ℓ ω]; exact (norm_mul_le_mul hrat).trans
        (mul_le_mul_of_nonneg_left ((le_ciSup ((hsP ℓ ω).bdd v) (m + n)).trans
          (by dsimp only [lyapOn, sLyap, uLyap] at *; linarith)) (hμ0 _ _ _))
    have hKer {ℓ ℓ' : ℕ} {ω ω' : ↥s} {v w : X} {R : ℝ} (hR : 0 ≤ R) (hwP : P ℓ' ω' w = 0)
        (hO : ∀ t, uOp hs Φ P t ℓ' ω' w = uOp hs Φ P t ℓ ω v)
        (hW : ∀ t, uWt μ_rate lam b t ℓ' ω' ≤ R * uWt μ_rate lam b t ℓ ω) :
        lyapOn hs Φ μ_rate P lam b ℓ' ω' w ≤ R * lyapOn hs Φ μ_rate P lam b ℓ ω v := by
      have hs_nn := (hsP ℓ ω).nonneg v; rw [show lyapOn hs Φ μ_rate P lam b ℓ' ω' w =
        uLyap hs Φ μ_rate P lam b ℓ' ω' w by simp [lyapOn, sLyap, hwP]]
      refine ciSup_le fun t ↦ ?_; rw [hO t]; exact (norm_mul_le_mul (hW t)).trans
        (mul_le_mul_of_nonneg_left ((le_ciSup ((huP ℓ ω).bdd v) t).trans
          (by dsimp only [lyapOn, sLyap, uLyap] at *; linarith)) hR)
    refine ⟨N, hasMuDichotomy_iff.mpr ⟨s, hs, hs_null, P, lam, fun _ _ ↦ 1, ⟨hd.isProj,
      hd.stronglyMeasurable_proj, hd.comm_proj, hd.unstable_bij, hd.stronglyMeasurable_back,
      hd.rv_lam, hd.lam_pos, .const hs 1, fun _ _ ↦ le_rfl, fun n ℓ ω v ↦ by
        rw [hN_on, hN_on, one_mul]; exact hSt n ℓ ω v, ?_⟩⟩, s, hs, hs_null, ?_, ?_⟩
    · rw [unstable_est_iff_shifted hθ hs Φ μ_rate N P hd.rv_lam.invariant
        (IsSkewShiftRV.const hs 1).invariant]; intro ℓ n hn ω v; rw [hN_on, hN_on, one_mul]
      have hwP : P (ℓ - n) (zActionRestrict hs (-(n : ℤ)) ω)
          (cocycleBackFrom Φ hs P n ℓ ω v) = 0 := by
        rw [cocycleBackFrom_def]; exact proj_unstableBackOp (hd.isProj ℓ ω) (hbij hn ω) v
      exact hKer (hμ0 _ _ _) hwP (fun t ↦ huO_b hn t ω v) (fun t ↦ huW_b hn t ω)
    · exact ⟨fun ℓ ω ↦ 2 * D ℓ ω + K ℓ ω, fun ℓ ω ↦ max (eps ℓ ω) (gam ℓ ω),
        ((IsSkewShiftRV.const hs 2).mul hd.rv_D).add hd.rv_K,
        fun ℓ ω ↦ by linarith [hd.D_pos ℓ ω, hd.K_pos ℓ ω], hd.rv_eps.sup hd.rv_gam,
        fun ℓ ω ↦ (hd.eps_pos ℓ ω).trans_le (le_max_left _ _),
        fun ℓ ω v ↦ by rw [hN_on]; exact hBds ℓ ω v⟩
    · refine ⟨b, fun _ _ ↦ 2, hasBoundedGrowthOn_iff.mpr ⟨hd.rv_b, hd.b_pos,
        IsSkewShiftRV.const hs 2, fun _ _ ↦ by norm_num, fun n ℓ ω v ↦ ?_⟩⟩
      have htri : N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 v) ≤
          N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 (P ℓ ω v)) +
          N (ℓ + n) (zActionRestrict hs (n : ℤ) ω).1 (Φ n ℓ ω.1 (v - P ℓ ω v)) := by
        rw [show Φ n ℓ ω.1 v = Φ n ℓ ω.1 (P ℓ ω v) + Φ n ℓ ω.1 (v - P ℓ ω v) by
          rw [← map_add, add_sub_cancel]]; exact N.add_le _ _ _ _
      rw [hN_on, hN_on, hN_on] at htri; rw [hN_on, hN_on]
      have hexp := Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div_of_le (Nat.le_add_right ℓ n))
        (by linarith [hd.lam_pos ℓ ω, hd.b_pos ℓ ω] : -lam ℓ ω ≤ b ℓ ω)
      have hs_est := (hSt n ℓ ω v).trans
        (mul_le_mul_of_nonneg_right hexp ((norm_nonneg v).trans (hBds ℓ ω v).1))
      have h0 : P ℓ ω (v - P ℓ ω v) = 0 := by rw [map_sub, isProj_apply (hd.isProj ℓ ω) v, sub_self]
      have hzP : P (ℓ + n) (zActionRestrict hs (n : ℤ) ω) (Φ n ℓ ω.1 (v - P ℓ ω v)) = 0 := by
        simpa [h0] using DFunLike.congr_fun (hd.comm_proj n ℓ ω) (v - P ℓ ω v)
      have hu := hKer (hμ0 _ _ _) hzP (fun t ↦ huO_f t n ℓ ω v) (fun t ↦ huW_f t n ℓ ω); nlinarith
  · obtain ⟨s₀, hs₀, hs₀_null, P₀, lam₀, D₀, hd₀⟩ := hasMuDichotomy_iff.mp hmu_dich
    obtain ⟨bK, bE, hrv_bK, hbK_pos, hrv_bE, hbE_pos, hN_equiv⟩ := hLN1
    obtain ⟨bL, M, hbg_on⟩ := hbg; obtain ⟨hrv_bL, _, hrv_M, hM_ge, hbg_est⟩ :=
      hasBoundedGrowthOn_iff.mp hbg_on
    let s : Set Ω := s₀ ∩ s₁; let hs : IsZActionInvariant θ s := hs₀.inter hs₁
    have hs_null : μ_meas sᶜ = 0 := by rw [compl_inter]; exact measure_union_null hs₀_null hs₁_null
    let ι₀ : ↥s → ↥s₀ := fun ω ↦ ⟨ω.1, ω.2.1⟩; let ι₁ : ↥s → ↥s₁ := fun ω ↦ ⟨ω.1, ω.2.2⟩
    have hD0 (ℓ : ℕ) (ω : ↥s) : 0 < D₀ ℓ (ι₀ ω) := zero_lt_one.trans_le (hd₀.one_le_D ℓ (ι₀ ω))
    have hM0 (ℓ : ℕ) (ω : ↥s) : 0 < M ℓ (ι₁ ω) := zero_lt_one.trans_le (hM_ge ℓ (ι₁ ω))
    have hι₀_z (z : ℤ) (ω : ↥s) : ι₀ (zActionRestrict hs z ω) = zActionRestrict hs₀ z (ι₀ ω) :=
      Subtype.ext (by simp [ι₀, coe_zActionRestrict])
    have hm_ι₀ : Measurable ι₀ := measurable_subtype_coe.subtype_mk
    have hunst_shift := (unstable_est_iff_shifted hθ hs₀ Φ μ_rate N P₀
      hd₀.rv_lam.invariant hd₀.rv_D.invariant).mp hd₀.unstable_est
    let r₀ {f} (hf : IsSkewShiftRV hs₀ f) := restrict_skewShiftRV (hs := hs) inter_subset_left hf
    let r₁ {f} (hf : IsSkewShiftRV hs₁ f) := restrict_skewShiftRV (hs := hs) inter_subset_right hf
    have hsand {ℓ ℓ' : ℕ} {z : ℤ} {ω : ↥s} {T : X →L[ℝ] X} {c : ℝ} (hc : 0 ≤ c)
        (hest : ∀ v, N ℓ' (θ z ω.1) (T v) ≤ c * N ℓ ω.1 v) :
        ‖T‖ ≤ c * (bK ℓ (ι₁ ω) * (ν_rate ℓ) ^ (bE ℓ (ι₁ ω))) := opNorm_of_norm_sandwich hc
      (mul_nonneg (hbK_pos ℓ (ι₁ ω)).le (Real.rpow_nonneg (hν.pos ℓ).le _))
      (fun v ↦ by simpa [ι₁, coe_zActionRestrict] using
        (hN_equiv ℓ' (zActionRestrict hs₁ z (ι₁ ω)) (T v)).1) hest (fun v ↦ (hN_equiv ℓ (ι₁ ω) v).2)
    refine hasStrongRandomMuNuDichotomy_iff.mpr ⟨s, hs, hs_null, fun ℓ ω ↦ P₀ ℓ (ι₀ ω),
      fun ℓ ω ↦ lam₀ ℓ (ι₀ ω), fun ℓ ω ↦ D₀ ℓ (ι₀ ω) * bK ℓ (ι₁ ω), fun ℓ ω ↦ bE ℓ (ι₁ ω),
      fun ℓ ω ↦ D₀ ℓ (ι₀ ω) * M ℓ (ι₁ ω) * bK ℓ (ι₁ ω),
      fun ℓ ω ↦ max (bL ℓ (ι₁ ω)) (lam₀ ℓ (ι₀ ω)), fun ℓ ω ↦ bE ℓ (ι₁ ω),
      ⟨⟨fun ℓ ω ↦ hd₀.isProj ℓ (ι₀ ω), fun ℓ v ↦ (hd₀.stronglyMeasurable_proj ℓ v).comp_measurable
          hm_ι₀, fun n ℓ ω ↦ by simpa only [hι₀_z] using hd₀.comm_proj n ℓ (ι₀ ω),
        fun n ℓ ω ↦ by simpa only [hι₀_z] using hd₀.unstable_bij n ℓ (ι₀ ω), fun n v ↦ by
          have heq : (fun p : ℕ × ↥s ↦ cocycleBack Φ hs (fun k x ↦ P₀ k (ι₀ x)) n p.1 p.2 v) =
              fun p : ℕ × ↥s ↦ cocycleBack Φ hs₀ P₀ n p.1 (ι₀ p.2) v :=
            funext fun p ↦ by simp only [cocycleBack_def, hι₀_z]; rfl
          rw [heq]; exact (hd₀.stronglyMeasurable_back n v).comp_measurable
            (Measurable.prodMk measurable_fst (hm_ι₀.comp measurable_snd)),
        r₀ hd₀.rv_lam, fun ℓ ω ↦ hd₀.lam_pos ℓ (ι₀ ω), (r₀ hd₀.rv_D).mul (r₁ hrv_bK),
        fun ℓ ω ↦ mul_pos (hD0 ℓ ω) (hbK_pos ℓ (ι₁ ω)), r₁ hrv_bE, fun ℓ ω ↦ hbE_pos ℓ (ι₁ ω),
        fun n ℓ ω ↦ ?_, fun ℓ n hn ω ↦ ?_⟩, ((r₀ hd₀.rv_D).mul (r₁ hrv_M)).mul (r₁ hrv_bK),
      fun ℓ ω ↦ mul_pos (mul_pos (hD0 ℓ ω) (hM0 ℓ ω)) (hbK_pos ℓ (ι₁ ω)),
      (r₁ hrv_bL).sup (r₀ hd₀.rv_lam), fun _ _ ↦ le_max_right _ _, r₁ hrv_bE,
      fun ℓ ω ↦ hbE_pos ℓ (ι₁ ω), fun n ℓ ω ↦ ?_⟩⟩
    · exact (hsand (mul_nonneg (hD0 ℓ ω).le (hμ0 _ _ _)) (fun v ↦ by
        simpa [ι₀, coe_zActionRestrict] using hd₀.stable_est n ℓ (ι₀ ω) v)).trans_eq (by ring)
    · have hbf : cocycleBackFrom Φ hs (fun k x ↦ P₀ k (ι₀ x)) n ℓ ω =
          cocycleBackFrom Φ hs₀ P₀ n ℓ (ι₀ ω) := by
        simp only [cocycleBackFrom_def, hι₀_z, coe_zActionRestrict]; rfl
      rw [hbf]; exact (hsand (mul_nonneg (hD0 ℓ ω).le (hμ0 _ _ _)) (fun v ↦ by
        simpa [ι₀, coe_zActionRestrict] using hunst_shift ℓ n hn (ι₀ ω) v)).trans_eq (by ring)
    · have hQ_est (v : X) : N ℓ ω.1 (v - P₀ ℓ (ι₀ ω) v) ≤ D₀ ℓ (ι₀ ω) * N ℓ ω.1 v := by
        have h0 := hd₀.unstable_est 0 ℓ (ι₀ ω) v
        rwa [hd₀.cocycleBack_zero hθ hΦ ℓ (ι₀ ω) v, Nat.add_zero, div_self (hμ.ne_zero ℓ),
          Real.one_rpow, mul_one, Int.natCast_zero, zActionRestrict_zero hθ] at h0
      have hexp := Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div_of_le (Nat.le_add_right ℓ n))
        (le_max_left (bL ℓ (ι₁ ω)) (lam₀ ℓ (ι₀ ω)))
      exact (hsand (z := (n : ℤ)) (mul_nonneg (mul_nonneg (hM0 ℓ ω).le (hμ0 _ _ _)) (hD0 ℓ ω).le)
        fun v ↦ by have hb := (hbg_est n ℓ (ι₁ ω) (v - P₀ ℓ (ι₀ ω) v)).trans (mul_le_mul
                     (mul_le_mul_of_nonneg_left hexp (hM0 ℓ ω).le) (hQ_est v) (N.nonneg _ _ _)
                     (mul_nonneg (hM0 ℓ ω).le (hμ0 _ _ _)))
                   rw [coe_zActionRestrict, ← mul_assoc] at hb; exact hb).trans_eq (by ring)
/-- Setting `K(ℓ, ω) = (ν_rate ℓ) ^ (eps ℓ ω)` in `prescribedCocycle` yields a measurable linear
NRDS admitting a strong random nonuniform `(μ, ν)`-dichotomy for any prescribed growth rates
`μ_rate` and `ν_rate` (`ν_n ≥ 1`). -/
theorem hasStrongRandomMuNuDichotomy_prescribedCocycle [CompleteSpace X] {θ : ℤ → Ω → Ω}
    {μ_meas : Measure Ω} (hMDS : IsMetricDynamicalSystem θ μ_meas) {μ_rate ν_rate : ℕ → ℝ}
    (hμ : IsGrowthRate μ_rate) (hν : IsGrowthRate ν_rate) (hν_ge_one : ∀ n : ℕ, 1 ≤ ν_rate n)
    {lam eps : ℕ → ↥(univ : Set Ω) → ℝ}
    (hlam : IsSkewShiftRV (IsZActionInvariant.univ (θ := θ)) lam)
    (hlam_pos : ∀ (ℓ : ℕ) (ω : ↥(univ : Set Ω)), 0 < lam ℓ ω)
    (heps : IsSkewShiftRV (IsZActionInvariant.univ (θ := θ)) eps)
    (heps_pos : ∀ (ℓ : ℕ) (ω : ↥(univ : Set Ω)), 0 < eps ℓ ω) {P : X →L[ℝ] X}
    (hP : IsIdempotentElem P) : let K : ℕ → Ω → ℝ := fun ℓ ω ↦ (ν_rate ℓ) ^ (eps ℓ ⟨ω, mem_univ ω⟩)
    IsLinearNRDS θ (prescribedCocycle θ μ_rate K lam P) ∧
      HasStrongRandomMuNuDichotomy θ μ_meas (prescribedCocycle θ μ_rate K lam P) μ_rate ν_rate := by
  intro K; have _ : IsProbabilityMeasure μ_meas := hMDS.isProbabilityMeasure
  have hK_meas : Measurable (Function.uncurry K) :=
    ((measurable_from_top : Measurable ν_rate).comp measurable_fst).pow
      (heps.measurable_uncurry.comp (Measurable.prodMk measurable_fst measurable_snd.subtype_mk))
  have hK_ge (ℓ : ℕ) (ω : Ω) : 1 ≤ K ℓ ω :=
    Real.one_le_rpow (hν_ge_one ℓ) (heps_pos ℓ ⟨ω, mem_univ ω⟩).le
  have hNRDS := isLinearNRDS_prescribedCocycle hMDS.zAction hμ hK_meas hK_ge hlam hP
  refine ⟨hNRDS, (hasStrongRandomMuNuDichotomy_iff_muDichotomy hMDS hNRDS hμ hν hν_ge_one).mpr ?_⟩
  let N := scaledRandomNorm (X := X) hK_meas hK_ge; let hs_u : IsZActionInvariant θ univ := .univ
  let Mc : ℝ := max 1 (‖P‖ + ‖ContinuousLinearMap.id ℝ X - P‖)
  refine ⟨N, hasMuDichotomy_prescribedCocycle hMDS hμ hK_meas hK_ge hlam hlam_pos hP, univ, hs_u,
    by simp, ⟨fun _ _ ↦ 1, eps, IsSkewShiftRV.const hs_u 1, fun _ _ ↦ zero_lt_one, heps, heps_pos,
      fun ℓ ω v ↦ ⟨by simpa [N] using le_mul_of_one_le_left (norm_nonneg v) (hK_ge ℓ ω.1),
        by simp [N, K]⟩⟩,
    ⟨lam, fun _ _ ↦ Mc, hasBoundedGrowthOn_iff.mpr ⟨hlam, hlam_pos, IsSkewShiftRV.const hs_u Mc,
      fun _ _ ↦ le_max_left 1 _, fun n ℓ ω v ↦ ?_⟩⟩⟩
  rw [scaledRandomNorm_apply, scaledRandomNorm_apply, coe_zActionRestrict, prescribedCocycle_apply]
  set r_s := (μ_rate (ℓ + n) / μ_rate ℓ) ^ (-lam ℓ ω)
  set r_u := (μ_rate (ℓ + n) / μ_rate ℓ) ^ (lam ℓ ω)
  have hru0 : 0 ≤ r_u := Real.rpow_nonneg (hμ.div_pos _ _).le _
  set K' := K (ℓ + n) (θ (n : ℤ) ω.1); have hK' : 0 < K' := zero_lt_one.trans_le (hK_ge _ _)
  have hK0 : 0 ≤ K ℓ ω.1 := zero_le_one.trans (hK_ge ℓ ω.1); have hKru := mul_nonneg hK0 hru0
  have hrs : r_s ≤ r_u := Real.rpow_le_rpow_of_exponent_le
    (hμ.one_le_div_of_le (Nat.le_add_right ℓ n)) (by linarith [hlam_pos ℓ ω])
  have hcancel := congrArg norm (show K' • (((K ℓ ω.1 / K') * r_s) • P v +
      ((K ℓ ω.1 / K') * r_u) • (v - P v)) = (K ℓ ω.1 * r_s) • P v + (K ℓ ω.1 * r_u) • (v - P v) by
    rw [smul_add, smul_smul, smul_smul, ← mul_assoc, mul_div_cancel₀ _ hK'.ne', ← mul_assoc,
      mul_div_cancel₀ _ hK'.ne'])
  rw [norm_smul, Real.norm_of_nonneg hK'.le] at hcancel; rw [hcancel]
  calc ‖(K ℓ ω.1 * r_s) • P v + (K ℓ ω.1 * r_u) • (v - P v)‖
      ≤ K ℓ ω.1 * r_s * ‖P v‖ + K ℓ ω.1 * r_u * ‖(ContinuousLinearMap.id ℝ X - P) v‖ := by
        refine (norm_add_le _ _).trans_eq ?_; rw [norm_smul, norm_smul, Real.norm_of_nonneg
          (mul_nonneg hK0 (Real.rpow_nonneg (hμ.div_pos _ _).le _)), Real.norm_of_nonneg hKru]; rfl
    _ ≤ K ℓ ω.1 * r_u * (‖P‖ * ‖v‖) + K ℓ ω.1 * r_u * (‖ContinuousLinearMap.id ℝ X - P‖ * ‖v‖) :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hrs hK0) (P.le_opNorm v)
          (norm_nonneg _) hKru)
          (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.id ℝ X - P).le_opNorm v) hKru)
    _ = (‖P‖ + ‖ContinuousLinearMap.id ℝ X - P‖) * r_u * (K ℓ ω.1 * ‖v‖) := by ring
    _ ≤ Mc * r_u * (K ℓ ω.1 * ‖v‖) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 1 _) hru0) (mul_nonneg hK0 (norm_nonneg v))
end NormedHelpers

/-- Explicit two-dimensional (`X = ℝ × ℝ`) non-degenerate witness with coordinate projection
`P(x, y) = (x, 0)` (nontrivial stable image and nontrivial unstable kernel) and
`μ_rate = ν_rate = discreteExpRate`, jointly satisfying all hypotheses of
`hasStrongRandomMuNuDichotomy_iff_muDichotomy` and inhabiting `HasStrongRandomMuNuDichotomy`. -/
theorem twoDim_strongRandomMuNuDichotomy_witness : ∃ (θ : ℤ → Unit → Unit) (μ_meas : Measure Unit)
    (Φ : ℕ → ℕ → Unit → ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
    IsMetricDynamicalSystem θ μ_meas ∧ IsLinearNRDS θ Φ ∧
    IsGrowthRate discreteExpRate ∧ (∀ n : ℕ, 1 ≤ discreteExpRate n) ∧
    IsIdempotentElem P ∧ ((1, 0) ≠ (0 : ℝ × ℝ) ∧ P (1, 0) = (1, 0)) ∧
    ((0, 1) ≠ (0 : ℝ × ℝ) ∧ P (0, 1) = 0) ∧
    HasStrongRandomMuNuDichotomy θ μ_meas Φ discreteExpRate discreteExpRate := by
  let θ : ℤ → Unit → Unit := fun _ _ ↦ (); let μ_meas : Measure Unit := Measure.dirac ()
  let P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
  have hMDS : IsMetricDynamicalSystem θ μ_meas := isMetricDynamicalSystem_iff.mpr
    ⟨isMeasurePreservingZAction_iff.mpr ⟨measurable_const, fun _ ↦ MeasurePreserving.id μ_meas,
      rfl, fun _ _ ↦ rfl⟩, ⟨by simp [μ_meas]⟩⟩
  have hP : IsIdempotentElem P := ContinuousLinearMap.ext fun p ↦ by ext <;> simp [P]
  have hexp_gr : IsGrowthRate discreteExpRate := isGrowthRateWith_discreteExpRate.isGrowthRate
  have hexp_ge (n : ℕ) : 1 ≤ discreteExpRate n := by
    rw [discreteExpRate_apply]; exact Real.one_le_exp (Nat.cast_nonneg n)
  let hs_u : IsZActionInvariant θ univ := .univ
  have hpres := hasStrongRandomMuNuDichotomy_prescribedCocycle (X := ℝ × ℝ) hMDS hexp_gr hexp_gr
    hexp_ge (IsSkewShiftRV.const hs_u 1) (fun _ _ ↦ zero_lt_one) (IsSkewShiftRV.const hs_u 1)
    (fun _ _ ↦ zero_lt_one) hP
  exact ⟨θ, μ_meas, _, P, hMDS, hpres.1, hexp_gr, hexp_ge, hP, ⟨by simp, by simp [P]⟩,
    ⟨by simp, by simp [P]⟩, hpres.2⟩
end EquivalenceTheorem
end Papers.arxiv_2410_13697
