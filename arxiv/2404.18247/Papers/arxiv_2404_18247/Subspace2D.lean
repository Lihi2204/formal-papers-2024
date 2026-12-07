module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Lopes Cardoso, Damián Mayorga Peña,
   Suresh Nampuri, "Classical integrability in the presence of a cosmological constant: analytic
   and machine learning results", arXiv:2404.18247 (v3), https://arxiv.org/abs/2404.18247, DOI:
   https://doi.org/10.1002/prop.202400267. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18247.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Separated Subspace of 2D Solutions (`arXiv:2404.18247v3`, Section 2.1)

Formalization of Section `\ref{sec:subsol}` of Cardoso–Mayorga Peña–Nampuri (`arXiv:2404.18247v3`)
under standard Lean axioms: reduction of the flat 2D field equations `(1654)-(1669)` to the
separable ansatz `rhot(ρ, v) = h(ρ) g(v)`, `twoSigma(ρ, v) = S(ρ)`, `M(ρ, v) = M₀(ρ)` (`A_v = 0`),
`g'' = -α g`, closed-form integration of `2Σ`, the `V = 0` current `A_ρ = C / h`, and the
basis normalization obstruction and repaired trace constraints (Erratum #1).

## Source correspondence

- `fortschr.tex` (`arXiv:2404.18247v3`),
  Section `\ref{sec:subsol}` (lines `313-419`).
-/

public section

namespace Papers.arxiv_2404_18247

open Matrix MeasureTheory
open scoped Topology

private lemma deriv_mul_const_nhds {f : ℝ → ℝ} {x c : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) :
    (∀ᶠ y in 𝓝 x, deriv (fun u ↦ f u * c) y = deriv f y * c) ∧
      deriv (fun u ↦ f u * c) x = deriv f x * c := by
  have hev : ∀ᶠ y in 𝓝 x, deriv (fun u ↦ f u * c) y = deriv f y * c :=
    hf.mono fun y hy ↦ (hy.hasDerivAt.mul_const c).deriv
  exact ⟨hev, hev.self_of_nhds⟩

private lemma deriv_const_mul_nhds {g : ℝ → ℝ} {y c : ℝ}
    (hg : ∀ᶠ s in 𝓝 y, DifferentiableAt ℝ g s) :
    (∀ᶠ s in 𝓝 y, deriv (fun v ↦ c * g v) s = c * deriv g s) ∧
      deriv (fun v ↦ c * g v) y = c * deriv g y := by
  have hev : ∀ᶠ s in 𝓝 y, deriv (fun v ↦ c * g v) s = c * deriv g s :=
    hg.mono fun s hs ↦ (hs.hasDerivAt.const_mul c).deriv
  exact ⟨hev, hev.self_of_nhds⟩

private lemma contDiffAt_eventually_diff {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧
      DifferentiableAt ℝ (deriv f) x := by
  have hf1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y := (hf.of_le (by norm_num)).eventually (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt one_ne_zero
  have hd1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y 1) x :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x hd
  have hev : ∀ᶠ y in 𝓝 x, deriv f y = fderiv ℝ f y 1 := hf1.mono fun y hy ↦
    ((hy.differentiableAt one_ne_zero).hasFDerivAt.hasDerivAt).deriv
  exact ⟨hf1.mono fun _ hy ↦ hy.differentiableAt one_ne_zero,
    hd1.congr_of_eventuallyEq hev⟩

/-- When `M(ρ, v) = M₀(ρ)` is independent of `v`, the gauge component `A_v = M⁻¹ ∂_v M` vanishes
identically (`fortschr.tex:325`). -/
theorem subsol_A_v_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₀ : ℝ → Matrix ι ι ℝ) (ρ v : ℝ) :
    let M : ℝ → ℝ → Matrix ι ι ℝ := fun x _ ↦ M₀ x
    matPartialV M ρ v = 0 ∧ (M ρ v)⁻¹ * matPartialV M ρ v = 0 := by
  intro M
  have hz : matPartialV M ρ v = 0 := by
    rw [matPartialV_def]
    exact entrywiseDeriv_const _ _
  exact ⟨hz, by rw [hz, Matrix.mul_zero]⟩

/-- Explicit first and second partial derivatives on the separable ansatz
`rhot(ρ, v) = h(ρ) * g(v)`, `twoSigma(ρ, v) = S(ρ)`. -/
theorem subsol_partials {h g S : ℝ → ℝ} {ρ v : ℝ}
    (hh : ContDiffAt ℝ 2 h ρ) (hg : ContDiffAt ℝ 2 g v) :
    let rhot : ℝ → ℝ → ℝ := fun x y ↦ h x * g y
    let twoSigma : ℝ → ℝ → ℝ := fun x _ ↦ S x
    partialRho rhot ρ v = deriv h ρ * g v ∧
      partialV rhot ρ v = h ρ * deriv g v ∧
      partialRho (partialRho rhot) ρ v = deriv (deriv h) ρ * g v ∧
      partialV (partialV rhot) ρ v = h ρ * deriv (deriv g) v ∧
      partialRho (partialV rhot) ρ v = deriv h ρ * deriv g v ∧
      partialRho twoSigma ρ v = deriv S ρ ∧
      partialV twoSigma ρ v = 0 ∧
      partialRho (partialRho twoSigma) ρ v = deriv (deriv S) ρ ∧
      partialV (partialV twoSigma) ρ v = 0 := by
  intro rhot twoSigma
  obtain ⟨hh_ev, hh_d2⟩ := contDiffAt_eventually_diff hh
  obtain ⟨hg_ev, hg_d2⟩ := contDiffAt_eventually_diff hg
  have hr_ρ := deriv_mul_const_nhds (c := g v) hh_ev
  have hr_v := deriv_const_mul_nhds (c := h ρ) hg_ev
  have hr_ρρ : partialRho (partialRho rhot) ρ v = deriv (deriv h) ρ * g v := by
    rw [partialRho_def]
    have hev : ∀ᶠ x in 𝓝 ρ, partialRho rhot x v = deriv h x * g v :=
      hh_ev.mono fun x hx ↦ by
        rw [partialRho_def]; exact (hx.hasDerivAt.mul_const (g v)).deriv
    rw [Filter.EventuallyEq.deriv_eq hev, (hh_d2.hasDerivAt.mul_const (g v)).deriv]
  have hr_vv : partialV (partialV rhot) ρ v = h ρ * deriv (deriv g) v := by
    rw [partialV_def]
    have hev : ∀ᶠ y in 𝓝 v, partialV rhot ρ y = h ρ * deriv g y :=
      hg_ev.mono fun y hy ↦ by
        rw [partialV_def]; exact (hy.hasDerivAt.const_mul (h ρ)).deriv
    rw [Filter.EventuallyEq.deriv_eq hev, (hg_d2.hasDerivAt.const_mul (h ρ)).deriv]
  have hr_ρv : partialRho (partialV rhot) ρ v = deriv h ρ * deriv g v := by
    rw [partialRho_def]
    have hev : ∀ᶠ x in 𝓝 ρ, partialV rhot x v = h x * deriv g v :=
      Filter.Eventually.of_forall fun x ↦ by
        rw [partialV_def]; exact (hg_ev.self_of_nhds.hasDerivAt.const_mul (h x)).deriv
    rw [Filter.EventuallyEq.deriv_eq hev,
      (hh_ev.self_of_nhds.hasDerivAt.mul_const (deriv g v)).deriv]
  have hS_ρ : partialRho twoSigma ρ v = deriv S ρ := by rw [partialRho_def]
  have hS_v : ∀ x y, partialV twoSigma x y = 0 := fun x y ↦ by
    rw [partialV_def]; exact deriv_const y (S x)
  have hS_ρρ : partialRho (partialRho twoSigma) ρ v = deriv (deriv S) ρ := by
    rw [partialRho_def]
    exact Filter.EventuallyEq.deriv_eq (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [partialRho_def])
  have hS_vv : partialV (partialV twoSigma) ρ v = 0 := by
    rw [partialV_def, Filter.EventuallyEq.deriv_eq (Filter.Eventually.of_forall fun y ↦ hS_v ρ y)]
    exact deriv_const v (0 : ℝ)
  refine ⟨?_, ?_, hr_ρρ, hr_vv, hr_ρv, hS_ρ, hS_v ρ v, hS_ρρ, hS_vv⟩
  · rw [partialRho_def]; exact hr_ρ.2
  · rw [partialV_def]; exact hr_v.2

/-- Reduced gauge equation `(330)` on the `rhot = h(ρ) * g(v)`, `A_v = 0` subspace (`hh0 : h ≠ 0`,
arbitrary `g'`). -/
theorem subsol_divCurrent2D {ι : Type*} {lam h h' g g' : ℝ}
    {A_ρ A_ρ' G : Matrix ι ι ℝ} (hh0 : h ≠ 0) (hg0 : g ≠ 0)
    (hdiv : divCurrent2D lam (h * g) (h' * g) (h * g') A_ρ 0 A_ρ' 0 = G) :
    lam • A_ρ' + (lam * h' / h) • A_ρ = G := by
  rw [← hdiv, divCurrent2D_def]
  simp only [add_zero, smul_zero,
    show lam * (h' * g) / (h * g) = lam * h' / h by field_simp [hh0, hg0]]

/-- Gauge equation `(330)` for genuine separable 2D fields `rhot(x, y) = h(x) * g(y)` and
`A_ρ(x, y) = Aρ(x)` with `A_v = 0`. -/
theorem subsol_divCurrent2D_of_fields {ι : Type*} {lam : ℝ} {h g : ℝ → ℝ}
    {Aρ G : ℝ → Matrix ι ι ℝ} {ρ v : ℝ}
    (hh : ContDiffAt ℝ 2 h ρ) (hg : ContDiffAt ℝ 2 g v) (hh0 : h ρ ≠ 0) (hg0 : g v ≠ 0)
    (hdiv : let rhot := fun x y ↦ h x * g y
      let A_ρ : ℝ → ℝ → Matrix ι ι ℝ := fun x _ ↦ Aρ x
      divCurrent2D lam (rhot ρ v) (partialRho rhot ρ v) (partialV rhot ρ v)
        (A_ρ ρ v) 0 (matPartialRho A_ρ ρ v) 0 = G ρ) :
    lam • entrywiseDeriv Aρ ρ + (lam * deriv h ρ / h ρ) • Aρ ρ = G ρ := by
  dsimp only at hdiv
  obtain ⟨hρ, hv, _⟩ := subsol_partials hh hg (S := fun _ ↦ (0 : ℝ))
  rw [hρ, hv, matPartialRho_def] at hdiv
  exact subsol_divCurrent2D hh0 hg0 hdiv

/-- Reduced subspace field equations `(342), (348)-(352), (365)` derived directly from
`FlatFieldEqs2D` on genuine 2D fields `rhot(x, y) = h(x) * g(y)`, `twoSigma(x, y) = S(x)`,
`A_ρ(x, y) = Aρ(x)`, `A_v = 0` satisfying `g'' = -α * g`. -/
theorem FlatFieldEqs2D.subsol_reduced {ι : Type*} [Fintype ι] {lam α : ℝ} {h g S calV : ℝ → ℝ → ℝ}
    {h₀ g₀ S₀ : ℝ → ℝ} {Aρ : ℝ → Matrix ι ι ℝ} {ρ v : ℝ}
    (hh : ContDiffAt ℝ 2 h₀ ρ) (hg : ContDiffAt ℝ 2 g₀ v)
    (hg0 : g₀ v ≠ 0) (hg'' : deriv (deriv g₀) v = -α * g₀ v)
    (hr_eq : h = fun x _ ↦ h₀ x) (hg_eq : g = fun _ y ↦ g₀ y) (hS_eq : S = fun x _ ↦ S₀ x)
    (heqs : FlatFieldEqs2D lam (fun x y ↦ h x y * g x y) S calV (fun x _ ↦ Aρ x) 0 ρ v) :
    h₀ ρ ≠ 0 ∧
      lam * (deriv (deriv h₀) ρ / h₀ ρ) - α = -(calV ρ v / (h₀ ρ * g₀ v)) ∧
      lam * deriv (deriv S₀) ρ = -(1 / 4 : ℝ) * lam * (Aρ ρ * Aρ ρ).trace -
        calV ρ v / (h₀ ρ * g₀ v) ∧
      (deriv h₀ ρ / h₀ ρ) * deriv S₀ ρ - 2 * lam * α - (1 / 4 : ℝ) * (Aρ ρ * Aρ ρ).trace +
        lam * (calV ρ v / (h₀ ρ * g₀ v)) = 0 ∧
      deriv g₀ v * (h₀ ρ * deriv S₀ ρ - 2 * deriv h₀ ρ) = 0 := by
  subst hr_eq hg_eq hS_eq
  obtain ⟨hr_ρ, hr_v, hr_ρρ, hr_vv, hr_ρv, hS_ρ, hS_v, hS_ρρ, hS_vv⟩ :=
    subsol_partials hh hg (S := S₀)
  have hh0 : h₀ ρ ≠ 0 := left_ne_zero_of_mul heqs.rhot_ne_zero
  have h1 := heqs.eqRhot
  have h2 := heqs.eqSigma
  have h3 := heqs.eqRhoRho
  have h5 := heqs.eqRhoV
  dsimp only at h1 h2 h3 h5
  rw [hr_ρρ, hr_vv, hg''] at h1
  rw [hS_ρρ, hS_vv] at h2
  rw [hr_ρ, hr_v, hr_vv, hS_ρ, hS_v, hg''] at h3
  rw [hr_ρ, hr_v, hr_ρv, hS_ρ, hS_v] at h5
  simp only [Pi.zero_apply, mul_zero, add_zero, sub_zero, smul_zero, Matrix.trace_zero,
    Matrix.trace_smul, smul_eq_mul, zero_add] at h2 h3 h5
  refine ⟨hh0, ?_, ?_, ?_, ?_⟩
  · field_simp [hh0, hg0]; linear_combination h1
  · linarith [h2]
  · field_simp [hh0, hg0]; linear_combination 4 * h3
  · linarith [h5]

/-- Logarithmic form of the reduced `(ρ, v)` constraint equation `(365)`. -/
theorem subsol_eqRhoV_log {h S : ℝ → ℝ} {ρ g' : ℝ} (hh : HasDerivAt h (deriv h ρ) ρ)
    (hS : HasDerivAt S (deriv S ρ) ρ) (hh0 : h ρ ≠ 0)
    (heq : g' * (h ρ * deriv S ρ - 2 * deriv h ρ) = 0) :
    h ρ * g' * deriv (fun x ↦ Real.log ((h x)⁻¹ ^ 2 * Real.exp (S x))) ρ = 0 := by
  have hval := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hh0)) (Real.exp_ne_zero (S ρ))
  have hexp : HasDerivAt (fun x ↦ (h x)⁻¹ ^ 2 * Real.exp (S x))
      (((h ρ)⁻¹ ^ 2 * Real.exp (S ρ)) * (deriv S ρ - 2 * deriv h ρ / h ρ)) ρ :=
    (((hh.inv hh0).fun_pow 2).fun_mul hS.exp).congr_deriv
      (by simp only [Pi.inv_apply]; norm_num; field_simp [hh0]; ring)
  rw [(hexp.log hval).deriv, mul_div_cancel_left₀ _ hval,
    show h ρ * g' * (deriv S ρ - 2 * deriv h ρ / h ρ) =
      g' * (h ρ * deriv S ρ - 2 * deriv h ρ) by field_simp [hh0], heq]

/-- Conservation law `(h * S' - 2 * h')' = 0` deduced from the three reduced radial equations. -/
theorem subsol_deriv_conserved_eq_zero {lam α calV_over_rhot trAA : ℝ} (hlam : lam ^ 2 = 1)
    {h S : ℝ → ℝ} {ρ : ℝ} (hh : HasDerivAt h (deriv h ρ) ρ)
    (hh' : HasDerivAt (deriv h) (deriv (deriv h) ρ) ρ)
    (hS' : HasDerivAt (deriv S) (deriv (deriv S) ρ) ρ)
    (heq1 : lam * (deriv (deriv h) ρ / h ρ) - α = -calV_over_rhot)
    (heq2 : lam * deriv (deriv S) ρ = -(1 / 4 : ℝ) * lam * trAA - calV_over_rhot)
    (heq3 : (deriv h ρ / h ρ) * deriv S ρ - 2 * lam * α - (1 / 4 : ℝ) * trAA +
      lam * calV_over_rhot = 0) (hh0 : h ρ ≠ 0) :
    HasDerivAt (fun x ↦ h x * deriv S x - 2 * deriv h x) 0 ρ := by
  refine ((hh.mul hS').sub (hh'.const_mul 2)).congr_deriv ?_
  field_simp [hh0] at heq1 heq3
  rcases sq_eq_one_iff.mp hlam with rfl | rfl
  · linear_combination (1 / 4 : ℝ) * heq3 + h ρ * heq2 - 2 * heq1
  · linear_combination (1 / 4 : ℝ) * heq3 - h ρ * heq2 + 2 * heq1

/-- Integral solution `S(ρ) - S(ρ₀) = 2 * log(h(ρ) / h(ρ₀)) - c * ∫ s in ρ₀..ρ, (h s)⁻¹`. -/
theorem subsol_sigma_integral {h S : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hh : ∀ ρ ∈ s, DifferentiableAt ℝ h ρ) (hS : ∀ ρ ∈ s, DifferentiableAt ℝ S ρ)
    (hh' : ∀ ρ ∈ s, DifferentiableAt ℝ (deriv h) ρ)
    (hS' : ∀ ρ ∈ s, DifferentiableAt ℝ (deriv S) ρ)
    (hcon : ∀ ρ ∈ s, HasDerivAt (fun x ↦ h x * deriv S x - 2 * deriv h x) 0 ρ) :
    ∃ c : ℝ, (∀ ρ ∈ s, h ρ * deriv S ρ - 2 * deriv h ρ = -c) ∧
      ∀ ⦃ρ₀ ρ : ℝ⦄, Set.uIcc ρ₀ ρ ⊆ s → (∀ x ∈ Set.uIcc ρ₀ ρ, 0 < h x) →
        S ρ - S ρ₀ = 2 * Real.log (h ρ / h ρ₀) - c * ∫ x in ρ₀..ρ, (h x)⁻¹ := by
  obtain ⟨c₀, hc₀⟩ := hs.exists_is_const_of_deriv_eq_zero hs'
    (fun ρ hρ ↦ (((hh ρ hρ).mul (hS' ρ hρ)).sub ((hh' ρ hρ).const_mul 2)).differentiableWithinAt)
    fun ρ hρ ↦ (hcon ρ hρ).deriv
  refine ⟨-c₀, fun ρ hρ ↦ by simpa using hc₀ ρ hρ, fun ρ₀ ρ hsub hpos ↦ ?_⟩
  have hder : ∀ x ∈ Set.uIcc ρ₀ ρ, HasDerivAt (fun y ↦ S y - 2 * Real.log (h y))
      (c₀ * (h x)⁻¹) x := fun x hx ↦ ((hS x (hsub hx)).hasDerivAt.sub
    (((hh x (hsub hx)).hasDerivAt.log (hpos x hx).ne').const_mul 2)).congr_deriv (by
      have hfx : h x * deriv S x - 2 * deriv h x = c₀ := hc₀ x (hsub hx)
      rw [inv_eq_one_div]; field_simp [(hpos x hx).ne']; linarith)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (ContinuousOn.intervalIntegrable (continuousOn_const.mul (ContinuousOn.inv₀ (fun x hx ↦
      (hh x (hsub hx)).continuousAt.continuousWithinAt) fun x hx ↦ (hpos x hx).ne')))
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [Real.log_div (hpos ρ Set.right_mem_uIcc).ne' (hpos ρ₀ Set.left_mem_uIcc).ne']; linarith

/-- When `g'(v₀) ≠ 0`, `c = 0` and `exp(S ρ) = C₀ * (h ρ)^2` (`(h ρ)^2` when normalized). -/
theorem subsol_exp_sigma_of_gDeriv_ne_zero {h S : ℝ → ℝ} {s : Set ℝ} {ρ₀ : ℝ} (hs : IsOpen s)
    (hs' : IsPreconnected s) (hρ₀ : ρ₀ ∈ s) (hh : ∀ ρ ∈ s, DifferentiableAt ℝ h ρ)
    (hS : ∀ ρ ∈ s, DifferentiableAt ℝ S ρ) (hpos : ∀ ρ ∈ s, 0 < h ρ) {c g' : ℝ}
    (hc : ∀ ρ ∈ s, h ρ * deriv S ρ - 2 * deriv h ρ = -c)
    (heqRV : g' * (h ρ₀ * deriv S ρ₀ - 2 * deriv h ρ₀) = 0) (hg' : g' ≠ 0) :
    c = 0 ∧ (∀ ρ ∈ s, Real.exp (S ρ) = (Real.exp (S ρ₀) / h ρ₀ ^ 2) * h ρ ^ 2) ∧
      (Real.exp (S ρ₀) = h ρ₀ ^ 2 → ∀ ρ ∈ s, Real.exp (S ρ) = h ρ ^ 2) := by
  have hc0 : c = 0 :=
    neg_eq_zero.mp ((mul_eq_zero.mp (by rwa [hc ρ₀ hρ₀] at heqRV)).resolve_left hg')
  have hφ (x : ℝ) (hx : x ∈ s) :=
    (hS x hx).hasDerivAt.fun_sub (((hh x hx).hasDerivAt.log (hpos x hx).ne').const_mul 2)
  have hlog : ∀ ρ ∈ s, S ρ - 2 * Real.log (h ρ) = S ρ₀ - 2 * Real.log (h ρ₀) := fun ρ hρ ↦ by
    refine hs.is_const_of_deriv_eq_zero hs'
      (fun x hx ↦ (hφ x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_) hρ hρ₀
    rw [Pi.zero_apply, (hφ x hx).deriv]
    have hcx : h x * deriv S x - 2 * deriv h x = 0 := by simpa [hc0] using hc x hx
    field_simp [(hpos x hx).ne']; linarith
  have hexp : ∀ ρ ∈ s, Real.exp (S ρ) = (Real.exp (S ρ₀) / h ρ₀ ^ 2) * h ρ ^ 2 := fun ρ hρ ↦ by
    rw [show S ρ = S ρ₀ - 2 * Real.log (h ρ₀) + 2 * Real.log (h ρ) by linarith [hlog ρ hρ]]
    simp only [Real.exp_add, Real.exp_sub, two_mul, Real.exp_log (hpos ρ₀ hρ₀),
      Real.exp_log (hpos ρ hρ), sq]
  exact ⟨hc0, hexp, fun hn ρ hρ ↦ by simp [hexp ρ hρ, hn, (hpos ρ₀ hρ₀).ne']⟩

/-- When `V = 0`, the reduced gauge equation integrates to `A_ρ(ρ) = (1 / h(ρ)) • C`. -/
theorem subsol_current_zero_potential {ι : Type*} {lam : ℝ} (hlam : lam ^ 2 = 1) {h : ℝ → ℝ}
    {A_ρ : ℝ → Matrix ι ι ℝ} {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hh : ∀ ρ ∈ s, DifferentiableAt ℝ h ρ)
    (hA : ∀ ρ ∈ s, ∀ i j, DifferentiableAt ℝ (fun x ↦ A_ρ x i j) ρ) (hh0 : ∀ ρ ∈ s, h ρ ≠ 0)
    (heq : ∀ ρ ∈ s, lam • entrywiseDeriv A_ρ ρ + (lam * deriv h ρ / h ρ) • A_ρ ρ = 0) :
    ∃ C : Matrix ι ι ℝ, ∀ ρ ∈ s, A_ρ ρ = (1 / h ρ) • C := by
  have hconst : ∀ i j, ∃ c : ℝ, ∀ ρ ∈ s, (h ρ • A_ρ ρ) i j = c := fun i j ↦
    hs.exists_is_const_of_deriv_eq_zero hs'
      (fun ρ hρ ↦ ((hh ρ hρ).mul (hA ρ hρ i j)).differentiableWithinAt) fun ρ hρ ↦ by
      have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) (heq ρ hρ)
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
      field_simp [hh0 ρ hρ] at hij
      rw [← entrywiseDeriv_apply (fun x ↦ h x • A_ρ x) ρ i j,
        entrywiseDeriv_smul (hh ρ hρ) (hA ρ hρ)]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.zero_apply]
      rcases sq_eq_one_iff.mp hlam with rfl | rfl <;> linarith
  choose C hC using hconst
  refine ⟨Matrix.of C, fun ρ hρ ↦ Matrix.ext fun i j ↦ ?_⟩
  have hCij := hC i j ρ hρ; simp only [Matrix.smul_apply, smul_eq_mul] at hCij
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]; field_simp [hh0 ρ hρ]; linarith

/-- General radial trace constraint `(393), (409)` for `V = 0` when `A_ρ = (1 / h) • C`. -/
theorem subsol_const_matrix_sq_trace {ι : Type*} [Fintype ι] {lam h h' S' α c : ℝ}
    {C : Matrix ι ι ℝ} (hh0 : h ≠ 0) (hc : h * S' - 2 * h' = -c)
    (heq3 : (h' / h) * S' - 2 * lam * α -
      (1 / 4 : ℝ) * (((1 / h) • C) * ((1 / h) • C)).trace = 0) :
    2 * h' ^ 2 - c * h' - 2 * lam * α * h ^ 2 - (1 / 4 : ℝ) * (C * C).trace = 0 := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at heq3
  field_simp [hh0] at heq3; linear_combination (1 / 4 : ℝ) * heq3 - h' * hc

/-- Radial trace constraint `(393)` for `V = 0` derived directly from `FlatFieldEqs2D` at
`calV = 0` on the separable ansatz `(h(ρ) g(v), S(ρ), (1/h(ρ)) C)`. -/
theorem subsol_const_matrix_sq_trace_of_flatFieldEqs2D {ι : Type*} [Fintype ι]
    {lam α c : ℝ} {h g S : ℝ → ℝ} {C : Matrix ι ι ℝ} {ρ v : ℝ}
    (hh : ContDiffAt ℝ 2 h ρ) (hg : ContDiffAt ℝ 2 g v)
    (hg0 : g v ≠ 0) (hg'' : deriv (deriv g) v = -α * g v)
    (hc : h ρ * deriv S ρ - 2 * deriv h ρ = -c)
    (heqs : FlatFieldEqs2D lam (fun x y ↦ h x * g y) (fun x _ ↦ S x)
      (fun _ _ ↦ (0 : ℝ)) (fun x _ ↦ (1 / h x) • C) 0 ρ v) :
    2 * deriv h ρ ^ 2 - c * deriv h ρ - 2 * lam * α * h ρ ^ 2 -
      (1 / 4 : ℝ) * (C * C).trace = 0 := by
  obtain ⟨hh0, _, _, heq3, _⟩ := heqs.subsol_reduced hh hg hg0 hg'' rfl rfl rfl
  simp only [zero_div, mul_zero, add_zero] at heq3
  exact subsol_const_matrix_sq_trace hh0 hc heq3

/-- Radial constraint `(393)` for `V = 0` when `c = 0`, derived from `FlatFieldEqs2D`. -/
theorem subsol_const_matrix_sq_trace_of_c_zero {ι : Type*} [Fintype ι] {lam α : ℝ}
    {h g S : ℝ → ℝ} {C : Matrix ι ι ℝ} {ρ v : ℝ}
    (hh : ContDiffAt ℝ 2 h ρ) (hg : ContDiffAt ℝ 2 g v)
    (hg0 : g v ≠ 0) (hg'' : deriv (deriv g) v = -α * g v)
    (hc0 : h ρ * deriv S ρ - 2 * deriv h ρ = 0)
    (heqs : FlatFieldEqs2D lam (fun x y ↦ h x * g y) (fun x _ ↦ S x)
      (fun _ _ ↦ (0 : ℝ)) (fun x _ ↦ (1 / h x) • C) 0 ρ v) :
    2 * deriv h ρ ^ 2 - 2 * lam * α * h ρ ^ 2 - (1 / 4 : ℝ) * (C * C).trace = 0 := by
  have htr := subsol_const_matrix_sq_trace_of_flatFieldEqs2D hh hg hg0 hg'' (c := 0)
    (by linarith) heqs
  simpa using htr

/-- Obstruction (Erratum #1): when `lam * α = 1`, `h₁^2 + lam * α * h₂^2 = 1` fails for real
`C^2` solutions of `h'' = lam * α * h`. -/
theorem not_exists_real_basis_sum_sq_eq_one {lam α : ℝ} (hk : lam * α = 1) {h₁ h₁' h₂ h₂' : ℝ → ℝ}
    (hh₁ : ∀ ρ, HasDerivAt h₁ (h₁' ρ) ρ) (hh₁' : ∀ ρ, HasDerivAt h₁' (lam * α * h₁ ρ) ρ)
    (hh₂ : ∀ ρ, HasDerivAt h₂ (h₂' ρ) ρ) (hh₂' : ∀ ρ, HasDerivAt h₂' (lam * α * h₂ ρ) ρ)
    (hnorm : ∀ ρ, h₁ ρ ^ 2 + lam * α * h₂ ρ ^ 2 = 1) : False := by
  have hd1 : ∀ ρ, h₁ ρ * h₁' ρ + h₂ ρ * h₂' ρ = 0 := fun ρ ↦ by
    have hd := (((hh₁ ρ).fun_pow 2).fun_add ((hh₂ ρ).fun_pow 2)).unique
      ((hasDerivAt_const ρ (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simpa [hk] using hnorm x))
    simp at hd; linarith
  have hz2 := (((hh₁ 0).fun_mul (hh₁' 0)).fun_add ((hh₂ 0).fun_mul (hh₂' 0))).unique
    ((hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq (Filter.Eventually.of_forall hd1))
  have hn0 : h₁ 0 ^ 2 + h₂ 0 ^ 2 = 1 := by simpa [hk] using hnorm 0
  simp only [hk, one_mul, ← sq] at hz2
  nlinarith [sq_nonneg (h₁' 0), sq_nonneg (h₂' 0)]

/-- Basis quadratic identity for `h₁^2 - lam * α * h₂^2 = 1` (`(lam * α)^2 = 1`). -/
theorem subsol_basis_quadratic_of_sq_sub {lam α a₁ a₂ : ℝ} (hk : (lam * α) ^ 2 = 1)
    {h₁ h₁' h₂ h₂' : ℝ → ℝ} (hh₁ : ∀ ρ, HasDerivAt h₁ (h₁' ρ) ρ)
    (hh₁' : ∀ ρ, HasDerivAt h₁' (lam * α * h₁ ρ) ρ) (hh₂ : ∀ ρ, HasDerivAt h₂ (h₂' ρ) ρ)
    (hh₂' : ∀ ρ, HasDerivAt h₂' (lam * α * h₂ ρ) ρ)
    (hnorm : ∀ ρ, h₁ ρ ^ 2 - lam * α * h₂ ρ ^ 2 = 1) (ρ : ℝ) :
    2 * ((a₁ * h₁' ρ + a₂ * h₂' ρ) ^ 2 - lam * α * (a₁ * h₁ ρ + a₂ * h₂ ρ) ^ 2) =
      2 * (a₂ ^ 2 - lam * α * a₁ ^ 2) := by
  have hd1 : ∀ x, h₁ x * h₁' x - lam * α * (h₂ x * h₂' x) = 0 := fun x ↦ by
    have hd := (((hh₁ x).fun_pow 2).fun_sub (((hh₂ x).fun_pow 2).const_mul (lam * α))).unique
      ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hnorm))
    simp at hd; linarith
  have hz2 := (((hh₁ ρ).fun_mul (hh₁' ρ)).fun_sub
    (((hh₂ ρ).fun_mul (hh₂' ρ)).const_mul (lam * α))).unique
      ((hasDerivAt_const ρ (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hd1))
  have h1d := sub_eq_zero.mp (hd1 ρ)
  have hsq : h₁ ρ ^ 2 * h₁' ρ ^ 2 = h₂ ρ ^ 2 * h₂' ρ ^ 2 := by
    rw [← mul_pow, h1d, mul_pow]; linear_combination (h₂ ρ * h₂' ρ) ^ 2 * hk
  have h2_quad : h₂' ρ ^ 2 - lam * α * h₂ ρ ^ 2 = 1 := by
    linear_combination -(lam * α) * h₁ ρ ^ 2 * (hz2 - lam * α * hnorm ρ) + lam * α * hsq -
      (lam * α) ^ 2 * (h₂' ρ ^ 2 - 1) * hnorm ρ -
      (lam * α * h₂ ρ ^ 2 * (h₂' ρ ^ 2 - 1) + (h₂' ρ ^ 2 - 1)) * hk
  have h1p : h₁' ρ ^ 2 = h₂ ρ ^ 2 := by
    linear_combination hz2 + lam * α * h2_quad - lam * α * hnorm ρ + h₂ ρ ^ 2 * hk
  have h2p : h₂' ρ ^ 2 = h₁ ρ ^ 2 := by linear_combination h2_quad - hnorm ρ
  have hcross : h₁' ρ * h₂' ρ - lam * α * h₁ ρ * h₂ ρ = 0 := sq_eq_zero_iff.mp (by
    linear_combination h₂' ρ ^ 2 * h1p - h₂ ρ ^ 2 * h2p - 2 * lam * α * h₂ ρ * h₂' ρ * h1d +
      (h₁ ρ ^ 2 * h₂ ρ ^ 2 - 2 * h₂ ρ ^ 2 * h₂' ρ ^ 2) * hk)
  linear_combination 2 * a₁ ^ 2 * (h1p - lam * α * hnorm ρ - h₂ ρ ^ 2 * hk) +
    4 * a₁ * a₂ * hcross + 2 * a₂ ^ 2 * (h2p + hnorm ρ)

/-- Swapped basis quadratic identity for `h₂^2 - lam * α * h₁^2 = 1`. -/
theorem subsol_basis_quadratic_of_sq_sub_swapped {lam α a₁ a₂ : ℝ} (hk : (lam * α) ^ 2 = 1)
    {h₁ h₁' h₂ h₂' : ℝ → ℝ} (hh₁ : ∀ ρ, HasDerivAt h₁ (h₁' ρ) ρ)
    (hh₁' : ∀ ρ, HasDerivAt h₁' (lam * α * h₁ ρ) ρ) (hh₂ : ∀ ρ, HasDerivAt h₂ (h₂' ρ) ρ)
    (hh₂' : ∀ ρ, HasDerivAt h₂' (lam * α * h₂ ρ) ρ)
    (hnorm : ∀ ρ, h₂ ρ ^ 2 - lam * α * h₁ ρ ^ 2 = 1) (ρ : ℝ) :
    2 * ((a₁ * h₁' ρ + a₂ * h₂' ρ) ^ 2 - lam * α * (a₁ * h₁ ρ + a₂ * h₂ ρ) ^ 2) =
      2 * (a₁ ^ 2 - lam * α * a₂ ^ 2) := by
  simpa [add_comm] using subsol_basis_quadratic_of_sq_sub (lam := lam) (α := α)
    (a₁ := a₂) (a₂ := a₁) hk hh₂ hh₂' hh₁ hh₁' hnorm ρ

/-- Explicit trigonometric basis (`lam * α = -1`, `h = a₁ cos + a₂ sin`). -/
theorem subsol_trig_basis_trace_constraint {ι : Type*} [Fintype ι] {lam α a₁ a₂ ρ : ℝ}
    (hk : lam * α = -1) (C : Matrix ι ι ℝ) (hcon : 2 * (-a₁ * Real.sin ρ + a₂ * Real.cos ρ) ^ 2 -
      2 * lam * α * (a₁ * Real.cos ρ + a₂ * Real.sin ρ) ^ 2 - (1 / 4 : ℝ) * (C * C).trace = 0) :
    (∀ x : ℝ, Real.cos x ^ 2 - lam * α * Real.sin x ^ 2 = 1) ∧
      2 * (a₁ ^ 2 + a₂ ^ 2) = (1 / 4 : ℝ) * (C * C).trace := by
  have hn : ∀ x : ℝ, Real.cos x ^ 2 - lam * α * Real.sin x ^ 2 = 1 :=
    fun x ↦ by simp [hk, Real.cos_sq_add_sin_sq]
  have hq := subsol_basis_quadratic_of_sq_sub (a₁ := a₁) (a₂ := a₂) (by rw [hk]; norm_num)
    Real.hasDerivAt_cos (fun x ↦ by simpa [hk] using (Real.hasDerivAt_sin x).fun_neg)
    Real.hasDerivAt_sin (fun x ↦ by simpa [hk] using Real.hasDerivAt_cos x) hn ρ
  exact ⟨hn, by linear_combination hcon - hq + 2 * a₁ ^ 2 * hk⟩

/-- Explicit hyperbolic basis `(cosh, sinh)` (`lam * α = 1`, `h = a₁ cosh + a₂ sinh`). -/
theorem subsol_hyperbolic_basis_trace_constraint {ι : Type*} [Fintype ι] {lam α a₁ a₂ ρ : ℝ}
    (hk : lam * α = 1) (C : Matrix ι ι ℝ) (hcon : 2 * (a₁ * Real.sinh ρ + a₂ * Real.cosh ρ) ^ 2 -
      2 * lam * α * (a₁ * Real.cosh ρ + a₂ * Real.sinh ρ) ^ 2 - (1 / 4 : ℝ) * (C * C).trace = 0) :
    (∀ x : ℝ, Real.cosh x ^ 2 - lam * α * Real.sinh x ^ 2 = 1) ∧
      2 * (a₂ ^ 2 - a₁ ^ 2) = (1 / 4 : ℝ) * (C * C).trace := by
  have hn : ∀ x : ℝ, Real.cosh x ^ 2 - lam * α * Real.sinh x ^ 2 = 1 :=
    fun x ↦ by simp [hk, Real.cosh_sq_sub_sinh_sq]
  have hq := subsol_basis_quadratic_of_sq_sub (a₁ := a₁) (a₂ := a₂) (by rw [hk]; norm_num)
    Real.hasDerivAt_cosh (fun x ↦ by simpa [hk] using Real.hasDerivAt_sinh x)
    Real.hasDerivAt_sinh (fun x ↦ by simpa [hk] using Real.hasDerivAt_cosh x) hn ρ
  exact ⟨hn, by linear_combination hcon - hq + 2 * a₁ ^ 2 * hk⟩

/-- Swapped hyperbolic basis `(sinh, cosh)` (`lam * α = 1`, `h = a₁ sinh + a₂ cosh`). -/
theorem subsol_hyperbolic_swapped_basis_trace_constraint {ι : Type*} [Fintype ι]
    {lam α a₁ a₂ ρ : ℝ} (hk : lam * α = 1) (C : Matrix ι ι ℝ)
    (hcon : 2 * (a₁ * Real.cosh ρ + a₂ * Real.sinh ρ) ^ 2 - 2 * lam * α *
      (a₁ * Real.sinh ρ + a₂ * Real.cosh ρ) ^ 2 - (1 / 4 : ℝ) * (C * C).trace = 0) :
    (∀ x : ℝ, Real.cosh x ^ 2 - lam * α * Real.sinh x ^ 2 = 1) ∧
      2 * (a₁ ^ 2 - a₂ ^ 2) = (1 / 4 : ℝ) * (C * C).trace := by
  have hn : ∀ x : ℝ, Real.cosh x ^ 2 - lam * α * Real.sinh x ^ 2 = 1 :=
    fun x ↦ by simp [hk, Real.cosh_sq_sub_sinh_sq]
  have hq := subsol_basis_quadratic_of_sq_sub_swapped (a₁ := a₁) (a₂ := a₂) (by rw [hk]; norm_num)
    Real.hasDerivAt_sinh (fun x ↦ by simpa [hk] using Real.hasDerivAt_cosh x)
    Real.hasDerivAt_cosh (fun x ↦ by simpa [hk] using Real.hasDerivAt_sinh x) hn ρ
  exact ⟨hn, by linear_combination hcon - hq + 2 * a₂ ^ 2 * hk⟩

/-- Trigonometric basis trace constraint derived directly from `FlatFieldEqs2D` (`calV = 0`). -/
theorem subsol_trig_basis_of_flatFieldEqs2D {ι : Type*} [Fintype ι] {lam α a₁ a₂ ρ v : ℝ}
    (hk : lam * α = -1) {g S : ℝ → ℝ} {C : Matrix ι ι ℝ}
    (hg : ContDiffAt ℝ 2 g v) (hg0 : g v ≠ 0) (hg'' : deriv (deriv g) v = -α * g v)
    (hc : (a₁ * Real.cos ρ + a₂ * Real.sin ρ) * deriv S ρ -
      2 * (-a₁ * Real.sin ρ + a₂ * Real.cos ρ) = 0)
    (heqs : let h := fun x ↦ a₁ * Real.cos x + a₂ * Real.sin x
      FlatFieldEqs2D lam (fun x y ↦ h x * g y) (fun x _ ↦ S x) (fun _ _ ↦ 0)
        (fun x _ ↦ (1 / h x) • C) 0 ρ v) :
    2 * (a₁ ^ 2 + a₂ ^ 2) = (1 / 4 : ℝ) * (C * C).trace := by
  let h : ℝ → ℝ := fun x ↦ a₁ * Real.cos x + a₂ * Real.sin x
  have hh_cd : ContDiff ℝ 2 h :=
    (contDiff_const.mul Real.contDiff_cos).add (contDiff_const.mul Real.contDiff_sin)
  have hder : deriv h ρ = -a₁ * Real.sin ρ + a₂ * Real.cos ρ := by
    have hd := ((Real.hasDerivAt_cos ρ).const_mul a₁).fun_add
      ((Real.hasDerivAt_sin ρ).const_mul a₂)
    rw [hd.deriv]; ring
  have htr := subsol_const_matrix_sq_trace_of_c_zero (hh_cd.contDiffAt) hg hg0 hg''
    (by dsimp only [h]; linarith) heqs
  rw [hder] at htr
  exact (subsol_trig_basis_trace_constraint hk C htr).2

/-- Hyperbolic basis `(cosh, sinh)` trace constraint derived directly from `FlatFieldEqs2D`
(`calV = 0`). -/
theorem subsol_hyperbolic_basis_of_flatFieldEqs2D {ι : Type*} [Fintype ι] {lam α a₁ a₂ ρ v : ℝ}
    (hk : lam * α = 1) {g S : ℝ → ℝ} {C : Matrix ι ι ℝ}
    (hg : ContDiffAt ℝ 2 g v) (hg0 : g v ≠ 0) (hg'' : deriv (deriv g) v = -α * g v)
    (hc : (a₁ * Real.cosh ρ + a₂ * Real.sinh ρ) * deriv S ρ -
      2 * (a₁ * Real.sinh ρ + a₂ * Real.cosh ρ) = 0)
    (heqs : let h := fun x ↦ a₁ * Real.cosh x + a₂ * Real.sinh x
      FlatFieldEqs2D lam (fun x y ↦ h x * g y) (fun x _ ↦ S x) (fun _ _ ↦ 0)
        (fun x _ ↦ (1 / h x) • C) 0 ρ v) :
    2 * (a₂ ^ 2 - a₁ ^ 2) = (1 / 4 : ℝ) * (C * C).trace := by
  let h : ℝ → ℝ := fun x ↦ a₁ * Real.cosh x + a₂ * Real.sinh x
  have hh_cd : ContDiff ℝ 2 h :=
    (contDiff_const.mul Real.contDiff_cosh).add (contDiff_const.mul Real.contDiff_sinh)
  have hder : deriv h ρ = a₁ * Real.sinh ρ + a₂ * Real.cosh ρ := by
    have hd := ((Real.hasDerivAt_cosh ρ).const_mul a₁).fun_add
      ((Real.hasDerivAt_sinh ρ).const_mul a₂)
    exact hd.deriv
  have htr := subsol_const_matrix_sq_trace_of_c_zero (hh_cd.contDiffAt) hg hg0 hg''
    (by dsimp only [h]; linarith) heqs
  rw [hder] at htr
  exact (subsol_hyperbolic_basis_trace_constraint hk C htr).2

/-- Linear `h(ρ) = a₁ + a₂ * ρ` (`α = 0`, `calV = 0`) derived directly from `FlatFieldEqs2D`,
giving `2 * a₂^2 - c * a₂ - (1 / 4) Tr(C^2) = 0` (`fortschr.tex:409-419`). -/
theorem subsol_linear_basis_trace_constraint {ι : Type*} [Fintype ι] {lam c a₁ a₂ ρ v : ℝ}
    {g S : ℝ → ℝ} {C : Matrix ι ι ℝ}
    (hg : ContDiffAt ℝ 2 g v) (hg0 : g v ≠ 0) (hg'' : deriv (deriv g) v = -(0 : ℝ) * g v)
    (hc : (a₁ + a₂ * ρ) * deriv S ρ - 2 * a₂ = -c)
    (heqs : let h := fun x ↦ a₁ + a₂ * x
      FlatFieldEqs2D lam (fun x y ↦ h x * g y) (fun x _ ↦ S x) (fun _ _ ↦ 0)
        (fun x _ ↦ (1 / h x) • C) 0 ρ v) :
    2 * a₂ ^ 2 - c * a₂ - (1 / 4 : ℝ) * (C * C).trace = 0 := by
  let h : ℝ → ℝ := fun x ↦ a₁ + a₂ * x
  have hh_cd : ContDiff ℝ 2 h := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hder : deriv h ρ = a₂ := by
    have hd := (hasDerivAt_const ρ a₁).fun_add ((hasDerivAt_id' ρ).const_mul a₂)
    rw [hd.deriv]; ring
  have hc' : h ρ * deriv S ρ - 2 * deriv h ρ = -c := by dsimp only [h]; linarith
  have htr := subsol_const_matrix_sq_trace_of_flatFieldEqs2D (hh_cd.contDiffAt) hg hg0 hg''
    hc' heqs
  simpa [hder] using htr

end Papers.arxiv_2404_18247
