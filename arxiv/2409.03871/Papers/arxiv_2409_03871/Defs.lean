module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, Bahman Gharesifard, Christian
   Ebenbauer, "Inferring Global Exponential Stability Properties using Lie-bracket
   Approximations", arXiv:2409.03871, https://arxiv.org/abs/2409.03871. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Input-Affine Systems, Lie-Bracket Systems, and Standing Assumptions

Core carriers, standing assumptions, Lie derivatives, and Lie brackets of time-varying vector fields
on $\mathbb{R}^n$ for `arXiv:2409.03871v1` (*Inferring Global Exponential Stability Properties using
Lie-bracket Approximations (Extended Version)*, Marc Weber, Bahman Gharesifard, Christian
Ebenbauer).

## Main declarations

* `Papers.arxiv_2409_03871.ditherPeriod`, `Papers.arxiv_2409_03871.gammaCoeff`:
  fundamental dither period $T = 2\pi\omega^{-1}$ and Lie-bracket interaction coefficient
  $\gamma_{ij}(\omega)$.
* `Papers.arxiv_2409_03871.timePartial`, `Papers.arxiv_2409_03871.lieDeriv`,
  `Papers.arxiv_2409_03871.lieBracketField`: time partial derivative $\partial_1 g$, essential
  spatial Lie derivative $\mathcal{L}_g h$, and Lie bracket $[g, h] = \mathcal{L}_g h -
  \mathcal{L}_h g$ on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2409_03871.esVectorField`, `Papers.arxiv_2409_03871.lbsBracketTerm`,
  `Papers.arxiv_2409_03871.lbsVectorField`: vector fields of the input-affine system `(S)` and
  the associated Lie-bracket system `(LBS)`.
* `Papers.arxiv_2409_03871.AssumptionUi`, `Papers.arxiv_2409_03871.AssumptionFiWith`,
  `Papers.arxiv_2409_03871.AssumptionFi`, `Papers.arxiv_2409_03871.AssumptionPi`: standing
  conditions on virtual inputs $u_i$, control vector fields $f_i$, and power interaction.

## Source correspondence

* `src/sections/problem-statement/es-lbs.tex`:
  `\label{eqn:es-system}`, `\label{eqn:gamma-ij}`.
* `src/assumptions/ui.tex`: `\label{ass:ui}`.
* `src/assumptions/fi.tex`: `\label{ass:fi}`
  (`\label{ass:fi:2:1}`–`\label{ass:fi:2:5}`).
* `src/assumptions/pi.tex`: `\label{ass:pi}`.
-/

@[expose] public section

namespace Papers.arxiv_2409_03871

open Filter Function MeasureTheory Set
open scoped BigOperators NNReal Topology

noncomputable section

/-! ### 1. Dither period, extended channels, and interaction coefficients -/

/-- Fundamental dither period $T(\omega) = 2\pi / \omega$ for frequency $\omega > 0$. -/
def ditherPeriod (ω : ℝ) : ℝ := 2 * Real.pi / ω

theorem ditherPeriod_def (ω : ℝ) : ditherPeriod ω = 2 * Real.pi / ω := rfl

@[simp]
theorem ditherPeriod_pos {ω : ℝ} (hω : 0 < ω) : 0 < ditherPeriod ω :=
  div_pos Real.two_pi_pos hω

theorem mul_ditherPeriod {ω : ℝ} (hω : ω ≠ 0) : ω * ditherPeriod ω = 2 * Real.pi := by
  rw [ditherPeriod_def, mul_div_cancel₀ _ hω]

/-- Extended input channels on `Fin (l + 1)`, setting channel `0` to the constant `1` and channel
`i.succ` to `u i`. -/
def extInput {l : ℕ} (u : Fin l → ℝ → ℝ) : Fin (l + 1) → ℝ → ℝ :=
  Fin.cases (fun _ ↦ 1) u

@[simp]
theorem extInput_zero {l : ℕ} (u : Fin l → ℝ → ℝ) (s : ℝ) : extInput u 0 s = 1 := rfl

@[simp]
theorem extInput_succ {l : ℕ} (u : Fin l → ℝ → ℝ) (i : Fin l) (s : ℝ) :
    extInput u i.succ s = u i s := rfl

/-- Extended frequency exponents on `Fin (l + 1)`, setting exponent `0` to `0` and exponent
`i.succ` to `p i`. -/
def extPower {l : ℕ} (p : Fin l → ℝ) : Fin (l + 1) → ℝ :=
  Fin.cases 0 p

@[simp]
theorem extPower_zero {l : ℕ} (p : Fin l → ℝ) : extPower p 0 = 0 := rfl

@[simp]
theorem extPower_succ {l : ℕ} (p : Fin l → ℝ) (i : Fin l) : extPower p i.succ = p i := rfl

/-- Unscaled single-period iterated dither integral
$\frac{1}{2\pi} \int_0^{2\pi} \int_0^\theta u_j(\theta) u_i(\tau) \, d\tau \, d\theta$. -/
def unitPeriodIteratedIntegral {l : ℕ} (u : Fin l → ℝ → ℝ) (i j : Fin l) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ τ in (0 : ℝ)..θ, u j θ * u i τ

theorem unitPeriodIteratedIntegral_def {l : ℕ} (u : Fin l → ℝ → ℝ) (i j : Fin l) :
    unitPeriodIteratedIntegral u i j =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ τ in (0 : ℝ)..θ, u j θ * u i τ := rfl

/-- Lie-bracket interaction coefficient
$\gamma_{ij}(\omega) = \frac{\omega^{p_i + p_j}}{T} \int_0^T \int_0^\theta u_j(\omega\theta)
u_i(\omega\tau) \, d\tau \, d\theta$ with $T = 2\pi / \omega$. -/
def gammaCoeff {l : ℕ} (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (i j : Fin l) (ω : ℝ) : ℝ :=
  (ω ^ (p i + p j) / ditherPeriod ω) *
    ∫ θ in (0 : ℝ)..ditherPeriod ω, ∫ τ in (0 : ℝ)..θ, u j (ω * θ) * u i (ω * τ)

theorem gammaCoeff_def {l : ℕ} (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (i j : Fin l) (ω : ℝ) :
    gammaCoeff u p i j ω =
      (ω ^ (p i + p j) / ditherPeriod ω) *
        ∫ θ in (0 : ℝ)..ditherPeriod ω, ∫ τ in (0 : ℝ)..θ, u j (ω * θ) * u i (ω * τ) := rfl

/-! ### 2. Time partial derivative, essential Lie derivative, and Lie bracket -/

/-- Partial derivative with respect to the first (time) argument $\partial_1 g(t, x)$. -/
def timePartial {n : ℕ}
    (g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  deriv (fun s ↦ g s x) t

theorem timePartial_def {n : ℕ}
    (g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    timePartial g t x = deriv (fun s ↦ g s x) t := rfl

@[simp]
theorem timePartial_const {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    timePartial (fun _ ↦ h) t x = 0 :=
  deriv_const t (h x)

/-- Essential spatial Lie derivative $\mathcal{L}_g h(t, x)$, defined as the limit along
`𝓝 x ⊓ ae volume` of $y \mapsto D_x h(t, y)[g(t, y)]$. -/
def lieDeriv {n : ℕ}
    (g h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  limUnder (𝓝 x ⊓ ae volume) (fun y ↦ fderiv ℝ (h t) y (g t y))

theorem lieDeriv_def {n : ℕ}
    (g h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieDeriv g h t x = limUnder (𝓝 x ⊓ ae volume) (fun y ↦ fderiv ℝ (h t) y (g t y)) := rfl

/-- The filter `𝓝 x ⊓ ae volume` on `EuclideanSpace ℝ (Fin n)` is nontrivial for every `n : ℕ`
and `x`. -/
theorem nhds_inf_ae_volume_neBot {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (𝓝 x ⊓ ae (volume : Measure (EuclideanSpace ℝ (Fin n)))).NeBot := by
  rw [Filter.inf_neBot_iff]
  intro U hU S hS
  obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hU
  have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) V :=
    hVopen.measure_pos volume ⟨x, hxV⟩
  have hne : (V ∩ S).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : V ⊆ Sᶜ :=
      subset_compl_iff_disjoint_right.mpr (disjoint_iff_inter_eq_empty.mpr hemp)
    exact hpos.ne' (measure_mono_null hsub (mem_ae_iff.mp hS))
  exact hne.mono (inter_subset_inter_left S hVU)

theorem lieDeriv_eq_of_tendsto {n : ℕ}
    {g h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} {x v : EuclideanSpace ℝ (Fin n)}
    (ht : Tendsto (fun y ↦ fderiv ℝ (h t) y (g t y)) (𝓝 x ⊓ ae volume) (𝓝 v)) :
    lieDeriv g h t x = v := by
  have := nhds_inf_ae_volume_neBot x
  exact ht.limUnder_eq

theorem lieDeriv_eq_fderiv_of_continuousAt {n : ℕ}
    {g h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hc : ContinuousAt (fun y ↦ fderiv ℝ (h t) y (g t y)) x) :
    lieDeriv g h t x = fderiv ℝ (h t) x (g t x) :=
  lieDeriv_eq_of_tendsto (hc.tendsto.mono_left inf_le_left)

theorem lieDeriv_eq_fderiv_of_contDiffAt {n : ℕ}
    {g h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ContinuousAt (g t) x) (hh : ContDiffAt ℝ 1 (h t) x) :
    lieDeriv g h t x = fderiv ℝ (h t) x (g t x) :=
  lieDeriv_eq_fderiv_of_continuousAt ((hh.continuousAt_fderiv one_ne_zero).clm_apply hg)

private lemma ae_eq_of_forall_tendsto_nhds_inf_ae {α β : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α]
    [MetricSpace β] {μ : Measure α} {Φ ψ : α → β} (hψ : Continuous ψ)
    (hlim : ∀ x, Tendsto Φ (𝓝 x ⊓ ae μ) (𝓝 (ψ x))) :
    Φ =ᵐ[μ] ψ := by
  have hnull : ∀ k : ℕ, μ {y | (1 : ℝ) / ((k : ℝ) + 1) ≤ dist (Φ y) (ψ y)} = 0 := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hloc : ∀ x : α, ∃ W : Set α, IsOpen W ∧ x ∈ W ∧
        μ (W ∩ {y | ε ≤ dist (Φ y) (ψ y)}) = 0 := by
      intro x
      have h1 : {y | dist (ψ y) (ψ x) < ε / 2} ∈ 𝓝 x :=
        (hψ.tendsto x).eventually (Metric.ball_mem_nhds (ψ x) (half_pos hε))
      have h2 : {y | dist (Φ y) (ψ x) < ε / 2} ∈ 𝓝 x ⊓ ae μ :=
        (hlim x).eventually (Metric.ball_mem_nhds (ψ x) (half_pos hε))
      rw [Filter.mem_inf_iff] at h2
      obtain ⟨U₂, hU₂, S, hS, hsub⟩ := h2
      set W := interior ({y | dist (ψ y) (ψ x) < ε / 2} ∩ U₂)
      refine ⟨W, isOpen_interior, mem_interior_iff_mem_nhds.mpr (Filter.inter_mem h1 hU₂), ?_⟩
      refine measure_mono_null (fun y hy ↦ ?_) (mem_ae_iff.mp hS)
      rcases hy with ⟨hyW, hyε⟩
      have hy_in := interior_subset hyW
      intro hyS
      have hΦx : dist (Φ y) (ψ x) < ε / 2 := by
        have hy_mem : y ∈ {z | dist (Φ z) (ψ x) < ε / 2} := hsub ▸ ⟨hy_in.2, hyS⟩
        exact hy_mem
      have hψx : dist (ψ y) (ψ x) < ε / 2 := hy_in.1
      have htri : dist (Φ y) (ψ y) ≤ dist (Φ y) (ψ x) + dist (ψ x) (ψ y) := dist_triangle _ _ _
      rw [dist_comm (ψ x) (ψ y)] at htri
      dsimp at hyε
      linarith
    choose W hWopen hxW hWnull using hloc
    obtain ⟨c, hc_count, hc_cov⟩ := TopologicalSpace.countable_cover_nhds fun x ↦
      (hWopen x).mem_nhds (hxW x)
    have hsub : {y | ε ≤ dist (Φ y) (ψ y)} ⊆ ⋃ x ∈ c, W x ∩ {y | ε ≤ dist (Φ y) (ψ y)} := by
      intro y hy
      have hy_univ : y ∈ ⋃ x ∈ c, W x := hc_cov.symm ▸ mem_univ y
      obtain ⟨x, hxc, hyWx⟩ := mem_iUnion₂.mp hy_univ
      exact mem_iUnion₂.mpr ⟨x, hxc, hyWx, hy⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff hc_count).mpr fun x _ ↦ hWnull x)
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {y | Φ y ≠ ψ y} ⊆ ⋃ k : ℕ, {y | (1 : ℝ) / ((k : ℝ) + 1) ≤ dist (Φ y) (ψ y)} := by
    intro y hy
    have hd : 0 < dist (Φ y) (ψ y) := dist_pos.mpr hy
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hd
    exact mem_iUnion.mpr ⟨k, hk.le⟩
  exact measure_mono_null hsub (measure_iUnion_null hnull)

/-- Control-theoretic Lie bracket $[g, h](t, x) = \mathcal{L}_g h(t, x) - \mathcal{L}_h g(t, x)$
of two time-varying vector fields on `EuclideanSpace ℝ (Fin n)`. -/
def lieBracketField {n : ℕ}
    (g h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  lieDeriv g h t x - lieDeriv h g t x

theorem lieBracketField_def {n : ℕ}
    (g h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieBracketField g h t x = lieDeriv g h t x - lieDeriv h g t x := rfl

@[simp]
theorem lieBracketField_self {n : ℕ}
    (g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieBracketField g g t x = 0 :=
  sub_self _

theorem lieBracketField_swap {n : ℕ}
    (g h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lieBracketField g h t x = -lieBracketField h g t x := by
  simp [lieBracketField]

/-- On $C^1$ vector fields, `lieBracketField` coincides with `VectorField.lieBracket ℝ`. -/
theorem lieBracketField_eq_vectorField_lieBracket {n : ℕ}
    {g h : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ 1 (g t) x) (hh : ContDiffAt ℝ 1 (h t) x) :
    lieBracketField g h t x = VectorField.lieBracket ℝ (g t) (h t) x := by
  rw [lieBracketField_def, lieDeriv_eq_fderiv_of_contDiffAt hg.continuousAt hh,
    lieDeriv_eq_fderiv_of_contDiffAt hh.continuousAt hg, VectorField.lieBracket]

/-! ### 3. Input-affine system `(S)` and associated Lie-bracket system `(LBS)` -/

/-- Right-hand side vector field of the input-affine system `(S)`:
$f_\omega(t, x) = f_0(t, x) + \sum_{i=1}^l \omega^{p_i} u_i(\omega t) f_i(t, x)$. -/
def esVectorField {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  f 0 t x + ∑ i : Fin l, (ω ^ p i * u i (ω * t)) • f i.succ t x

theorem esVectorField_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    esVectorField f u p ω t x =
      f 0 t x + ∑ i : Fin l, (ω ^ p i * u i (ω * t)) • f i.succ t x := rfl

theorem esVectorField_eq_sum_ext {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω : ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    esVectorField f u p ω t x =
      ∑ i : Fin (l + 1), (ω ^ extPower p i * extInput u i (ω * t)) • f i t x := by
  rw [Fin.sum_univ_succ, extPower_zero, Real.rpow_zero, extInput_zero, mul_one, one_smul]
  rfl

/-- Asymptotic Lie-bracket drift term
$\lim_{\omega \to \infty} \gamma_{ij}(\omega) [f_i, f_j](t, x)$ for channels $(i, j)$. -/
def lbsBracketTerm {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (i j : Fin l)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  limUnder atTop (fun ω : ℝ ↦ gammaCoeff u p i j ω • lieBracketField (f i.succ) (f j.succ) t x)

theorem lbsBracketTerm_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (i j : Fin l)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lbsBracketTerm f u p i j t x =
      limUnder atTop
        (fun ω : ℝ ↦ gammaCoeff u p i j ω • lieBracketField (f i.succ) (f j.succ) t x) := rfl

/-- Upper-triangular index pairs
$\{(i, j) \in \mathrm{Fin}\,l \times \mathrm{Fin}\,l \mid i < j\}$. -/
def upperPairs (l : ℕ) : Finset (Fin l × Fin l) :=
  Finset.univ.filter fun ij ↦ ij.1 < ij.2

theorem upperPairs_def (l : ℕ) :
    upperPairs l = Finset.univ.filter fun ij ↦ ij.1 < ij.2 := rfl

@[simp]
theorem mem_upperPairs {l : ℕ} {ij : Fin l × Fin l} :
    ij ∈ upperPairs l ↔ ij.1 < ij.2 := by
  simp [upperPairs]

theorem card_upperPairs (l : ℕ) : (upperPairs l).card = l * (l - 1) / 2 := by
  have hbij : (upperPairs l).card =
      (Finset.univ.powersetCard 2 : Finset (Finset (Fin l))).card := by
    refine Finset.card_bij (fun ij _ ↦ {ij.1, ij.2}) ?_ ?_ ?_
    · intro ij hij
      rw [mem_upperPairs] at hij
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hij.ne⟩
    · intro a ha b hb heq
      rw [mem_upperPairs] at ha hb
      have ha1 : a.1 ∈ ({b.1, b.2} : Finset (Fin l)) := heq ▸ Finset.mem_insert_self _ _
      have ha2 : a.2 ∈ ({b.1, b.2} : Finset (Fin l)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hb1 : b.1 ∈ ({a.1, a.2} : Finset (Fin l)) := heq.symm ▸ Finset.mem_insert_self _ _
      have hb2 : b.2 ∈ ({a.1, a.2} : Finset (Fin l)) :=
        heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2 hb1 hb2
      ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact ⟨(x, y), mem_upperPairs.mpr hlt, rfl⟩
      · exact absurd rfl hxy
      · exact ⟨(y, x), mem_upperPairs.mpr hgt, Finset.pair_comm y x⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_fin, Nat.choose_two_right]

/-- Right-hand side vector field of the associated Lie-bracket system `(LBS)`:
$\bar{f}(t, x) = f_0(t, x) + \sum_{1 \le i < j \le l} \lim_{\omega \to \infty}
\gamma_{ij}(\omega) [f_i, f_j](t, x)$. -/
def lbsVectorField {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  f 0 t x + ∑ ij ∈ upperPairs l, lbsBracketTerm f u p ij.1 ij.2 t x

theorem lbsVectorField_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lbsVectorField f u p t x =
      f 0 t x + ∑ ij ∈ upperPairs l, lbsBracketTerm f u p ij.1 ij.2 t x := rfl

/-! ### 4. Standing assumptions (`ass:ui`, `ass:fi`, `ass:pi`) -/

/-- Standing conditions on the virtual inputs (dither signals) $u_1, \dots, u_l$:
each $u_i$ is measurable with $|u_i(t)| \le 1$ for all $t \in \mathbb{R}$, $2\pi$-periodic, and
has zero mean over $[0, 2\pi]$. -/
structure AssumptionUi {l : ℕ} (u : Fin l → ℝ → ℝ) : Prop where
  /-- Measurability of each dither channel $u_i$. -/
  measurable : ∀ i : Fin l, Measurable (u i)
  /-- Uniform amplitude bound $|u_i(t)| \le 1$ for all $t \in \mathbb{R}$. -/
  abs_le_one : ∀ (i : Fin l) (t : ℝ), |u i t| ≤ 1
  /-- Periodicity $u_i(t + 2\pi) = u_i(t)$ for all $t \in \mathbb{R}$. -/
  periodic : ∀ i : Fin l, Function.Periodic (u i) (2 * Real.pi)
  /-- Zero mean $\int_0^{2\pi} u_i(t) \, dt = 0$ over one period. -/
  integral_zero : ∀ i : Fin l, (∫ t in (0 : ℝ)..(2 * Real.pi), u i t) = 0

/-- Standing regularity, global uniform $L$-Lipschitz, and origin-equilibrium conditions on the
vector fields $f_0, f_1, \dots, f_l$ with explicit Lipschitz constant $L > 0$. -/
structure AssumptionFiWith {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L : ℝ) : Prop where
  /-- Positivity of the shared Lipschitz constant $L > 0$. -/
  L_pos : 0 < L
  /-- Continuity of $t \mapsto f_i(t, x)$ for each $i$ and $x$. -/
  cont_f : ∀ (i : Fin (l + 1)) (x : EuclideanSpace ℝ (Fin n)), Continuous (fun t ↦ f i t x)
  /-- Global uniform $L$-Lipschitz continuity of $x \mapsto f_i(t, x)$. -/
  lip_f : ∀ (i : Fin (l + 1)) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)),
    ‖f i t x - f i t y‖ ≤ L * ‖x - y‖
  /-- Equilibrium at the origin $f_i(t, 0) = 0$. -/
  zero_f : ∀ (i : Fin (l + 1)) (t : ℝ), f i t 0 = 0
  /-- Time differentiability of $s \mapsto f_i(s, x)$ guarding $\partial_1 f_i$. -/
  diff_time_f : ∀ (i : Fin (l + 1)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
    DifferentiableAt ℝ (fun s ↦ f i s x) t
  /-- Continuity of $t \mapsto \partial_1 f_i(t, x)$. -/
  cont_df : ∀ (i : Fin (l + 1)) (x : EuclideanSpace ℝ (Fin n)),
    Continuous (fun t ↦ timePartial (f i) t x)
  /-- Global uniform $L$-Lipschitz continuity of $x \mapsto \partial_1 f_i(t, x)$. -/
  lip_df : ∀ (i : Fin (l + 1)) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)),
    ‖timePartial (f i) t x - timePartial (f i) t y‖ ≤ L * ‖x - y‖
  /-- Equilibrium $\partial_1 f_i(t, 0) = 0$. -/
  zero_df : ∀ (i : Fin (l + 1)) (t : ℝ), timePartial (f i) t 0 = 0
  /-- Existence of the essential limit defining $\mathcal{L}_{f_j} f_i(t, x)$ at every $(t, x)$. -/
  tendsto_lie1 : ∀ (i j : Fin (l + 1)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
    ∃ v, Tendsto (fun y ↦ fderiv ℝ (f i t) y (f j t y)) (𝓝 x ⊓ ae volume) (𝓝 v)
  /-- Continuity of $t \mapsto \mathcal{L}_{f_j} f_i(t, x)$. -/
  cont_lie1 : ∀ (i j : Fin (l + 1)) (x : EuclideanSpace ℝ (Fin n)),
    Continuous (fun t ↦ lieDeriv (f j) (f i) t x)
  /-- Global uniform $L$-Lipschitz continuity of $x \mapsto \mathcal{L}_{f_j} f_i(t, x)$. -/
  lip_lie1 : ∀ (i j : Fin (l + 1)) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)),
    ‖lieDeriv (f j) (f i) t x - lieDeriv (f j) (f i) t y‖ ≤ L * ‖x - y‖
  /-- Equilibrium $\mathcal{L}_{f_j} f_i(t, 0) = 0$. -/
  zero_lie1 : ∀ (i j : Fin (l + 1)) (t : ℝ), lieDeriv (f j) (f i) t 0 = 0
  /-- Time differentiability of $s \mapsto \mathcal{L}_{f_j} f_i(s, x)$ guarding
  $\partial_1 \mathcal{L}_{f_j} f_i$. -/
  diff_time_lie1 : ∀ (i j : Fin (l + 1)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
    DifferentiableAt ℝ (fun s ↦ lieDeriv (f j) (f i) s x) t
  /-- Continuity of $t \mapsto \partial_1 \mathcal{L}_{f_j} f_i(t, x)$. -/
  cont_dlie1 : ∀ (i j : Fin (l + 1)) (x : EuclideanSpace ℝ (Fin n)),
    Continuous (fun t ↦ timePartial (lieDeriv (f j) (f i)) t x)
  /-- Global uniform $L$-Lipschitz continuity of
  $x \mapsto \partial_1 \mathcal{L}_{f_j} f_i(t, x)$. -/
  lip_dlie1 : ∀ (i j : Fin (l + 1)) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)),
    ‖timePartial (lieDeriv (f j) (f i)) t x - timePartial (lieDeriv (f j) (f i)) t y‖ ≤
      L * ‖x - y‖
  /-- Equilibrium $\partial_1 \mathcal{L}_{f_j} f_i(t, 0) = 0$. -/
  zero_dlie1 : ∀ (i j : Fin (l + 1)) (t : ℝ), timePartial (lieDeriv (f j) (f i)) t 0 = 0
  /-- Existence of the essential limit defining $\mathcal{L}_{f_m}\mathcal{L}_{f_j} f_i(t, x)$ at
  every $(t, x)$. -/
  tendsto_lie2 : ∀ (i j m : Fin (l + 1)) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
    ∃ v, Tendsto (fun y ↦ fderiv ℝ (lieDeriv (f j) (f i) t) y (f m t y))
      (𝓝 x ⊓ ae volume) (𝓝 v)
  /-- Continuity of $t \mapsto \mathcal{L}_{f_m}\mathcal{L}_{f_j} f_i(t, x)$. -/
  cont_lie2 : ∀ (i j m : Fin (l + 1)) (x : EuclideanSpace ℝ (Fin n)),
    Continuous (fun t ↦ lieDeriv (f m) (lieDeriv (f j) (f i)) t x)
  /-- Global uniform $L$-Lipschitz continuity of
  $x \mapsto \mathcal{L}_{f_m}\mathcal{L}_{f_j} f_i(t, x)$. -/
  lip_lie2 : ∀ (i j m : Fin (l + 1)) (t : ℝ) (x y : EuclideanSpace ℝ (Fin n)),
    ‖lieDeriv (f m) (lieDeriv (f j) (f i)) t x -
        lieDeriv (f m) (lieDeriv (f j) (f i)) t y‖ ≤ L * ‖x - y‖
  /-- Equilibrium $\mathcal{L}_{f_m}\mathcal{L}_{f_j} f_i(t, 0) = 0$. -/
  zero_lie2 : ∀ (i j m : Fin (l + 1)) (t : ℝ),
    lieDeriv (f m) (lieDeriv (f j) (f i)) t 0 = 0

/-- Standing conditions on the vector fields $f_0, f_1, \dots, f_l$ with existential Lipschitz
constant $L > 0$. -/
def AssumptionFi {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ L : ℝ, AssumptionFiWith f L

theorem assumptionFi_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    AssumptionFi f = ∃ L : ℝ, AssumptionFiWith f L := rfl

/-- Monotonicity of `AssumptionFiWith` in the Lipschitz bound `L`. -/
theorem AssumptionFiWith.mono {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L L' : ℝ} (hf : AssumptionFiWith f L) (hLL' : L ≤ L') :
    AssumptionFiWith f L' where
  L_pos := hf.L_pos.trans_le hLL'
  cont_f := hf.cont_f
  lip_f i t x y := (hf.lip_f i t x y).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))
  zero_f := hf.zero_f
  diff_time_f := hf.diff_time_f
  cont_df := hf.cont_df
  lip_df i t x y := (hf.lip_df i t x y).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))
  zero_df := hf.zero_df
  tendsto_lie1 := hf.tendsto_lie1
  cont_lie1 := hf.cont_lie1
  lip_lie1 i j t x y :=
    (hf.lip_lie1 i j t x y).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))
  zero_lie1 := hf.zero_lie1
  diff_time_lie1 := hf.diff_time_lie1
  cont_dlie1 := hf.cont_dlie1
  lip_dlie1 i j t x y :=
    (hf.lip_dlie1 i j t x y).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))
  zero_dlie1 := hf.zero_dlie1
  tendsto_lie2 := hf.tendsto_lie2
  cont_lie2 := hf.cont_lie2
  lip_lie2 i j m t x y :=
    (hf.lip_lie2 i j m t x y).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))
  zero_lie2 := hf.zero_lie2

theorem AssumptionFiWith.norm_f_le {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hf : AssumptionFiWith f L) (i : Fin (l + 1)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖f i t x‖ ≤ L * ‖x‖ := by
  simpa [hf.zero_f i t] using hf.lip_f i t x 0

theorem AssumptionFiWith.norm_df_le {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hf : AssumptionFiWith f L) (i : Fin (l + 1)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖timePartial (f i) t x‖ ≤ L * ‖x‖ := by
  simpa [hf.zero_df i t] using hf.lip_df i t x 0

theorem AssumptionFiWith.norm_lie1_le {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hf : AssumptionFiWith f L) (i j : Fin (l + 1)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖lieDeriv (f j) (f i) t x‖ ≤ L * ‖x‖ := by
  simpa [hf.zero_lie1 i j t] using hf.lip_lie1 i j t x 0

theorem AssumptionFiWith.norm_dlie1_le {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hf : AssumptionFiWith f L) (i j : Fin (l + 1)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖timePartial (lieDeriv (f j) (f i)) t x‖ ≤ L * ‖x‖ := by
  simpa [hf.zero_dlie1 i j t] using hf.lip_dlie1 i j t x 0

theorem AssumptionFiWith.norm_lie2_le {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hf : AssumptionFiWith f L) (i j m : Fin (l + 1)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖lieDeriv (f m) (lieDeriv (f j) (f i)) t x‖ ≤ L * ‖x‖ := by
  simpa [hf.zero_lie2 i j m t] using hf.lip_lie2 i j m t x 0

theorem AssumptionFiWith.lip_lieBracket {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hf : AssumptionFiWith f L) (i j : Fin (l + 1)) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖lieBracketField (f i) (f j) t x - lieBracketField (f i) (f j) t y‖ ≤
      2 * L * ‖x - y‖ := by
  calc ‖lieBracketField (f i) (f j) t x - lieBracketField (f i) (f j) t y‖
    _ = ‖(lieDeriv (f i) (f j) t x - lieDeriv (f i) (f j) t y) -
          (lieDeriv (f j) (f i) t x - lieDeriv (f j) (f i) t y)‖ := by
        simp only [lieBracketField_def]; congr 1; abel
    _ ≤ ‖lieDeriv (f i) (f j) t x - lieDeriv (f i) (f j) t y‖ +
          ‖lieDeriv (f j) (f i) t x - lieDeriv (f j) (f i) t y‖ := norm_sub_le _ _
    _ ≤ L * ‖x - y‖ + L * ‖x - y‖ := add_le_add (hf.lip_lie1 j i t x y) (hf.lip_lie1 i j t x y)
    _ = 2 * L * ‖x - y‖ := by ring

theorem AssumptionFiWith.zero_lieBracket {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hf : AssumptionFiWith f L) (i j : Fin (l + 1)) (t : ℝ) :
    lieBracketField (f i) (f j) t 0 = 0 := by
  rw [lieBracketField_def, hf.zero_lie1 j i t, hf.zero_lie1 i j t, sub_self]

theorem AssumptionFiWith.norm_lieBracket_le {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hf : AssumptionFiWith f L) (i j : Fin (l + 1)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖lieBracketField (f i) (f j) t x‖ ≤ 2 * L * ‖x‖ := by
  simpa [hf.zero_lieBracket i j t] using hf.lip_lieBracket i j t x 0

theorem AssumptionFiWith.ae_eq_lie1 {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hf : AssumptionFiWith f L) (i j : Fin (l + 1)) (t : ℝ) :
    (fun y ↦ fderiv ℝ (f i t) y (f j t y)) =ᵐ[volume] lieDeriv (f j) (f i) t := by
  have hcont : Continuous (lieDeriv (f j) (f i) t) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hf.L_pos.le]
      exact hf.lip_lie1 i j t x y).continuous
  refine ae_eq_of_forall_tendsto_nhds_inf_ae hcont fun x ↦ ?_
  obtain ⟨v, hv⟩ := hf.tendsto_lie1 i j t x
  rwa [lieDeriv_eq_of_tendsto hv]

theorem AssumptionFiWith.ae_eq_lie2 {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hf : AssumptionFiWith f L) (i j m : Fin (l + 1)) (t : ℝ) :
    (fun y ↦ fderiv ℝ (lieDeriv (f j) (f i) t) y (f m t y)) =ᵐ[volume]
      lieDeriv (f m) (lieDeriv (f j) (f i)) t := by
  have hcont : Continuous (lieDeriv (f m) (lieDeriv (f j) (f i)) t) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hf.L_pos.le]
      exact hf.lip_lie2 i j m t x y).continuous
  refine ae_eq_of_forall_tendsto_nhds_inf_ae hcont fun x ↦ ?_
  obtain ⟨v, hv⟩ := hf.tendsto_lie2 i j m t x
  rwa [lieDeriv_eq_of_tendsto hv]

/-- Standing interaction condition between frequency powers $p_i$ and Lie brackets $[f_i, f_j]$:
whenever $p_i + p_j > 1$, either the period-iterated dither integral vanishes or $[f_i, f_j]$
vanishes identically on $\mathbb{R} \times \mathbb{R}^n$. -/
def AssumptionPi {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) : Prop :=
  ∀ i j : Fin l, 1 < p i + p j →
    (∀ ω : ℝ, 0 < ω →
      (∫ θ in (0 : ℝ)..ditherPeriod ω, ∫ τ in (0 : ℝ)..θ, u j (ω * θ) * u i (ω * τ)) = 0) ∨
    (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)), lieBracketField (f i.succ) (f j.succ) t x = 0)

theorem assumptionPi_def {n l : ℕ}
    (f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) :
    AssumptionPi f u p =
      (∀ i j : Fin l, 1 < p i + p j →
        (∀ ω : ℝ, 0 < ω →
          (∫ θ in (0 : ℝ)..ditherPeriod ω, ∫ τ in (0 : ℝ)..θ, u j (ω * θ) * u i (ω * τ)) = 0) ∨
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin n)),
          lieBracketField (f i.succ) (f j.succ) t x = 0)) := rfl

/-! ### 5. Rescaling and bounds for `gammaCoeff` and `lbsBracketTerm` -/

theorem AssumptionUi.intervalIntegrable {l : ℕ} {u : Fin l → ℝ → ℝ} (hu : AssumptionUi u)
    (i : Fin l) (a b : ℝ) : IntervalIntegrable (u i) volume a b := by
  rw [intervalIntegrable_iff]
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne)
    (hu.measurable i).aestronglyMeasurable ?_
  filter_upwards with t
  simpa using hu.abs_le_one i t

theorem AssumptionUi.intervalIntegrable_comp_mul {l : ℕ} {u : Fin l → ℝ → ℝ}
    (hu : AssumptionUi u) (i : Fin l) (ω a b : ℝ) :
    IntervalIntegrable (fun t ↦ u i (ω * t)) volume a b := by
  rw [intervalIntegrable_iff]
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne)
    ((hu.measurable i).comp (measurable_const_mul ω)).aestronglyMeasurable ?_
  filter_upwards with t
  simpa using hu.abs_le_one i (ω * t)

theorem gammaCoeff_eq_rpow_mul_unitPeriod {l : ℕ} {u : Fin l → ℝ → ℝ} (p : Fin l → ℝ)
    (i j : Fin l) {ω : ℝ} (hω : 0 < ω) :
    gammaCoeff u p i j ω = ω ^ (p i + p j - 1) * unitPeriodIteratedIntegral u i j := by
  have hω0 : ω ≠ 0 := hω.ne'
  have hinner : ∀ θ : ℝ,
      (∫ τ in (0 : ℝ)..θ, u j (ω * θ) * u i (ω * τ)) =
        ω⁻¹ * ∫ s in (0 : ℝ)..(ω * θ), u j (ω * θ) * u i s := fun θ ↦ by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun s ↦ u j (ω * θ) * u i s) hω0
      (a := 0) (b := θ)
    rw [mul_zero, smul_eq_mul] at hcomp
    exact hcomp
  have houter :
      (∫ θ in (0 : ℝ)..ditherPeriod ω, ∫ τ in (0 : ℝ)..θ, u j (ω * θ) * u i (ω * τ)) =
        ω⁻¹ ^ 2 * ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ τ in (0 : ℝ)..s, u j s * u i τ := by
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun s ↦ ∫ τ in (0 : ℝ)..s, u j s * u i τ) hω0 (a := 0) (b := ditherPeriod ω)
    rw [mul_zero, mul_ditherPeriod hω0, smul_eq_mul] at hcomp
    rw [hcomp]; ring
  rw [gammaCoeff_def, houter, ditherPeriod_def, unitPeriodIteratedIntegral]
  have hrpow : ω ^ (p i + p j) * ω⁻¹ = ω ^ (p i + p j - 1) := by
    rw [← Real.rpow_neg_one ω, ← Real.rpow_add hω, sub_eq_add_neg]
  calc (ω ^ (p i + p j) / (2 * Real.pi / ω)) *
        (ω⁻¹ ^ 2 * ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ τ in (0 : ℝ)..s, u j s * u i τ)
    _ = (ω ^ (p i + p j) * ω⁻¹) * ((ω * ω⁻¹) * (2 * Real.pi)⁻¹ *
          ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ τ in (0 : ℝ)..s, u j s * u i τ) := by
        field_simp [Real.two_pi_pos.ne', hω0]
    _ = ω ^ (p i + p j - 1) *
          ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ τ in (0 : ℝ)..s, u j s * u i τ) := by
        rw [hrpow, mul_inv_cancel₀ hω0, one_mul]

theorem AssumptionUi.abs_unitPeriodIteratedIntegral_le {l : ℕ} {u : Fin l → ℝ → ℝ}
    (hu : AssumptionUi u) (i j : Fin l) :
    |unitPeriodIteratedIntegral u i j| ≤ Real.pi := by
  rw [unitPeriodIteratedIntegral, abs_mul, abs_inv, abs_of_pos Real.two_pi_pos]
  have hinner : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |∫ τ in (0 : ℝ)..θ, u j θ * u i τ| ≤ θ := fun θ hθ ↦ by
    rw [intervalIntegral.integral_const_mul, abs_mul]
    have hle1 : ‖∫ τ in (0 : ℝ)..θ, u i τ‖ ≤ ∫ τ in (0 : ℝ)..θ, (1 : ℝ) :=
      intervalIntegral.norm_integral_le_of_norm_le hθ.1
        (Eventually.of_forall fun τ _ ↦ by rw [Real.norm_eq_abs]; exact hu.abs_le_one i τ)
        intervalIntegrable_const
    rw [Real.norm_eq_abs] at hle1
    calc |u j θ| * |∫ τ in (0 : ℝ)..θ, u i τ|
      _ ≤ 1 * ∫ τ in (0 : ℝ)..θ, (1 : ℝ) :=
          mul_le_mul (hu.abs_le_one j θ) hle1 (abs_nonneg _) zero_le_one
      _ = θ := by simp
  have houter : |∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ τ in (0 : ℝ)..θ, u j θ * u i τ| ≤
      2 * Real.pi ^ 2 := by
    have hle2 : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ τ in (0 : ℝ)..θ, u j θ * u i τ‖ ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), θ :=
      intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le
        (Eventually.of_forall fun θ hθ ↦ by
          rw [Real.norm_eq_abs]; exact hinner θ ⟨hθ.1.le, hθ.2⟩)
        (continuous_id.intervalIntegrable _ _)
    rw [Real.norm_eq_abs] at hle2
    have hid : (∫ θ in (0 : ℝ)..(2 * Real.pi), θ) = 2 * Real.pi ^ 2 := by
      rw [integral_id]; ring
    exact hle2.trans_eq hid
  calc (2 * Real.pi)⁻¹ * |∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ τ in (0 : ℝ)..θ, u j θ * u i τ|
    _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi ^ 2) :=
        mul_le_mul_of_nonneg_left houter (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = Real.pi := by field_simp [Real.pi_ne_zero]

theorem AssumptionUi.abs_gammaCoeff_le {l : ℕ} {u : Fin l → ℝ → ℝ} (hu : AssumptionUi u)
    (p : Fin l → ℝ) (i j : Fin l) {ω : ℝ} (hω : 0 < ω) :
    |gammaCoeff u p i j ω| ≤ Real.pi * ω ^ (p i + p j - 1) := by
  rw [gammaCoeff_eq_rpow_mul_unitPeriod p i j hω, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hω _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hu.abs_unitPeriodIteratedIntegral_le i j)
    (Real.rpow_pos_of_pos hω _).le

theorem lbsBracketTerm_of_lt_one {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ} {i j : Fin l} (hp : p i + p j < 1)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ω : ℝ ↦ gammaCoeff u p i j ω • lieBracketField (f i.succ) (f j.succ) t x)
      atTop (𝓝 0) ∧ lbsBracketTerm f u p i j t x = 0 := by
  have htend : Tendsto (fun ω : ℝ ↦ gammaCoeff u p i j ω) atTop (𝓝 0) := by
    have hrpow0 : Tendsto (fun ω : ℝ ↦ ω ^ (-(1 - (p i + p j)))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (sub_pos.mpr hp)
    have hrpow : Tendsto (fun ω : ℝ ↦ ω ^ (p i + p j - 1) * unitPeriodIteratedIntegral u i j)
        atTop (𝓝 0) := by
      have hneg : -(1 - (p i + p j)) = p i + p j - 1 := by ring
      rw [hneg] at hrpow0
      simpa using hrpow0.mul_const (unitPeriodIteratedIntegral u i j)
    refine hrpow.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ω hω
    exact (gammaCoeff_eq_rpow_mul_unitPeriod p i j hω).symm
  have hsmul : Tendsto
      (fun ω : ℝ ↦ gammaCoeff u p i j ω • lieBracketField (f i.succ) (f j.succ) t x)
      atTop (𝓝 0) := by
    simpa using htend.smul_const (lieBracketField (f i.succ) (f j.succ) t x)
  exact ⟨hsmul, hsmul.limUnder_eq⟩

theorem lbsBracketTerm_of_eq_one {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ} {i j : Fin l} (hp : p i + p j = 1)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ω : ℝ ↦ gammaCoeff u p i j ω • lieBracketField (f i.succ) (f j.succ) t x)
      atTop (𝓝 (unitPeriodIteratedIntegral u i j • lieBracketField (f i.succ) (f j.succ) t x)) ∧
    lbsBracketTerm f u p i j t x =
      unitPeriodIteratedIntegral u i j • lieBracketField (f i.succ) (f j.succ) t x := by
  have hconst : Tendsto
      (fun ω : ℝ ↦ gammaCoeff u p i j ω • lieBracketField (f i.succ) (f j.succ) t x)
      atTop (𝓝 (unitPeriodIteratedIntegral u i j • lieBracketField (f i.succ) (f j.succ) t x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ω hω
    rw [gammaCoeff_eq_rpow_mul_unitPeriod p i j hω, hp, sub_self, Real.rpow_zero, one_mul]
  exact ⟨hconst, hconst.limUnder_eq⟩

theorem AssumptionPi.lbsBracketTerm_of_gt_one {n l : ℕ}
    {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ} (hpi : AssumptionPi f u p)
    {i j : Fin l} (hp : 1 < p i + p j) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∀ ω : ℝ, 0 < ω → gammaCoeff u p i j ω • lieBracketField (f i.succ) (f j.succ) t x = 0) ∧
    Tendsto (fun ω : ℝ ↦ gammaCoeff u p i j ω • lieBracketField (f i.succ) (f j.succ) t x)
      atTop (𝓝 0) ∧ lbsBracketTerm f u p i j t x = 0 := by
  have hzero : ∀ ω : ℝ, 0 < ω →
      gammaCoeff u p i j ω • lieBracketField (f i.succ) (f j.succ) t x = 0 := by
    rcases hpi i j hp with hint | hbr
    · intro ω hω
      rw [gammaCoeff_def, hint ω hω, mul_zero, zero_smul]
    · intro ω _
      rw [hbr t x, smul_zero]
  have htend : Tendsto
      (fun ω : ℝ ↦ gammaCoeff u p i j ω • lieBracketField (f i.succ) (f j.succ) t x)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_gt_atTop 0] with ω hω; exact (hzero ω hω).symm)
  exact ⟨hzero, htend, htend.limUnder_eq⟩

end

end Papers.arxiv_2409_03871
