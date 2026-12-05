module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Götz, Tyll Krüger, Karol
   Niedzielewski, Radomir Pestow, Moritz Schäfer, Jan Schneider, "Chaos in opinion-driven
   disease dynamics", arXiv:2410.08030 (v1), https://arxiv.org/abs/2410.08030, DOI:
   https://doi.org/10.3390/e26040298. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coupled Opinion–Epidemic Dynamical Systems

Formalizes the dynamical systems and conservation laws from Sections 2.1–2.4 of
Götz et al., *Chaos in opinion-driven disease dynamics* (`arXiv:2410.08030v1`).

## Main declarations

- `Papers.«arxiv-2410.08030».linearTransmission`: opinion-dependent transmission rate
  $\beta(x) = \beta^0 + (\beta^1 - \beta^0) x$.
- `Papers.«arxiv-2410.08030».IsOpinionSIS`: continuous-opinion $SIS$ epidemiological system
  `\eqref{eq:epi}`.
- `Papers.«arxiv-2410.08030».isOpinionSIS_total_opinion_const`: invariance of $S(t,x) + Z(t,x)$
  in time under the pure $SIS$ dynamics.
- `Papers.«arxiv-2410.08030».twoStateQVoterRhs`, `Papers.«arxiv-2410.08030».IsTwoStateQVoter`:
  classical two-state $q$-voter model `\eqref{eq:qvotersimple}`.
- `Papers.«arxiv-2410.08030».continuousTwoVoterRhs`,
  `Papers.«arxiv-2410.08030».IsContinuousTwoVoter`: continuous-opinion $2$-voter model
  `\eqref{eq:opi}` with interaction kernel $k(x,y)$.
- `Papers.«arxiv-2410.08030».boundedConfidenceKernel`,
  `Papers.«arxiv-2410.08030».IsCoupledOpinionEpidemic`: coupled opinion–epidemics system
  `\eqref{eq:epi-opi}` with Bounded Confidence threshold $\tau$.
- `Papers.«arxiv-2410.08030».gridOpinion`,
  `Papers.«arxiv-2410.08030».IsDiscretizedOpinionEpidemic`: $2n$-dimensional opinion-discretized
  ODE system `\eqref{eq:epi-opi-disc}` (`\eqref{eq:zi}`, `\eqref{eq:ui}`).
- `Papers.«arxiv-2410.08030».isDiscretizedOpinionEpidemic_sum_u_const`: conservation of total
  opinion mass $\sum_{i} u_i(t)$ for any symmetric interaction kernel $\rho$.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2410.08030v1`), Sections 2.1–2.4:
  `\label{eq:epi}`, `\label{sec:opiForm}`, `\label{eq:qvotersimple}`, `\label{eq:opi}`,
  `\label{eq:epi-opi}`, `\label{eq:epi-opi-disc}`, `\label{eq:zi}`, `\label{eq:ui}`.
-/

@[expose] public section

namespace Papers.arxiv_2410_08030

noncomputable section

open scoped Interval
open MeasureTheory intervalIntegral

/-- Interval integrability on $[0, 1]$ of $x \mapsto \int_0^1 F(x, y)\,dy$ for continuous $F$. -/
lemma intervalIntegrable_integral_of_continuous {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, F (x, y)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hprod : Integrable F
      ((volume.restrict (Set.Ioc 0 1)).prod (volume.restrict (Set.Ioc 0 1))) := by
    rw [Measure.prod_restrict, ← IntegrableOn]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le zero_le_one]
  exact hprod.integral_prod_left

/-! ### Section 2.1: Opinion-Dependent SIS Epidemiological System -/

/-- Opinion-dependent transmission rate $\beta(x) = \beta^0 + (\beta^1 - \beta^0) x$ for
$x \in [0, 1]$ (`\eqref{eq:epi}`). -/
def linearTransmission (β₀ β₁ x : ℝ) : ℝ :=
  β₀ + (β₁ - β₀) * x

lemma linearTransmission_def (β₀ β₁ x : ℝ) :
    linearTransmission β₀ β₁ x = β₀ + (β₁ - β₀) * x := rfl

@[simp]
lemma linearTransmission_zero (β₀ β₁ : ℝ) :
    linearTransmission β₀ β₁ 0 = β₀ := by
  simp [linearTransmission]

@[simp]
lemma linearTransmission_one (β₀ β₁ : ℝ) :
    linearTransmission β₀ β₁ 1 = β₁ := by
  simp [linearTransmission]

@[simp]
lemma linearTransmission_const (β x : ℝ) :
    linearTransmission β β x = β := by
  simp [linearTransmission]

/-- Positivity of $\beta(x) = \beta^0 + (\beta^1 - \beta^0) x$ on $[0, 1]$ when $\beta^0 > 0$
and $\beta^1 > 0$. -/
lemma linearTransmission_pos {β₀ β₁ x : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < linearTransmission β₀ β₁ x := by
  have h1 : linearTransmission β₀ β₁ x = (1 - x) * β₀ + x * β₁ := by
    simp only [linearTransmission]
    ring
  rw [h1]
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simpa using hβ₀
  · have h2 : 0 ≤ (1 - x) * β₀ := mul_nonneg (sub_nonneg.mpr hx.2) hβ₀.le
    have h3 : 0 < x * β₁ := mul_pos hx0 hβ₁
    linarith

/-- Strict monotonicity of $\beta(x)$ when $\beta^0 < \beta^1$. -/
lemma linearTransmission_strictMono {β₀ β₁ : ℝ} (hβ : β₀ < β₁) :
    StrictMono (linearTransmission β₀ β₁) := by
  intro x y hxy
  simp only [linearTransmission]
  nlinarith [sub_pos.mpr hβ]

/-- Right-hand side of the susceptible compartment equation in `\eqref{eq:epi}`:
$-\frac{\beta(x)}{N} S(x) \int_0^1 Z(y)\,dy + \gamma Z(x)$. -/
def opinionSISRhsS (β : ℝ → ℝ) (N γ : ℝ) (S Z : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(β x / N) * S x * (∫ y in (0 : ℝ)..1, Z y) + γ * Z x

/-- Right-hand side of the infectious compartment equation in `\eqref{eq:epi}`:
$\frac{\beta(x)}{N} S(x) \int_0^1 Z(y)\,dy - \gamma Z(x)$. -/
def opinionSISRhsZ (β : ℝ → ℝ) (N γ : ℝ) (S Z : ℝ → ℝ) (x : ℝ) : ℝ :=
  (β x / N) * S x * (∫ y in (0 : ℝ)..1, Z y) - γ * Z x

@[simp]
lemma opinionSISRhsS_add_opinionSISRhsZ (β : ℝ → ℝ) (N γ : ℝ) (S Z : ℝ → ℝ) (x : ℝ) :
    opinionSISRhsS β N γ S Z x + opinionSISRhsZ β N γ S Z x = 0 := by
  simp only [opinionSISRhsS, opinionSISRhsZ]
  ring

/-- A pair $(S(t,x), Z(t,x))$ solves the continuous-opinion $SIS$ epidemiological system
`\eqref{eq:epi}` on $x \in [0, 1]$ with population scale $N$, transmission rate $\beta(x)$,
and recovery rate $\gamma$. -/
def IsOpinionSIS (β : ℝ → ℝ) (N γ : ℝ) (S Z : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt (fun s ↦ S s x) (opinionSISRhsS β N γ (S t) (Z t) x) t ∧
    HasDerivAt (fun s ↦ Z s x) (opinionSISRhsZ β N γ (S t) (Z t) x) t

/-- In the epidemiological system `\eqref{eq:epi}`, the total number of individuals
$U(t, x) = S(t, x) + Z(t, x)$ at each opinion $x \in [0, 1]$ has zero time derivative. -/
theorem isOpinionSIS_total_opinion_hasDerivAt_zero {β : ℝ → ℝ} {N γ : ℝ}
    {S Z : ℝ → ℝ → ℝ} (h : IsOpinionSIS β N γ S Z) (t : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ S s x + Z s x) 0 t := by
  have hd := (h t x hx).1.fun_add (h t x hx).2
  simpa using hd

/-- In the epidemiological system `\eqref{eq:epi}`, $U(t, x) = S(t, x) + Z(t, x)$ is
conserved in time for every opinion $x \in [0, 1]$. -/
theorem isOpinionSIS_total_opinion_const {β : ℝ → ℝ} {N γ : ℝ}
    {S Z : ℝ → ℝ → ℝ} (h : IsOpinionSIS β N γ S Z) (t : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    S t x + Z t x = S 0 x + Z 0 x :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (isOpinionSIS_total_opinion_hasDerivAt_zero h s hx).differentiableAt)
    (fun s ↦ (isOpinionSIS_total_opinion_hasDerivAt_zero h s hx).deriv) t 0

/-- Consequently, the total population $N(t) = \int_0^1 (S(t, x) + Z(t, x))\,dx$ is invariant
in time under `\eqref{eq:epi}`. -/
theorem isOpinionSIS_total_pop_const {β : ℝ → ℝ} {N γ : ℝ}
    {S Z : ℝ → ℝ → ℝ} (h : IsOpinionSIS β N γ S Z) (t : ℝ) :
    (∫ x in (0 : ℝ)..1, (S t x + Z t x)) = ∫ x in (0 : ℝ)..1, (S 0 x + Z 0 x) := by
  apply integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  exact isOpinionSIS_total_opinion_const h t hx

/-! ### Section 2.2: Two-State and Continuous Opinion Formation Systems -/

/-- Right-hand side of the classical two-state $q$-voter ODE `\eqref{eq:qvotersimple}`:
$f(v) = \alpha \left[ (1 - v) v^q - v (1 - v)^q \right]$. -/
def twoStateQVoterRhs (α : ℝ) (q : ℕ) (v : ℝ) : ℝ :=
  α * ((1 - v) * v ^ q - v * (1 - v) ^ q)

lemma twoStateQVoterRhs_def (α : ℝ) (q : ℕ) (v : ℝ) :
    twoStateQVoterRhs α q v = α * ((1 - v) * v ^ q - v * (1 - v) ^ q) := rfl

/-- Factored form of the two-state $q$-voter right-hand side (`\eqref{eq:qvotersimple}`) for
$q \ge 1$: $\alpha v (1 - v) \left[ v^{q-1} - (1 - v)^{q-1} \right]$. -/
theorem twoStateQVoterRhs_eq_factored (α : ℝ) {q : ℕ} (hq : 1 ≤ q) (v : ℝ) :
    twoStateQVoterRhs α q v = α * v * (1 - v) * (v ^ (q - 1) - (1 - v) ^ (q - 1)) := by
  rcases q with _ | m
  · omega
  · simp only [twoStateQVoterRhs, Nat.succ_sub_one, pow_succ]
    ring

/-- A differentiable function $v : \mathbb{R} \to \mathbb{R}$ solves the two-state $q$-voter
model `\eqref{eq:qvotersimple}` with rate $\alpha$. -/
def IsTwoStateQVoter (α : ℝ) (q : ℕ) (v : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt v (twoStateQVoterRhs α q (v t)) t

/-- Right-hand side of the continuous-opinion $2$-voter integro-differential equation
`\eqref{eq:opi}` with interaction kernel $k(x, y)$, conformist rate $a$, and spontaneous
opinion-change rate $\epsilon$. -/
def continuousTwoVoterRhs (a ε : ℝ) (k : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (a * (u x) ^ 2 + ε) * (∫ y in (0 : ℝ)..1, u y * k x y) -
    u x * (∫ y in (0 : ℝ)..1, (a * (u y) ^ 2 + ε) * k y x)

lemma continuousTwoVoterRhs_def (a ε : ℝ) (k : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    continuousTwoVoterRhs a ε k u x =
      (a * (u x) ^ 2 + ε) * (∫ y in (0 : ℝ)..1, u y * k x y) -
        u x * (∫ y in (0 : ℝ)..1, (a * (u y) ^ 2 + ε) * k y x) := rfl

/-- A function $U(t, x)$ solves the continuous-opinion $2$-voter model `\eqref{eq:opi}` on
$x \in [0, 1]$. -/
def IsContinuousTwoVoter (a ε : ℝ) (k : ℝ → ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt (fun s ↦ U s x) (continuousTwoVoterRhs a ε k (U t) x) t

/-- Any spatially uniform opinion profile $u(x) = c$ is a stationary state of
`\eqref{eq:opi}` whenever the interaction kernel $k(x, y)$ is symmetric. -/
theorem continuousTwoVoterRhs_const_eq_zero (a ε : ℝ) {k : ℝ → ℝ → ℝ}
    (hk : ∀ x y, k x y = k y x) (c x : ℝ) :
    continuousTwoVoterRhs a ε k (fun _ ↦ c) x = 0 := by
  simp only [continuousTwoVoterRhs, intervalIntegral.integral_const_mul]
  have h1 : (∫ y in (0 : ℝ)..1, k x y) = ∫ y in (0 : ℝ)..1, k y x :=
    integral_congr (fun y _ ↦ hk x y)
  rw [h1]
  ring

/-- For any symmetric continuous kernel $k(x,y) = k(y,x)$ and continuous profile $u$, the
spatial integral of the $2$-voter right-hand side `\eqref{eq:opi}` over $[0, 1]$ vanishes
identically (total population conservation). -/
theorem continuousTwoVoterRhs_integral_eq_zero (a ε : ℝ) {k : ℝ → ℝ → ℝ}
    (hk_symm : ∀ x y, k x y = k y x)
    (hk_cont : Continuous (fun p : ℝ × ℝ ↦ k p.1 p.2))
    {u : ℝ → ℝ} (hu_cont : Continuous u) :
    (∫ x in (0 : ℝ)..1, continuousTwoVoterRhs a ε k u x) = 0 := by
  have hF : Continuous (fun p : ℝ × ℝ ↦ (a * (u p.1) ^ 2 + ε) * (u p.2 * k p.1 p.2)) := by
    fun_prop
  have hG : Continuous (fun p : ℝ × ℝ ↦ u p.1 * ((a * (u p.2) ^ 2 + ε) * k p.2 p.1)) := by
    fun_prop
  have h1 : ∀ x : ℝ,
      (a * (u x) ^ 2 + ε) * (∫ y in (0 : ℝ)..1, u y * k x y) =
        ∫ y in (0 : ℝ)..1, (a * (u x) ^ 2 + ε) * (u y * k x y) :=
    fun x ↦ (intervalIntegral.integral_const_mul _ _).symm
  have h2 : ∀ x : ℝ,
      u x * (∫ y in (0 : ℝ)..1, (a * (u y) ^ 2 + ε) * k y x) =
        ∫ y in (0 : ℝ)..1, u x * ((a * (u y) ^ 2 + ε) * k y x) :=
    fun x ↦ (intervalIntegral.integral_const_mul _ _).symm
  have hF_int : IntegrableOn
      (Function.uncurry fun x y ↦ (a * (u x) ^ 2 + ε) * (u y * k x y))
      (Set.uIoc 0 1 ×ˢ Set.uIoc 0 1) := by
    rw [Set.uIoc_of_le zero_le_one]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp_rw [continuousTwoVoterRhs, h1, h2]
  rw [integral_sub (intervalIntegrable_integral_of_continuous hF)
        (intervalIntegrable_integral_of_continuous hG),
      sub_eq_zero, intervalIntegral_intervalIntegral_swap hF_int]
  refine integral_congr fun x _ ↦ integral_congr fun y _ ↦ ?_
  rw [hk_symm y x]
  ring

/-! ### Section 2.3: Continuous Coupled Opinion–Epidemics Model -/

/-- Bounded Confidence interaction kernel $\rho(r) = \mathbf{1}_{r \le \tau}$
(`\eqref{eq:epi-opi}`). -/
def boundedConfidenceKernel (τ r : ℝ) : ℝ :=
  if r ≤ τ then 1 else 0

lemma boundedConfidenceKernel_def (τ r : ℝ) :
    boundedConfidenceKernel τ r = if r ≤ τ then 1 else 0 := rfl

lemma boundedConfidenceKernel_nonneg (τ r : ℝ) :
    0 ≤ boundedConfidenceKernel τ r := by
  unfold boundedConfidenceKernel
  split_ifs <;> norm_num

lemma boundedConfidenceKernel_le_one (τ r : ℝ) :
    boundedConfidenceKernel τ r ≤ 1 := by
  unfold boundedConfidenceKernel
  split_ifs <;> norm_num

lemma boundedConfidenceKernel_symm (τ x y : ℝ) :
    boundedConfidenceKernel τ |x - y| = boundedConfidenceKernel τ |y - x| := by
  simp [abs_sub_comm]

/-- When $\tau \ge 1$, the Bounded Confidence kernel equals $1$ on all pairs
$(x, y) \in [0, 1]^2$. -/
lemma boundedConfidenceKernel_eq_one_of_one_le {τ x y : ℝ} (hτ : 1 ≤ τ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    boundedConfidenceKernel τ |x - y| = 1 := by
  unfold boundedConfidenceKernel
  rw [ite_eq_left]
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Right-hand side of the infected density equation in the continuous coupled model
`\eqref{eq:epi-opi}`. -/
def coupledInfectedRhs (β₀ β₁ γ : ℝ) (z u : ℝ → ℝ) (x : ℝ) : ℝ :=
  linearTransmission β₀ β₁ x * (u x - z x) * (∫ y in (0 : ℝ)..1, z y) - γ * z x

/-- Right-hand side of the opinion density equation in the continuous coupled model
`\eqref{eq:epi-opi}`. -/
def coupledOpinionRhs (a ε : ℝ) (ρ : ℝ → ℝ) (z u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (∫ y in (0 : ℝ)..1, z y)) *
    ((a * (u x) ^ 2 + ε) * (∫ y in (0 : ℝ)..1, z y * u y * ρ |x - y|) -
      u x * z x * (∫ y in (0 : ℝ)..1, (a * (u y) ^ 2 + ε) * ρ |x - y|))

/-- A pair of time-dependent densities $(z(t,x), u(t,x))$ solves the continuous coupled
opinion–epidemics system `\eqref{eq:epi-opi}` on $x \in [0, 1]$. -/
def IsCoupledOpinionEpidemic (a ε β₀ β₁ γ : ℝ) (ρ : ℝ → ℝ) (z u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt (fun s ↦ z s x) (coupledInfectedRhs β₀ β₁ γ (z t) (u t) x) t ∧
    HasDerivAt (fun s ↦ u s x) (coupledOpinionRhs a ε ρ (z t) (u t) x) t

/-- For any continuous distance kernel $\rho$ and continuous profiles $z, u$, the spatial
integral of the coupled opinion right-hand side `\eqref{eq:epi-opi}` over $[0, 1]$ vanishes
identically. -/
theorem coupledOpinionRhs_integral_eq_zero (a ε : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    {z u : ℝ → ℝ} (hz : Continuous z) (hu : Continuous u) :
    (∫ x in (0 : ℝ)..1, coupledOpinionRhs a ε ρ z u x) = 0 := by
  have hF : Continuous
      (fun p : ℝ × ℝ ↦ (a * (u p.1) ^ 2 + ε) * (z p.2 * u p.2 * ρ |p.1 - p.2|)) := by
    fun_prop
  have hG : Continuous
      (fun p : ℝ × ℝ ↦ u p.1 * z p.1 * ((a * (u p.2) ^ 2 + ε) * ρ |p.1 - p.2|)) := by
    fun_prop
  have h1 : ∀ x : ℝ,
      (a * (u x) ^ 2 + ε) * (∫ y in (0 : ℝ)..1, z y * u y * ρ |x - y|) =
        ∫ y in (0 : ℝ)..1, (a * (u x) ^ 2 + ε) * (z y * u y * ρ |x - y|) :=
    fun x ↦ (intervalIntegral.integral_const_mul _ _).symm
  have h2 : ∀ x : ℝ,
      u x * z x * (∫ y in (0 : ℝ)..1, (a * (u y) ^ 2 + ε) * ρ |x - y|) =
        ∫ y in (0 : ℝ)..1, u x * z x * ((a * (u y) ^ 2 + ε) * ρ |x - y|) :=
    fun x ↦ (intervalIntegral.integral_const_mul _ _).symm
  have hF_int : IntegrableOn
      (Function.uncurry fun x y ↦ (a * (u x) ^ 2 + ε) * (z y * u y * ρ |x - y|))
      (Set.uIoc 0 1 ×ˢ Set.uIoc 0 1) := by
    rw [Set.uIoc_of_le zero_le_one]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp_rw [coupledOpinionRhs, intervalIntegral.integral_const_mul, h1, h2]
  rw [integral_sub (intervalIntegrable_integral_of_continuous hF)
        (intervalIntegrable_integral_of_continuous hG),
      mul_eq_zero, sub_eq_zero]
  right
  rw [intervalIntegral_intervalIntegral_swap hF_int]
  refine integral_congr fun x _ ↦ integral_congr fun y _ ↦ ?_
  rw [abs_sub_comm y x]
  ring

/-! ### Section 2.4: Discretized $2n$-Dimensional ODE System -/

/-- Equidistant grid opinion point $x_i = \frac{i + 1/2}{n} \in (0, 1)$ for $i \in \mathrm{Fin}\, n$
(corresponding to $x_k = h(k - \frac{1}{2})$ with $h = 1/n$ for $k = 1, \dots, n$). -/
def gridOpinion (n : ℕ) (i : Fin n) : ℝ :=
  ((i : ℝ) + 1 / 2) / (n : ℝ)

lemma gridOpinion_def (n : ℕ) (i : Fin n) :
    gridOpinion n i = ((i : ℝ) + 1 / 2) / (n : ℝ) := rfl

/-- Every grid opinion point lies strictly inside $(0, 1)$ when $n > 0$. -/
lemma gridOpinion_mem_Ioo {n : ℕ} (hn : 0 < n) (i : Fin n) :
    gridOpinion n i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hi_nonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hi_lt : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  simp only [gridOpinion, Set.mem_Ioo]
  refine ⟨div_pos (by linarith) hn_pos, ?_⟩
  rw [div_lt_one hn_pos]
  linarith

/-- Grid opinion points $x_i$ are strictly increasing with the index $i$. -/
lemma gridOpinion_strictMono (n : ℕ) : StrictMono (gridOpinion n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact fun i ↦ Fin.elim0 i
  · intro i j hij
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hij' : (i : ℝ) < j := Nat.cast_lt.mpr hij
    simp only [gridOpinion]
    exact div_lt_div_of_pos_right (by linarith) hn_pos

/-- Scaled Bounded Confidence interaction kernel $\rho_h(|i - k|) = \rho(|i - k| / n)$
with step size $h = 1/n$ (`\eqref{eq:epi-opi-disc}`). -/
def scaledBCKernel (n : ℕ) (ρ : ℝ → ℝ) (i k : Fin n) : ℝ :=
  ρ (|(i : ℝ) - (k : ℝ)| / (n : ℝ))

lemma scaledBCKernel_symm (n : ℕ) (ρ : ℝ → ℝ) (i k : Fin n) :
    scaledBCKernel n ρ i k = scaledBCKernel n ρ k i := by
  simp [scaledBCKernel, abs_sub_comm]

/-- Total discrete infected fraction $Z = \sum_{k=1}^n z_k$ (`\eqref{eq:epi-opi-disc}`). -/
def discTotalInfected {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  ∑ k, z k

lemma discTotalInfected_def {n : ℕ} (z : Fin n → ℝ) :
    discTotalInfected z = ∑ k, z k := rfl

/-- Right-hand side of the discretized infected equation `\eqref{eq:zi}`:
$\beta_i (u_i - z_i) Z - \gamma z_i$. -/
def discInfectedRhs {n : ℕ} (β₀ β₁ γ : ℝ) (z u : Fin n → ℝ) (i : Fin n) : ℝ :=
  linearTransmission β₀ β₁ (gridOpinion n i) * (u i - z i) * discTotalInfected z - γ * z i

lemma discInfectedRhs_def {n : ℕ} (β₀ β₁ γ : ℝ) (z u : Fin n → ℝ) (i : Fin n) :
    discInfectedRhs β₀ β₁ γ z u i =
      linearTransmission β₀ β₁ (gridOpinion n i) * (u i - z i) * discTotalInfected z - γ * z i :=
  rfl

/-- Right-hand side of the discretized opinion equation `\eqref{eq:ui}`:
$\frac{1}{Z} \left( (a u_i^2 + \epsilon) \sum_k z_k u_k \rho_h(|i - k|) -
u_i z_i \sum_k (a u_k^2 + \epsilon) \rho_h(|i - k|) \right)$. -/
def discOpinionRhs {n : ℕ} (a ε : ℝ) (ρ : ℝ → ℝ) (z u : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 / discTotalInfected z) *
    ((a * (u i) ^ 2 + ε) * (∑ k, z k * u k * scaledBCKernel n ρ i k) -
      u i * z i * (∑ k, (a * (u k) ^ 2 + ε) * scaledBCKernel n ρ i k))

lemma discOpinionRhs_def {n : ℕ} (a ε : ℝ) (ρ : ℝ → ℝ) (z u : Fin n → ℝ) (i : Fin n) :
    discOpinionRhs a ε ρ z u i =
      (1 / discTotalInfected z) *
        ((a * (u i) ^ 2 + ε) * (∑ k, z k * u k * scaledBCKernel n ρ i k) -
          u i * z i * (∑ k, (a * (u k) ^ 2 + ε) * scaledBCKernel n ρ i k)) :=
  rfl

/-- A trajectory $(z(t), u(t)) \in (\mathbb{R}^n)^2$ solves the $2n$-dimensional discretized
opinion–epidemic ODE system `\eqref{eq:epi-opi-disc}` (`\eqref{eq:zi}`, `\eqref{eq:ui}`). -/
def IsDiscretizedOpinionEpidemic {n : ℕ} (a ε β₀ β₁ γ : ℝ) (ρ : ℝ → ℝ)
    (z u : ℝ → Fin n → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : Fin n,
    HasDerivAt (fun s ↦ z s i) (discInfectedRhs β₀ β₁ γ (z t) (u t) i) t ∧
    HasDerivAt (fun s ↦ u s i) (discOpinionRhs a ε ρ (z t) (u t) i) t

/-- The sum of the discretized opinion right-hand sides $\sum_{i=1}^n u_i'$ vanishes
identically for every distance kernel $\rho$. -/
theorem discOpinionRhs_sum_eq_zero {n : ℕ} (a ε : ℝ) (ρ : ℝ → ℝ) (z u : Fin n → ℝ) :
    ∑ i, discOpinionRhs a ε ρ z u i = 0 := by
  simp only [discOpinionRhs, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [mul_eq_zero]
  right
  rw [sub_eq_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [scaledBCKernel_symm n ρ k i]
  ring

/-- In the discretized coupled model `\eqref{eq:epi-opi-disc}`, the total opinion mass
$\sum_{i=1}^n u_i(t)$ is invariant in time. -/
theorem isDiscretizedOpinionEpidemic_sum_u_const {n : ℕ} {a ε β₀ β₁ γ : ℝ}
    {ρ : ℝ → ℝ} {z u : ℝ → Fin n → ℝ}
    (h : IsDiscretizedOpinionEpidemic a ε β₀ β₁ γ ρ z u) (t : ℝ) :
    ∑ i, u t i = ∑ i, u 0 i := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ ↦ ∑ i, u τ i) 0 s := by
    intro s
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (h s i).2
    simpa [discOpinionRhs_sum_eq_zero] using hsum
  exact is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity check: for $\beta > \gamma > 0$, the homogeneous endemic profile
$z(t, x) \equiv 1 - \gamma/\beta$, $u(t, x) \equiv 1$ satisfies `IsCoupledOpinionEpidemic`
on the Bounded Confidence kernel with $0 < Z < 1$ and $\int_0^1 u(t, x)\,dx = 1$. -/
theorem nonvacuity_homogeneous_endemic_coupled {a ε β γ τ : ℝ}
    (hγ : 0 < γ) (hβ : γ < β) :
    let z : ℝ → ℝ → ℝ := fun _ _ ↦ 1 - γ / β
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    IsCoupledOpinionEpidemic a ε β β γ (boundedConfidenceKernel τ) z u ∧
      (∀ t, 0 < ∫ y in (0 : ℝ)..1, z t y) ∧
      (∀ t, (∫ y in (0 : ℝ)..1, z t y) < 1) ∧
      (∀ t, (∫ y in (0 : ℝ)..1, u t y) = 1) := by
  have hβ_pos : 0 < β := lt_trans hγ hβ
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  have hZ_pos : 0 < 1 - γ / β := by
    rw [sub_pos, div_lt_one hβ_pos]
    exact hβ
  have hZ_lt : 1 - γ / β < 1 := by
    linarith [div_pos hγ hβ_pos]
  refine ⟨?_, fun _ ↦ by simpa using hZ_pos, fun _ ↦ by simpa using hZ_lt, fun _ ↦ by simp⟩
  intro t x _
  refine ⟨?_, ?_⟩
  · have h0 : coupledInfectedRhs β β γ (fun _ ↦ 1 - γ / β) (fun _ ↦ 1) x = 0 := by
      simp only [coupledInfectedRhs, linearTransmission_const, intervalIntegral.integral_const,
        sub_zero, one_smul]
      field_simp [hβ_ne]
      ring
    rw [h0]
    exact hasDerivAt_const t (1 - γ / β)
  · have h0 : coupledOpinionRhs a ε (boundedConfidenceKernel τ)
        (fun _ ↦ 1 - γ / β) (fun _ ↦ 1) x = 0 := by
      simp only [coupledOpinionRhs, one_pow, mul_one, one_mul, intervalIntegral.integral_const_mul]
      have hsymm : (∫ y in (0 : ℝ)..1, boundedConfidenceKernel τ |x - y|) =
          ∫ y in (0 : ℝ)..1, boundedConfidenceKernel τ |y - x| :=
        integral_congr (fun y _ ↦ boundedConfidenceKernel_symm τ x y)
      rw [hsymm]
      ring
    rw [h0]
    exact hasDerivAt_const t 1

end

end Papers.arxiv_2410_08030
