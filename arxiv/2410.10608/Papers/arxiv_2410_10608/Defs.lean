module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Angelani, Alessandro De Gregorio,
   Roberto Garra, "Generalized time-fractional kinetic-type equations with multiple parameters",
   arXiv:2410.10608 (v1), https://arxiv.org/abs/2410.10608. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# Definitions for Generalized Time-Fractional Kinetic Equations

Canonical parameter maps $(\eta, \epsilon)$, admissible parameter regions (hexagon and complete
Bernstein / PDF region), Laplace–Fourier characteristic symbol $z(s)$, projector $\mathbb{P}$,
Laplace–Fourier solution $\hat{\tilde{P}}(k,s)$, spatial Laplace solution $\tilde{P}(x,s)$, mean
square displacement, and special-case solutions for Angelani–De Gregorio–Garra
(`arXiv:2410.10608v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_10608

open Set

/-! ### Exponent Maps and Parameter Regions -/

/-- Effective telegraph exponent $\eta(\nu, \mu, \lambda) = 1 + \nu + \lambda - 2\mu$. -/
@[expose] def eta (ν μ lam : ℝ) : ℝ := 1 + ν + lam - 2 * μ

/-- Effective relaxation exponent $\epsilon(\nu, \lambda) = 1 + \nu - \lambda$. -/
@[expose] def eps (ν lam : ℝ) : ℝ := 1 + ν - lam

/-- Exact hexagonal parameter region in $(\eta, \epsilon)$-space obtained as the image of
$(\nu, \mu, \lambda) \in (0, 1)^3$: $\eta \in (-1, 3)$, $\epsilon \in (0, 2)$,
$0 < \eta + \epsilon < 4$, and $-2 < \epsilon - \eta < 2$. -/
@[expose] def exponentHexagon : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (-1 : ℝ) 3 ∧ p.2 ∈ Ioo (0 : ℝ) 2 ∧
    p.1 + p.2 ∈ Ioo (0 : ℝ) 4 ∧ p.2 - p.1 ∈ Ioo (-2 : ℝ) 2}

lemma mem_exponentHexagon {p : ℝ × ℝ} :
    p ∈ exponentHexagon ↔ p.1 ∈ Ioo (-1 : ℝ) 3 ∧ p.2 ∈ Ioo (0 : ℝ) 2 ∧
      p.1 + p.2 ∈ Ioo (0 : ℝ) 4 ∧ p.2 - p.1 ∈ Ioo (-2 : ℝ) 2 := Iff.rfl

/-- Parameter region $\{(\eta, \epsilon) : 0 < \eta < 2,\, 0 < \epsilon < \min(1, 2 - \eta)\}$
in which $z(s) = \sqrt{s^\eta(s^\epsilon + \alpha)}$ is a complete Bernstein function for all
$\alpha \ge 0$ and $\tilde{P}(x, s)$ is completely monotone on $(0, \infty)$. -/
@[expose] def cbfRegion : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 2 ∧ 0 < p.2 ∧ p.2 < min 1 (2 - p.1)}

lemma mem_cbfRegion {p : ℝ × ℝ} :
    p ∈ cbfRegion ↔ 0 < p.1 ∧ p.1 < 2 ∧ 0 < p.2 ∧ p.2 < min 1 (2 - p.1) := Iff.rfl

/-- Extended region $\{(\eta, \epsilon) : 0 < \eta + \epsilon < 2\}$ where $P$ is non-negative when
$\alpha = 0$, on which $z(s) = s^{(\eta + \epsilon)/2}$ is a complete Bernstein function. -/
@[expose] def alphaZeroNonnegRegion : Set (ℝ × ℝ) :=
  {p | 0 < p.1 + p.2 ∧ p.1 + p.2 < 2}

lemma mem_alphaZeroNonnegRegion {p : ℝ × ℝ} :
    p ∈ alphaZeroNonnegRegion ↔ 0 < p.1 + p.2 ∧ p.1 + p.2 < 2 := Iff.rfl

/-! ### Projector Operator and Characteristic Symbol -/

/-- Orientation average projector $\mathbb{P}(f_{+1}, f_{-1}) = \frac{1}{2}(f_{+1} + f_{-1})$
acting on left/right-oriented states indexed by `Bool` (`true` for $+1 = R$, `false` for
$-1 = L$). -/
@[expose] def projOp {α : Type*} [Add α] [SMul ℝ α] (f : Bool → α) : α :=
  ((1 / 2 : ℝ) • (f true + f false))

/-- Right-hand side of the orientation-indexed kinetic system in orientation form. -/
@[expose] def rtSign (b : Bool) : ℝ := if b then 1 else -1

@[simp]
lemma rtSign_true : rtSign true = 1 := rfl

@[simp]
lemma rtSign_false : rtSign false = -1 := rfl

/-- Characteristic Laplace exponent $z(s) = \sqrt{s^\eta (s^\epsilon + \alpha)}$ for $s \ge 0$,
extended by $0$ for $s < 0$ when needed via `Real.rpow`. -/
@[expose] def zFun (α η ε s : ℝ) : ℝ :=
  Real.sqrt (s ^ η * (s ^ ε + α))

/-! ### Laplace–Fourier and Spatial Laplace Solutions -/

/-- Auxiliary orientation-averaged Green kernel $P_0(k, s)$ from Section 2 of the paper. -/
@[expose] def pZero (v α ν μ lam k s : ℝ) : ℝ :=
  (s ^ ν + α * s ^ (lam - 1)) /
    ((s ^ ν + α * s ^ (lam - 1)) ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2)

/-- Explicit Laplace–Fourier transform $\hat{\tilde{P}}(k, s)$ of Equation `(Pks)`:
$\hat{\tilde{P}}(k, s) = \frac{s^{\eta - 1}(s^\epsilon + \alpha)}{s^\eta(s^\epsilon + \alpha) +
v^2 k^2}$. -/
@[expose] def pHatTilde (v α η ε k s : ℝ) : ℝ :=
  (s ^ (η - 1) * (s ^ ε + α)) / (s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2)

/-- Spatial Laplace solution $\tilde{P}(x, s)$ of Equation `(Pxs)`:
$\tilde{P}(x, s) = \frac{z(s)}{2 v s} \exp\!\left(-\frac{|x| z(s)}{v}\right)$. -/
@[expose] def pTilde (v α η ε x s : ℝ) : ℝ :=
  (zFun α η ε s / (2 * v * s)) * Real.exp (-(zFun α η ε s * |x| / v))

/-! ### Mean Square Displacement (Section 4.1) -/

/-- Laplace transform of the mean square displacement $\tilde{r^2}(s) = \frac{2 v^2}{s^{\eta + 1}
(s^\epsilon + \alpha)}$ of Equation `(r2s)`. -/
@[expose] def msdLaplace (v α η ε s : ℝ) : ℝ :=
  (2 * v ^ 2) / (s ^ (η + 1) * (s ^ ε + α))

/-- Time-domain mean square displacement $r^2(t) = 2 v^2 t^{\eta + \epsilon}
E_{\epsilon, 1 + \eta + \epsilon}(-\alpha t^\epsilon)$ of Equation `(r2t)`. -/
@[expose] def msdTime (v α η ε t : ℝ) : ℝ :=
  2 * v ^ 2 * t ^ (η + ε) * Real.mittagLeffler ε (1 + η + ε) (-α * t ^ ε)

/-! ### Higher-Order Diffusive Case ($\alpha = 0, \eta + \epsilon = 3$, Section 4.2) -/

/-- Laplace–Fourier solution $\frac{s^2}{s^3 + v^2 k^2}$ of the third-order equation `(3p)`. -/
@[expose] def thirdOrderPHatTilde (v k s : ℝ) : ℝ :=
  s ^ 2 / (s ^ 3 + v ^ 2 * k ^ 2)

/-- Spatial Laplace solution $\frac{s^{1/2}}{2v} \exp(-|x| s^{3/2}/v)$ for $\alpha = 0,
\eta + \epsilon = 3$. -/
@[expose] def thirdOrderPTilde (v x s : ℝ) : ℝ :=
  (s ^ ((1 : ℝ) / 2) / (2 * v)) * Real.exp (-((|x| / v) * s ^ ((3 : ℝ) / 2)))

/-- First partial-fraction component $\hat{\tilde{P}}_1(k, s) = \frac{1}{s + (v^2 k^2)^{1/3}}$. -/
@[expose] def p1HatTilde (v k s : ℝ) : ℝ :=
  1 / (s + (v ^ 2 * k ^ 2) ^ ((1 : ℝ) / 3))

/-- Second partial-fraction component $\hat{\tilde{P}}_2(k, s) =
\frac{2s - (v^2 k^2)^{1/3}}{s^2 + (v^2 k^2)^{2/3} - s(v^2 k^2)^{1/3}}$. -/
@[expose] def p2HatTilde (v k s : ℝ) : ℝ :=
  (2 * s - (v ^ 2 * k ^ 2) ^ ((1 : ℝ) / 3)) /
    (s ^ 2 + (v ^ 2 * k ^ 2) ^ ((2 : ℝ) / 3) - s * (v ^ 2 * k ^ 2) ^ ((1 : ℝ) / 3))

/-- Time-Fourier component $\hat{P}_1(k, t) = \exp(-|vk|^{2/3} t)$. -/
@[expose] def pHat1Time (v k t : ℝ) : ℝ :=
  Real.exp (-((|v * k| ^ ((2 : ℝ) / 3)) * t))

/-! ### Fractional Integral Equation Case ($\eta < 0, \beta = -\eta$, Section 4.3) -/

/-- Laplace–Fourier solution $\hat{\tilde{P}}(k, s) =
\frac{1}{s}\frac{s^\epsilon + \alpha}{s^\epsilon + \alpha + s^\beta v^2 k^2}$ for
$\eta = -\beta < 0$ (Equation `(Pksn)`). -/
@[expose] def pHatTildeNeg (v α β ε k s : ℝ) : ℝ :=
  (1 / s) * ((s ^ ε + α) / (s ^ ε + α + s ^ β * v ^ 2 * k ^ 2))

/-- Spatial Laplace solution $\tilde{P}(x, s) = \frac{1}{2vs}\sqrt{\frac{s^\epsilon + \alpha}
{s^\beta}} \exp\!\left(-\frac{|x|}{v}\sqrt{\frac{s^\epsilon + \alpha}{s^\beta}}\right)$ for
$\eta = -\beta < 0$ (Equation `(Pxsn)`). -/
@[expose] def pTildeNeg (v α β ε x s : ℝ) : ℝ :=
  (1 / (2 * v * s)) * Real.sqrt ((s ^ ε + α) / s ^ β) *
    Real.exp (-((|x| / v) * Real.sqrt ((s ^ ε + α) / s ^ β)))

end Papers.arxiv_2410_10608
