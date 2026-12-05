module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abderrahman Baza, Mohamed Rossafi, "On the stability of radical functional equation in modular
space", arXiv:2408.10225 (v1), https://arxiv.org/abs/2408.10225v1. Original paper copyright (c)
2024 Abderrahman Baza, Mohamed Rossafi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ModularSpace.FixedPoint
public import Papers.arxiv_2408_10225.WithoutDelta2

/-!
# Fixed-Point Stability of the Radical Functional Equation in Modular Spaces

This module formalizes the fixed-point Hyers–Ulam stability theory of the radical functional
equation
$$\phi(x) + \phi(y) + \phi(z) = q\,\phi\!\left(\sqrt[s]{\frac{x^s + y^s + z^s}{q}}\right)$$
in convex $\rho$-complete modular spaces $Y_\rho$ satisfying the Fatou property and the
$\Delta_2$-condition, following Section 4 of Abderrahman Baza and Mohamed Rossafi, *On the
stability of radical functional equation in modular space* (`arXiv:2408.10225v1`).

Starting from Khamsi's modular quasi-contraction fixed-point theorem on $Y_\rho$, we construct the
Luxemburg-type weighted modular $\hat{\rho}$ on the function space $\mathbb{R} \to Y_\rho$ with
weight $w(x) = \alpha(x, x, -2^{1/s} x)$, prove that the dyadic scaling operator
$(\Lambda g)(x) = \frac{1}{2} g(2^{1/s} x)$ is a $\hat{\rho}$-strict contraction of ratio
$L \in (0, 1)$, bound the Picard iterates $\Lambda^n \phi$ and the $\hat{\rho}$-orbit diameter of
$\phi$ via the $\Delta_2$-condition, and deduce existence and uniqueness of the approximating
$(s, q)$-radical mapping $\hat{\phi}$. We also provide a finite real-valued specialization via
`FunctionModular.ofRealFun` and a sharpness counterexample showing that the oddness hypothesis on
$\phi$ cannot be omitted.

## Main declarations

* `RadicalFunctionalEquation.modular_quasiContraction_fixedPoint`: Khamsi's modular
  quasi-contraction fixed-point theorem on subsets of $Y_\rho$.
* `RadicalFunctionalEquation.radicalWeight`, `RadicalFunctionalEquation.radicalWeight_def`,
  `RadicalFunctionalEquation.radicalWeight_nonneg`,
  `RadicalFunctionalEquation.radicalWeight_two_rpow_inv_mul_le`: the dyadic defect weight
  $w(x) = \alpha(x, x, -2^{1/s} x)$ and its contraction scaling.
* `RadicalFunctionalEquation.radicalScalingOp`, `RadicalFunctionalEquation.radicalScalingOp_def`,
  `RadicalFunctionalEquation.radicalScalingOp_apply`,
  `RadicalFunctionalEquation.radicalScalingOp_sub`,
  `RadicalFunctionalEquation.radicalScalingOp_iterate_apply`,
  `RadicalFunctionalEquation.IsRadicalMapping.isFixedPt_radicalScalingOp`: the dyadic scaling
  operator $(\Lambda g)(x) = \frac{1}{2} g(2^{1/s} x)$, its $n$-fold iterates, and fixed-point
  invariance of $(s, q)$-radical mappings.
* `RadicalFunctionalEquation.isStrictContractionOn_radicalScalingOp`,
  `RadicalFunctionalEquation.iterate_radicalScalingOp_sub_le`,
  `RadicalFunctionalEquation.weightedFunModular_iterate_sub_le`,
  `RadicalFunctionalEquation.weightedFunModular_sub_sub_le_of_hasDelta2`,
  `RadicalFunctionalEquation.weightedFunModular_iterate_sub_iterate_le`,
  `RadicalFunctionalEquation.orbitDiam_radicalScalingOp_le`,
  `RadicalFunctionalEquation.orbitDiam_radicalScalingOp_lt_top`,
  `RadicalFunctionalEquation.isRadicalMapping_of_tendsto_radicalScalingOp`: strict contraction,
  inductive Picard-iterate error bounds, $\Delta_2$ orbit-diameter finiteness, and transfer of the
  radical equation to the limit.
* `RadicalFunctionalEquation.existsUnique_radicalMapping_fixedPoint`: fixed-point stability of the
  radical functional equation in convex $\rho$-complete modular spaces with the Fatou property and
  $\Delta_2$-condition.
* `RadicalFunctionalEquation.existsUnique_radicalMapping_fixedPoint_ofRealFun`: specialization to
  finite nonnegative real-valued convex modulars constructed via `FunctionModular.ofRealFun`.
* `RadicalFunctionalEquation.not_exists_radicalMapping_fixedPoint_without_odd_modular`,
  `RadicalFunctionalEquation.theorem42_counterexample_without_odd`: counterexample on
  $(\mathbb{R}, \mathrm{normModular})$ with $s = 3$, $q = 1$, and $L = 2^{-5/6}$ satisfying all
  other hypotheses while admitting no approximating $(3, 1)$-radical mapping.

## Source correspondence

* Section 4, Theorem 4.1 (`main.tex` lines 401–410) of `arXiv:2408.10225v1`
  $\leftrightarrow$ `RadicalFunctionalEquation.modular_quasiContraction_fixedPoint`.
* Section 4, Theorem 4.2 and its proof (, `main.tex` lines 412–506) of
  `arXiv:2408.10225v1` $\leftrightarrow$ `RadicalFunctionalEquation.radicalWeight`,
  `RadicalFunctionalEquation.radicalScalingOp`,
  `RadicalFunctionalEquation.isStrictContractionOn_radicalScalingOp`,
  `RadicalFunctionalEquation.iterate_radicalScalingOp_sub_le`,
  `RadicalFunctionalEquation.weightedFunModular_iterate_sub_le`,
  `RadicalFunctionalEquation.orbitDiam_radicalScalingOp_lt_top`,
  `RadicalFunctionalEquation.existsUnique_radicalMapping_fixedPoint`,
  `RadicalFunctionalEquation.existsUnique_radicalMapping_fixedPoint_ofRealFun`, and
  `RadicalFunctionalEquation.theorem42_counterexample_without_odd`.

## Formalization Notes

* Statement and proof notes on Section 4 of `arXiv:2408.10225v1`:
  1. In Theorem 4.1 (lines 401–410), iterating $T^n(x)$ on $C \subseteq Y_\rho$ requires $C$ to be
     $T$-invariant (`Set.MapsTo T C C`) with $0 \le K < 1$, line 407 omits the finiteness bound
     $\delta_\rho(x) < \infty$ (`ρ.restrictSpace.orbitDiam T x < ⊤`), and verifying $T(\omega) =
     \omega$ from $\rho(\omega - T(\omega)) < \infty$ and $\rho(x - T(\omega)) < \infty$ uses the
     Fatou property of $\rho$ (`ρ.HasFatouProperty`).
  2. In Theorem 4.2 (lines 412–422), oddness of $\phi$ ($\phi(-x) = -\phi(x)$) is omitted from the
     printed statement, although line 454 substitutes $y = x$, $z = -2^{1/s} x$ into `(4.1)` to
     obtain $\rho(2\phi(x) - \phi(2^{1/s} x)) \le \alpha(x, x, -2^{1/s} x)$ (using both
     $\phi(-2^{1/s} x) = -\phi(2^{1/s} x)$ and $\phi(0) = 0$). Without oddness,
     `theorem42_counterexample_without_odd` verifies every remaining hypothesis on $(\mathbb{R},
     |\cdot|)$ with $s = 3$, $q = 1$, and $L = 2^{-5/6}$ while refuting existence of an
     approximating $(3, 1)$-radical mapping.
  3. Standing assumptions used in the proof of Theorem 4.2 are made explicit: convexity of $\rho$
     (`[ρ.IsConvex]`, lines 429, 442, 458, 471), the Fatou property (`ρ.HasFatouProperty`, line
     486, where "$\hat{\rho}$-atom property" is a typographical slip for "$\hat{\rho}$-Fatou
     property"), `Odd s`, $q \ne 0$, $|q| \le 1$, and $\alpha \ge 0$.
  4. Minor typographical slips in the proof text: line 431 writes $A$ for $\Lambda$ (and line 492
     duplicates line 491 with $\phi$ and $A$); lines 458, 464, and 471 omit $x$ inside
     $\phi(2^{1/s} x)$, $2^{i/s} x$, and $2^{m/s} x$; and line 479 writes
     "$\delta_{\hat{p}}(\phi) < 0$" for "$\delta_{\hat{\rho}}(\phi) < \infty$". In the uniqueness
     step (lines 495–505), any $(s, q)$-radical mapping $\bar{\phi}$ satisfies $\Lambda\bar{\phi} =
     \bar{\phi}$ by dyadic homogeneity, and the $\Delta_2$-condition combined with the error
     bounds for $\hat{\phi}$ and $\bar{\phi}$ ensures $\hat{\rho}(\hat{\phi} - \bar{\phi}) \le
     \frac{\tau}{2(1 - L)} < \infty$, allowing cancellation of $\hat{\rho}(\bar{\phi} - \hat{\phi})
     \le L \hat{\rho}(\bar{\phi} - \hat{\phi})$.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace RadicalFunctionalEquation

/-! ### Khamsi's Modular Quasi-Contraction Fixed-Point Theorem on $Y_\rho$ -/

section ModularQuasiContractionFixedPoint

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- **Khamsi's modular quasi-contraction fixed-point theorem** on a $\rho$-complete invariant
subset $C \subseteq Y_\rho$ under the Fatou property: for any $x \in C$ with finite modular orbit
diameter under a $\rho$-quasi-contraction $T$ ($0 \le K < 1$), the Picard iterates $T^n(x)$
$\rho$-converge to a unique limit $\omega \in C$; if $\rho(\omega - T(\omega)) < \infty$ and
$\rho(x - T(\omega)) < \infty$ then $T(\omega) = \omega$; and any fixed point $\omega' \in C$ of
$T$ with $\rho(\omega - \omega') < \infty$ equals $\omega$. -/
theorem modular_quasiContraction_fixedPoint (ρ : FunctionModular ℝ Y)
    {C : Set ρ.space} (hC : ρ.restrictSpace.IsComplete C)
    {T : ρ.space → ρ.space} (hT : Set.MapsTo T C C)
    (h_fatou : ρ.HasFatouProperty)
    {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hq : ρ.restrictSpace.IsQuasiContractionOn K C T)
    {x : ρ.space} (hx : x ∈ C) (hDiam : ρ.restrictSpace.orbitDiam T x < ⊤) :
    ∃ ω ∈ C,
      ρ.restrictSpace.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω ∧
      (∀ ω' : ρ.space, ρ.restrictSpace.Tendsto (fun n ↦ T^[n] x) Filter.atTop ω' → ω' = ω) ∧
      (ρ ((ω - T ω : ρ.space) : Y) < ⊤ → ρ ((x - T ω : ρ.space) : Y) < ⊤ → T ω = ω) ∧
      (T ω = ω → ∀ ω' ∈ C, T ω' = ω' → ρ ((ω - ω' : ρ.space) : Y) < ⊤ → ω = ω') := by
  obtain ⟨ω, hωC, hlim, huniq, -, hfp, hfp_uniq⟩ :=
    FunctionModular.khamsi_quasiContraction_fixedPoint_restrictSpace h_fatou hC hT hK0 hK1 hq hx
      hDiam
  exact ⟨ω, hωC, hlim, huniq, hfp, hfp_uniq⟩

end ModularQuasiContractionFixedPoint

/-! ### Weighted Function-Space Modular and Dyadic Scaling Operator -/

section FixedPointApparatus

/-- The dyadic defect weight $w(x) = \alpha(x, x, -2^{1/s} x)$ associated with a degree $s \in
\mathbb{N}$ and control gauge $\alpha : \mathbb{R}^3 \to \mathbb{R}$. -/
noncomputable def radicalWeight (s : ℕ) (α : ℝ → ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x)

/-- Definitional unfolding of `radicalWeight`. -/
theorem radicalWeight_def (s : ℕ) (α : ℝ → ℝ → ℝ → ℝ) (x : ℝ) :
    radicalWeight s α x = α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x) := rfl

/-- Nonnegativity of `radicalWeight s α` when `α` takes nonnegative values. -/
theorem radicalWeight_nonneg (s : ℕ) {α : ℝ → ℝ → ℝ → ℝ}
    (hα_nonneg : ∀ x y z, 0 ≤ α x y z) (x : ℝ) : 0 ≤ radicalWeight s α x :=
  hα_nonneg x x _

/-- Single-step dyadic scaling bound $w(2^{1/s} x) \le 2 L w(x)$ for `radicalWeight`. -/
theorem radicalWeight_two_rpow_inv_mul_le {s : ℕ} {α : ℝ → ℝ → ℝ → ℝ} {L : ℝ}
    (h_scale : ∀ x : ℝ,
      α ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x)
          (-(2 : ℝ) ^ ((2 : ℝ) / (s : ℝ)) * x) ≤
        2 * L * α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x))
    (x : ℝ) :
    radicalWeight s α ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) ≤ 2 * L * radicalWeight s α x := by
  rw [radicalWeight_def, radicalWeight_def]
  have hz : -(2 : ℝ) ^ ((s : ℝ)⁻¹) * ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) =
      -(2 : ℝ) ^ ((2 : ℝ) / (s : ℝ)) * x := by
    rw [neg_mul, ← mul_assoc, ← Real.rpow_add zero_lt_two,
      show (s : ℝ)⁻¹ + (s : ℝ)⁻¹ = (2 : ℝ) / (s : ℝ) by ring, neg_mul]
  rw [hz]
  exact h_scale x

/-- The dyadic scaling operator $(\Lambda g)(x) = \frac{1}{2} g(2^{1/s} x)$ on mappings
$g : \mathbb{R} \to V$ into a real vector space $V$. -/
noncomputable def radicalScalingOp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : ℕ) (g : ℝ → V) (x : ℝ) : V :=
  (1 / 2 : ℝ) • g ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x)

/-- Definitional unfolding of `radicalScalingOp`. -/
theorem radicalScalingOp_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : ℕ) (g : ℝ → V) (x : ℝ) :
    radicalScalingOp s g x = (1 / 2 : ℝ) • g ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) := rfl

/-- Pointwise evaluation of `radicalScalingOp`. -/
@[simp, grind =]
theorem radicalScalingOp_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : ℕ) (g : ℝ → V) (x : ℝ) :
    radicalScalingOp s g x = (1 / 2 : ℝ) • g ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) := rfl

/-- Compatibility of `radicalScalingOp` with pointwise subtraction. -/
theorem radicalScalingOp_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : ℕ) (f g : ℝ → V) :
    radicalScalingOp s (f - g) = radicalScalingOp s f - radicalScalingOp s g := by
  ext x; simp [smul_sub]

/-- Explicit formula for the $n$-th iterate of `radicalScalingOp`:
$(\Lambda^n g)(x) = 2^{-n} g(2^{n/s} x)$. -/
@[simp, grind =]
theorem radicalScalingOp_iterate_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : ℕ) (g : ℝ → V) (n : ℕ) (x : ℝ) :
    ((radicalScalingOp s)^[n] g) x =
      (1 / (2 : ℝ) ^ n) • g ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', radicalScalingOp_apply, ih, smul_smul, ← mul_assoc,
      ← Real.rpow_add zero_lt_two]
    have hscalar : (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ n) = 1 / (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]; ring
    have hexp : (n : ℝ) / (s : ℝ) + (s : ℝ)⁻¹ = ((n + 1 : ℕ) : ℝ) / (s : ℝ) := by
      push_cast; ring
    rw [hscalar, hexp]

/-- Every $(s, q)$-radical mapping with odd $s$ and $|q| \le 1$ is a fixed point of
`radicalScalingOp s`. -/
theorem IsRadicalMapping.isFixedPt_radicalScalingOp {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : ℕ} {q : ℝ} {ϕ : ℝ → V} (hϕ : IsRadicalMapping s q ϕ) (hs : Odd s) (hq1 : |q| ≤ 1) :
    radicalScalingOp s ϕ = ϕ := by
  ext x
  rw [radicalScalingOp_apply, hϕ.map_two_rpow_inv_mul hs hq1 x, smul_smul]
  norm_num

section ModularApparatus

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

private lemma odd_map_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {ϕ : ℝ → V}
    (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x) : ϕ 0 = 0 := by
  have h2 : (2 : ℝ) • ϕ 0 = 0 := by
    rw [two_smul]; nth_rw 2 [← neg_zero]; rw [hϕ_odd 0, add_neg_cancel]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma one_step_radical_defect_le (ρ : FunctionModular ℝ Y) {s : ℕ} (hs : Odd s) {q : ℝ}
    (hq0 : q ≠ 0) {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x) {α : ℝ → ℝ → ℝ → ℝ}
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (x : ℝ) :
    ρ ((ϕ ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) - (2 : ℝ) • ϕ x : ρ.space) : Y) ≤
      ENNReal.ofReal (radicalWeight s α x) := by
  have htwo : ((2 : ℝ) ^ ((s : ℝ)⁻¹)) ^ s = 2 := Real.rpow_inv_natCast_pow zero_le_two hs.pos.ne'
  have hdiv : (x ^ s + x ^ s + (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x) ^ s) / q = 0 := by
    rw [div_eq_iff hq0, neg_mul, hs.neg_pow, mul_pow, htwo]; ring
  have h0 : ϕ 0 = 0 := odd_map_zero hϕ_odd
  have hstep := h_approx x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x)
  rw [hdiv, Real.oddRoot_zero hs.pos.ne', h0, smul_zero, sub_zero] at hstep
  have hneg : ((ϕ ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) - (2 : ℝ) • ϕ x : ρ.space) : Y) =
      -((ϕ x + ϕ x + ϕ (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x) : ρ.space) : Y) := by
    rw [neg_mul, hϕ_odd, two_smul]
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg]; abel
  rw [hneg, ρ.map_neg, radicalWeight_def]
  exact hstep

/-- Under convexity of $\rho$, $0 < L$, and the dyadic scaling bound on $\alpha$, the operator
`radicalScalingOp s` is a strict contraction of constant $L$ on `Set.univ` with respect to
`ρ.weightedFunModular (radicalWeight s α) _`. -/
theorem isStrictContractionOn_radicalScalingOp (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {s : ℕ}
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z) {L : ℝ} (hL0 : 0 < L)
    (h_scale : ∀ x : ℝ,
      α ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x)
          (-(2 : ℝ) ^ ((2 : ℝ) / (s : ℝ)) * x) ≤
        2 * L * α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x)) :
    (ρ.weightedFunModular (radicalWeight s α)
      (radicalWeight_nonneg s hα_nonneg)).IsStrictContractionOn L Set.univ
      (radicalScalingOp s) := by
  let hw := radicalWeight_nonneg s hα_nonneg
  let ρhat := ρ.weightedFunModular (radicalWeight s α) hw
  rw [ρhat.isStrictContractionOn_iff]
  intro f _ g _
  rcases eq_or_ne (ρhat (f - g)) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hL0).ne']
    exact le_top
  · set c : ℝ := (ρhat (f - g)).toReal
    have hc : 0 ≤ c := ENNReal.toReal_nonneg
    have hfg_le (y : ℝ) :
        ρ (((f - g) y : ρ.space) : Y) ≤
          ENNReal.ofReal c * ENNReal.ofReal (radicalWeight s α y) :=
      (FunctionModular.weightedFunModular_le_ofReal_iff ρ (radicalWeight s α) hw hc).1
        (ENNReal.ofReal_toReal hfin).ge y
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hL0.le]
    refine (FunctionModular.weightedFunModular_le_ofReal_iff ρ (radicalWeight s α) hw
      (mul_nonneg hL0.le hc)).2 fun x ↦ ?_
    let y : ℝ := (2 : ℝ) ^ ((s : ℝ)⁻¹) * x
    have hhalf_norm : ‖(1 / 2 : ℝ)‖ ≤ 1 := by norm_num
    have hsub_eq : (((radicalScalingOp s f - radicalScalingOp s g) x : ρ.space) : Y) =
        (1 / 2 : ℝ) • (((f - g) y : ρ.space) : Y) := by
      simp [y, smul_sub]
    rw [hsub_eq]
    calc
      ρ ((1 / 2 : ℝ) • (((f - g) y : ρ.space) : Y)) ≤
          ENNReal.ofReal ‖(1 / 2 : ℝ)‖ * ρ (((f - g) y : ρ.space) : Y) :=
        ρ.map_smul_le_of_norm_le_one hhalf_norm _
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
            (ENNReal.ofReal c * ENNReal.ofReal (radicalWeight s α y)) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_right (hfg_le y) _
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
            (ENNReal.ofReal c * ENNReal.ofReal (2 * L * radicalWeight s α x)) :=
        mul_le_mul_right (mul_le_mul_right
          (ENNReal.ofReal_le_ofReal (radicalWeight_two_rpow_inv_mul_le h_scale x)) _) _
      _ = ENNReal.ofReal (L * c) * ENNReal.ofReal (radicalWeight s α x) := by
        have hw_x : 0 ≤ radicalWeight s α x := hw x
        rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← ENNReal.ofReal_mul (mul_nonneg hL0.le hc)]
        congr 1; ring

/-- Pointwise inductive error bound along the Picard orbit of an odd approximate radical mapping:
$\rho((\Lambda^n \phi)(x) - \phi(x)) \le \frac{1}{2(1 - L)} w(x)$ for every $n \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem iterate_radicalScalingOp_sub_le (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {s : ℕ}
    (hs : Odd s) {q : ℝ} (hq0 : q ≠ 0) {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1)
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (h_scale : ∀ x : ℝ,
      α ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x)
          (-(2 : ℝ) ^ ((2 : ℝ) / (s : ℝ)) * x) ≤
        2 * L * α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x))
    (n : ℕ) (x : ℝ) :
    ρ ((((radicalScalingOp s)^[n] ϕ) x - ϕ x : ρ.space) : Y) ≤
      ENNReal.ofReal ((1 / (2 * (1 - L))) * radicalWeight s α x) := by
  have h1L : 0 < 1 - L := sub_pos.mpr hL1
  let C : ℝ := 1 / (2 * (1 - L))
  have hC_nonneg : 0 ≤ C := div_nonneg zero_le_one (by positivity)
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let y : ℝ := (2 : ℝ) ^ ((s : ℝ)⁻¹) * x
    have hsplit : (((radicalScalingOp s)^[n + 1] ϕ) x - ϕ x : ρ.space) =
        (1 / 2 : ℝ) • (((radicalScalingOp s)^[n] ϕ) y - ϕ y) +
          (1 / 2 : ℝ) • (ϕ y - (2 : ℝ) • ϕ x) := by
      rw [Function.iterate_succ_apply', radicalScalingOp_apply]
      change (1 / 2 : ℝ) • ((radicalScalingOp s)^[n] ϕ y) - ϕ x = _
      rw [smul_sub, smul_sub, smul_smul]
      norm_num
    have hcoe : ((((radicalScalingOp s)^[n + 1] ϕ) x - ϕ x : ρ.space) : Y) =
        (1 / 2 : ℝ) • ((((radicalScalingOp s)^[n] ϕ) y - ϕ y : ρ.space) : Y) +
          (1 / 2 : ℝ) • ((ϕ y - (2 : ℝ) • ϕ x : ρ.space) : Y) := by
      rw [hsplit, Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
    rw [hcoe]
    have h1 := ih y
    have h2 := one_step_radical_defect_le ρ hs hq0 hϕ_odd h_approx x
    have hw_y : radicalWeight s α y ≤ 2 * L * radicalWeight s α x :=
      radicalWeight_two_rpow_inv_mul_le h_scale x
    have hw_x : 0 ≤ radicalWeight s α x := radicalWeight_nonneg s hα_nonneg x
    calc
      ρ ((1 / 2 : ℝ) • ((((radicalScalingOp s)^[n] ϕ) y - ϕ y : ρ.space) : Y) +
          (1 / 2 : ℝ) • ((ϕ y - (2 : ℝ) • ϕ x : ρ.space) : Y)) ≤
          ENNReal.ofReal (1 / 2 : ℝ) *
            ρ ((((radicalScalingOp s)^[n] ϕ) y - ϕ y : ρ.space) : Y) +
          ENNReal.ofReal (1 / 2 : ℝ) * ρ ((ϕ y - (2 : ℝ) • ϕ x : ρ.space) : Y) :=
        ρ.map_real_smul_add_le_convex (by norm_num) (by norm_num) (by norm_num) _ _
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (C * radicalWeight s α y) +
            ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (radicalWeight s α x) :=
        add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (C * (2 * L * radicalWeight s α x)) +
            ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (radicalWeight s α x) :=
        add_le_add (mul_le_mul_right
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw_y hC_nonneg)) _) le_rfl
      _ = ENNReal.ofReal (C * radicalWeight s α x) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ← ENNReal.ofReal_add (mul_nonneg (by norm_num)
            (mul_nonneg hC_nonneg (mul_nonneg (by positivity) hw_x)))
            (mul_nonneg (by norm_num) hw_x)]
        congr 1
        dsimp only [C]
        have hne : 1 - L ≠ 0 := h1L.ne'
        field_simp [hne]
        ring

/-- Weighted function-space modular bound $\hat{\rho}(\Lambda^n \phi - \phi) \le
\frac{1}{2(1 - L)}$ for all $n \in \mathbb{N}$. -/
theorem weightedFunModular_iterate_sub_le (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {s : ℕ}
    (hs : Odd s) {q : ℝ} (hq0 : q ≠ 0) {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1)
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (h_scale : ∀ x : ℝ,
      α ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x)
          (-(2 : ℝ) ^ ((2 : ℝ) / (s : ℝ)) * x) ≤
        2 * L * α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x))
    (n : ℕ) :
    ρ.weightedFunModular (radicalWeight s α) (radicalWeight_nonneg s hα_nonneg)
        ((radicalScalingOp s)^[n] ϕ - ϕ) ≤
      ENNReal.ofReal (1 / (2 * (1 - L))) := by
  have hC : 0 ≤ 1 / (2 * (1 - L)) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two (sub_nonneg.mpr hL1.le))
  refine (FunctionModular.weightedFunModular_le_ofReal_iff ρ (radicalWeight s α)
    (radicalWeight_nonneg s hα_nonneg) hC).2 fun x ↦ ?_
  rw [← ENNReal.ofReal_mul hC]
  exact iterate_radicalScalingOp_sub_le ρ hs hq0 hϕ_odd hα_nonneg hL0 hL1 h_approx h_scale n x

/-- Quasi-triangle inequality in `FunctionModular.weightedFunModular` under convexity and the
$\Delta_2$-condition: if $\hat{\rho}(f - h) \le c$ and $\hat{\rho}(g - h) \le c$, then
$\hat{\rho}(f - g) \le \tau c$. -/
theorem weightedFunModular_sub_sub_le_of_hasDelta2 (ρ : FunctionModular ℝ Y) [ρ.IsConvex]
    {τ : ℝ} (hΔ2 : ρ.HasDelta2 τ) {X : Type*} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    {f g h : X → ρ.space} {c : ℝ} (hc : 0 ≤ c)
    (hf : ρ.weightedFunModular w hw (f - h) ≤ ENNReal.ofReal c)
    (hg : ρ.weightedFunModular w hw (g - h) ≤ ENNReal.ofReal c) :
    ρ.weightedFunModular w hw (f - g) ≤ ENNReal.ofReal (τ * c) := by
  have hτ_pos : 0 < τ := hΔ2.pos
  have hf_pt := (FunctionModular.weightedFunModular_le_ofReal_iff ρ w hw hc).1 hf
  have hg_pt := (FunctionModular.weightedFunModular_le_ofReal_iff ρ w hw hc).1 hg
  refine (FunctionModular.weightedFunModular_le_ofReal_iff ρ w hw
    (mul_nonneg hτ_pos.le hc)).2 fun x ↦ ?_
  let u₁ : ρ.space := f x - h x
  let u₂ : ρ.space := g x - h x
  have hsplit : (((f - g) x : ρ.space) : Y) =
      (1 / 2 : ℝ) • ((2 : ℝ) • (u₁ : Y)) + (1 / 2 : ℝ) • (-((2 : ℝ) • (u₂ : Y))) := by
    simp only [u₁, u₂, Pi.sub_apply, Submodule.coe_sub, smul_neg, smul_smul]
    norm_num
  rw [hsplit]
  calc
    ρ ((1 / 2 : ℝ) • ((2 : ℝ) • (u₁ : Y)) + (1 / 2 : ℝ) • (-((2 : ℝ) • (u₂ : Y)))) ≤
        ENNReal.ofReal (1 / 2 : ℝ) * ρ ((2 : ℝ) • (u₁ : Y)) +
          ENNReal.ofReal (1 / 2 : ℝ) * ρ (-((2 : ℝ) • (u₂ : Y))) :=
      ρ.map_real_smul_add_le_convex (by norm_num) (by norm_num) (by norm_num) _ _
    _ = ENNReal.ofReal (1 / 2 : ℝ) * ρ ((2 : ℝ) • (u₁ : Y)) +
          ENNReal.ofReal (1 / 2 : ℝ) * ρ ((2 : ℝ) • (u₂ : Y)) := by rw [ρ.map_neg]
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal τ * ρ (u₁ : Y)) +
          ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal τ * ρ (u₂ : Y)) :=
      add_le_add (mul_le_mul_right (hΔ2.two_real_smul_le u₁.2) _)
        (mul_le_mul_right (hΔ2.two_real_smul_le u₂.2) _)
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) *
          (ENNReal.ofReal τ * (ENNReal.ofReal c * ENNReal.ofReal (w x))) +
        ENNReal.ofReal (1 / 2 : ℝ) *
          (ENNReal.ofReal τ * (ENNReal.ofReal c * ENNReal.ofReal (w x))) :=
      add_le_add (mul_le_mul_right (mul_le_mul_right (hf_pt x) _) _)
        (mul_le_mul_right (mul_le_mul_right (hg_pt x) _) _)
    _ = ENNReal.ofReal (τ * c) * ENNReal.ofReal (w x) := by
      rw [← mul_assoc (ENNReal.ofReal τ), ← ENNReal.ofReal_mul hτ_pos.le,
        ← mul_assoc (ENNReal.ofReal (1 / 2 : ℝ)),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ← add_mul,
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (mul_nonneg hτ_pos.le hc))
          (mul_nonneg (by norm_num) (mul_nonneg hτ_pos.le hc))]
      congr 2; ring

/-- Pairwise weighted modular bound $\hat{\rho}(\Lambda^n \phi - \Lambda^m \phi) \le
\frac{\tau}{2(1 - L)}$ under the $\Delta_2$-condition. -/
theorem weightedFunModular_iterate_sub_iterate_le (ρ : FunctionModular ℝ Y) [ρ.IsConvex]
    {τ : ℝ} (hΔ2 : ρ.HasDelta2 τ) {s : ℕ} (hs : Odd s) {q : ℝ} (hq0 : q ≠ 0)
    {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1)
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (h_scale : ∀ x : ℝ,
      α ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x)
          (-(2 : ℝ) ^ ((2 : ℝ) / (s : ℝ)) * x) ≤
        2 * L * α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x))
    (n m : ℕ) :
    ρ.weightedFunModular (radicalWeight s α) (radicalWeight_nonneg s hα_nonneg)
        ((radicalScalingOp s)^[n] ϕ - (radicalScalingOp s)^[m] ϕ) ≤
      ENNReal.ofReal (τ / (2 * (1 - L))) := by
  have hC : 0 ≤ 1 / (2 * (1 - L)) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two (sub_nonneg.mpr hL1.le))
  have hle := weightedFunModular_sub_sub_le_of_hasDelta2 ρ hΔ2 (radicalWeight_nonneg s hα_nonneg)
    hC
    (weightedFunModular_iterate_sub_le ρ hs hq0 hϕ_odd hα_nonneg hL0 hL1 h_approx h_scale n)
    (weightedFunModular_iterate_sub_le ρ hs hq0 hϕ_odd hα_nonneg hL0 hL1 h_approx h_scale m)
  rwa [mul_one_div] at hle

/-- Explicit upper bound $\delta_{\hat{\rho}}(\phi) \le \frac{\tau}{2(1 - L)}$ on the weighted
modular orbit diameter of $\phi$ under `radicalScalingOp s`. -/
theorem orbitDiam_radicalScalingOp_le (ρ : FunctionModular ℝ Y) [ρ.IsConvex]
    {τ : ℝ} (hΔ2 : ρ.HasDelta2 τ) {s : ℕ} (hs : Odd s) {q : ℝ} (hq0 : q ≠ 0)
    {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1)
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (h_scale : ∀ x : ℝ,
      α ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x)
          (-(2 : ℝ) ^ ((2 : ℝ) / (s : ℝ)) * x) ≤
        2 * L * α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x)) :
    (ρ.weightedFunModular (radicalWeight s α) (radicalWeight_nonneg s hα_nonneg)).orbitDiam
        (radicalScalingOp s) ϕ ≤
      ENNReal.ofReal (τ / (2 * (1 - L))) :=
  FunctionModular.orbitDiam_le_iff.2 fun m n ↦
    weightedFunModular_iterate_sub_iterate_le ρ hΔ2 hs hq0 hϕ_odd hα_nonneg hL0 hL1 h_approx
      h_scale n m

/-- Finiteness $\delta_{\hat{\rho}}(\phi) < \infty$ of the weighted modular orbit diameter of
$\phi$ under `radicalScalingOp s`. -/
theorem orbitDiam_radicalScalingOp_lt_top (ρ : FunctionModular ℝ Y) [ρ.IsConvex]
    {τ : ℝ} (hΔ2 : ρ.HasDelta2 τ) {s : ℕ} (hs : Odd s) {q : ℝ} (hq0 : q ≠ 0)
    {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L < 1)
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (h_scale : ∀ x : ℝ,
      α ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x)
          (-(2 : ℝ) ^ ((2 : ℝ) / (s : ℝ)) * x) ≤
        2 * L * α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x)) :
    (ρ.weightedFunModular (radicalWeight s α) (radicalWeight_nonneg s hα_nonneg)).orbitDiam
        (radicalScalingOp s) ϕ < ⊤ :=
  (orbitDiam_radicalScalingOp_le ρ hΔ2 hs hq0 hϕ_odd hα_nonneg hL0 hL1 h_approx h_scale).trans_lt
    ENNReal.ofReal_lt_top

/-- Any pointwise $\rho$-limit $\hat{\phi}$ of the Picard iterates $(\Lambda^n \phi)(x)$ satisfies
the $(s, q)$-radical functional equation when $\alpha(2^{n/s} x, 2^{n/s} y, 2^{n/s} z) / 2^n \to 0$.
-/
theorem isRadicalMapping_of_tendsto_radicalScalingOp (ρ : FunctionModular ℝ Y) [ρ.IsConvex]
    {s : ℕ} (hs : Odd s) {q : ℝ} (hq1 : |q| ≤ 1) {ϕ ϕhat : ℝ → ρ.space} {α : ℝ → ℝ → ℝ → ℝ}
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (h_lim : ∀ x y z : ℝ,
      Filter.Tendsto (fun n : ℕ ↦
        α ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * y)
          ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * z) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0))
    (h_tendsto : ∀ x : ℝ,
      ρ.Tendsto (fun n ↦ (((radicalScalingOp s)^[n] ϕ) x : Y)) Filter.atTop (ϕhat x : Y)) :
    IsRadicalMapping s q ϕhat := by
  intro x y z
  let r : ℝ := Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)
  let err : ρ.space := ϕhat x + ϕhat y + ϕhat z - q • ϕhat r
  let u : ℕ → Fin 5 → Y := fun n i ↦ match i with
    | 0 => (ϕhat x : Y) - (((radicalScalingOp s)^[n] ϕ) x : Y)
    | 1 => (ϕhat y : Y) - (((radicalScalingOp s)^[n] ϕ) y : Y)
    | 2 => (ϕhat z : Y) - (((radicalScalingOp s)^[n] ϕ) z : Y)
    | 3 => q • ((((radicalScalingOp s)^[n] ϕ) r : Y) - (ϕhat r : Y))
    | 4 => (((radicalScalingOp s)^[n] ϕ) x : Y) + (((radicalScalingOp s)^[n] ϕ) y : Y) +
        (((radicalScalingOp s)^[n] ϕ) z : Y) - q • (((radicalScalingOp s)^[n] ϕ) r : Y)
  have hle_sum : ∀ n : ℕ, ρ ((1 / 5 : ℝ) • (err : Y)) ≤
      ∑ i : Fin 5, ENNReal.ofReal (1 / 5 : ℝ) * ρ (u n i) := fun n ↦ by
    have hsum_u : ∑ i : Fin 5, (1 / 5 : ℝ) • u n i = (1 / 5 : ℝ) • (err : Y) := by
      rw [← Finset.smul_sum, Fin.sum_univ_five]; congr 1
      dsimp only [u, err]
      simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul_of_tower, smul_sub]
      abel
    rw [← hsum_u]
    exact ρ.map_sum_real_smul_le Finset.univ (fun _ _ ↦ by norm_num) (by norm_num) (u n)
  have ht0 : Filter.Tendsto (fun n ↦ ρ (u n 0)) Filter.atTop (𝓝 0) := by
    simpa only [u, ρ.map_sub_rev (ϕhat x : Y)] using (ρ.tendsto_iff).mp (h_tendsto x)
  have ht1 : Filter.Tendsto (fun n ↦ ρ (u n 1)) Filter.atTop (𝓝 0) := by
    simpa only [u, ρ.map_sub_rev (ϕhat y : Y)] using (ρ.tendsto_iff).mp (h_tendsto y)
  have ht2 : Filter.Tendsto (fun n ↦ ρ (u n 2)) Filter.atTop (𝓝 0) := by
    simpa only [u, ρ.map_sub_rev (ϕhat z : Y)] using (ρ.tendsto_iff).mp (h_tendsto z)
  have ht3 : Filter.Tendsto (fun n ↦ ρ (u n 3)) Filter.atTop (𝓝 0) := by
    have hsmul := ρ.tendsto_smul_of_norm_le_one (c := q) (by simpa using hq1) (h_tendsto r)
    simpa only [u, smul_sub] using (ρ.tendsto_iff).mp hsmul
  have ht4 : Filter.Tendsto (fun n ↦ ρ (u n 4)) Filter.atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, ρ (u n 4) ≤ ENNReal.ofReal
        (α ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * y)
          ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * z) / (2 : ℝ) ^ n) := fun n ↦ by
      let c : ℝ := (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))
      have hr_mul := (Real.oddRoot_mul_pow_add_div hs c x y z q).symm
      have hnorm : ‖(1 / (2 : ℝ) ^ n : ℝ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
      have hu4 : u n 4 = (1 / (2 : ℝ) ^ n) • ((ϕ (c * x) + ϕ (c * y) + ϕ (c * z) -
          q • ϕ (Real.oddRoot s (((c * x) ^ s + (c * y) ^ s + (c * z) ^ s) / q)) :
            ρ.space) : Y) := by
        dsimp only [u, c, r]
        simp only [radicalScalingOp_iterate_apply]
        rw [← hr_mul]
        simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul_of_tower, smul_sub,
          smul_add, smul_comm (1 / (2 : ℝ) ^ n) q]
        rfl
      rw [hu4]
      refine (ρ.map_smul_le_of_norm_le_one hnorm _).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_right (h_approx (c * x) (c * y) (c * z)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), one_div, mul_comm, ← div_eq_mul_inv]
    have hlim_enn : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal
        (α ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * y)
          ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * z) / (2 : ℝ) ^ n)) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (h_lim x y z)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_enn
      (fun _ ↦ bot_le) hbound
  have hsum_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ ∑ i : Fin 5, ENNReal.ofReal (1 / 5 : ℝ) * ρ (u n i)) Filter.atTop (𝓝 0) := by
    have hmul : ∀ f : ℕ → ℝ≥0∞, Filter.Tendsto f Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun n ↦ ENNReal.ofReal (1 / 5 : ℝ) * f n) Filter.atTop (𝓝 0) :=
      fun f hf ↦ by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul hf (Or.inr ENNReal.ofReal_ne_top)
    simpa only [Fin.sum_univ_five, add_zero] using
      ((((hmul _ ht0).add (hmul _ ht1)).add (hmul _ ht2)).add (hmul _ ht3)).add (hmul _ ht4)
  have hrho_zero : ρ ((1 / 5 : ℝ) • (err : Y)) = 0 :=
    nonpos_iff_eq_zero.mp (ge_of_tendsto' hsum_tendsto hle_sum)
  have herr_zero : (err : Y) = 0 :=
    (smul_eq_zero.mp ((ρ.map_eq_zero_iff _).mp hrho_zero)).resolve_left (by norm_num)
  exact sub_eq_zero.mp (Subtype.coe_injective herr_zero)

end ModularApparatus

end FixedPointApparatus

/-! ### Fixed-Point Stability of the Radical Functional Equation -/

section FixedPointStability

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- **Fixed-point stability of the radical functional equation** in a convex $\rho$-complete modular
space satisfying the Fatou property and the $\Delta_2$-condition: for an odd mapping
$\phi : \mathbb{R} \to Y_\rho$ whose $(s, q)$-radical defect is bounded by a nonnegative gauge
$\alpha$ satisfying $\alpha(2^{1/s} x, 2^{1/s} x, -2^{2/s} x) \le 2 L \alpha(x, x, -2^{1/s} x)$
($0 < L < 1$) and $\alpha(2^{n/s} x, 2^{n/s} y, 2^{n/s} z) / 2^n \to 0$, there exists a unique
$(s, q)$-radical mapping $\hat{\phi} : \mathbb{R} \to Y_\rho$ such that
$$\rho(\phi(x) - \hat{\phi}(x)) \le \frac{1}{2(1 - L)} \alpha(x, x, -2^{1/s} x)$$
for all $x \in \mathbb{R}$. -/
theorem existsUnique_radicalMapping_fixedPoint
    (ρ : FunctionModular ℝ Y) [ρ.IsConvex] (h_compl : ρ.IsCompleteSpace)
    (h_fatou : ρ.HasFatouProperty) {τ : ℝ} (hΔ2 : ρ.HasDelta2 τ)
    {s : ℕ} (hs : Odd s) {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≤ 1)
    {ϕ : ℝ → ρ.space} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    (h_approx : ∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z))
    (h_scale : ∀ x : ℝ,
      α ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x)
          (-(2 : ℝ) ^ ((2 : ℝ) / (s : ℝ)) * x) ≤
        2 * L * α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x))
    (h_lim : ∀ x y z : ℝ,
      Filter.Tendsto (fun n : ℕ ↦
        α ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * y)
          ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * z) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0)) :
    ∃! ϕhat : ℝ → ρ.space, IsRadicalMapping s q ϕhat ∧
      ∀ x : ℝ, ρ ((ϕ x - ϕhat x : ρ.space) : Y) ≤
        ENNReal.ofReal ((1 / (2 * (1 - L))) * α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x)) := by
  let hw := radicalWeight_nonneg s hα_nonneg
  let ρhat : FunctionModular ℝ (ℝ → ρ.space) := ρ.weightedFunModular (radicalWeight s α) hw
  have hF_hat : ρhat.HasGlobalFatou :=
    FunctionModular.hasGlobalFatou_weightedFunModular h_fatou (radicalWeight s α) hw
  have hC_hat : ρhat.IsComplete Set.univ :=
    FunctionModular.isComplete_univ_weightedFunModular h_fatou h_compl (radicalWeight s α) hw
  have hs_contr : ρhat.IsStrictContractionOn L Set.univ (radicalScalingOp s) :=
    isStrictContractionOn_radicalScalingOp ρ hα_nonneg hL0 h_scale
  have hDiam : ρhat.orbitDiam (radicalScalingOp s) ϕ < ⊤ :=
    orbitDiam_radicalScalingOp_lt_top ρ hΔ2 hs hq0 hϕ_odd hα_nonneg hL0.le hL1 h_approx h_scale
  obtain ⟨ϕhat, -, hfp_hat, hlim_hat, -, _⟩ :=
    FunctionModular.strictContraction_fixedPoint_of_hasGlobalFatou hF_hat hC_hat
      (Set.mapsTo_univ (radicalScalingOp s) Set.univ) hL0.le hL1 hs_contr (Set.mem_univ ϕ) hDiam
  have hC_nonneg : 0 ≤ 1 / (2 * (1 - L)) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two (sub_nonneg.mpr hL1.le))
  have h_sub_lim : ρhat.Tendsto (fun n ↦ ϕ - (radicalScalingOp s)^[n] ϕ)
      Filter.atTop (ϕ - ϕhat) := by
    rw [ρhat.tendsto_iff]
    refine (ρhat.tendsto_iff.1 hlim_hat).congr fun n ↦ ?_
    rw [show (ϕ - (radicalScalingOp s)^[n] ϕ) - (ϕ - ϕhat) =
      -((radicalScalingOp s)^[n] ϕ - ϕhat) by abel, ρhat.map_neg]
  have h_hat_bd : ρhat (ϕ - ϕhat) ≤ ENNReal.ofReal (1 / (2 * (1 - L))) := by
    refine hF_hat.le_of_eventually_le h_sub_lim (Eventually.of_forall fun n ↦ ?_)
    rw [ρhat.map_sub_rev]
    exact weightedFunModular_iterate_sub_le ρ hs hq0 hϕ_odd hα_nonneg hL0.le hL1 h_approx h_scale n
  have h_pt_bd : ∀ x : ℝ, ρ ((ϕ x - ϕhat x : ρ.space) : Y) ≤
      ENNReal.ofReal ((1 / (2 * (1 - L))) * α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x)) := fun x ↦ by
    have hle := (FunctionModular.weightedFunModular_le_ofReal_iff ρ (radicalWeight s α) hw
      hC_nonneg).1 h_hat_bd x
    rwa [← ENNReal.ofReal_mul hC_nonneg, radicalWeight_def] at hle
  have h_pt_lim : ∀ x : ℝ,
      ρ.Tendsto (fun n ↦ (((radicalScalingOp s)^[n] ϕ) x : Y)) Filter.atTop (ϕhat x : Y) :=
    fun x ↦ FunctionModular.tendsto_eval_of_tendsto_weightedFunModular hlim_hat x
  have h_rad_hat : IsRadicalMapping s q ϕhat :=
    isRadicalMapping_of_tendsto_radicalScalingOp ρ hs hq1 h_approx h_lim h_pt_lim
  refine ⟨ϕhat, ⟨h_rad_hat, h_pt_bd⟩, fun ϕbar ⟨h_rad_bar, h_bd_bar⟩ ↦ ?_⟩
  have hfp_bar : radicalScalingOp s ϕbar = ϕbar :=
    h_rad_bar.isFixedPt_radicalScalingOp hs hq1
  have h_bar_hat_bd : ρhat (ϕ - ϕbar) ≤ ENNReal.ofReal (1 / (2 * (1 - L))) := by
    refine (FunctionModular.weightedFunModular_le_ofReal_iff ρ (radicalWeight s α) hw
      hC_nonneg).2 fun x ↦ ?_
    rw [← ENNReal.ofReal_mul hC_nonneg, radicalWeight_def]
    exact h_bd_bar x
  have h_diff_lt_top : ρhat (ϕhat - ϕbar) < ⊤ := by
    have h1 : ρhat (ϕhat - ϕ) ≤ ENNReal.ofReal (1 / (2 * (1 - L))) := by
      rwa [ρhat.map_sub_rev]
    have h2 : ρhat (ϕbar - ϕ) ≤ ENNReal.ofReal (1 / (2 * (1 - L))) := by
      rwa [ρhat.map_sub_rev]
    exact (weightedFunModular_sub_sub_le_of_hasDelta2 ρ hΔ2 hw hC_nonneg h1 h2).trans_lt
      ENNReal.ofReal_lt_top
  exact (FunctionModular.eq_of_isFixedPt_isQuasiContractionOn hL1 hs_contr.isQuasiContractionOn
    (Set.mem_univ ϕhat) (Set.mem_univ ϕbar) hfp_hat hfp_bar h_diff_lt_top).symm

private lemma hasFatouProperty_ofRealFun_aux (ρ₀ : Y → ℝ) (h_nonneg : ∀ u, 0 ≤ ρ₀ u)
    (h_zero : ∀ u, ρ₀ u = 0 ↔ u = 0) (h_unit : ∀ {c : ℝ}, ‖c‖ = 1 → ∀ u, ρ₀ (c • u) = ρ₀ u)
    (h_add : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v, ρ₀ (a • u + b • v) ≤ ρ₀ u + ρ₀ v)
    (h_fatou : ∀ (u : ℕ → Y) (x : Y),
      Filter.Tendsto (fun n ↦ ρ₀ (u n - x)) Filter.atTop (𝓝 0) →
      BddAbove (Set.range fun n ↦ ρ₀ (u n)) →
      ρ₀ x ≤ Filter.liminf (fun n ↦ ρ₀ (u n)) Filter.atTop) :
    (FunctionModular.ofRealFun ρ₀ h_nonneg h_zero h_unit h_add).HasFatouProperty := by
  let ρ := FunctionModular.ofRealFun ρ₀ h_nonneg h_zero h_unit h_add
  intro u x _ _ ht
  by_contra hlt; push Not at hlt
  obtain ⟨y, hy1, hy2⟩ := exists_between hlt
  have hy_pos : 0 < y := bot_le.trans_lt hy1
  have hy_top : y < ⊤ := hy2.trans ENNReal.ofReal_lt_top
  have hy_real_pos : 0 < y.toReal := ENNReal.toReal_pos hy_pos.ne' hy_top.ne
  have hy_eq : ENNReal.ofReal y.toReal = y := ENNReal.ofReal_toReal hy_top.ne
  have hfreq_real : ∃ᶠ n in Filter.atTop, ρ₀ (u n) < y.toReal :=
    (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hy1).mono fun n hn ↦ by
      rw [← hy_eq, FunctionModular.ofRealFun_apply] at hn
      exact (ENNReal.ofReal_lt_ofReal_iff hy_real_pos).mp hn
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq_real
  have h_tend : Filter.Tendsto (fun n ↦ ρ₀ (u (φ n) - x)) Filter.atTop (𝓝 0) := by
    have ht_real : Filter.Tendsto (fun n ↦ ρ₀ (u n - x)) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, ρ, FunctionModular.ofRealFun_apply,
        ENNReal.toReal_ofReal (h_nonneg _), ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
    exact ht_real.comp hφ_mono.tendsto_atTop
  have hle_lim : ρ₀ x ≤ Filter.liminf (fun n ↦ ρ₀ (u (φ n))) Filter.atTop :=
    h_fatou (fun n ↦ u (φ n)) x h_tend ⟨y.toReal, by rintro _ ⟨n, rfl⟩; exact (hφ_lt n).le⟩
  have hlim_le : Filter.liminf (fun n ↦ ρ₀ (u (φ n))) Filter.atTop ≤ y.toReal :=
    Filter.liminf_le_of_le ⟨0, Filter.eventually_map.2 (Filter.Eventually.of_forall fun _ ↦
        h_nonneg _)⟩ fun _ hb ↦ let ⟨n, hn⟩ := hb.exists; hn.trans (hφ_lt n).le
  have hx_pos : 0 < ρ₀ x := ENNReal.ofReal_pos.mp (hy_pos.trans hy2)
  rw [← hy_eq] at hy2
  linarith [(ENNReal.ofReal_lt_ofReal_iff hx_pos).mp hy2]

/-- Finite real-valued specialization of `existsUnique_radicalMapping_fixedPoint` for a convex real
modular functional $\rho_0 : Y \to \mathbb{R}$ constructed via `FunctionModular.ofRealFun`. -/
theorem existsUnique_radicalMapping_fixedPoint_ofRealFun
    (ρ₀ : Y → ℝ) (h_nonneg : ∀ u, 0 ≤ ρ₀ u) (h_zero : ∀ u, ρ₀ u = 0 ↔ u = 0)
    (h_neg : ∀ u, ρ₀ (-u) = ρ₀ u)
    (h_conv : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v,
      ρ₀ (a • u + b • v) ≤ a * ρ₀ u + b * ρ₀ v)
    (h_compl : ∀ u : ℕ → Y,
      Filter.Tendsto (fun p : ℕ × ℕ ↦ ρ₀ (u p.1 - u p.2)) Filter.atTop (𝓝 0) →
      ∃ x : Y, Filter.Tendsto (fun n ↦ ρ₀ (u n - x)) Filter.atTop (𝓝 0))
    (h_fatou : ∀ (u : ℕ → Y) (x : Y),
      Filter.Tendsto (fun n ↦ ρ₀ (u n - x)) Filter.atTop (𝓝 0) →
      BddAbove (Set.range fun n ↦ ρ₀ (u n)) →
      ρ₀ x ≤ Filter.liminf (fun n ↦ ρ₀ (u n)) Filter.atTop)
    {τ : ℝ} (hτ_pos : 0 < τ) (hΔ2 : ∀ u : Y, ρ₀ ((2 : ℝ) • u) ≤ τ * ρ₀ u)
    {s : ℕ} (hs : Odd s) {q : ℝ} (hq0 : q ≠ 0) (hq1 : |q| ≤ 1)
    {ϕ : ℝ → Y} (hϕ_odd : ∀ x : ℝ, ϕ (-x) = -ϕ x)
    {α : ℝ → ℝ → ℝ → ℝ} (hα_nonneg : ∀ x y z, 0 ≤ α x y z)
    {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    (h_approx : ∀ x y z : ℝ,
      ρ₀ (ϕ x + ϕ y + ϕ z - q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q))) ≤ α x y z)
    (h_scale : ∀ x : ℝ,
      α ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x)
          (-(2 : ℝ) ^ ((2 : ℝ) / (s : ℝ)) * x) ≤
        2 * L * α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x))
    (h_lim : ∀ x y z : ℝ,
      Filter.Tendsto (fun n : ℕ ↦
        α ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * y)
          ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * z) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0)) :
    ∃! ϕhat : ℝ → Y, IsRadicalMapping s q ϕhat ∧
      ∀ x : ℝ, ρ₀ (ϕ x - ϕhat x) ≤
        (1 / (2 * (1 - L))) * α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x) := by
  have h_unit : ∀ {c : ℝ}, ‖c‖ = 1 → ∀ u, ρ₀ (c • u) = ρ₀ u := by
    intro c hc u; rw [Real.norm_eq_abs, abs_eq zero_le_one] at hc
    rcases hc with rfl | rfl <;> simp [h_neg u]
  have h_add : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ u v,
      ρ₀ (a • u + b • v) ≤ ρ₀ u + ρ₀ v := by
    intro a b ha hb hab u v
    have ha1 : a ≤ 1 := by linarith
    have hb1 : b ≤ 1 := by linarith
    calc
      ρ₀ (a • u + b • v) ≤ a * ρ₀ u + b * ρ₀ v := h_conv ha hb hab u v
      _ ≤ 1 * ρ₀ u + 1 * ρ₀ v := by
        gcongr
        · exact h_nonneg u
        · exact h_nonneg v
      _ = ρ₀ u + ρ₀ v := by ring
  let ρ := FunctionModular.ofRealFun ρ₀ h_nonneg h_zero h_unit h_add
  have h_isConv : ρ.IsConvex := FunctionModular.isConvex_ofRealFun ρ₀ h_nonneg h_zero h_unit h_add
    fun ha hb hab u v ↦ h_conv ha hb hab u v
  have h_compl_mod : ρ.IsCompleteSpace := by
    intro u _ hc
    have hc_real : Filter.Tendsto (fun p : ℕ × ℕ ↦ ρ₀ (u p.1 - u p.2)) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, ρ, FunctionModular.ofRealFun_apply,
        ENNReal.toReal_ofReal (h_nonneg _), ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hc
    obtain ⟨x, hx⟩ := h_compl u hc_real
    refine ⟨x, ρ.mem_space_of_ne_top ENNReal.ofReal_ne_top, ?_⟩
    simpa only [FunctionModular.tendsto_iff, Function.comp_def, ρ, FunctionModular.ofRealFun_apply,
      ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hx
  have h_fatou_mod : ρ.HasFatouProperty :=
    hasFatouProperty_ofRealFun_aux ρ₀ h_nonneg h_zero h_unit h_add h_fatou
  have h_Δ2_mod : ρ.HasDelta2 τ := ρ.hasDelta2_iff.2 ⟨hτ_pos, fun u _ ↦ by
    simp only [ρ, FunctionModular.ofRealFun_apply]
    exact (ENNReal.ofReal_le_ofReal (hΔ2 u)).trans_eq (ENNReal.ofReal_mul hτ_pos.le)⟩
  let e : ρ.space ≃ₗ[ℝ] Y :=
    LinearEquiv.ofTop ρ.space (ρ.space_eq_top_of_ne_top fun _ ↦ ENNReal.ofReal_ne_top)
  let ϕ' : ℝ → ρ.space := fun x ↦ e.symm (ϕ x)
  have hϕ'_odd : ∀ x : ℝ, ϕ' (-x) = -ϕ' x := fun x ↦ by dsimp only [ϕ']; rw [hϕ_odd x, map_neg]
  have h_approx' : ∀ x y z : ℝ,
      ρ ((ϕ' x + ϕ' y + ϕ' z -
          q • ϕ' (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) ≤
        ENNReal.ofReal (α x y z) := fun x y z ↦ by
    have hcoe : ((ϕ' x + ϕ' y + ϕ' z -
        q • ϕ' (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) : ρ.space) : Y) =
        ϕ x + ϕ y + ϕ z - q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) := by
      change e (ϕ' x + ϕ' y + ϕ' z - q • ϕ' (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q))) = _
      simp [ϕ']
    rw [hcoe]; exact ENNReal.ofReal_le_ofReal (h_approx x y z)
  obtain ⟨A, ⟨hA_rad, hA_bd⟩, hA_uniq⟩ :=
    existsUnique_radicalMapping_fixedPoint ρ h_compl_mod h_fatou_mod h_Δ2_mod hs hq0 hq1 hϕ'_odd
      hα_nonneg hL0 hL1 h_approx' h_scale h_lim
  have hC_nonneg : 0 ≤ 1 / (2 * (1 - L)) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two (sub_nonneg.mpr hL1.le))
  have h_bd_iff : ∀ (B : ℝ → Y) (x : ℝ),
      ρ ((ϕ' x - e.symm (B x) : ρ.space) : Y) ≤
        ENNReal.ofReal ((1 / (2 * (1 - L))) * α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x)) ↔
      ρ₀ (ϕ x - B x) ≤ (1 / (2 * (1 - L))) * α x x (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x) := fun B x ↦ by
    have hcoe : ((ϕ' x - e.symm (B x) : ρ.space) : Y) = ϕ x - B x := by
      change e (ϕ' x - e.symm (B x)) = _; simp [ϕ']
    rw [hcoe]
    exact FunctionModular.ofRealFun_le_ofReal_iff ρ₀ h_nonneg h_zero h_unit h_add
      (mul_nonneg hC_nonneg (hα_nonneg _ _ _))
  refine ⟨e ∘ A, ⟨(isRadicalMapping_comp_linearEquiv_iff e).mpr hA_rad, fun x ↦ ?_⟩, ?_⟩
  · exact (h_bd_iff (e ∘ A) x).mp (by simpa [Function.comp_apply] using hA_bd x)
  · rintro B ⟨hB_rad, hB_bd⟩
    have hB'_eq : e.symm ∘ B = A := hA_uniq (e.symm ∘ B)
      ⟨(isRadicalMapping_comp_linearEquiv_iff e.symm).mpr hB_rad,
        fun x ↦ (h_bd_iff B x).mpr (hB_bd x)⟩
    ext x; simpa [Function.comp_apply] using congrArg e (congr_fun hB'_eq x)

end FixedPointStability

/-! ### Sharpness of the Oddness Hypothesis in Fixed-Point Stability -/

section NonOddCounterexample

/-- Modular-space formulation of `not_exists_radicalMapping_without_odd_contraction` on
`FunctionModular.normModular ℝ ℝ` with $s = 3$, $q = 1$, and $L = 2^{-5/6}$. -/
theorem not_exists_radicalMapping_fixedPoint_without_odd_modular :
    ¬ ∃ ϕhat : ℝ → (FunctionModular.normModular ℝ ℝ).space,
      IsRadicalMapping 3 1 ϕhat ∧
        ∀ x : ℝ,
          FunctionModular.normModular ℝ ℝ
            ((nonOddCounterexamplePhiSpace x - ϕhat x :
                (FunctionModular.normModular ℝ ℝ).space) : ℝ) ≤
            ENNReal.ofReal ((1 / (2 * (1 - (2 : ℝ) ^ (-(5 : ℝ) / 6)))) *
              nonOddCounterexampleAlpha x x (-(2 : ℝ) ^ ((3 : ℝ)⁻¹) * x)) := by
  rintro ⟨ϕhat, h_rad, h_bd⟩
  let e : (FunctionModular.normModular ℝ ℝ).space ≃ₗ[ℝ] ℝ :=
    LinearEquiv.ofTop _ (FunctionModular.space_normModular ℝ ℝ)
  refine not_exists_radicalMapping_without_odd_contraction
    ⟨e ∘ ϕhat, (isRadicalMapping_comp_linearEquiv_iff e).mpr h_rad, fun x ↦ ?_⟩
  have hL1 : (2 : ℝ) ^ (-(5 : ℝ) / 6) < 1 := nonOddCounterexample_contraction_mem_Ioo.2
  have hC : 0 ≤ 1 / (2 * (1 - (2 : ℝ) ^ (-(5 : ℝ) / 6))) :=
    div_nonneg zero_le_one (mul_nonneg zero_le_two (sub_nonneg.mpr hL1.le))
  have hnonneg : 0 ≤ (1 / (2 * (1 - (2 : ℝ) ^ (-(5 : ℝ) / 6)))) *
      nonOddCounterexampleAlpha x x (-(2 : ℝ) ^ ((3 : ℝ)⁻¹) * x) :=
    mul_nonneg hC (nonOddCounterexampleAlpha_nonneg _ _ _)
  have h := h_bd x
  rw [FunctionModular.normModular_apply, ENNReal.ofReal_le_ofReal_iff hnonneg] at h
  have hinv : (3 : ℝ)⁻¹ = (1 : ℝ) / 3 := (one_div (3 : ℝ)).symm
  rw [hinv] at h
  simpa [e, Real.norm_eq_abs] using h

/-- Complete sharpness witness for fixed-point radical stability without oddness: on
`FunctionModular.normModular ℝ ℝ` with $\tau = 2$, $s = 3$, $q = 1$, $\phi =
\mathrm{nonOddCounterexamplePhiSpace}$, $\alpha = \mathrm{nonOddCounterexampleAlpha}$, and
$L = 2^{-5/6}$, every hypothesis of `existsUnique_radicalMapping_fixedPoint` except oddness of
$\phi$ holds, yet no $(3, 1)$-radical mapping satisfies the contraction stability estimate. -/
theorem theorem42_counterexample_without_odd :
    let ρ := FunctionModular.normModular ℝ ℝ
    let ϕ := nonOddCounterexamplePhiSpace
    let α := nonOddCounterexampleAlpha
    let L : ℝ := (2 : ℝ) ^ (-(5 : ℝ) / 6)
    ρ.IsConvex ∧
    ρ.IsCompleteSpace ∧
    ρ.HasFatouProperty ∧
    ρ.HasDelta2 2 ∧
    Odd (3 : ℕ) ∧
    (1 : ℝ) ≠ 0 ∧
    |(1 : ℝ)| ≤ 1 ∧
    (∀ x y z : ℝ, 0 ≤ α x y z) ∧
    0 < L ∧
    L < 1 ∧
    (∀ x y z : ℝ,
      ρ ((ϕ x + ϕ y + ϕ z -
          (1 : ℝ) • ϕ (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / 1)) : ρ.space) : ℝ) ≤
        ENNReal.ofReal (α x y z)) ∧
    (∀ x : ℝ,
      α ((2 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) * x) ((2 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) * x)
          (-(2 : ℝ) ^ ((2 : ℝ) / ((3 : ℕ) : ℝ)) * x) ≤
        2 * L * α x x (-(2 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) * x)) ∧
    (∀ x y z : ℝ,
      Filter.Tendsto (fun n : ℕ ↦
        α ((2 : ℝ) ^ ((n : ℝ) / ((3 : ℕ) : ℝ)) * x) ((2 : ℝ) ^ ((n : ℝ) / ((3 : ℕ) : ℝ)) * y)
          ((2 : ℝ) ^ ((n : ℝ) / ((3 : ℕ) : ℝ)) * z) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0)) ∧
    (¬ ∀ x : ℝ, ϕ (-x) = -ϕ x) ∧
    (¬ ∃ ϕhat : ℝ → ρ.space,
      IsRadicalMapping 3 1 ϕhat ∧
        ∀ x : ℝ, ρ ((ϕ x - ϕhat x : ρ.space) : ℝ) ≤
          ENNReal.ofReal ((1 / (2 * (1 - L))) * α x x (-(2 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) * x))) := by
  refine ⟨inferInstance,
    FunctionModular.isCompleteSpace_normModular ℝ ℝ,
    (FunctionModular.hasGlobalFatou_normModular ℝ ℝ).hasFatouProperty,
    FunctionModular.hasDelta2_normModular ℝ ℝ,
    ⟨1, rfl⟩,
    one_ne_zero,
    by norm_num,
    nonOddCounterexampleAlpha_nonneg,
    nonOddCounterexample_contraction_mem_Ioo.1,
    nonOddCounterexample_contraction_mem_Ioo.2,
    nonOddCounterexamplePhiSpace_approx_normModular,
    fun x ↦ ?_,
    fun x y z ↦ by simpa using nonOddCounterexampleAlpha_lim x y z,
    fun h_odd ↦ nonOddCounterexamplePhi_not_odd fun x ↦ congrArg Subtype.val (h_odd x),
    not_exists_radicalMapping_fixedPoint_without_odd_modular⟩
  have hinv : ((3 : ℕ) : ℝ)⁻¹ = (1 : ℝ) / 3 := by norm_num
  have hz : -(2 : ℝ) ^ ((2 : ℝ) / ((3 : ℕ) : ℝ)) * x =
      (2 : ℝ) ^ ((1 : ℝ) / 3) * (-(2 : ℝ) ^ ((1 : ℝ) / 3) * x) := by
    rw [show (2 : ℝ) / ((3 : ℕ) : ℝ) = (1 : ℝ) / 3 + (1 : ℝ) / 3 by norm_num,
      Real.rpow_add zero_lt_two]
    ring
  rw [hinv, hz]
  exact (nonOddCounterexampleAlpha_dyadic_contraction x x (-(2 : ℝ) ^ ((1 : ℝ) / 3) * x)).le

end NonOddCounterexample

end RadicalFunctionalEquation
