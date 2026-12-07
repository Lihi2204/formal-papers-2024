module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda E. Diegel, Cheng Wang, Steven M.
   Wise, "Convergence Analysis of a Preconditioned Steepest Descent Solver for the Cahn-Hilliard
   Equation with Logarithmic Potential", arXiv:2401.16316 (v2),
   https://arxiv.org/abs/2401.16316v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16316.ConvexSplitting
public import Papers.arxiv_2401_16316.TorusSpaces
public import Papers.arxiv_2401_16316.TorusSobolev
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Continuous Cahn--Hilliard Equation, Energy Dissipation, and Regularity Class

Continuous Flory--Huggins free energy (1.1), chemical potential (1.3), Cahn--Hilliard PDE (1.2)
with general and constant mobility, energy dissipation law (1.4), regularity class $\mathcal{R}$
(2.7), and strict separation property (2.11).

## Main declarations

- `Papers.arxiv_2401_16316.continuousFreeEnergy`: continuous Flory--Huggins free energy (1.1).
- `Papers.arxiv_2401_16316.continuousChemPotentialCk` and
  `Papers.arxiv_2401_16316.continuousChemPotential`: continuous chemical potential (1.3).
- `Papers.arxiv_2401_16316.divMobGrad`: divergence-mobility operator
  $\nabla \cdot (\mathcal{M}(\phi)\nabla \mu)$.
- `Papers.arxiv_2401_16316.continuousFreeEnergy_hasDerivAt`,
  `Papers.arxiv_2401_16316.continuousFreeEnergy_dissipation`, and
  `Papers.arxiv_2401_16316.continuousFreeEnergy_dissipation_const`: energy dissipation law (1.4).
- `Papers.arxiv_2401_16316.InRegularityClass`: regularity class $\mathcal{R}$ (2.7).
- `Papers.arxiv_2401_16316.SatisfiesCHPDE`: Cahn--Hilliard PDE predicate (1.2)--(1.3).
- `Papers.arxiv_2401_16316.HasStrictSeparation` and
  `Papers.arxiv_2401_16316.exists_strictSeparation_of_abs_lt_one`: separation (2.11).

## Source correspondence

- `psd_final.tex` (arXiv:2401.16316v2), Sections 1, 2.2, 2.3:
  `\label{CH energy}`,
  `\label{assumption:separation}`.

## Formalization notes

None in the definitions and theorems formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16316

open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ContDiff Topology

/-! ### 1. Continuous Free Energy (1.1), Chemical Potential (1.3), and Mobility Flux -/

/-- Compatibility of `TorusCk.partialDerivL` with `TorusCk.toLowerL`. -/
theorem partialDerivL_toLowerL (i : Fin 2) {k₁ k₂ : ℕ} (h : k₁ + 1 ≤ k₂ + 1)
    (u : TorusCk (k₂ + 1)) (z : UnitAddTorus (Fin 2)) :
    TorusCk.partialDerivL i (TorusCk.toLowerL h u) z = TorusCk.partialDerivL i u z := by
  have hd1 := TorusCk.hasDerivAt_partialDerivL i (TorusCk.toLowerL h u) z
  have hd2 := TorusCk.hasDerivAt_partialDerivL i u z
  have heq : (fun t : ℝ ↦ TorusCk.toLowerL h u
        (z + fun j ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle))) =
      fun t : ℝ ↦ u (z + fun j ↦ ((t * (if j = i then (1 : ℝ) else 0) : ℝ) : UnitAddCircle)) := by
    funext t
    rw [TorusCk.toLowerL_apply]
  rw [heq] at hd1
  exact hd1.unique hd2

/-- Compatibility of `TorusCk.laplacianL` with `TorusCk.toLowerL`. -/
theorem laplacianL_toLowerL {k₁ k₂ : ℕ} (h : k₁ + 2 ≤ k₂ + 2) (u : TorusCk (k₂ + 2))
    (z : UnitAddTorus (Fin 2)) :
    TorusCk.laplacianL (TorusCk.toLowerL h u) z = TorusCk.laplacianL u z := by
  have hpd : ∀ i : Fin 2,
      TorusCk.partialDerivL i (TorusCk.toLowerL h u) =
        TorusCk.toLowerL (by omega : k₁ + 1 ≤ k₂ + 1) (TorusCk.partialDerivL i u) := fun i ↦ by
    apply TorusCk.ext
    intro w
    rw [TorusCk.toLowerL_apply]
    exact partialDerivL_toLowerL i h u w
  rw [TorusCk.laplacianL_apply, TorusCk.laplacianL_apply, hpd 0, hpd 1,
    partialDerivL_toLowerL 0 (by omega), partialDerivL_toLowerL 1 (by omega)]

/-- Continuous Flory--Huggins free energy $E(\phi)$ (Equation (1.1)):
$\int_\Omega ((1+\phi)\ln(1+\phi) + (1-\phi)\ln(1-\phi) - \frac{\theta_0}{2}\phi^2 +
\frac{\varepsilon^2}{2}|\nabla\phi|^2)\,d\mathbf{x}$. -/
def continuousFreeEnergy (θ₀ ε : ℝ) (φ : TorusCk 1) : ℝ :=
  ∫ z : UnitAddTorus (Fin 2),
    floryHugginsPotential (φ z) - (θ₀ / 2) * φ z ^ 2 +
      (ε ^ 2 / 2) * TorusCk.gradNormAt φ z ^ 2

theorem continuousFreeEnergy_def (θ₀ ε : ℝ) (φ : TorusCk 1) :
    continuousFreeEnergy θ₀ ε φ =
      ∫ z : UnitAddTorus (Fin 2),
        floryHugginsPotential (φ z) - (θ₀ / 2) * φ z ^ 2 +
          (ε ^ 2 / 2) * TorusCk.gradNormAt φ z ^ 2 := by
  unfold continuousFreeEnergy; rfl

/-- Continuous chemical potential $\mu = \delta_\phi E$ at $C^k_{\mathrm{per}}$ regularity
for $\phi \in C^{k+2}_{\mathrm{per}}$ (Equation (1.3)). -/
def continuousChemPotentialCk {k : ℕ} (θ₀ ε : ℝ) (φ : TorusCk (k + 2))
    (hφ : ∀ z, -1 < φ z ∧ φ z < 1) : TorusCk k :=
  floryHugginsDerivTorusCk (TorusCk.toLowerL (by omega : k ≤ k + 2) φ)
      (fun z ↦ by simpa only [TorusCk.toLowerL_apply] using hφ z) -
    θ₀ • TorusCk.toLowerL (by omega : k ≤ k + 2) φ - ε ^ 2 • TorusCk.laplacianL φ

@[simp]
theorem continuousChemPotentialCk_apply {k : ℕ} (θ₀ ε : ℝ) (φ : TorusCk (k + 2))
    (hφ : ∀ z, -1 < φ z ∧ φ z < 1) (z : UnitAddTorus (Fin 2)) :
    continuousChemPotentialCk θ₀ ε φ hφ z =
      floryHugginsDeriv (φ z) - θ₀ * φ z - ε ^ 2 * TorusCk.laplacianL φ z := by
  unfold continuousChemPotentialCk
  simp [TorusCk.coe_sub, TorusCk.coe_smul, floryHugginsDerivTorusCk_apply, TorusCk.toLowerL_apply]

/-- Continuous chemical potential $\mu \in C_{\mathrm{per}}(\Omega)$ for
$\phi \in C^2_{\mathrm{per}}(\Omega)$ (Equation (1.3)). -/
abbrev continuousChemPotential (θ₀ ε : ℝ) (φ : TorusCk 2)
    (hφ : ∀ z, -1 < φ z ∧ φ z < 1) : TorusCk 0 :=
  continuousChemPotentialCk (k := 0) θ₀ ε φ hφ

/-- Pointwise multiplication in `TorusCk k`. -/
def torusCkMul {k : ℕ} (u v : TorusCk k) : TorusCk k :=
  TorusCk.ofTorusContDiff (fun z ↦ u z * v z) (by
    have hcomp : torusLift (fun z ↦ u z * v z) = torusLift u * torusLift v := by
      funext x
      rw [torusLift_apply, Pi.mul_apply, torusLift_apply, torusLift_apply]
    rw [hcomp]
    exact u.contDiff.mul v.contDiff)

@[simp]
theorem torusCkMul_apply {k : ℕ} (u v : TorusCk k) (z : UnitAddTorus (Fin 2)) :
    torusCkMul u v z = u z * v z := by
  unfold torusCkMul
  rw [TorusCk.coe_ofTorusContDiff]

/-- Composition with a smooth scalar function in `TorusCk k`. -/
def compContDiffTorusCk {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ k f) (u : TorusCk k) :
    TorusCk k :=
  TorusCk.ofTorusContDiff (fun z ↦ f (u z)) (by
    have hcomp : torusLift (fun z ↦ f (u z)) = f ∘ torusLift u := by
      funext x
      rw [torusLift_apply, Function.comp_apply, torusLift_apply]
    rw [hcomp]
    exact hf.comp u.contDiff)

@[simp]
theorem compContDiffTorusCk_apply {k : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ k f) (u : TorusCk k)
    (z : UnitAddTorus (Fin 2)) :
    compContDiffTorusCk hf u z = f (u z) := by
  unfold compContDiffTorusCk
  rw [TorusCk.coe_ofTorusContDiff]

/-- Divergence mobility operator $\nabla \cdot (\mathcal{M}(\phi)\nabla \mu)$ in `TorusCk k`
for $\mathcal{M} \in C^{k+1}(\mathbb{R})$, $\phi \in C^{k+1}_{\mathrm{per}}$, and
$\mu \in C^{k+2}_{\mathrm{per}}$. -/
def divMobGrad (M : ℝ → ℝ) {k : ℕ} (hM : ContDiff ℝ ((k + 1 : ℕ)) M)
    (φ : TorusCk (k + 1)) (μ : TorusCk (k + 2)) : TorusCk k :=
  TorusCk.partialDerivL 0 (torusCkMul (compContDiffTorusCk hM φ) (TorusCk.partialDerivL 0 μ)) +
    TorusCk.partialDerivL 1 (torusCkMul (compContDiffTorusCk hM φ) (TorusCk.partialDerivL 1 μ))

theorem divMobGrad_one {k : ℕ} (φ : TorusCk (k + 1)) (μ : TorusCk (k + 2)) :
    divMobGrad (fun _ ↦ 1) contDiff_const φ μ = TorusCk.laplacianL μ := by
  apply TorusCk.ext
  intro z
  unfold divMobGrad
  have h0 : torusCkMul (compContDiffTorusCk (contDiff_const (c := (1 : ℝ))) φ)
      (TorusCk.partialDerivL 0 μ) = TorusCk.partialDerivL 0 μ := by
    apply TorusCk.ext; intro w; simp
  have h1 : torusCkMul (compContDiffTorusCk (contDiff_const (c := (1 : ℝ))) φ)
      (TorusCk.partialDerivL 1 μ) = TorusCk.partialDerivL 1 μ := by
    apply TorusCk.ext; intro w; simp
  rw [TorusCk.coe_add, h0, h1, TorusCk.laplacianL_apply]

/-- Periodic integration by parts for $\nabla \cdot (\mathcal{M}(\phi)\nabla \mu)$:
$\int_\Omega \mu\,\nabla \cdot (\mathcal{M}(\phi)\nabla \mu) =
-\int_\Omega \mathcal{M}(\phi)|\nabla\mu|^2$. -/
theorem integral_mul_divMobGrad (M : ℝ → ℝ) {k : ℕ} (hM : ContDiff ℝ ((k + 1 : ℕ)) M)
    (φ : TorusCk (k + 1)) (μ : TorusCk (k + 2)) :
    ∫ z : UnitAddTorus (Fin 2), μ z * divMobGrad M hM φ μ z =
      -∫ z : UnitAddTorus (Fin 2), M (φ z) * TorusCk.gradNormAt μ z ^ 2 := by
  let fx := torusCkMul (compContDiffTorusCk hM φ) (TorusCk.partialDerivL 0 μ)
  let fy := torusCkMul (compContDiffTorusCk hM φ) (TorusCk.partialDerivL 1 μ)
  have hsplit : (fun z : UnitAddTorus (Fin 2) ↦ μ z * divMobGrad M hM φ μ z) =
      fun z ↦ μ z * TorusCk.partialDerivL 0 fx z + μ z * TorusCk.partialDerivL 1 fy z := by
    ext z
    unfold divMobGrad
    simp [fx, fy, TorusCk.coe_add, mul_add]
  have hi0 : Integrable (fun z : UnitAddTorus (Fin 2) ↦ μ z * TorusCk.partialDerivL 0 fx z)
      volume :=
    (μ.continuous.mul (TorusCk.partialDerivL 0 fx).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hi1 : Integrable (fun z : UnitAddTorus (Fin 2) ↦ μ z * TorusCk.partialDerivL 1 fy z)
      volume :=
    (μ.continuous.mul (TorusCk.partialDerivL 1 fy).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [hsplit, integral_add hi0 hi1,
    TorusCk.integral_mul_partialDerivL 0 μ fx,
    TorusCk.integral_mul_partialDerivL 1 μ fy]
  have hj0 : Integrable (fun z : UnitAddTorus (Fin 2) ↦ TorusCk.partialDerivL 0 μ z * fx z)
      volume :=
    ((TorusCk.partialDerivL 0 μ).continuous.mul fx.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hj1 : Integrable (fun z : UnitAddTorus (Fin 2) ↦ TorusCk.partialDerivL 1 μ z * fy z)
      volume :=
    ((TorusCk.partialDerivL 1 μ).continuous.mul fy.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hsum_eq : (fun z : UnitAddTorus (Fin 2) ↦
      TorusCk.partialDerivL 0 μ z * fx z + TorusCk.partialDerivL 1 μ z * fy z) =
      fun z ↦ M (φ z) * TorusCk.gradNormAt μ z ^ 2 := by
    ext z
    rw [TorusCk.gradNormAt_sq]
    simp only [fx, fy, torusCkMul_apply]
    rw [compContDiffTorusCk_apply]
    ring
  rw [← neg_add, ← integral_add hj0 hj1, hsum_eq]

/-! ### 2. Continuous Energy Dissipation Law (1.4) -/

private lemma hasDerivAt_floryHugginsPotential {s : ℝ} (hs1 : -1 < s) (hs2 : s < 1) :
    HasDerivAt floryHugginsPotential (floryHugginsDeriv s) s := by
  have hfun : floryHugginsPotential =
      fun x ↦ (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) :=
    funext floryHugginsPotential_def
  rw [hfun, floryHugginsDeriv_def]
  have hp : 0 < 1 + s := by linarith
  have hm : 0 < 1 - s := by linarith
  have d1 : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x))
      (1 * Real.log (1 + s) + (1 + s) * (1 + s)⁻¹) s := by
    have ha : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by
      simpa using (hasDerivAt_id s).const_add 1
    convert ha.mul (ha.log hp.ne') using 1
    rw [one_div]
  have d2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - s) + (1 - s) * (-(1 - s)⁻¹)) s := by
    have hb : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have hlog := hb.log hm.ne'
    convert hb.mul hlog using 1
    ring
  have dsum := d1.add d2
  convert dsum using 1
  field_simp [hp.ne', hm.ne']
  ring

private lemma hasDerivAt_floryHugginsDeriv {s : ℝ} (hs1 : -1 < s) (hs2 : s < 1) :
    HasDerivAt floryHugginsDeriv (floryHugginsSecondDeriv s) s := by
  have hfun : floryHugginsDeriv = fun x ↦ Real.log (1 + x) - Real.log (1 - x) :=
    funext floryHugginsDeriv_def
  rw [hfun, floryHugginsSecondDeriv_def]
  have hp : 0 < 1 + s := by linarith
  have hm : 0 < 1 - s := by linarith
  have ha : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by simpa using (hasDerivAt_id s).const_add 1
  have hb : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have h1 := ha.log hp.ne'
  have h2 := hb.log hm.ne'
  convert h1.sub h2 using 1
  field_simp [hp.ne', hm.ne']
  ring

private lemma floryHuggins_taylor_bound {θ₀ δ : ℝ} (hδ : 0 < δ) {a b : ℝ}
    (ha : δ ≤ 1 + a ∧ δ ≤ 1 - a) (hb : δ ≤ 1 + b ∧ δ ≤ 1 - b) :
    |(floryHugginsPotential b - (θ₀ / 2) * b ^ 2) -
        (floryHugginsPotential a - (θ₀ / 2) * a ^ 2) -
        (floryHugginsDeriv a - θ₀ * a) * (b - a)| ≤
      (2 * δ⁻¹ + |θ₀|) * (b - a) ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ floryHugginsPotential x - (θ₀ / 2) * x ^ 2
  let F' : ℝ → ℝ := fun x ↦ floryHugginsDeriv x - θ₀ * x
  let M₂ : ℝ := 2 * δ⁻¹ + |θ₀|
  have hF : ∀ x ∈ Icc (-1 + δ) (1 - δ), HasDerivAt F (F' x) x := fun x hx ↦ by
    have hd1 := hasDerivAt_floryHugginsPotential (s := x)
      (by linarith [hx.1]) (by linarith [hx.2])
    have hd2 := ((hasDerivAt_pow 2 x).const_mul (θ₀ / 2))
    have hd := hd1.sub hd2
    convert hd using 1
    simp [F']
    ring
  have hF' : ∀ x ∈ Icc (-1 + δ) (1 - δ),
      HasDerivAt F' (floryHugginsSecondDeriv x - θ₀) x := fun x hx ↦ by
    have hd1 := hasDerivAt_floryHugginsDeriv (s := x) (by linarith [hx.1]) (by linarith [hx.2])
    have hd2 := (hasDerivAt_id x).const_mul θ₀
    have hd := hd1.sub hd2
    convert hd using 1
    · funext y; simp [F']
    · ring
  have hF''_bd : ∀ x ∈ Icc (-1 + δ) (1 - δ), |floryHugginsSecondDeriv x - θ₀| ≤ M₂ :=
    fun x hx ↦ by
      have hsec := floryHugginsSecondDeriv_le_eight_inv (s := x) (ε₀ := 4 * δ) (by positivity)
        (by linarith [hx.1]) (by linarith [hx.2])
      have hpos : 0 < floryHugginsSecondDeriv x :=
        floryHugginsSecondDeriv_pos (by linarith [hx.1]) (by linarith [hx.2])
      have hsec' : floryHugginsSecondDeriv x ≤ 2 * δ⁻¹ := by
        calc floryHugginsSecondDeriv x ≤ 8 * (4 * δ)⁻¹ := hsec
          _ = 2 * δ⁻¹ := by ring
      have hle : |floryHugginsSecondDeriv x - θ₀| ≤ floryHugginsSecondDeriv x + |θ₀| := by
        simpa [abs_of_pos hpos] using abs_sub (floryHugginsSecondDeriv x) θ₀
      linarith
  have ha_mem : a ∈ Icc (-1 + δ) (1 - δ) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hb_mem : b ∈ Icc (-1 + δ) (1 - δ) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hslope_diff : ∀ c ∈ Icc (-1 + δ) (1 - δ),
      |F' c - F' a| ≤ M₂ * |c - a| := fun c hc ↦ by
    rcases lt_trichotomy a c with hac | rfl | hca
    · have hcont : ContinuousOn F' (Icc a c) := fun x hx ↦
        (hF' x ⟨le_trans ha_mem.1 hx.1, le_trans hx.2 hc.2⟩).continuousAt.continuousWithinAt
      obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_slope F'
        (fun x ↦ floryHugginsSecondDeriv x - θ₀)
        hac hcont fun x hx ↦ hF' x ⟨le_trans ha_mem.1 hx.1.le, le_trans hx.2.le hc.2⟩
      have hη_mem : η ∈ Icc (-1 + δ) (1 - δ) :=
        ⟨le_trans ha_mem.1 hη.1.le, le_trans hη.2.le hc.2⟩
      have hq : |F' c - F' a| = |floryHugginsSecondDeriv η - θ₀| * |c - a| := by
        have hpos : 0 < c - a := sub_pos.mpr hac
        rw [← div_mul_cancel₀ (F' c - F' a) hpos.ne', hη_eq, abs_mul, abs_of_pos hpos]
      rw [hq]
      exact mul_le_mul_of_nonneg_right (hF''_bd η hη_mem) (abs_nonneg _)
    · simp
    · have hcont : ContinuousOn F' (Icc c a) := fun x hx ↦
        (hF' x ⟨le_trans hc.1 hx.1, le_trans hx.2 ha_mem.2⟩).continuousAt.continuousWithinAt
      obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_slope F'
        (fun x ↦ floryHugginsSecondDeriv x - θ₀)
        hca hcont fun x hx ↦ hF' x ⟨le_trans hc.1 hx.1.le, le_trans hx.2.le ha_mem.2⟩
      have hη_mem : η ∈ Icc (-1 + δ) (1 - δ) :=
        ⟨le_trans hc.1 hη.1.le, le_trans hη.2.le ha_mem.2⟩
      have hq : |F' c - F' a| = |floryHugginsSecondDeriv η - θ₀| * |c - a| := by
        have hpos : 0 < a - c := sub_pos.mpr hca
        rw [abs_sub_comm (F' c) (F' a), abs_sub_comm c a,
          ← div_mul_cancel₀ (F' a - F' c) hpos.ne', hη_eq, abs_mul, abs_of_pos hpos]
      rw [hq]
      exact mul_le_mul_of_nonneg_right (hF''_bd η hη_mem) (abs_nonneg _)
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hcont : ContinuousOn F (Icc a b) := fun x hx ↦
      (hF x ⟨le_trans ha_mem.1 hx.1, le_trans hx.2 hb_mem.2⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope F F' hab hcont fun x hx ↦
      hF x ⟨le_trans ha_mem.1 hx.1.le, le_trans hx.2.le hb_mem.2⟩
    have hξ_mem : ξ ∈ Icc (-1 + δ) (1 - δ) :=
      ⟨le_trans ha_mem.1 hξ.1.le, le_trans hξ.2.le hb_mem.2⟩
    have heq : F b - F a - F' a * (b - a) = (F' ξ - F' a) * (b - a) := by
      have hpos : (b - a) ≠ 0 := (sub_pos.mpr hab).ne'
      have hfab : F b - F a = F' ξ * (b - a) := by
        rw [hξ_eq, div_mul_cancel₀ _ hpos]
      linarith
    rw [show (floryHugginsPotential b - (θ₀ / 2) * b ^ 2) -
        (floryHugginsPotential a - (θ₀ / 2) * a ^ 2) -
        (floryHugginsDeriv a - θ₀ * a) * (b - a) = F b - F a - F' a * (b - a) from rfl,
      heq, abs_mul]
    have hle1 := hslope_diff ξ hξ_mem
    have hle2 : |ξ - a| ≤ |b - a| := by
      rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hab)]
      exact sub_le_sub_right hξ.2.le a
    calc |F' ξ - F' a| * |b - a|
        ≤ (M₂ * |ξ - a|) * |b - a| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
      _ ≤ (M₂ * |b - a|) * |b - a| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle2 (by positivity)) (abs_nonneg _)
      _ = M₂ * (b - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  · simp
  · have hcont : ContinuousOn F (Icc b a) := fun x hx ↦
      (hF x ⟨le_trans hb_mem.1 hx.1, le_trans hx.2 ha_mem.2⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope F F' hba hcont fun x hx ↦
      hF x ⟨le_trans hb_mem.1 hx.1.le, le_trans hx.2.le ha_mem.2⟩
    have hξ_mem : ξ ∈ Icc (-1 + δ) (1 - δ) :=
      ⟨le_trans hb_mem.1 hξ.1.le, le_trans hξ.2.le ha_mem.2⟩
    have heq' : F b - F a - F' a * (b - a) = (F' ξ - F' a) * (b - a) := by
      have hpos : (a - b) ≠ 0 := (sub_pos.mpr hba).ne'
      have hneg : F a - F b = F' ξ * (a - b) := by
        rw [hξ_eq, div_mul_cancel₀ _ hpos]
      linarith
    rw [show (floryHugginsPotential b - (θ₀ / 2) * b ^ 2) -
        (floryHugginsPotential a - (θ₀ / 2) * a ^ 2) -
        (floryHugginsDeriv a - θ₀ * a) * (b - a) = F b - F a - F' a * (b - a) from rfl,
      heq', abs_mul]
    have hle1 := hslope_diff ξ hξ_mem
    have hle2 : |ξ - a| ≤ |b - a| := by
      rw [abs_sub_comm ξ a, abs_sub_comm b a,
        abs_of_pos (sub_pos.mpr hξ.2), abs_of_pos (sub_pos.mpr hba)]
      exact sub_le_sub_left hξ.1.le a
    calc |F' ξ - F' a| * |b - a|
        ≤ (M₂ * |ξ - a|) * |b - a| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
      _ ≤ (M₂ * |b - a|) * |b - a| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle2 (by positivity)) (abs_nonneg _)
      _ = M₂ * (b - a) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma torusCk_min_separation {k : ℕ} (u : TorusCk k) (hu : ∀ z, -1 < u z ∧ u z < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, 2 * δ ≤ 1 + u z ∧ 2 * δ ≤ 1 - u z := by
  let g : UnitAddTorus (Fin 2) → ℝ := fun z ↦ min (1 + u z) (1 - u z)
  have hg : Continuous g :=
    (continuous_const.add u.continuous).min (continuous_const.sub u.continuous)
  obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  have hpos : 0 < g z₀ := lt_min (by linarith [(hu z₀).1]) (by linarith [(hu z₀).2])
  refine ⟨g z₀ / 2, by positivity, fun z ↦ ?_⟩
  have hz : g z₀ ≤ g z := hz₀ (Set.mem_univ z)
  have h1 := hz.trans (min_le_left _ _)
  have h2 := hz.trans (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩

/-- Chain rule for the continuous free energy (Equation (1.1) against (1.3)):
if `Φ : ℝ → TorusCk 2` satisfies `-1 < Φ t z < 1` and `HasDerivAt Φ φ' t`, then
$\frac{d}{dt} E(\phi(t)) = \int_\Omega \mu(t)\,\partial_t\phi(t)\,d\mathbf{x}$. -/
theorem continuousFreeEnergy_hasDerivAt {θ₀ ε : ℝ} {Φ : ℝ → TorusCk 2} {φ' : TorusCk 2} {t : ℝ}
    (ht : ∀ z, -1 < Φ t z ∧ Φ t z < 1) (hd : HasDerivAt Φ φ' t) :
    HasDerivAt
      (fun r ↦ continuousFreeEnergy θ₀ ε (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ r)))
      (∫ z : UnitAddTorus (Fin 2),
        continuousChemPotential θ₀ ε (Φ t) ht z * φ' z) t := by
  obtain ⟨δ, hδ, hsep_t⟩ := torusCk_min_separation (Φ t) ht
  have hcont : ContinuousAt Φ t := hd.continuousAt
  have hball : ∀ᶠ s in 𝓝 t, ‖Φ s - Φ t‖ ≤ δ := by
    filter_upwards [hcont.tendsto (Metric.closedBall_mem_nhds (Φ t) hδ)] with s hs
    exact mem_closedBall_iff_norm.mp hs
  have hd_slope : Tendsto (fun s ↦ (s - t)⁻¹ • (Φ s - Φ t) - φ') (𝓝[≠] t) (𝓝 0) := by
    rw [tendsto_sub_nhds_zero_iff]
    exact (hasDerivAt_iff_tendsto_slope.mp hd).comp tendsto_id
  have hnorm_slope : Tendsto (fun s ↦ ‖(s - t)⁻¹ • (Φ s - Φ t) - φ'‖) (𝓝[≠] t) (𝓝 0) := by
    simpa only [norm_zero] using hd_slope.norm
  have hnorm_diff : Tendsto (fun s ↦ ‖Φ s - Φ t‖) (𝓝 t) (𝓝 0) := by
    have hsub : ContinuousAt (fun s ↦ Φ s - Φ t) t := hcont.sub continuousAt_const
    simpa only [ContinuousAt, sub_self, norm_zero] using hsub.norm
  have he_lim : Tendsto (fun s ↦ (floryHugginsDeriv (1 - 2 * δ) -
      floryHugginsDeriv (-1 + 2 * δ) + |θ₀| +
      2 * ε ^ 2 * (9 * ‖Φ t‖ + 9 * ‖φ'‖ + 1)) * ‖(s - t)⁻¹ • (Φ s - Φ t) - φ'‖ +
      ((2 * δ⁻¹ + |θ₀|) + 9 * ε ^ 2) *
        (‖Φ s - Φ t‖ * ‖(s - t)⁻¹ • (Φ s - Φ t)‖)) (𝓝[≠] t) (𝓝 0) := by
    have hterm1 : Tendsto (fun s ↦ (floryHugginsDeriv (1 - 2 * δ) -
        floryHugginsDeriv (-1 + 2 * δ) + |θ₀| +
        2 * ε ^ 2 * (9 * ‖Φ t‖ + 9 * ‖φ'‖ + 1)) *
        ‖(s - t)⁻¹ • (Φ s - Φ t) - φ'‖) (𝓝[≠] t) (𝓝 0) := by
      simpa only [mul_zero] using hnorm_slope.const_mul _
    have hslope_lim : Tendsto (fun s ↦ ‖(s - t)⁻¹ • (Φ s - Φ t)‖) (𝓝[≠] t) (𝓝 ‖φ'‖) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).norm
    have hterm2 : Tendsto (fun s ↦ ((2 * δ⁻¹ + |θ₀|) + 9 * ε ^ 2) *
        (‖Φ s - Φ t‖ * ‖(s - t)⁻¹ • (Φ s - Φ t)‖)) (𝓝[≠] t) (𝓝 0) := by
      have hprod := (hnorm_diff.mono_left nhdsWithin_le_nhds).mul hslope_lim
      rw [zero_mul] at hprod
      simpa only [mul_zero] using hprod.const_mul _
    simpa only [add_zero] using hterm1.add hterm2
  let derivVal : ℝ := ∫ z : UnitAddTorus (Fin 2),
    continuousChemPotential θ₀ ε (Φ t) ht z * φ' z
  have hderiv_rewrite : derivVal = ∫ z : UnitAddTorus (Fin 2),
      ((floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * φ' z +
        ε ^ 2 * (TorusCk.partialDerivL 0 (Φ t) z * TorusCk.partialDerivL 0 φ' z +
          TorusCk.partialDerivL 1 (Φ t) z * TorusCk.partialDerivL 1 φ' z)) := by
    have hiF : Integrable (fun z : UnitAddTorus (Fin 2) ↦
        (floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * φ' z) volume := by
      let fh := floryHugginsDerivTorusCk (TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ t))
        (fun z ↦ by simpa [TorusCk.toLowerL_apply] using ht z)
      have hfh_eq : ∀ z, floryHugginsDeriv (Φ t z) = fh z := fun z ↦ by
        simp [fh, floryHugginsDerivTorusCk_apply, TorusCk.toLowerL_apply]
      have hc : Continuous (fun z ↦ (floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * φ' z) := by
        simp_rw [hfh_eq]
        exact (fh.continuous.sub (continuous_const.mul (Φ t).continuous)).mul φ'.continuous
      exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hiL : Integrable (fun z : UnitAddTorus (Fin 2) ↦
        ε ^ 2 * (TorusCk.laplacianL (Φ t) z * φ' z)) volume :=
      (continuous_const.mul ((TorusCk.laplacianL (Φ t)).continuous.mul
        φ'.continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hiG : Integrable (fun z : UnitAddTorus (Fin 2) ↦
        ε ^ 2 * (TorusCk.partialDerivL 0 (Φ t) z * TorusCk.partialDerivL 0 φ' z +
          TorusCk.partialDerivL 1 (Φ t) z * TorusCk.partialDerivL 1 φ' z)) volume :=
      (continuous_const.mul
        (((TorusCk.partialDerivL 0 (Φ t)).continuous.mul
          (TorusCk.partialDerivL 0 φ').continuous).add
        ((TorusCk.partialDerivL 1 (Φ t)).continuous.mul
          (TorusCk.partialDerivL 1 φ').continuous))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    have hsplit : (fun z : UnitAddTorus (Fin 2) ↦
        continuousChemPotential θ₀ ε (Φ t) ht z * φ' z) =
        fun z ↦ (floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * φ' z -
          ε ^ 2 * (TorusCk.laplacianL (Φ t) z * φ' z) := by
      ext z
      rw [continuousChemPotentialCk_apply]
      ring
    have hibp := TorusCk.integral_mul_laplacianL_eq_neg_grad (Φ t) φ'
    calc derivVal
        = ∫ z, ((floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * φ' z -
            ε ^ 2 * (TorusCk.laplacianL (Φ t) z * φ' z)) := by
          dsimp only [derivVal]
          rw [hsplit]
      _ = (∫ z, (floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * φ' z) -
            ε ^ 2 * ∫ z, TorusCk.laplacianL (Φ t) z * φ' z := by
          rw [integral_sub hiF hiL, integral_const_mul]
      _ = (∫ z, (floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * φ' z) +
            ε ^ 2 * ∫ z, (TorusCk.partialDerivL 0 (Φ t) z * TorusCk.partialDerivL 0 φ' z +
              TorusCk.partialDerivL 1 (Φ t) z * TorusCk.partialDerivL 1 φ' z) := by
          rw [hibp]; ring
      _ = _ := by
          rw [← integral_const_mul, ← integral_add hiF hiG]
  rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
  simp_rw [slope_def_module]
  have hev : ∀ᶠ s in 𝓝[≠] t,
      ‖(s - t)⁻¹ • (continuousFreeEnergy θ₀ ε (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ s)) -
        continuousFreeEnergy θ₀ ε (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ t))) - derivVal‖ ≤
      (floryHugginsDeriv (1 - 2 * δ) - floryHugginsDeriv (-1 + 2 * δ) + |θ₀| +
        2 * ε ^ 2 * (9 * ‖Φ t‖ + 9 * ‖φ'‖ + 1)) * ‖(s - t)⁻¹ • (Φ s - Φ t) - φ'‖ +
      ((2 * δ⁻¹ + |θ₀|) + 9 * ε ^ 2) *
        (‖Φ s - Φ t‖ * ‖(s - t)⁻¹ • (Φ s - Φ t)‖) := by
    have hball' : ∀ᶠ s in 𝓝[≠] t, ‖Φ s - Φ t‖ ≤ δ := hball.filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hball'] with s _ hsδ
    have hsep_s : ∀ z, δ ≤ 1 + Φ s z ∧ δ ≤ 1 - Φ s z := fun z ↦ by
      have hdiff_z : |Φ s z - Φ t z| ≤ δ := by
        simpa [TorusCk.coe_sub] using ((Φ s - Φ t).norm_apply_le z).trans hsδ
      have ha := abs_le.mp hdiff_z
      exact ⟨by linarith [(hsep_t z).1, ha.1], by linarith [(hsep_t z).2, ha.2]⟩
    let gs : UnitAddTorus (Fin 2) → ℝ := fun z ↦
      floryHugginsPotential (Φ s z) - (θ₀ / 2) * Φ s z ^ 2 +
        (ε ^ 2 / 2) * TorusCk.gradNormAt (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ s)) z ^ 2
    let gt : UnitAddTorus (Fin 2) → ℝ := fun z ↦
      floryHugginsPotential (Φ t z) - (θ₀ / 2) * Φ t z ^ 2 +
        (ε ^ 2 / 2) * TorusCk.gradNormAt (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ t)) z ^ 2
    let g0 : UnitAddTorus (Fin 2) → ℝ := fun z ↦
      (floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * φ' z +
        ε ^ 2 * (TorusCk.partialDerivL 0 (Φ t) z * TorusCk.partialDerivL 0 φ' z +
          TorusCk.partialDerivL 1 (Φ t) z * TorusCk.partialDerivL 1 φ' z)
    have hgs_int : Integrable gs volume := by
      have h1 : Continuous fun z ↦ floryHugginsPotential (Φ s z) - (θ₀ / 2) * Φ s z ^ 2 :=
        (continuous_floryHugginsPotential.comp (Φ s).continuous).sub
          (continuous_const.mul ((Φ s).continuous.pow 2))
      have h2 : Continuous fun z ↦
          (ε ^ 2 / 2) * TorusCk.gradNormAt (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ s)) z ^ 2 := by
        simp_rw [TorusCk.gradNormAt_sq]
        exact continuous_const.mul
          (((TorusCk.partialDerivL 0 _).continuous.pow 2).add
            ((TorusCk.partialDerivL 1 _).continuous.pow 2))
      exact (h1.add h2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hgt_int : Integrable gt volume := by
      have h1 : Continuous fun z ↦ floryHugginsPotential (Φ t z) - (θ₀ / 2) * Φ t z ^ 2 :=
        (continuous_floryHugginsPotential.comp (Φ t).continuous).sub
          (continuous_const.mul ((Φ t).continuous.pow 2))
      have h2 : Continuous fun z ↦
          (ε ^ 2 / 2) * TorusCk.gradNormAt (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ t)) z ^ 2 := by
        simp_rw [TorusCk.gradNormAt_sq]
        exact continuous_const.mul
          (((TorusCk.partialDerivL 0 _).continuous.pow 2).add
            ((TorusCk.partialDerivL 1 _).continuous.pow 2))
      exact (h1.add h2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hg0_int : Integrable g0 volume := by
      let fh := floryHugginsDerivTorusCk (TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ t))
        (fun z ↦ by simpa [TorusCk.toLowerL_apply] using ht z)
      have hfh_eq : ∀ z, floryHugginsDeriv (Φ t z) = fh z := fun z ↦ by
        simp [fh, floryHugginsDerivTorusCk_apply, TorusCk.toLowerL_apply]
      have h1 : Continuous fun z ↦ (floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * φ' z := by
        simp_rw [hfh_eq]
        exact (fh.continuous.sub (continuous_const.mul (Φ t).continuous)).mul φ'.continuous
      have h2 : Continuous fun z ↦
          ε ^ 2 * (TorusCk.partialDerivL 0 (Φ t) z * TorusCk.partialDerivL 0 φ' z +
            TorusCk.partialDerivL 1 (Φ t) z * TorusCk.partialDerivL 1 φ' z) :=
        continuous_const.mul
          (((TorusCk.partialDerivL 0 (Φ t)).continuous.mul
            (TorusCk.partialDerivL 0 φ').continuous).add
          ((TorusCk.partialDerivL 1 (Φ t)).continuous.mul
            (TorusCk.partialDerivL 1 φ').continuous))
      exact (h1.add h2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hEs :
        continuousFreeEnergy θ₀ ε (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ s)) = ∫ z, gs z := by
      rw [continuousFreeEnergy_def]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp [gs, TorusCk.toLowerL_apply]
    have hEt :
        continuousFreeEnergy θ₀ ε (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ t)) = ∫ z, gt z := by
      rw [continuousFreeEnergy_def]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp [gt, TorusCk.toLowerL_apply]
    have hdiff_eq : (s - t)⁻¹ •
        (continuousFreeEnergy θ₀ ε (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ s)) -
          continuousFreeEnergy θ₀ ε (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ t))) - derivVal =
        ∫ z : UnitAddTorus (Fin 2), ((s - t)⁻¹ * (gs z - gt z) - g0 z) := by
      have hderiv_eq : derivVal = ∫ z, g0 z := hderiv_rewrite
      have hsub_int : Integrable (fun z ↦ (s - t)⁻¹ * (gs z - gt z)) volume :=
        (hgs_int.sub hgt_int).const_mul (s - t)⁻¹
      rw [hEs, hEt, hderiv_eq, smul_eq_mul, ← integral_sub hgs_int hgt_int,
        ← integral_const_mul]
      exact (integral_sub hsub_int hg0_int).symm
    let R_rhs : ℝ := (floryHugginsDeriv (1 - 2 * δ) - floryHugginsDeriv (-1 + 2 * δ) + |θ₀| +
        2 * ε ^ 2 * (9 * ‖Φ t‖ + 9 * ‖φ'‖ + 1)) * ‖(s - t)⁻¹ • (Φ s - Φ t) - φ'‖ +
      ((2 * δ⁻¹ + |θ₀|) + 9 * ε ^ 2) *
        (‖Φ s - Φ t‖ * ‖(s - t)⁻¹ • (Φ s - Φ t)‖)
    have hpt : ∀ z : UnitAddTorus (Fin 2),
        |(s - t)⁻¹ * (gs z - gt z) - g0 z| ≤ R_rhs := fun z ↦ by
      have hpd_s0 : TorusCk.partialDerivL 0 (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ s)) z =
          TorusCk.partialDerivL 0 (Φ s) z :=
        partialDerivL_toLowerL 0 (by omega) (Φ s) z
      have hpd_s1 : TorusCk.partialDerivL 1 (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ s)) z =
          TorusCk.partialDerivL 1 (Φ s) z :=
        partialDerivL_toLowerL 1 (by omega) (Φ s) z
      have hpd_t0 : TorusCk.partialDerivL 0 (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ t)) z =
          TorusCk.partialDerivL 0 (Φ t) z :=
        partialDerivL_toLowerL 0 (by omega) (Φ t) z
      have hpd_t1 : TorusCk.partialDerivL 1 (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ t)) z =
          TorusCk.partialDerivL 1 (Φ t) z :=
        partialDerivL_toLowerL 1 (by omega) (Φ t) z
      let remF := (floryHugginsPotential (Φ s z) - (θ₀ / 2) * Φ s z ^ 2) -
        (floryHugginsPotential (Φ t z) - (θ₀ / 2) * Φ t z ^ 2) -
        (floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * (Φ s z - Φ t z)
      let errSlope := (s - t)⁻¹ • (Φ s - Φ t) - φ'
      have herr_z : |errSlope z| ≤ ‖errSlope‖ := errSlope.norm_apply_le z
      have hF_bd : |(s - t)⁻¹ * ((floryHugginsPotential (Φ s z) - (θ₀ / 2) * Φ s z ^ 2) -
          (floryHugginsPotential (Φ t z) - (θ₀ / 2) * Φ t z ^ 2)) -
          (floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * φ' z| ≤
          (floryHugginsDeriv (1 - 2 * δ) - floryHugginsDeriv (-1 + 2 * δ) + |θ₀|) *
            ‖errSlope‖ + (2 * δ⁻¹ + |θ₀|) * (‖Φ s - Φ t‖ * ‖(s - t)⁻¹ • (Φ s - Φ t)‖) := by
        have hid : (s - t)⁻¹ * ((floryHugginsPotential (Φ s z) - (θ₀ / 2) * Φ s z ^ 2) -
            (floryHugginsPotential (Φ t z) - (θ₀ / 2) * Φ t z ^ 2)) -
            (floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * φ' z =
            (floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * errSlope z + (s - t)⁻¹ * remF := by
          simp only [errSlope, remF, TorusCk.coe_sub, TorusCk.coe_smul]
          ring
        have hF'z_bd : |floryHugginsDeriv (Φ t z) - θ₀ * Φ t z| ≤
            floryHugginsDeriv (1 - 2 * δ) - floryHugginsDeriv (-1 + 2 * δ) + |θ₀| := by
          have h1 := hsep_t z
          have hlo : floryHugginsDeriv (-1 + 2 * δ) ≤ floryHugginsDeriv (Φ t z) := by
            rw [floryHugginsDeriv_def, floryHugginsDeriv_def]
            have l1 := Real.log_le_log (by linarith)
              (by linarith [h1.1] : 1 + (-1 + 2 * δ) ≤ 1 + Φ t z)
            have l2 := Real.log_le_log (by linarith [h1.2])
              (by linarith [h1.2] : 1 - Φ t z ≤ 1 - (-1 + 2 * δ))
            linarith
          have hhi : floryHugginsDeriv (Φ t z) ≤ floryHugginsDeriv (1 - 2 * δ) := by
            rw [floryHugginsDeriv_def, floryHugginsDeriv_def]
            have l1 := Real.log_le_log (by linarith [h1.1])
              (by linarith [h1.1] : 1 + Φ t z ≤ 1 + (1 - 2 * δ))
            have l2 := Real.log_le_log (by linarith)
              (by linarith [h1.2] : 1 - (1 - 2 * δ) ≤ 1 - Φ t z)
            linarith
          have habs_fh : |floryHugginsDeriv (Φ t z)| ≤
              floryHugginsDeriv (1 - 2 * δ) - floryHugginsDeriv (-1 + 2 * δ) := by
            have hsym : floryHugginsDeriv (-1 + 2 * δ) = -floryHugginsDeriv (1 - 2 * δ) := by
              rw [floryHugginsDeriv_def, floryHugginsDeriv_def]
              ring_nf
            rw [hsym] at hlo
            rw [abs_le]
            constructor <;> linarith
          have hphi_bd : |Φ t z| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [(ht z).1, (ht z).2]
          calc |floryHugginsDeriv (Φ t z) - θ₀ * Φ t z|
              ≤ |floryHugginsDeriv (Φ t z)| + |θ₀ * Φ t z| := abs_sub _ _
            _ ≤ (floryHugginsDeriv (1 - 2 * δ) - floryHugginsDeriv (-1 + 2 * δ)) + |θ₀| * 1 := by
                rw [abs_mul]
                gcongr
            _ = _ := by ring
        have hrem_bd : |(s - t)⁻¹ * remF| ≤
            (2 * δ⁻¹ + |θ₀|) * (‖Φ s - Φ t‖ * ‖(s - t)⁻¹ • (Φ s - Φ t)‖) := by
          have htay := floryHuggins_taylor_bound (θ₀ := θ₀) (a := Φ t z) (b := Φ s z) hδ
            ⟨by linarith [(hsep_t z).1], by linarith [(hsep_t z).2]⟩ (hsep_s z)
          have hdiff_norm : |Φ s z - Φ t z| ≤ ‖Φ s - Φ t‖ := by
            simpa [TorusCk.coe_sub] using (Φ s - Φ t).norm_apply_le z
          have hsl_norm : |(s - t)⁻¹ * (Φ s z - Φ t z)| ≤ ‖(s - t)⁻¹ • (Φ s - Φ t)‖ := by
            simpa [TorusCk.coe_smul, TorusCk.coe_sub, smul_eq_mul] using
              ((s - t)⁻¹ • (Φ s - Φ t)).norm_apply_le z
          calc |(s - t)⁻¹ * remF|
              = |(s - t)⁻¹| * |remF| := abs_mul _ _
            _ ≤ |(s - t)⁻¹| * ((2 * δ⁻¹ + |θ₀|) * (Φ s z - Φ t z) ^ 2) :=
                mul_le_mul_of_nonneg_left htay (abs_nonneg _)
            _ = (2 * δ⁻¹ + |θ₀|) * (|Φ s z - Φ t z| * |(s - t)⁻¹ * (Φ s z - Φ t z)|) := by
                rw [← sq_abs (Φ s z - Φ t z), sq, abs_mul]
                ring
            _ ≤ (2 * δ⁻¹ + |θ₀|) * (‖Φ s - Φ t‖ * ‖(s - t)⁻¹ • (Φ s - Φ t)‖) := by
                gcongr
        rw [hid]
        calc |(floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * errSlope z + (s - t)⁻¹ * remF|
            ≤ |(floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * errSlope z| + |(s - t)⁻¹ * remF| :=
              abs_add_le _ _
          _ ≤ (floryHugginsDeriv (1 - 2 * δ) - floryHugginsDeriv (-1 + 2 * δ) + |θ₀|) *
                ‖errSlope‖ + _ := by
              rw [abs_mul]
              exact add_le_add (mul_le_mul hF'z_bd herr_z (abs_nonneg _)
                ((abs_nonneg _).trans hF'z_bd)) hrem_bd
      have hgrad_bd : ∀ i : Fin 2,
          |((s - t)⁻¹ * ((TorusCk.partialDerivL i (Φ s) z ^ 2 -
              TorusCk.partialDerivL i (Φ t) z ^ 2) / 2) -
            TorusCk.partialDerivL i (Φ t) z * TorusCk.partialDerivL i φ' z)| ≤
          (9 * ‖Φ t‖ + 9 * ‖φ'‖ + 1) * ‖errSlope‖ +
            (9 / 2) * (‖Φ s - Φ t‖ * ‖(s - t)⁻¹ • (Φ s - Φ t)‖) := fun i ↦ by
        let ui := TorusCk.partialDerivL i (Φ t) z
        let vi := TorusCk.partialDerivL i (Φ s) z
        let wi := TorusCk.partialDerivL i φ' z
        let ei := TorusCk.partialDerivL i errSlope z
        have hei_eq : ei = (s - t)⁻¹ * (vi - ui) - wi := by
          simp [ei, errSlope, ui, vi, wi, map_sub, map_smul, TorusCk.coe_sub, TorusCk.coe_smul]
        have hid : (s - t)⁻¹ * ((vi ^ 2 - ui ^ 2) / 2) - ui * wi =
            ui * ei + ((s - t)⁻¹ * (vi - ui)) * (vi - ui) / 2 := by
          rw [hei_eq]; ring
        have hui : |ui| ≤ 3 * ‖Φ t‖ :=
          ((TorusCk.partialDerivL i (Φ t)).norm_apply_le z).trans
            (TorusCk.norm_partialDerivL_le i (Φ t))
        have hei : |ei| ≤ 3 * ‖errSlope‖ :=
          ((TorusCk.partialDerivL i errSlope).norm_apply_le z).trans
            (TorusCk.norm_partialDerivL_le i errSlope)
        have hdiff_i : |vi - ui| ≤ 3 * ‖Φ s - Φ t‖ := by
          have := ((TorusCk.partialDerivL i (Φ s - Φ t)).norm_apply_le z).trans
            (TorusCk.norm_partialDerivL_le i (Φ s - Φ t))
          simpa [ui, vi, map_sub, TorusCk.coe_sub] using this
        have hslope_i : |(s - t)⁻¹ * (vi - ui)| ≤ 3 * ‖(s - t)⁻¹ • (Φ s - Φ t)‖ := by
          have := ((TorusCk.partialDerivL i ((s - t)⁻¹ • (Φ s - Φ t))).norm_apply_le z).trans
            (TorusCk.norm_partialDerivL_le i ((s - t)⁻¹ • (Φ s - Φ t)))
          simpa [ui, vi, map_sub, map_smul, TorusCk.coe_sub, TorusCk.coe_smul, smul_eq_mul]
            using this
        rw [hid]
        calc |ui * ei + ((s - t)⁻¹ * (vi - ui)) * (vi - ui) / 2|
            ≤ |ui * ei| + |((s - t)⁻¹ * (vi - ui)) * (vi - ui) / 2| := abs_add_le _ _
          _ = |ui| * |ei| + |(s - t)⁻¹ * (vi - ui)| * |vi - ui| / 2 := by
              rw [abs_mul, abs_div, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
          _ ≤ (3 * ‖Φ t‖) * (3 * ‖errSlope‖) +
                (3 * ‖(s - t)⁻¹ • (Φ s - Φ t)‖) * (3 * ‖Φ s - Φ t‖) / 2 := by gcongr
          _ ≤ (9 * ‖Φ t‖ + 9 * ‖φ'‖ + 1) * ‖errSlope‖ +
                (9 / 2) * (‖Φ s - Φ t‖ * ‖(s - t)⁻¹ • (Φ s - Φ t)‖) := by
              nlinarith [norm_nonneg (Φ t), norm_nonneg errSlope, norm_nonneg φ']
      have hsplit_g : (s - t)⁻¹ * (gs z - gt z) - g0 z =
          ((s - t)⁻¹ * ((floryHugginsPotential (Φ s z) - (θ₀ / 2) * Φ s z ^ 2) -
            (floryHugginsPotential (Φ t z) - (θ₀ / 2) * Φ t z ^ 2)) -
            (floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * φ' z) +
          ε ^ 2 * (((s - t)⁻¹ * ((TorusCk.partialDerivL 0 (Φ s) z ^ 2 -
              TorusCk.partialDerivL 0 (Φ t) z ^ 2) / 2) -
            TorusCk.partialDerivL 0 (Φ t) z * TorusCk.partialDerivL 0 φ' z) +
          ((s - t)⁻¹ * ((TorusCk.partialDerivL 1 (Φ s) z ^ 2 -
              TorusCk.partialDerivL 1 (Φ t) z ^ 2) / 2) -
            TorusCk.partialDerivL 1 (Φ t) z * TorusCk.partialDerivL 1 φ' z)) := by
        simp only [gs, gt, g0, TorusCk.gradNormAt_sq, hpd_s0, hpd_s1, hpd_t0, hpd_t1]
        ring
      have hb0 := hgrad_bd 0
      have hb1 := hgrad_bd 1
      have hsum_bd : |(s - t)⁻¹ * (gs z - gt z) - g0 z| ≤
          (floryHugginsDeriv (1 - 2 * δ) - floryHugginsDeriv (-1 + 2 * δ) + |θ₀|) *
            ‖errSlope‖ + (2 * δ⁻¹ + |θ₀|) * (‖Φ s - Φ t‖ * ‖(s - t)⁻¹ • (Φ s - Φ t)‖) +
          ε ^ 2 * (2 * ((9 * ‖Φ t‖ + 9 * ‖φ'‖ + 1) * ‖errSlope‖ +
            (9 / 2) * (‖Φ s - Φ t‖ * ‖(s - t)⁻¹ • (Φ s - Φ t)‖))) := by
        rw [hsplit_g]
        have htri1 := abs_add_le
          ((s - t)⁻¹ * ((floryHugginsPotential (Φ s z) - (θ₀ / 2) * Φ s z ^ 2) -
            (floryHugginsPotential (Φ t z) - (θ₀ / 2) * Φ t z ^ 2)) -
            (floryHugginsDeriv (Φ t z) - θ₀ * Φ t z) * φ' z)
          (ε ^ 2 * (((s - t)⁻¹ * ((TorusCk.partialDerivL 0 (Φ s) z ^ 2 -
            TorusCk.partialDerivL 0 (Φ t) z ^ 2) / 2) -
            TorusCk.partialDerivL 0 (Φ t) z * TorusCk.partialDerivL 0 φ' z) +
            ((s - t)⁻¹ * ((TorusCk.partialDerivL 1 (Φ s) z ^ 2 -
            TorusCk.partialDerivL 1 (Φ t) z ^ 2) / 2) -
            TorusCk.partialDerivL 1 (Φ t) z * TorusCk.partialDerivL 1 φ' z)))
        have htri2 := abs_add_le
          ((s - t)⁻¹ * ((TorusCk.partialDerivL 0 (Φ s) z ^ 2 -
            TorusCk.partialDerivL 0 (Φ t) z ^ 2) / 2) -
            TorusCk.partialDerivL 0 (Φ t) z * TorusCk.partialDerivL 0 φ' z)
          ((s - t)⁻¹ * ((TorusCk.partialDerivL 1 (Φ s) z ^ 2 -
            TorusCk.partialDerivL 1 (Φ t) z ^ 2) / 2) -
            TorusCk.partialDerivL 1 (Φ t) z * TorusCk.partialDerivL 1 φ' z)
        have hε_eq : |ε ^ 2 * (((s - t)⁻¹ * ((TorusCk.partialDerivL 0 (Φ s) z ^ 2 -
            TorusCk.partialDerivL 0 (Φ t) z ^ 2) / 2) -
            TorusCk.partialDerivL 0 (Φ t) z * TorusCk.partialDerivL 0 φ' z) +
            ((s - t)⁻¹ * ((TorusCk.partialDerivL 1 (Φ s) z ^ 2 -
            TorusCk.partialDerivL 1 (Φ t) z ^ 2) / 2) -
            TorusCk.partialDerivL 1 (Φ t) z * TorusCk.partialDerivL 1 φ' z))| =
          ε ^ 2 * |((s - t)⁻¹ * ((TorusCk.partialDerivL 0 (Φ s) z ^ 2 -
            TorusCk.partialDerivL 0 (Φ t) z ^ 2) / 2) -
            TorusCk.partialDerivL 0 (Φ t) z * TorusCk.partialDerivL 0 φ' z) +
            ((s - t)⁻¹ * ((TorusCk.partialDerivL 1 (Φ s) z ^ 2 -
            TorusCk.partialDerivL 1 (Φ t) z ^ 2) / 2) -
            TorusCk.partialDerivL 1 (Φ t) z * TorusCk.partialDerivL 1 φ' z)| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
        have hlin2 : ε ^ 2 * |((s - t)⁻¹ * ((TorusCk.partialDerivL 0 (Φ s) z ^ 2 -
            TorusCk.partialDerivL 0 (Φ t) z ^ 2) / 2) -
            TorusCk.partialDerivL 0 (Φ t) z * TorusCk.partialDerivL 0 φ' z) +
            ((s - t)⁻¹ * ((TorusCk.partialDerivL 1 (Φ s) z ^ 2 -
            TorusCk.partialDerivL 1 (Φ t) z ^ 2) / 2) -
            TorusCk.partialDerivL 1 (Φ t) z * TorusCk.partialDerivL 1 φ' z)| ≤
          ε ^ 2 * (2 * ((9 * ‖Φ t‖ + 9 * ‖φ'‖ + 1) * ‖errSlope‖ +
            (9 / 2) * (‖Φ s - Φ t‖ * ‖(s - t)⁻¹ • (Φ s - Φ t)‖))) :=
          mul_le_mul_of_nonneg_left (htri2.trans (by linarith)) (sq_nonneg ε)
        linarith
      refine hsum_bd.trans_eq ?_
      dsimp [R_rhs]
      ring
    have hvol1 : (volume : Measure (UnitAddTorus (Fin 2))).real Set.univ = 1 := by
      rw [← TorusCk.periodicBoxMeasure_two_one,
        UnitAddTorus.periodicBoxMeasure_real_univ 2 zero_le_one, one_pow]
    rw [hdiff_eq]
    have hnorm_int : ‖∫ z : UnitAddTorus (Fin 2), ((s - t)⁻¹ * (gs z - gt z) - g0 z)‖ ≤
        ∫ z : UnitAddTorus (Fin 2), ‖(s - t)⁻¹ * (gs z - gt z) - g0 z‖ :=
      norm_integral_le_integral_norm _
    have hint_le : ∫ z : UnitAddTorus (Fin 2), ‖(s - t)⁻¹ * (gs z - gt z) - g0 z‖ ≤
        ∫ _z : UnitAddTorus (Fin 2), R_rhs :=
      integral_mono (((hgs_int.sub hgt_int).const_mul _).sub hg0_int).norm (integrable_const _)
        fun z ↦ by simpa only [Real.norm_eq_abs] using hpt z
    have hconst : ∫ _z : UnitAddTorus (Fin 2), R_rhs = R_rhs := by
      rw [integral_const, hvol1, one_smul]
    exact (hnorm_int.trans hint_le).trans_eq hconst
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hev he_lim

/-- Energy dissipation law (Equation (1.4)) for a general-mobility Cahn--Hilliard flow
$\partial_t \phi = \nabla \cdot (\mathcal{M}(\phi) \nabla \mu)$:
$\frac{d}{dt} E(\phi(t)) = -\int_\Omega \mathcal{M}(\phi)|\nabla\mu|^2\,d\mathbf{x} \le 0$. -/
theorem continuousFreeEnergy_dissipation {θ₀ ε : ℝ} (M : ℝ → ℝ) (hM : ContDiff ℝ 1 M)
    {Φ : ℝ → TorusCk 4} {φ' : TorusCk 4} {t : ℝ}
    (ht : ∀ z, -1 < Φ t z ∧ Φ t z < 1)
    (hd : HasDerivAt Φ φ' t)
    (hpde : ∀ z, φ' z = divMobGrad M hM
      (TorusCk.toLowerL (by omega : 1 ≤ 4) (Φ t))
      (continuousChemPotentialCk (k := 2) θ₀ ε (Φ t) ht) z) :
    HasDerivAt
      (fun r ↦ continuousFreeEnergy θ₀ ε (TorusCk.toLowerL (by omega : 1 ≤ 4) (Φ r)))
      (-∫ z : UnitAddTorus (Fin 2),
        M (Φ t z) *
          TorusCk.gradNormAt (continuousChemPotentialCk (k := 2) θ₀ ε (Φ t) ht) z ^ 2) t ∧
      ((∀ z, 0 ≤ M (Φ t z)) →
        -∫ z : UnitAddTorus (Fin 2),
          M (Φ t z) *
            TorusCk.gradNormAt (continuousChemPotentialCk (k := 2) θ₀ ε (Φ t) ht) z ^ 2 ≤ 0) := by
  let Φ₂ : ℝ → TorusCk 2 := fun r ↦ TorusCk.toLowerL (by omega : 2 ≤ 4) (Φ r)
  let φ'₂ : TorusCk 2 := TorusCk.toLowerL (by omega : 2 ≤ 4) φ'
  have hd₂ : HasDerivAt Φ₂ φ'₂ t :=
    (TorusCk.toLowerL (by omega : 2 ≤ 4)).hasFDerivAt.comp_hasDerivAt t hd
  have ht₂ : ∀ z, -1 < Φ₂ t z ∧ Φ₂ t z < 1 := fun z ↦ by
    simpa only [Φ₂, TorusCk.toLowerL_apply] using ht z
  have hraw := continuousFreeEnergy_hasDerivAt (θ₀ := θ₀) (ε := ε) ht₂ hd₂
  have heq_fun :
      (fun r ↦ continuousFreeEnergy θ₀ ε (TorusCk.toLowerL (by omega : 1 ≤ 4) (Φ r))) =
      fun r ↦ continuousFreeEnergy θ₀ ε (TorusCk.toLowerL (by omega : 1 ≤ 2) (Φ₂ r)) := by
    funext r
    congr 1
    apply TorusCk.ext
    intro z
    simp [Φ₂, TorusCk.toLowerL_apply]
  let μ₂ : TorusCk 2 := continuousChemPotentialCk (k := 2) θ₀ ε (Φ t) ht
  have hibp := integral_mul_divMobGrad M hM (TorusCk.toLowerL (by omega : 1 ≤ 4) (Φ t)) μ₂
  have heq_val : (∫ z : UnitAddTorus (Fin 2),
      continuousChemPotential θ₀ ε (Φ₂ t) ht₂ z * φ'₂ z) =
      -∫ z : UnitAddTorus (Fin 2), M (Φ t z) * TorusCk.gradNormAt μ₂ z ^ 2 := by
    have hμ_eq : ∀ z, continuousChemPotential θ₀ ε (Φ₂ t) ht₂ z = μ₂ z := fun z ↦ by
      rw [continuousChemPotentialCk_apply, continuousChemPotentialCk_apply]
      congr 2
      · simp [Φ₂, TorusCk.toLowerL_apply]
      · simp [Φ₂, TorusCk.toLowerL_apply]
      · exact laplacianL_toLowerL (by omega : 2 ≤ 4) (Φ t) z
    calc ∫ z, continuousChemPotential θ₀ ε (Φ₂ t) ht₂ z * φ'₂ z
        = ∫ z, μ₂ z * divMobGrad M hM (TorusCk.toLowerL (by omega : 1 ≤ 4) (Φ t)) μ₂ z := by
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          dsimp only
          rw [hμ_eq z, show φ'₂ z = φ' z from TorusCk.toLowerL_apply _ φ' z, hpde z]
      _ = -∫ z, M (TorusCk.toLowerL (by omega : 1 ≤ 4) (Φ t) z) *
            TorusCk.gradNormAt μ₂ z ^ 2 := hibp
      _ = -∫ z, M (Φ t z) * TorusCk.gradNormAt μ₂ z ^ 2 := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          simp only [TorusCk.toLowerL_apply]
  rw [← heq_fun, heq_val] at hraw
  refine ⟨hraw, fun hMnn ↦ ?_⟩
  rw [neg_nonpos]
  exact integral_nonneg fun z ↦ mul_nonneg (hMnn z) (sq_nonneg _)

/-- Constant-mobility energy dissipation law (Equation (1.4) with $\mathcal{M} \equiv 1$):
$\frac{d}{dt} E(\phi(t)) = -\int_\Omega |\nabla\mu|^2\,d\mathbf{x} \le 0$. -/
theorem continuousFreeEnergy_dissipation_const {θ₀ ε : ℝ} {Φ : ℝ → TorusCk 4}
    {φ' : TorusCk 4} {t : ℝ} (ht : ∀ z, -1 < Φ t z ∧ Φ t z < 1) (hd : HasDerivAt Φ φ' t)
    (hpde : ∀ z, φ' z =
      TorusCk.laplacianL (continuousChemPotentialCk (k := 2) θ₀ ε (Φ t) ht) z) :
    HasDerivAt
      (fun r ↦ continuousFreeEnergy θ₀ ε (TorusCk.toLowerL (by omega : 1 ≤ 4) (Φ r)))
      (-∫ z : UnitAddTorus (Fin 2),
        TorusCk.gradNormAt (continuousChemPotentialCk (k := 2) θ₀ ε (Φ t) ht) z ^ 2) t ∧
      (-∫ z : UnitAddTorus (Fin 2),
        TorusCk.gradNormAt (continuousChemPotentialCk (k := 2) θ₀ ε (Φ t) ht) z ^ 2 ≤ 0) := by
  have hpde' : ∀ z, φ' z = divMobGrad (fun _ ↦ 1) contDiff_const
      (TorusCk.toLowerL (by omega : 1 ≤ 4) (Φ t))
      (continuousChemPotentialCk (k := 2) θ₀ ε (Φ t) ht) z := fun z ↦ by
    rw [divMobGrad_one, hpde z]
  have h := continuousFreeEnergy_dissipation (θ₀ := θ₀) (ε := ε) (fun _ ↦ 1) contDiff_const
    ht hd hpde'
  have h1 := h.1
  have h2 := h.2 (fun _ ↦ zero_le_one)
  simp only [one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-! ### 3. Regularity Class $\mathcal{R}$ (2.7), Strict Separation (2.11), and PDE Definition -/

/-- Exact-solution regularity class $\mathcal{R} := H^2(0,T; C_{\mathrm{per}}(\Omega)) \cap
H^1(0,T; C^2_{\mathrm{per}}(\Omega)) \cap L^\infty(0,T; C^6_{\mathrm{per}}(\Omega))$
(Equation (2.7)), represented via a time-continuous $C^2_{\mathrm{per}}$ trajectory with weak
time derivatives in $C^2_{\mathrm{per}}$ and $C_{\mathrm{per}}$ and an
$L^\infty_t C^6_{\mathrm{per}}$ a.e. lift. -/
def InRegularityClass (T : ℝ) (Φ : ℝ → TorusCk 2) : Prop :=
  ContinuousOn Φ (Icc 0 T) ∧
  IntegrableOn (fun t ↦ ‖Φ t‖ ^ 2) (Ioo 0 T) ∧
  (∃ Φ_t : ℝ → TorusCk 2,
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1 ∧
    IntegrableOn (fun t ↦ ‖Φ_t t‖ ^ 2) (Ioo 0 T) ∧
    ∃ Φ_tt : ℝ → TorusCk 0,
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) Φ_tt 1 ∧
      IntegrableOn (fun t ↦ ‖Φ_tt t‖ ^ 2) (Ioo 0 T)) ∧
  (∃ (B₆ : ℝ) (Φ₆ : ℝ → TorusCk 6), 0 ≤ B₆ ∧
    (∀ t ∈ Icc 0 T, ‖Φ₆ t‖ ≤ B₆) ∧
    (fun t ↦ TorusCk.toLowerL (by omega : 2 ≤ 6) (Φ₆ t)) =ᵐ[volume.restrict (Ioo 0 T)] Φ)

theorem inRegularityClass_iff (T : ℝ) (Φ : ℝ → TorusCk 2) :
    InRegularityClass T Φ ↔
      ContinuousOn Φ (Icc 0 T) ∧
      IntegrableOn (fun t ↦ ‖Φ t‖ ^ 2) (Ioo 0 T) ∧
      (∃ Φ_t : ℝ → TorusCk 2,
        TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ Φ Φ_t 1 ∧
        IntegrableOn (fun t ↦ ‖Φ_t t‖ ^ 2) (Ioo 0 T) ∧
        ∃ Φ_tt : ℝ → TorusCk 0,
          TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩
            (fun t ↦ TorusCk.toLowerL (by omega : 0 ≤ 2) (Φ_t t)) Φ_tt 1 ∧
          IntegrableOn (fun t ↦ ‖Φ_tt t‖ ^ 2) (Ioo 0 T)) ∧
      (∃ (B₆ : ℝ) (Φ₆ : ℝ → TorusCk 6), 0 ≤ B₆ ∧
        (∀ t ∈ Icc 0 T, ‖Φ₆ t‖ ≤ B₆) ∧
        (fun t ↦ TorusCk.toLowerL (by omega : 2 ≤ 6) (Φ₆ t)) =ᵐ[volume.restrict (Ioo 0 T)]
          Φ) :=
  Iff.rfl

/-- Constant-mobility Cahn--Hilliard PDE (Equations (1.2)--(1.3) with $\mathcal{M} \equiv 1$)
along a trajectory $\Phi : \mathbb{R} \to C^2_{\mathrm{per}}(\Omega)$ with weak time derivative
$\Phi_t$. -/
def SatisfiesCHPDE (θ₀ ε T : ℝ) (Φ Φ_t : ℝ → TorusCk 2) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ z, -1 < Φ t z ∧ Φ t z < 1) ∧
  (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
    ∃ (w : TorusCk 4) (hw : ∀ z, -1 < w z ∧ w z < 1),
      (∀ z, w z = Φ t z) ∧
      ∀ z, Φ_t t z = TorusCk.laplacianL (continuousChemPotentialCk (k := 2) θ₀ ε w hw) z)

theorem satisfiesCHPDE_iff (θ₀ ε T : ℝ) (Φ Φ_t : ℝ → TorusCk 2) :
    SatisfiesCHPDE θ₀ ε T Φ Φ_t ↔
      (∀ t ∈ Icc 0 T, ∀ z, -1 < Φ t z ∧ Φ t z < 1) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        ∃ (w : TorusCk 4) (hw : ∀ z, -1 < w z ∧ w z < 1),
          (∀ z, w z = Φ t z) ∧
          ∀ z, Φ_t t z =
            TorusCk.laplacianL (continuousChemPotentialCk (k := 2) θ₀ ε w hw) z) :=
  Iff.rfl

/-- Strict separation property (Equation (2.11)): $1 + \Phi \ge \epsilon_0$ and
$1 - \Phi \ge \epsilon_0$ pointwise on $[0, T] \times \mathbb{T}^2$. -/
def HasStrictSeparation (T ε₀ : ℝ) (Φ : ℝ → TorusCk 2) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ z, ε₀ ≤ 1 + Φ t z ∧ ε₀ ≤ 1 - Φ t z

theorem hasStrictSeparation_iff (T ε₀ : ℝ) (Φ : ℝ → TorusCk 2) :
    HasStrictSeparation T ε₀ Φ ↔
      ∀ t ∈ Icc 0 T, ∀ z, ε₀ ≤ 1 + Φ t z ∧ ε₀ ≤ 1 - Φ t z :=
  Iff.rfl

/-- Compactness consequence: if $\Phi \in C([0, T]; C^2_{\mathrm{per}}(\Omega))$ satisfies
$-1 < \Phi(t, z) < 1$ everywhere on $[0, T] \times \mathbb{T}^2$, then `HasStrictSeparation` holds
for some $\epsilon_0 > 0$. -/
theorem exists_strictSeparation_of_abs_lt_one {T : ℝ} (hT : 0 ≤ T) {Φ : ℝ → TorusCk 2}
    (hcont : ContinuousOn Φ (Icc 0 T))
    (hlt : ∀ t ∈ Icc 0 T, ∀ z, -1 < Φ t z ∧ Φ t z < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ HasStrictSeparation T ε₀ Φ := by
  let g : ℝ × UnitAddTorus (Fin 2) → ℝ := fun p ↦ min (1 + Φ p.1 p.2) (1 - Φ p.1 p.2)
  have hev_cont : Continuous (fun p : TorusCk 2 × UnitAddTorus (Fin 2) ↦ p.1 p.2) := by
    rw [Metric.continuous_iff]
    intro ⟨u₀, z₀⟩ ε' hε'
    have hz₀ := (Metric.continuous_iff.mp u₀.continuous) z₀ (ε' / 2) (by positivity)
    obtain ⟨δ, hδ, hδ_prop⟩ := hz₀
    refine ⟨min (ε' / 2) δ, lt_min (by positivity) hδ, fun ⟨u, z⟩ hdist ↦ ?_⟩
    have hdu : dist u u₀ < ε' / 2 := (le_max_left (dist u u₀) (dist z z₀)).trans_lt
      (hdist.trans_le (min_le_left _ _))
    have hdz : dist z z₀ < δ := (le_max_right (dist u u₀) (dist z z₀)).trans_lt
      (hdist.trans_le (min_le_right _ _))
    have h1 : |u z - u₀ z| ≤ ‖u - u₀‖ := by
      simpa [TorusCk.coe_sub] using (u - u₀).norm_apply_le z
    have h2 : ‖u - u₀‖ < ε' / 2 := by simpa only [dist_eq_norm] using hdu
    have h3 : |u₀ z - u₀ z₀| < ε' / 2 := by simpa only [Real.dist_eq] using hδ_prop z hdz
    rw [Real.dist_eq]
    calc |u z - u₀ z₀| ≤ |u z - u₀ z| + |u₀ z - u₀ z₀| := abs_sub_le _ _ _
      _ < ε' / 2 + ε' / 2 := add_lt_add (h1.trans_lt h2) h3
      _ = ε' := add_halves ε'
  have hcomp_cont : ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 2) ↦ Φ p.1 p.2)
      (Icc 0 T ×ˢ Set.univ) := by
    have hfst : ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 2) ↦ Φ p.1)
        (Icc 0 T ×ˢ Set.univ) :=
      hcont.comp continuousOn_fst fun p hp ↦ hp.1
    have hpair : ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 2) ↦ (Φ p.1, p.2))
        (Icc 0 T ×ˢ Set.univ) :=
      hfst.prodMk continuousOn_snd
    exact hev_cont.comp_continuousOn hpair
  have hg_cont : ContinuousOn g (Icc 0 T ×ˢ Set.univ) := fun p hp ↦
    (continuousWithinAt_const.add (hcomp_cont p hp)).min
      (continuousWithinAt_const.sub (hcomp_cont p hp))
  have hcpt : IsCompact (Icc 0 T ×ˢ (Set.univ : Set (UnitAddTorus (Fin 2)))) :=
    isCompact_Icc.prod isCompact_univ
  have hne : (Icc 0 T ×ˢ (Set.univ : Set (UnitAddTorus (Fin 2)))).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hT⟩, Set.mem_univ _⟩
  obtain ⟨⟨t₀, z₀⟩, hp₀, hmin⟩ := hcpt.exists_isMinOn hne hg_cont
  have hpos : 0 < g (t₀, z₀) :=
    lt_min (by linarith [(hlt t₀ hp₀.1 z₀).1]) (by linarith [(hlt t₀ hp₀.1 z₀).2])
  refine ⟨g (t₀, z₀), hpos, fun t ht z ↦ ?_⟩
  have hmem : (t, z) ∈ Icc 0 T ×ˢ (Set.univ : Set (UnitAddTorus (Fin 2))) := ⟨ht, Set.mem_univ z⟩
  have hz : g (t₀, z₀) ≤ g (t, z) := hmin hmem
  exact ⟨hz.trans (min_le_left _ _), hz.trans (min_le_right _ _)⟩

end Papers.arxiv_2401_16316
