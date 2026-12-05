module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rainey Lyons, Grigor Nika, Adrian Muntean,
   "A Bound Preserving Energy Stable Scheme for a Nonlocal Cahn-Hilliard Equation",
   arXiv:2404.03990, https://arxiv.org/abs/2404.03990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Papers.arxiv_2404_03990.ContinuousModel
public import Papers.arxiv_2404_03990.EnergyStability
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Implicit Scheme Solvability, Section 4 Benchmarks, and Kernel Mass Necessity

This module completes the formalization of `arXiv:2404.03990` by establishing:
1. Unconditional existence of bound-preserving implicit scheme steps and full discrete-time
   trajectories on `Grid2D N` via a Patankar-factorized continuous self-map on the hypercube
   $[-1, 1]^{\mathrm{Grid2D}\ N}$ and Brouwer's fixed-point theorem
   (`TauCeti.brouwerFixedPoint_compactConvex`), specialized in particular to the Ginzburg--Landau
   splitting (`exists_ginzburgLandau_schemeStep`, `exists_ginzburgLandau_schemeTrajectory`).
2. The Section 4 numerical simulation parameters ($N = 2^7 = 128$, $\beta = 5$,
   $\Delta t = 10^{-2}$) and exact equilibrium / zero-energy invariants of the well-mixed state
   $\rho \equiv 0$ for both the Flory--Huggins and Ginzburg--Landau potentials.
3. A rigorous counterexample on the coarse $2 \times 2$ periodic grid ($N = 2$, $h = 1$,
   $N h = 2$) showing that point-sampling a compactly supported radial unit-mass kernel
   satisfying `(J1)-(J3)` can produce discrete mass $[J_{\mathrm{pt}} \star 1] > 1$, demonstrating
   the necessity of cell-averaging (`discreteKernelMass_cellAvgPeriodicKernel`) or an explicit
   $[J_h \star 1] \le 1$ hypothesis in Theorem 3.2 (`README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2404_03990.phaseBox`: compact convex invariant hypercube
  $\{\rho : \mathrm{Grid2D}\ N \to \mathbb{R} \mid \forall p,\ \rho_p \in [-1, 1]\}$.
- `Papers.arxiv_2404_03990.exists_schemeStep_of_continuous`: unconditional existence of a
  bound-preserving next state $\rho^{k+1} \in [-1, 1]^{\mathrm{Grid2D}\ N}$ solving
  `IsSchemeStep` for any continuous $f_c' : \mathbb{R} \to \mathbb{R}$, $\beta \ge 0$,
  $\Delta t > 0$, $h > 0$.
- `Papers.arxiv_2404_03990.exists_schemeTrajectory_of_continuous`: unconditional existence of a
  global bound-preserving discrete trajectory $(\rho^k)_{k \in \mathbb{N}}$.
- `Papers.arxiv_2404_03990.benchmarkGridN`, `Papers.arxiv_2404_03990.benchmarkBeta`,
  `Papers.arxiv_2404_03990.benchmarkDt`: Section 4 benchmark parameters ($N = 2^7$, $\beta = 5$,
  $\Delta t = 10^{-2}$).
- `Papers.arxiv_2404_03990.exists_pointSample_kernelMass_gt_one`: explicit `(J1)-(J3)` radial
  unit-mass kernel on $\mathbb{R}^2$ whose $2 \times 2$ periodic point-sampling satisfies
  $1 < [J_{\mathrm{pt}} \star 1]$.

## Source correspondence

- Section 3.3--3.4, Eq. (16) and Theorem 3.2 (lines 303--372): `exists_schemeStep_of_continuous`,
  `exists_schemeTrajectory_of_continuous`, `exists_pointSample_kernelMass_gt_one`.
- Section 4, Figures 1--3 (`\label{Sec:Simulation}`, lines 460--495): `benchmarkGridN`,
  `benchmarkBeta`, `benchmarkDt`, `wellMixedState`, `wellMixed_floryHuggins_schemeStep`,
  `wellMixed_ginzburgLandau_schemeStep`.

## Formalization Notes

- Theorem 3.2 omits the discrete kernel mass normalization $[J_h \star 1] \le 1$ needed to absorb
  $-\langle J \star (\rho^k - \rho^{k-1}), \rho^k - \rho^{k-1} \rangle_h \le
  \|\rho^k - \rho^{k-1}\|_{\ell^2}^2$. `exists_pointSample_kernelMass_gt_one` exhibits a concrete
  kernel satisfying `(J1)-(J3)` whose point-sampled grid discretization has $[J_h \star 1] > 1$.
-/

public section

namespace Papers.arxiv_2404_03990

/-! ### Implicit Step Solvability via Brouwer's Fixed-Point Theorem -/

section ImplicitSolvability

variable {N : ℕ}

/-- Physical invariant hypercube $[-1, 1]^{\mathrm{Grid2D}\ N}$ of discrete phase-field states. -/
def phaseBox (N : ℕ) : Set (Grid2D N → ℝ) :=
  Set.pi Set.univ (fun _ : Grid2D N ↦ Set.Icc (-1 : ℝ) 1)

theorem phaseBox_def (N : ℕ) :
    phaseBox N = Set.pi Set.univ (fun _ : Grid2D N ↦ Set.Icc (-1 : ℝ) 1) := by
  delta phaseBox; rfl

theorem mem_phaseBox_iff {ρ : Grid2D N → ℝ} :
    ρ ∈ phaseBox N ↔ ∀ p : Grid2D N, |ρ p| ≤ 1 := by
  simp only [phaseBox_def, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, abs_le]

theorem isCompact_phaseBox (N : ℕ) : IsCompact (phaseBox N) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem convex_phaseBox (N : ℕ) : Convex ℝ (phaseBox N) :=
  convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1

theorem nonempty_phaseBox (N : ℕ) : (phaseBox N).Nonempty :=
  ⟨fun _ ↦ 0, fun _ _ ↦ by norm_num⟩

private def leftMobFactor (β y : ℝ) : ℝ :=
  β * posPart (1 - y)

private def rightMobFactor (β x : ℝ) : ℝ :=
  β * posPart (1 + x)

private lemma leftMobFactor_nonneg {β : ℝ} (hβ : 0 ≤ β) (y : ℝ) :
    0 ≤ leftMobFactor β y :=
  mul_nonneg hβ (posPart_nonneg (1 - y))

private lemma rightMobFactor_nonneg {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) :
    0 ≤ rightMobFactor β x :=
  mul_nonneg hβ (posPart_nonneg (1 + x))

private lemma splitMobility_eq_left (β x y : ℝ) :
    splitMobility β x y = posPart (1 + x) * leftMobFactor β y := by
  rw [splitMobility_def, leftMobFactor]
  ring

private lemma splitMobility_eq_right (β x y : ℝ) :
    splitMobility β x y = posPart (1 - y) * rightMobFactor β x := by
  rw [splitMobility_def, rightMobFactor]
  ring

private lemma continuous_leftMobFactor (β : ℝ) : Continuous (leftMobFactor β) :=
  continuous_const.mul (continuous_posPart.comp (continuous_const.sub continuous_id))

private lemma continuous_rightMobFactor (β : ℝ) : Continuous (rightMobFactor β) :=
  continuous_const.mul (continuous_posPart.comp (continuous_const.add continuous_id))

/-- Unscaled Patankar outflow coefficient multiplying $[1 + \rho_p]^+$ in $h (\nabla_h \cdot F)_p$.
-/
private noncomputable def rawOutflow (β h : ℝ) (ρ w : Grid2D N → ℝ) (p : Grid2D N) : ℝ :=
  leftMobFactor β (ρ (shiftX p)) * posPart (velX h w p) +
    leftMobFactor β (ρ (shiftXInv p)) * (-negPart (velX h w (shiftXInv p))) +
    leftMobFactor β (ρ (shiftY p)) * posPart (velY h w p) +
    leftMobFactor β (ρ (shiftYInv p)) * (-negPart (velY h w (shiftYInv p)))

/-- Unscaled Patankar inflow coefficient multiplying $[1 - \rho_p]^+$ in $h (\nabla_h \cdot F)_p$.
-/
private noncomputable def rawInflow (β h : ℝ) (ρ w : Grid2D N → ℝ) (p : Grid2D N) : ℝ :=
  rightMobFactor β (ρ (shiftX p)) * (-negPart (velX h w p)) +
    rightMobFactor β (ρ (shiftXInv p)) * posPart (velX h w (shiftXInv p)) +
    rightMobFactor β (ρ (shiftY p)) * (-negPart (velY h w p)) +
    rightMobFactor β (ρ (shiftYInv p)) * posPart (velY h w (shiftYInv p))

private lemma rawOutflow_nonneg {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) (ρ w : Grid2D N → ℝ)
    (p : Grid2D N) : 0 ≤ rawOutflow β h ρ w p := by
  unfold rawOutflow
  have h1 := mul_nonneg (leftMobFactor_nonneg hβ (ρ (shiftX p))) (posPart_nonneg (velX h w p))
  have h2 := mul_nonneg (leftMobFactor_nonneg hβ (ρ (shiftXInv p)))
    (neg_nonneg.mpr (negPart_nonpos (velX h w (shiftXInv p))))
  have h3 := mul_nonneg (leftMobFactor_nonneg hβ (ρ (shiftY p))) (posPart_nonneg (velY h w p))
  have h4 := mul_nonneg (leftMobFactor_nonneg hβ (ρ (shiftYInv p)))
    (neg_nonneg.mpr (negPart_nonpos (velY h w (shiftYInv p))))
  linarith

private lemma rawInflow_nonneg {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) (ρ w : Grid2D N → ℝ)
    (p : Grid2D N) : 0 ≤ rawInflow β h ρ w p := by
  unfold rawInflow
  have h1 := mul_nonneg (rightMobFactor_nonneg hβ (ρ (shiftX p)))
    (neg_nonneg.mpr (negPart_nonpos (velX h w p)))
  have h2 := mul_nonneg (rightMobFactor_nonneg hβ (ρ (shiftXInv p)))
    (posPart_nonneg (velX h w (shiftXInv p)))
  have h3 := mul_nonneg (rightMobFactor_nonneg hβ (ρ (shiftY p)))
    (neg_nonneg.mpr (negPart_nonpos (velY h w p)))
  have h4 := mul_nonneg (rightMobFactor_nonneg hβ (ρ (shiftYInv p)))
    (posPart_nonneg (velY h w (shiftYInv p)))
  linarith

private lemma fluxDiv_eq_patankar (β h : ℝ) (ρ w : Grid2D N → ℝ) (p : Grid2D N) :
    fluxDiv β h ρ w p = (1 / h) *
      (posPart (1 + ρ p) * rawOutflow β h ρ w p - posPart (1 - ρ p) * rawInflow β h ρ w p) := by
  have hx0 : fluxX β h ρ w p =
      posPart (1 + ρ p) * (leftMobFactor β (ρ (shiftX p)) * posPart (velX h w p)) +
        posPart (1 - ρ p) * (rightMobFactor β (ρ (shiftX p)) * negPart (velX h w p)) := by
    rw [fluxX_def, upwindFlux_def, splitMobility_eq_left, splitMobility_eq_right]
    ring
  have hx1 : fluxX β h ρ w (shiftXInv p) =
      posPart (1 - ρ p) *
          (rightMobFactor β (ρ (shiftXInv p)) * posPart (velX h w (shiftXInv p))) +
        posPart (1 + ρ p) *
          (leftMobFactor β (ρ (shiftXInv p)) * negPart (velX h w (shiftXInv p))) := by
    rw [fluxX_def, upwindFlux_def, shiftX_shiftXInv, splitMobility_eq_right, splitMobility_eq_left]
    ring
  have hy0 : fluxY β h ρ w p =
      posPart (1 + ρ p) * (leftMobFactor β (ρ (shiftY p)) * posPart (velY h w p)) +
        posPart (1 - ρ p) * (rightMobFactor β (ρ (shiftY p)) * negPart (velY h w p)) := by
    rw [fluxY_def, upwindFlux_def, splitMobility_eq_left, splitMobility_eq_right]
    ring
  have hy1 : fluxY β h ρ w (shiftYInv p) =
      posPart (1 - ρ p) *
          (rightMobFactor β (ρ (shiftYInv p)) * posPart (velY h w (shiftYInv p))) +
        posPart (1 + ρ p) *
          (leftMobFactor β (ρ (shiftYInv p)) * negPart (velY h w (shiftYInv p))) := by
    rw [fluxY_def, upwindFlux_def, shiftY_shiftYInv, splitMobility_eq_right, splitMobility_eq_left]
    ring
  rw [fluxDiv_def, hx0, hx1, hy0, hy1, rawOutflow, rawInflow]
  ring

variable [NeZero N]

private noncomputable def patankarA (β dt h : ℝ) (fc' fe' : ℝ → ℝ)
    (J ρ_curr ρ : Grid2D N → ℝ) (p : Grid2D N) : ℝ :=
  (dt / h) * rawOutflow β h ρ (discreteChemPot h fc' fe' J ρ ρ_curr) p

private noncomputable def patankarB (β dt h : ℝ) (fc' fe' : ℝ → ℝ)
    (J ρ_curr ρ : Grid2D N → ℝ) (p : Grid2D N) : ℝ :=
  (dt / h) * rawInflow β h ρ (discreteChemPot h fc' fe' J ρ ρ_curr) p

private noncomputable def patankarStepMap (β dt h : ℝ) (fc' fe' : ℝ → ℝ)
    (J ρ_curr ρ : Grid2D N → ℝ) (p : Grid2D N) : ℝ :=
  (ρ_curr p - patankarA β dt h fc' fe' J ρ_curr ρ p + patankarB β dt h fc' fe' J ρ_curr ρ p) /
    (1 + patankarA β dt h fc' fe' J ρ_curr ρ p + patankarB β dt h fc' fe' J ρ_curr ρ p)

private lemma patankarA_nonneg {β dt h : ℝ} (hβ : 0 ≤ β) (hdt : 0 < dt) (hh : 0 < h)
    (fc' fe' : ℝ → ℝ) (J ρ_curr ρ : Grid2D N → ℝ) (p : Grid2D N) :
    0 ≤ patankarA β dt h fc' fe' J ρ_curr ρ p :=
  mul_nonneg (div_nonneg hdt.le hh.le) (rawOutflow_nonneg hβ h ρ _ p)

private lemma patankarB_nonneg {β dt h : ℝ} (hβ : 0 ≤ β) (hdt : 0 < dt) (hh : 0 < h)
    (fc' fe' : ℝ → ℝ) (J ρ_curr ρ : Grid2D N → ℝ) (p : Grid2D N) :
    0 ≤ patankarB β dt h fc' fe' J ρ_curr ρ p :=
  mul_nonneg (div_nonneg hdt.le hh.le) (rawInflow_nonneg hβ h ρ _ p)

private lemma continuous_patankarStepMap {β dt h : ℝ} (hβ : 0 ≤ β) (hdt : 0 < dt) (hh : 0 < h)
    {fc' : ℝ → ℝ} (hfc' : Continuous fc') (fe' : ℝ → ℝ) (J ρ_curr : Grid2D N → ℝ) :
    Continuous (patankarStepMap β dt h fc' fe' J ρ_curr) := by
  have hw_cont : ∀ q : Grid2D N,
      Continuous (fun ρ : Grid2D N → ℝ ↦ discreteChemPot h fc' fe' J ρ ρ_curr q) := fun q ↦ by
    simp_rw [discreteChemPot_def]
    exact (((hfc'.comp (continuous_apply q)).sub continuous_const).add
      (continuous_const.mul (continuous_apply q))).sub continuous_const
  have hvelX_cont : ∀ q : Grid2D N,
      Continuous (fun ρ : Grid2D N → ℝ ↦
        velX h (discreteChemPot h fc' fe' J ρ ρ_curr) q) := fun q ↦ by
    simp_rw [velX_def]
    exact continuous_const.mul ((hw_cont (shiftX q)).sub (hw_cont q))
  have hvelY_cont : ∀ q : Grid2D N,
      Continuous (fun ρ : Grid2D N → ℝ ↦
        velY h (discreteChemPot h fc' fe' J ρ ρ_curr) q) := fun q ↦ by
    simp_rw [velY_def]
    exact continuous_const.mul ((hw_cont (shiftY q)).sub (hw_cont q))
  have hA_cont : ∀ p : Grid2D N, Continuous (fun ρ ↦ patankarA β dt h fc' fe' J ρ_curr ρ p) :=
    fun p ↦ by
      unfold patankarA rawOutflow
      refine continuous_const.mul ((((
        ((continuous_leftMobFactor β).comp (continuous_apply (shiftX p))).mul
          (continuous_posPart.comp (hvelX_cont p))).add
        (((continuous_leftMobFactor β).comp (continuous_apply (shiftXInv p))).mul
          ((continuous_negPart.comp (hvelX_cont (shiftXInv p))).neg))).add
        (((continuous_leftMobFactor β).comp (continuous_apply (shiftY p))).mul
          (continuous_posPart.comp (hvelY_cont p)))).add
        (((continuous_leftMobFactor β).comp (continuous_apply (shiftYInv p))).mul
          ((continuous_negPart.comp (hvelY_cont (shiftYInv p))).neg)))
  have hB_cont : ∀ p : Grid2D N, Continuous (fun ρ ↦ patankarB β dt h fc' fe' J ρ_curr ρ p) :=
    fun p ↦ by
      unfold patankarB rawInflow
      refine continuous_const.mul ((((
        ((continuous_rightMobFactor β).comp (continuous_apply (shiftX p))).mul
          ((continuous_negPart.comp (hvelX_cont p)).neg)).add
        (((continuous_rightMobFactor β).comp (continuous_apply (shiftXInv p))).mul
          (continuous_posPart.comp (hvelX_cont (shiftXInv p))))).add
        (((continuous_rightMobFactor β).comp (continuous_apply (shiftY p))).mul
          ((continuous_negPart.comp (hvelY_cont p)).neg))).add
        (((continuous_rightMobFactor β).comp (continuous_apply (shiftYInv p))).mul
          (continuous_posPart.comp (hvelY_cont (shiftYInv p)))))
  refine continuous_pi fun p ↦ ?_
  have hnum_cont : Continuous (fun ρ ↦
      ρ_curr p - patankarA β dt h fc' fe' J ρ_curr ρ p + patankarB β dt h fc' fe' J ρ_curr ρ p) :=
    (continuous_const.sub (hA_cont p)).add (hB_cont p)
  have hden_cont : Continuous (fun ρ ↦
      1 + patankarA β dt h fc' fe' J ρ_curr ρ p + patankarB β dt h fc' fe' J ρ_curr ρ p) :=
    (continuous_const.add (hA_cont p)).add (hB_cont p)
  refine hnum_cont.div hden_cont fun ρ h0 ↦ ?_
  have hA := patankarA_nonneg hβ hdt hh fc' fe' J ρ_curr ρ p
  have hB := patankarB_nonneg hβ hdt hh fc' fe' J ρ_curr ρ p
  linarith

private lemma patankarStepMap_mem_phaseBox {β dt h : ℝ} (hβ : 0 ≤ β) (hdt : 0 < dt) (hh : 0 < h)
    (fc' fe' : ℝ → ℝ) (J : Grid2D N → ℝ) {ρ_curr : Grid2D N → ℝ}
    (hcurr : ρ_curr ∈ phaseBox N) (ρ : Grid2D N → ℝ) :
    patankarStepMap β dt h fc' fe' J ρ_curr ρ ∈ phaseBox N := by
  rw [mem_phaseBox_iff] at hcurr ⊢
  intro p
  obtain ⟨hc_lo, hc_hi⟩ := abs_le.mp (hcurr p)
  have hA := patankarA_nonneg hβ hdt hh fc' fe' J ρ_curr ρ p
  have hB := patankarB_nonneg hβ hdt hh fc' fe' J ρ_curr ρ p
  have hden : 0 < 1 + patankarA β dt h fc' fe' J ρ_curr ρ p +
      patankarB β dt h fc' fe' J ρ_curr ρ p := by linarith
  rw [abs_le, patankarStepMap, le_div_iff₀ hden, div_le_iff₀ hden]
  constructor <;> nlinarith

private lemma isSchemeStep_of_patankar_fixed {β dt h : ℝ} (hβ : 0 ≤ β) (hdt : 0 < dt) (hh : 0 < h)
    {fc' fe' : ℝ → ℝ} {J ρ_curr ρ : Grid2D N → ℝ}
    (hρ : ρ ∈ phaseBox N) (hfix : patankarStepMap β dt h fc' fe' J ρ_curr ρ = ρ) :
    IsSchemeStep β dt h fc' fe' J ρ_curr ρ := by
  rw [mem_phaseBox_iff] at hρ
  rw [isSchemeStep_iff]
  intro p
  obtain ⟨hp_lo, hp_hi⟩ := abs_le.mp (hρ p)
  have hA := patankarA_nonneg hβ hdt hh fc' fe' J ρ_curr ρ p
  have hB := patankarB_nonneg hβ hdt hh fc' fe' J ρ_curr ρ p
  have hden : 0 < 1 + patankarA β dt h fc' fe' J ρ_curr ρ p +
      patankarB β dt h fc' fe' J ρ_curr ρ p := by linarith
  have hp_eq : patankarStepMap β dt h fc' fe' J ρ_curr ρ p = ρ p := congrFun hfix p
  rw [patankarStepMap, div_eq_iff hden.ne'] at hp_eq
  have hpos1 : posPart (1 + ρ p) = 1 + ρ p := posPart_eq_self (by linarith)
  have hpos2 : posPart (1 - ρ p) = 1 - ρ p := posPart_eq_self (by linarith)
  rw [fluxDiv_eq_patankar, hpos1, hpos2]
  have hA_def : patankarA β dt h fc' fe' J ρ_curr ρ p =
      (dt / h) * rawOutflow β h ρ (discreteChemPot h fc' fe' J ρ ρ_curr) p := rfl
  have hB_def : patankarB β dt h fc' fe' J ρ_curr ρ p =
      (dt / h) * rawInflow β h ρ (discreteChemPot h fc' fe' J ρ ρ_curr) p := rfl
  have hscaled : (ρ p - ρ_curr p) +
      dt * ((1 / h) * ((1 + ρ p) * rawOutflow β h ρ (discreteChemPot h fc' fe' J ρ ρ_curr) p -
        (1 - ρ p) * rawInflow β h ρ (discreteChemPot h fc' fe' J ρ ρ_curr) p)) = 0 := by
    have hmul : dt * ((1 / h) *
        ((1 + ρ p) * rawOutflow β h ρ (discreteChemPot h fc' fe' J ρ ρ_curr) p -
          (1 - ρ p) * rawInflow β h ρ (discreteChemPot h fc' fe' J ρ ρ_curr) p)) =
        (1 + ρ p) * patankarA β dt h fc' fe' J ρ_curr ρ p -
          (1 - ρ p) * patankarB β dt h fc' fe' J ρ_curr ρ p := by
      rw [hA_def, hB_def]
      ring
    linarith
  have hdiv : ((ρ p - ρ_curr p) +
      dt * ((1 / h) * ((1 + ρ p) * rawOutflow β h ρ (discreteChemPot h fc' fe' J ρ ρ_curr) p -
        (1 - ρ p) * rawInflow β h ρ (discreteChemPot h fc' fe' J ρ ρ_curr) p))) / dt = 0 := by
    rw [hscaled, zero_div]
  rw [add_div, mul_div_cancel_left₀ _ hdt.ne'] at hdiv
  exact hdiv

/-- Unconditional nonlinear implicit step existence (Eq. (16)): for any $\beta \ge 0$,
$\Delta t > 0$, $h > 0$, continuous $f_c' : \mathbb{R} \to \mathbb{R}$, $f_e' : \mathbb{R} \to
\mathbb{R}$, discrete kernel $J$, and current state $\rho^k \in [-1, 1]^{\mathrm{Grid2D}\ N}$,
there exists a next state $\rho^{k+1} \in [-1, 1]^{\mathrm{Grid2D}\ N}$ solving
`IsSchemeStep β dt h fc' fe' J ρ^k ρ^{k+1}`. -/
theorem exists_schemeStep_of_continuous {β dt h : ℝ} (hβ : 0 ≤ β) (hdt : 0 < dt) (hh : 0 < h)
    {fc' : ℝ → ℝ} (hfc' : Continuous fc') (fe' : ℝ → ℝ) (J : Grid2D N → ℝ)
    {ρ_curr : Grid2D N → ℝ} (hcurr : ∀ p : Grid2D N, |ρ_curr p| ≤ 1) :
    ∃ ρ_next : Grid2D N → ℝ,
      (∀ p : Grid2D N, |ρ_next p| ≤ 1) ∧ IsSchemeStep β dt h fc' fe' J ρ_curr ρ_next := by
  have hcurr_box : ρ_curr ∈ phaseBox N := mem_phaseBox_iff.mpr hcurr
  let selfMap : C(phaseBox N, phaseBox N) :=
    ⟨fun x ↦ ⟨patankarStepMap β dt h fc' fe' J ρ_curr x.1,
      patankarStepMap_mem_phaseBox hβ hdt hh fc' fe' J hcurr_box x.1⟩,
      ((continuous_patankarStepMap hβ hdt hh hfc' fe' J ρ_curr).comp
        continuous_subtype_val).subtype_mk _⟩
  obtain ⟨⟨ρ_next, hnext_box⟩, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex
    (isCompact_phaseBox N) (convex_phaseBox N) (nonempty_phaseBox N) selfMap
  have hfix' : patankarStepMap β dt h fc' fe' J ρ_curr ρ_next = ρ_next :=
    congrArg Subtype.val hfix
  exact ⟨ρ_next, mem_phaseBox_iff.mp hnext_box,
    isSchemeStep_of_patankar_fixed hβ hdt hh hnext_box hfix'⟩

/-- Global-in-time existence of bound-preserving discrete trajectories $(\rho^k)_{k \in \mathbb{N}}$
for any continuous $f_c' : \mathbb{R} \to \mathbb{R}$, $\beta \ge 0$, $\Delta t > 0$, $h > 0$,
and initial state $\rho^0 \in [-1, 1]^{\mathrm{Grid2D}\ N}$. -/
theorem exists_schemeTrajectory_of_continuous {β dt h : ℝ} (hβ : 0 ≤ β) (hdt : 0 < dt) (hh : 0 < h)
    {fc' : ℝ → ℝ} (hfc' : Continuous fc') (fe' : ℝ → ℝ) (J : Grid2D N → ℝ)
    {ρ₀ : Grid2D N → ℝ} (h₀ : ∀ p : Grid2D N, |ρ₀ p| ≤ 1) :
    ∃ ρ : ℕ → Grid2D N → ℝ,
      ρ 0 = ρ₀ ∧
      IsSchemeTrajectory β dt h fc' fe' J ρ ∧
      ∀ (k : ℕ) (p : Grid2D N), |ρ k p| ≤ 1 := by
  have hstep : ∀ st : {u : Grid2D N → ℝ // ∀ p, |u p| ≤ 1},
      {v : Grid2D N → ℝ // (∀ p, |v p| ≤ 1) ∧ IsSchemeStep β dt h fc' fe' J st.1 v} := fun st ↦
    ⟨Classical.choose (exists_schemeStep_of_continuous hβ hdt hh hfc' fe' J st.2),
      Classical.choose_spec (exists_schemeStep_of_continuous hβ hdt hh hfc' fe' J st.2)⟩
  let seq : ℕ → {u : Grid2D N → ℝ // ∀ p, |u p| ≤ 1} :=
    Nat.rec ⟨ρ₀, h₀⟩ fun _ prev ↦ ⟨(hstep prev).1, (hstep prev).2.1⟩
  refine ⟨fun k ↦ (seq k).1, rfl, ?_, fun k ↦ (seq k).2⟩
  rw [isSchemeTrajectory_iff]
  exact fun k ↦ (hstep (seq k)).2.2

/-- Specialization of `exists_schemeStep_of_continuous` to the Ginzburg--Landau convex splitting
$f_c'(\rho) = \rho^3$, $f_e'(\rho) = \rho$. -/
theorem exists_ginzburgLandau_schemeStep {β dt h : ℝ} (hβ : 0 ≤ β) (hdt : 0 < dt) (hh : 0 < h)
    (J : Grid2D N → ℝ) {ρ_curr : Grid2D N → ℝ} (hcurr : ∀ p : Grid2D N, |ρ_curr p| ≤ 1) :
    ∃ ρ_next : Grid2D N → ℝ,
      (∀ p : Grid2D N, |ρ_next p| ≤ 1) ∧
      IsSchemeStep β dt h ginzburgLandauConvexDeriv ginzburgLandauConcaveDeriv J ρ_curr ρ_next :=
  exists_schemeStep_of_continuous hβ hdt hh
    (contDiff_ginzburgLandauConvexDeriv (n := 0)).continuous
    ginzburgLandauConcaveDeriv J hcurr

/-- Specialization of `exists_schemeTrajectory_of_continuous` to the Ginzburg--Landau convex
splitting $f_c'(\rho) = \rho^3$, $f_e'(\rho) = \rho$. -/
theorem exists_ginzburgLandau_schemeTrajectory {β dt h : ℝ} (hβ : 0 ≤ β) (hdt : 0 < dt) (hh : 0 < h)
    (J : Grid2D N → ℝ) {ρ₀ : Grid2D N → ℝ} (h₀ : ∀ p : Grid2D N, |ρ₀ p| ≤ 1) :
    ∃ ρ : ℕ → Grid2D N → ℝ,
      ρ 0 = ρ₀ ∧
      IsSchemeTrajectory β dt h ginzburgLandauConvexDeriv ginzburgLandauConcaveDeriv J ρ ∧
      ∀ (k : ℕ) (p : Grid2D N), |ρ k p| ≤ 1 :=
  exists_schemeTrajectory_of_continuous hβ hdt hh
    (contDiff_ginzburgLandauConvexDeriv (n := 0)).continuous
    ginzburgLandauConcaveDeriv J h₀

end ImplicitSolvability

/-! ### Section 4 Simulation Parameters and Well-Mixed Equilibrium State -/

section SimulationBenchmarks

/-- Section 4 grid resolution $N = 2^7 = 128$ (`\label{fig:PhaseSeparation}`, line 463). -/
def benchmarkGridN : ℕ := 2 ^ 7

/-- Section 4 inverse temperature parameter $\beta = 5$ (`\label{fig:PhaseSeparation}`, line 463).
-/
def benchmarkBeta : ℝ := 5

/-- Section 4 time step $\Delta t = 10^{-2}$ (`\label{fig:PhaseSeparation}`, line 463). -/
noncomputable def benchmarkDt : ℝ := 1 / 100

theorem benchmarkGridN_eq : benchmarkGridN = 128 := by decide

theorem benchmarkBeta_pos : 0 < benchmarkBeta := by norm_num [benchmarkBeta]

theorem benchmarkDt_pos : 0 < benchmarkDt := by norm_num [benchmarkDt]

/-- Unperturbed well-mixed uniform state $\rho \equiv 0$ on `Grid2D N` (Section 4, lines 468--469).
-/
def wellMixedState (N : ℕ) : Grid2D N → ℝ := fun _ ↦ 0

theorem wellMixedState_def (N : ℕ) (p : Grid2D N) : wellMixedState N p = 0 := by
  delta wellMixedState; rfl

theorem abs_wellMixedState_le_one (N : ℕ) (p : Grid2D N) : |wellMixedState N p| ≤ 1 := by
  simp [wellMixedState_def]

/-- Any discrete state with vanishing chemical potential $w \equiv 0$ is an exact stationary fixed
point of `IsSchemeStep` for any $\beta, \Delta t, h \in \mathbb{R}$. -/
theorem isSchemeStep_self_of_chemPot_zero {N : ℕ} [NeZero N] {β dt h : ℝ}
    {fc' fe' : ℝ → ℝ} {J ρ : Grid2D N → ℝ}
    (hw : ∀ p : Grid2D N, discreteChemPot h fc' fe' J ρ ρ p = 0) :
    IsSchemeStep β dt h fc' fe' J ρ ρ := by
  rw [isSchemeStep_iff]
  intro p
  have hvelX : ∀ q : Grid2D N, velX h (discreteChemPot h fc' fe' J ρ ρ) q = 0 := fun q ↦ by
    simp [velX_def, hw]
  have hvelY : ∀ q : Grid2D N, velY h (discreteChemPot h fc' fe' J ρ ρ) q = 0 := fun q ↦ by
    simp [velY_def, hw]
  have hfluxX : ∀ q : Grid2D N, fluxX β h ρ (discreteChemPot h fc' fe' J ρ ρ) q = 0 := fun q ↦ by
    simp [fluxX_def, upwindFlux_def, hvelX, posPart_def, negPart_def]
  have hfluxY : ∀ q : Grid2D N, fluxY β h ρ (discreteChemPot h fc' fe' J ρ ρ) q = 0 := fun q ↦ by
    simp [fluxY_def, upwindFlux_def, hvelY, posPart_def, negPart_def]
  simp [fluxDiv_def, hfluxX, hfluxY]

/-- The unperturbed well-mixed state $\rho \equiv 0$ is an exact stationary solution of the
Flory--Huggins discrete scheme for any $\beta, \Delta t, h \in \mathbb{R}$ and any kernel $J$. -/
theorem wellMixed_floryHuggins_schemeStep {N : ℕ} [NeZero N] {β dt h : ℝ}
    (J : Grid2D N → ℝ) :
    IsSchemeStep β dt h (floryHugginsConvexDeriv β) floryHugginsConcaveDeriv J
      (wellMixedState N) (wellMixedState N) := by
  refine isSchemeStep_self_of_chemPot_zero fun p ↦ ?_
  simp [discreteChemPot_def, wellMixedState_def, circConv_def, floryHugginsConvexDeriv_zero,
    floryHugginsConcaveDeriv_def]

/-- The unperturbed well-mixed state $\rho \equiv 0$ is an exact stationary solution of the
Ginzburg--Landau discrete scheme for any $\beta, \Delta t, h \in \mathbb{R}$ and any kernel $J$. -/
theorem wellMixed_ginzburgLandau_schemeStep {N : ℕ} [NeZero N] {β dt h : ℝ}
    (J : Grid2D N → ℝ) :
    IsSchemeStep β dt h ginzburgLandauConvexDeriv ginzburgLandauConcaveDeriv J
      (wellMixedState N) (wellMixedState N) := by
  refine isSchemeStep_self_of_chemPot_zero fun p ↦ ?_
  simp [discreteChemPot_def, wellMixedState_def, circConv_def, ginzburgLandauConvexDeriv_def,
    ginzburgLandauConcaveDeriv_def]

/-- Exact evaluation of the discrete Ginzburg--Landau free energy at $\rho \equiv 0$, where
$f_c(0) - f_e(0) = 1/4$ yields $\mathcal{E}_h(0) = \frac{1}{4}(N h)^2$. -/
theorem discreteFreeEnergy_ginzburgLandau_wellMixed {N : ℕ} [NeZero N] (h : ℝ)
    (J : Grid2D N → ℝ) :
    discreteFreeEnergy h ginzburgLandauConvex ginzburgLandauConcavePart J
      (wellMixedState N) = (h * N) ^ 2 / 4 := by
  simp only [discreteFreeEnergy_def, wellMixedState_def, ginzburgLandauConvex_def,
    ginzburgLandauConcavePart_def, discreteInner_def, circConv_def, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul, nsmul_eq_mul]
  ring

end SimulationBenchmarks

/-! ### Coarse-Grid Point-Sampling Mass Counterexample for Theorem 3.2
(`README.md#formalization-notes`) -/

section PointSampleCounterexample

/-- Rescaled 2D radial interaction kernel $J_{1/3}(x) = 9 J_{\mathrm{std}}(3 x)$ supported in
$B_{1/3}(0) \subset B_1(0)$. -/
private noncomputable def thirdRadiusKernel2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  9 * stdRadialKernel2D ((3 : ℝ) • x)

private lemma isInteractionKernel_thirdRadiusKernel2D :
    IsInteractionKernel 2 thirdRadiusKernel2D := by
  have hstd := isInteractionKernel_stdRadialKernel2D
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold thirdRadiusKernel2D
    exact contDiff_const.mul (hstd.contDiff.comp (contDiff_const_smul (3 : ℝ)))
  · intro x
    unfold thirdRadiusKernel2D
    exact mul_nonneg (by norm_num) (hstd.nonneg _)
  · intro x hx
    unfold thirdRadiusKernel2D
    have hnorm : 1 ≤ ‖(3 : ℝ) • x‖ := by
      rw [norm_smul, Real.norm_ofNat]
      linarith
    rw [hstd.support_subset _ hnorm, mul_zero]
  · unfold thirdRadiusKernel2D
    rw [MeasureTheory.integral_const_mul]
    let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    have he : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
        (MeasureTheory.volume_preserving_finTwoArrow ℝ)
    let f2 : ℝ × ℝ → ℝ := fun p ↦ stdRadialKernel2D (WithLp.toLp 2 ![p.1, p.2])
    have hf_eq : ∀ x : EuclideanSpace ℝ (Fin 2), stdRadialKernel2D x = f2 (e x) := by
      intro x
      simp only [f2, e, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp_symm,
        MeasurableEquiv.finTwoArrow_apply]
      congr 1
      ext i
      fin_cases i <;> rfl
    have hfs_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
        stdRadialKernel2D ((3 : ℝ) • x) = (fun p : ℝ × ℝ ↦ f2 (3 * p.1, 3 * p.2)) (e x) := by
      intro x
      simp only [f2, e, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_toLp_symm,
        MeasurableEquiv.finTwoArrow_apply]
      congr 1
      ext i
      fin_cases i <;> simp
    have hf2_int : MeasureTheory.Integrable f2 := by
      have hstd_int : MeasureTheory.Integrable (fun x ↦ f2 (e x)) := by
        convert hstd.integrable using 1
        ext x
        exact (hf_eq x).symm
      exact (he.integrable_comp_emb e.measurableEmbedding).mp hstd_int
    have hfs_int_e : MeasureTheory.Integrable (fun x ↦ stdRadialKernel2D ((3 : ℝ) • x)) := by
      have hcont : Continuous
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ stdRadialKernel2D ((3 : ℝ) • x)) :=
        hstd.continuous.comp (continuous_const_smul (3 : ℝ))
      have hsupp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 2) ↦
          stdRadialKernel2D ((3 : ℝ) • x)) := by
        refine IsCompact.of_isClosed_subset
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (isClosed_tsupport _)
          (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall)
        rw [Function.mem_support] at hx
        rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hlt
        have h1 : 1 ≤ ‖x‖ := le_of_not_ge hlt
        have h3 : 1 ≤ ‖(3 : ℝ) • x‖ := by
          rw [norm_smul, Real.norm_ofNat]
          linarith
        exact hx (hstd.support_subset _ h3)
      exact hcont.integrable_of_hasCompactSupport hsupp
    have hf2s_int : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ f2 (3 * p.1, 3 * p.2)) := by
      have h' : MeasureTheory.Integrable
          (fun x ↦ (fun p : ℝ × ℝ ↦ f2 (3 * p.1, 3 * p.2)) (e x)) := by
        convert hfs_int_e using 1
        ext x
        exact (hfs_eq x).symm
      exact (he.integrable_comp_emb e.measurableEmbedding).mp h'
    have h1 : ∫ x, stdRadialKernel2D ((3 : ℝ) • x) = ∫ p : ℝ × ℝ, f2 (3 * p.1, 3 * p.2) := by
      have h1' : ∫ x, stdRadialKernel2D ((3 : ℝ) • x) =
          ∫ x, (fun p : ℝ × ℝ ↦ f2 (3 * p.1, 3 * p.2)) (e x) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hfs_eq)
      rw [h1']
      exact he.integral_comp' (fun p : ℝ × ℝ ↦ f2 (3 * p.1, 3 * p.2))
    have h2 : ∫ x, stdRadialKernel2D x = ∫ p : ℝ × ℝ, f2 p := by
      have h2' : ∫ x, stdRadialKernel2D x = ∫ x, f2 (e x) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hf_eq)
      rw [h2']
      exact he.integral_comp' f2
    rw [h1]
    change 9 * ∫ p : ℝ × ℝ, f2 (3 * p.1, 3 * p.2)
      ∂(MeasureTheory.Measure.prod MeasureTheory.volume MeasureTheory.volume) = 1
    rw [MeasureTheory.integral_prod _ hf2s_int]
    have hinner : (fun a : ℝ ↦ ∫ b : ℝ, f2 (3 * a, 3 * b)) =
        fun a : ℝ ↦ |(3 : ℝ)⁻¹| * ∫ b : ℝ, f2 (3 * a, b) := by
      ext a
      simpa [smul_eq_mul] using
        MeasureTheory.Measure.integral_comp_mul_left (fun b : ℝ ↦ f2 (3 * a, b)) (3 : ℝ)
    have houter : (∫ a : ℝ, ∫ b : ℝ, f2 (3 * a, b)) =
        |(3 : ℝ)⁻¹| * ∫ a : ℝ, ∫ b : ℝ, f2 (a, b) := by
      simpa [smul_eq_mul] using
        MeasureTheory.Measure.integral_comp_mul_left (fun a : ℝ ↦ ∫ b : ℝ, f2 (a, b)) (3 : ℝ)
    rw [hinner, MeasureTheory.integral_const_mul, houter,
      ← MeasureTheory.integral_prod _ hf2_int]
    change 9 * (|(3 : ℝ)⁻¹| * (|(3 : ℝ)⁻¹| * ∫ p : ℝ × ℝ, f2 p)) = 1
    rw [← h2, hstd.integral_eq_one]
    norm_num
  · obtain ⟨g, hg⟩ := hstd.radial
    refine ⟨fun r ↦ 9 * g (3 * r), fun x ↦ ?_⟩
    unfold thirdRadiusKernel2D
    rw [hg, norm_smul, Real.norm_ofNat]

private lemma thirdRadiusKernel2D_zero_gt_one : 1 < thirdRadiusKernel2D 0 := by
  set Z : ℝ := ∫ y : EuclideanSpace ℝ (Fin 2),
    if ‖y‖ ^ 2 ≤ 1 then (1 - ‖y‖ ^ 2) ^ 3 else 0
  have hstd0 : stdRadialKernel2D 0 = 1 / Z := by
    simp [stdRadialKernel2D_def, Z]
  have hZ_pos : 0 < Z := by
    by_contra hle
    push Not at hle
    have hint := isInteractionKernel_stdRadialKernel2D.integral_eq_one
    have hzero : stdRadialKernel2D = 0 := by
      ext y
      by_cases hy : 1 ≤ ‖y‖
      · exact isInteractionKernel_stdRadialKernel2D.support_subset y hy
      · push Not at hy
        have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
        have hnonpos : stdRadialKernel2D y ≤ 0 := by
          rw [stdRadialKernel2D_def]
          simp only [hy2, ↓reduceIte]
          exact div_nonpos_of_nonneg_of_nonpos (by positivity) hle
        exact le_antisymm hnonpos (isInteractionKernel_stdRadialKernel2D.nonneg y)
    rw [hzero] at hint
    simp at hint
  let box : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | y 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ y 1 ∈ Set.Icc (-1 : ℝ) 1}
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hbox_meas : MeasurableSet box :=
    e.measurable (measurableSet_Icc.prod measurableSet_Icc)
  have hbox_vol : MeasureTheory.volume box = ENNReal.ofReal 4 := by
    have hmp : MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
        (MeasureTheory.volume_preserving_finTwoArrow ℝ)
    have hpre : box = e ⁻¹' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := rfl
    rw [hpre, hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
    change (MeasureTheory.Measure.prod MeasureTheory.volume MeasureTheory.volume)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) = _
    rw [MeasureTheory.Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hle_ind : ∀ y : EuclideanSpace ℝ (Fin 2),
      (if ‖y‖ ^ 2 ≤ 1 then (1 - ‖y‖ ^ 2) ^ 3 else 0) ≤
        Set.indicator box (fun _ ↦ (1 : ℝ)) y := by
    intro y
    split_ifs with hy
    · have hy01 : y ∈ box := by
        have hsq : (y 0) ^ 2 + (y 1) ^ 2 ≤ 1 := by
          simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hy
        constructor <;> constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      rw [Set.indicator_of_mem hy01]
      have hnn : 0 ≤ ‖y‖ ^ 2 := sq_nonneg ‖y‖
      nlinarith [sq_nonneg (1 - ‖y‖ ^ 2)]
    · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hZ_int : MeasureTheory.Integrable
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ if ‖y‖ ^ 2 ≤ 1 then (1 - ‖y‖ ^ 2) ^ 3 else 0) := by
    have hint1 := isInteractionKernel_stdRadialKernel2D.integral_eq_one
    have heq_mul : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        if ‖y‖ ^ 2 ≤ 1 then (1 - ‖y‖ ^ 2) ^ 3 else 0) =
        fun y ↦ Z * stdRadialKernel2D y := by
      ext y
      rw [stdRadialKernel2D_def, mul_div_cancel₀ _ hZ_pos.ne']
    rw [heq_mul]
    refine MeasureTheory.Integrable.const_mul ?_ Z
    by_contra hnot
    rw [MeasureTheory.integral_undef hnot] at hint1
    norm_num at hint1
  have hind_int : MeasureTheory.Integrable (Set.indicator box (fun _ ↦ (1 : ℝ))) :=
    (MeasureTheory.integrableOn_const
      (by rw [hbox_vol]; exact ENNReal.ofReal_ne_top)).integrable_indicator hbox_meas
  have hZ_le : Z ≤ 4 := by
    have hint_le := MeasureTheory.integral_mono hZ_int hind_int hle_ind
    rw [MeasureTheory.integral_indicator hbox_meas, MeasureTheory.setIntegral_const,
      MeasureTheory.Measure.real, hbox_vol] at hint_le
    change Z ≤ ENNReal.toReal (ENNReal.ofReal 4) • (1 : ℝ) at hint_le
    simpa using hint_le
  have hval : thirdRadiusKernel2D 0 = 9 / Z := by
    simp only [thirdRadiusKernel2D, smul_zero, hstd0]
    ring
  rw [hval, one_lt_div hZ_pos]
  linarith

/-- On the $2 \times 2$ periodic grid ($N = 2$, $h = 1$, domain side $N h = 2$), there exists a
smooth compactly supported radial unit-mass interaction kernel $J$ satisfying `(J1)-(J3)` whose
point-sampled periodic discrete kernel violates $[J_h \star 1] \le 1$, showing that the mass
normalization $[J_h \star 1] \le 1$ is indispensable in Theorem 3.2
(`README.md#formalization-notes`). -/
theorem exists_pointSample_kernelMass_gt_one :
    ∃ J : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsInteractionKernel 2 J ∧
      1 < discreteKernelMass (N := 2) 1 (pointSamplePeriodicKernel 2 1 J) := by
  refine ⟨thirdRadiusKernel2D, isInteractionKernel_thirdRadiusKernel2D, ?_⟩
  have hJ_nonneg := isInteractionKernel_thirdRadiusKernel2D.nonneg
  have hmass_ge : pointSamplePeriodicKernel 2 1 thirdRadiusKernel2D (0, 0) ≤
      discreteKernelMass (N := 2) 1 (pointSamplePeriodicKernel 2 1 thirdRadiusKernel2D) := by
    rw [discreteKernelMass_def, one_pow, one_mul]
    exact Finset.single_le_sum
      (fun q _ ↦ pointSamplePeriodicKernel_nonneg 2 1 hJ_nonneg q) (Finset.mem_univ (0, 0))
  have hpt_ge : thirdRadiusKernel2D 0 ≤
      pointSamplePeriodicKernel 2 1 thirdRadiusKernel2D (0, 0) := by
    rw [pointSamplePeriodicKernel_def, torusPeriodize_def]
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-1 : ℤ) 1 := by decide
    have hstep1 : (∑ k₂ ∈ Finset.Icc (-1 : ℤ) 1,
        thirdRadiusKernel2D (WithLp.toLp 2
          ![((0 : ZMod 2).val : ℝ) * 1 + (0 : ℤ) * ((2 : ℕ) * 1),
            ((0 : ZMod 2).val : ℝ) * 1 + k₂ * ((2 : ℕ) * 1)])) ≤
        ∑ k₁ ∈ Finset.Icc (-1 : ℤ) 1, ∑ k₂ ∈ Finset.Icc (-1 : ℤ) 1,
          thirdRadiusKernel2D (WithLp.toLp 2
            ![((0 : ZMod 2).val : ℝ) * 1 + k₁ * ((2 : ℕ) * 1),
              ((0 : ZMod 2).val : ℝ) * 1 + k₂ * ((2 : ℕ) * 1)]) :=
      Finset.single_le_sum
        (f := fun k₁ : ℤ ↦ ∑ k₂ ∈ Finset.Icc (-1 : ℤ) 1,
          thirdRadiusKernel2D (WithLp.toLp 2
            ![((0 : ZMod 2).val : ℝ) * 1 + k₁ * ((2 : ℕ) * 1),
              ((0 : ZMod 2).val : ℝ) * 1 + k₂ * ((2 : ℕ) * 1)]))
        (fun k₁ _ ↦ Finset.sum_nonneg fun k₂ _ ↦ hJ_nonneg _) h0mem
    have hstep2 : thirdRadiusKernel2D (WithLp.toLp 2
          ![((0 : ZMod 2).val : ℝ) * 1 + (0 : ℤ) * ((2 : ℕ) * 1),
            ((0 : ZMod 2).val : ℝ) * 1 + (0 : ℤ) * ((2 : ℕ) * 1)]) ≤
        ∑ k₂ ∈ Finset.Icc (-1 : ℤ) 1,
          thirdRadiusKernel2D (WithLp.toLp 2
            ![((0 : ZMod 2).val : ℝ) * 1 + (0 : ℤ) * ((2 : ℕ) * 1),
              ((0 : ZMod 2).val : ℝ) * 1 + k₂ * ((2 : ℕ) * 1)]) :=
      Finset.single_le_sum
        (f := fun k₂ : ℤ ↦ thirdRadiusKernel2D (WithLp.toLp 2
          ![((0 : ZMod 2).val : ℝ) * 1 + (0 : ℤ) * ((2 : ℕ) * 1),
            ((0 : ZMod 2).val : ℝ) * 1 + k₂ * ((2 : ℕ) * 1)]))
        (fun k₂ _ ↦ hJ_nonneg _) h0mem
    have hzero_vec : (WithLp.toLp 2
        ![((0 : ZMod 2).val : ℝ) * 1 + (0 : ℤ) * ((2 : ℕ) * 1),
          ((0 : ZMod 2).val : ℝ) * 1 + (0 : ℤ) * ((2 : ℕ) * 1)] :
        EuclideanSpace ℝ (Fin 2)) = 0 := by
      ext i
      fin_cases i <;> simp
    rw [hzero_vec] at hstep2
    exact hstep2.trans hstep1
  exact thirdRadiusKernel2D_zero_gt_one.trans_le (hpt_ge.trans hmass_ge)

end PointSampleCounterexample

end Papers.arxiv_2404_03990
