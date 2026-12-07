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

public import Papers.arxiv_2404_03990.ContinuousModel
public import Papers.arxiv_2404_03990.EnergyStability
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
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
- `Papers.arxiv_2404_03990.exists_pointSample_theorem32_counterexample`: explicit `(J1)-(J3)`
  radial unit-mass kernel on $\mathbb{R}^2$ whose $4 \times 4$ ($h = 1/2$) periodic
  point-sampling strictly violates the literal pseudo-energy inequality of Theorem 3.2 along an
  actual bound-preserving two-step trajectory of the Ginzburg--Landau scheme.

## Source correspondence

- Section 3.3--3.4, Eq. (16) and Theorem 3.2 (lines 303--372): `exists_schemeStep_of_continuous`,
  `exists_schemeTrajectory_of_continuous`, `exists_pointSample_kernelMass_gt_one`,
  `exists_pointSample_theorem32_counterexample`.
- Section 4, Figures 1--3 (`nonlocal_CHv2.tex:444-495`): `benchmarkGridN`,
  `benchmarkBeta`, `benchmarkDt`, `wellMixedState`, `wellMixed_floryHuggins_schemeStep`,
  `wellMixed_ginzburgLandau_schemeStep`.

## Formalization Notes

- Theorem 3.2 omits the discrete kernel mass normalization $[J_h \star 1] \le 1$ needed to absorb
  $-\langle J \star (\rho^k - \rho^{k-1}), \rho^k - \rho^{k-1} \rangle_h \le
  \|\rho^k - \rho^{k-1}\|_{\ell^2}^2$. `exists_pointSample_kernelMass_gt_one` exhibits a concrete
  kernel satisfying `(J1)-(J3)` whose point-sampled grid discretization has $[J_h \star 1] > 1$,
  and `exists_pointSample_theorem32_counterexample` exhibits a concrete `(J1)-(J3)` kernel and
  bound-preserving two-step Ginzburg--Landau scheme trajectory violating Theorem 3.2's literal
  inequality when $[J_h \star 1] > 1$.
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

/-- Section 4 grid resolution $N = 2^7 = 128$ (`nonlocal_CHv2.tex:463`). -/
def benchmarkGridN : ℕ := 2 ^ 7

/-- Section 4 inverse temperature parameter $\beta = 5$ (`nonlocal_CHv2.tex:463`). -/
def benchmarkBeta : ℝ := 5

/-- Section 4 time step $\Delta t = 10^{-2}$ (`nonlocal_CHv2.tex:463`). -/
noncomputable def benchmarkDt : ℝ := 1 / 100

theorem benchmarkGridN_eq : benchmarkGridN = 128 := by decide

theorem benchmarkBeta_def : benchmarkBeta = 5 := by
  delta benchmarkBeta; rfl

theorem benchmarkDt_def : benchmarkDt = 1 / 100 := by
  delta benchmarkDt; rfl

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
    have heq_mul : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        if ‖y‖ ^ 2 ≤ 1 then (1 - ‖y‖ ^ 2) ^ 3 else 0) =
        fun y ↦ Z * stdRadialKernel2D y := by
      ext y
      rw [stdRadialKernel2D_def, mul_div_cancel₀ _ hZ_pos.ne']
    rw [heq_mul]
    exact isInteractionKernel_stdRadialKernel2D.integrable.const_mul Z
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

private theorem continuous_if_le_sb {f g : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : f c = g c) : Continuous (fun u ↦ if u ≤ c then f u else g u) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u c with hlt | rfl | hgt
  · refine (hf.continuousAt).congr (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x hx ↦ ?_)
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hx) h).symm
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine hf.continuousAt.continuousWithinAt.congr
        (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h) (by simp)
    · refine (hg.continuousAt.continuousWithinAt.congr (fun x hx ↦ ?_) ?_)
      · rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hlt
        · simp [hfg]
        · exact ite_eq_right_iff.mpr fun hle ↦ absurd hlt (not_lt_of_ge hle)
      · simp [hfg]
  · refine (hg.continuousAt).congr (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ ?_)
    exact (ite_eq_right_iff.mpr fun hle ↦ absurd (Set.mem_Ioi.mp hx) (not_lt_of_ge hle)).symm

private theorem hasDerivAt_if_le_sb {f g f' g' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ u, HasDerivAt f (f' u) u) (hg : ∀ u, HasDerivAt g (g' u) u)
    (h0 : f c = g c) (h1 : f' c = g' c) (u : ℝ) :
    HasDerivAt (fun x ↦ if x ≤ c then f x else g x) (if u ≤ c then f' u else g' u) u := by
  rcases lt_trichotomy u c with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    refine (hf u).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x hx ↦ ?_)
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iio.mp hx).le h
  · have hleft : HasDerivWithinAt (fun x ↦ if x ≤ u then f x else g x) (f' u) (Set.Iic u) u :=
      (hf u).hasDerivWithinAt.congr (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h)
        (by simp)
    simp only [le_refl, ↓reduceIte]
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    refine hleft.union ?_
    · rw [h1]
      refine (hg u).hasDerivWithinAt.congr (fun x hx ↦ ?_) (by simp [h0])
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hlt
      · simp [h0]
      · exact ite_eq_right_iff.mpr fun hle ↦ absurd hlt (not_lt_of_ge hle)
  · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hgt (not_lt_of_ge hle)]
    refine (hg u).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ ?_)
    exact ite_eq_right_iff.mpr fun hle ↦ absurd (Set.mem_Ioi.mp hx) (not_lt_of_ge hle)

private theorem contDiff_two_if_le_sb {f g f' g' f'' g'' : ℝ → ℝ} {c : ℝ}
    (hf1 : ∀ u, HasDerivAt f (f' u) u) (hg1 : ∀ u, HasDerivAt g (g' u) u)
    (hf2 : ∀ u, HasDerivAt f' (f'' u) u) (hg2 : ∀ u, HasDerivAt g' (g'' u) u)
    (hf2_cont : Continuous f'') (hg2_cont : Continuous g'')
    (h0 : f c = g c) (h1 : f' c = g' c) (h2 : f'' c = g'' c) :
    ContDiff ℝ 2 (fun u ↦ if u ≤ c then f u else g u) := by
  have hd1 := hasDerivAt_if_le_sb hf1 hg1 h0 h1
  have hd2 := hasDerivAt_if_le_sb hf2 hg2 h1 h2
  have hderiv1 : deriv (fun u ↦ if u ≤ c then f u else g u) =
      fun u ↦ if u ≤ c then f' u else g' u :=
    funext fun u ↦ (hd1 u).deriv
  have hderiv2 : deriv (fun u ↦ if u ≤ c then f' u else g' u) =
      fun u ↦ if u ≤ c then f'' u else g'' u :=
    funext fun u ↦ (hd2 u).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hd1 u).differentiableAt, by simp, ?_⟩
  rw [hderiv1, contDiff_one_iff_deriv, hderiv2]
  exact ⟨fun u ↦ (hd2 u).differentiableAt, continuous_if_le_sb hf2_cont hg2_cont h2⟩

private noncomputable def ringBumpProfile (u : ℝ) : ℝ :=
  if u ≤ 1 then (1 - u) ^ 3 else 0

private theorem contDiff_ringBumpProfile : ContDiff ℝ 2 ringBumpProfile := by
  refine contDiff_two_if_le_sb (f' := fun u ↦ -3 * (1 - u) ^ 2) (g' := fun _ ↦ 0)
    (f'' := fun u ↦ 6 * (1 - u)) (g'' := fun _ ↦ 0) ?_ (fun u ↦ hasDerivAt_const u 0)
    ?_ (fun u ↦ hasDerivAt_const u 0) (by fun_prop) continuous_const
    (by norm_num) (by norm_num) (by norm_num)
  · intro u
    have h0 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 3) _ u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).pow 3
    convert h0 using 1
    dsimp only [Pi.sub_apply, id_eq]
    ring
  · intro u
    have h0 : HasDerivAt (fun x : ℝ ↦ -3 * (1 - x) ^ 2) _ u :=
      (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).pow 2).const_mul (-3)
    convert h0 using 1
    dsimp only [Pi.sub_apply, id_eq]
    ring

private noncomputable def ringUnnorm2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ringBumpProfile (1024 * (‖x‖ ^ 2 - 1 / 4) ^ 2)

private lemma norm_sq_fin2_sb (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma ringUnnorm2D_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ringUnnorm2D x := by
  simp only [ringUnnorm2D, ringBumpProfile]
  split_ifs with h
  · exact pow_nonneg (by linarith) 3
  · exact le_refl 0

private lemma ringUnnorm2D_le_one (x : EuclideanSpace ℝ (Fin 2)) : ringUnnorm2D x ≤ 1 := by
  simp only [ringUnnorm2D, ringBumpProfile]
  split_ifs with h
  · have hnn : 0 ≤ 1024 * (‖x‖ ^ 2 - 1 / 4) ^ 2 := by positivity
    have h1 : 1 - 1024 * (‖x‖ ^ 2 - 1 / 4) ^ 2 ≤ 1 := by linarith
    have h0 : 0 ≤ 1 - 1024 * (‖x‖ ^ 2 - 1 / 4) ^ 2 := by linarith
    nlinarith [sq_nonneg (1 - 1024 * (‖x‖ ^ 2 - 1 / 4) ^ 2)]
  · exact zero_le_one

private lemma ringUnnorm2D_eq_zero_of_sq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ^ 2 ≤ 7 / 32 ∨ 9 / 32 ≤ ‖x‖ ^ 2) : ringUnnorm2D x = 0 := by
  have hge : 1 ≤ 1024 * (‖x‖ ^ 2 - 1 / 4) ^ 2 := by
    rcases hx with hle | hge'
    · have hdiff : 1 / 32 ≤ 1 / 4 - ‖x‖ ^ 2 := by linarith
      nlinarith [sq_nonneg (1 / 4 - ‖x‖ ^ 2 - 1 / 32),
        show (‖x‖ ^ 2 - 1 / 4) ^ 2 = (1 / 4 - ‖x‖ ^ 2) ^ 2 by ring]
    · have hdiff : 1 / 32 ≤ ‖x‖ ^ 2 - 1 / 4 := by linarith
      nlinarith [sq_nonneg (‖x‖ ^ 2 - 1 / 4 - 1 / 32)]
  simp only [ringUnnorm2D, ringBumpProfile]
  split_ifs with h
  · have heq : 1024 * (‖x‖ ^ 2 - 1 / 4) ^ 2 = 1 := le_antisymm h hge
    rw [heq]
    norm_num
  · rfl

private lemma ringUnnorm2D_eq_zero_of_one_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : 1 ≤ ‖x‖) : ringUnnorm2D x = 0 := by
  apply ringUnnorm2D_eq_zero_of_sq
  right
  nlinarith

private lemma contDiff_ringUnnorm2D : ContDiff ℝ 2 ringUnnorm2D :=
  contDiff_ringBumpProfile.comp
    (contDiff_const.mul (((contDiff_norm_sq ℝ).sub contDiff_const).pow 2))

private lemma integrable_ringUnnorm2D : MeasureTheory.Integrable ringUnnorm2D := by
  refine contDiff_ringUnnorm2D.continuous.integrable_of_hasCompactSupport ?_
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (isClosed_tsupport _) (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall)
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hx (ringUnnorm2D_eq_zero_of_one_le (le_of_not_ge hlt))

private noncomputable def euclid2EquivProdSB : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_euclid2EquivProdSB :
    MeasureTheory.MeasurePreserving euclid2EquivProdSB
      MeasureTheory.volume MeasureTheory.volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)

private def rect2DSB (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Set.Icc a b ∧ y 1 ∈ Set.Icc c d}

private lemma measurableSet_rect2DSB (a b c d : ℝ) : MeasurableSet (rect2DSB a b c d) :=
  euclid2EquivProdSB.measurable (measurableSet_Icc.prod measurableSet_Icc)

private lemma volume_rect2DSB {a b c d : ℝ} (hab : a ≤ b) (_hcd : c ≤ d) :
    MeasureTheory.volume (rect2DSB a b c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  have hpre : rect2DSB a b c d = euclid2EquivProdSB ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d) := rfl
  rw [hpre, measurePreserving_euclid2EquivProdSB.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change (MeasureTheory.Measure.prod MeasureTheory.volume MeasureTheory.volume)
    (Set.Icc a b ×ˢ Set.Icc c d) = _
  rw [MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

private lemma integral_ringUnnorm2D_pos : 0 < ∫ y, ringUnnorm2D y := by
  let B := rect2DSB (49 / 100) (51 / 100) (-1 / 100) (1 / 100)
  have hB_meas : MeasurableSet B := measurableSet_rect2DSB _ _ _ _
  have hB_vol : MeasureTheory.volume B = ENNReal.ofReal (1 / 2500) := by
    rw [volume_rect2DSB (by norm_num) (by norm_num)]
    norm_num
  have hB_fin : MeasureTheory.volume B ≠ ⊤ := by rw [hB_vol]; exact ENNReal.ofReal_ne_top
  have h_ind_le : ∀ y, B.indicator (fun _ ↦ (27 / 64 : ℝ)) y ≤ ringUnnorm2D y := by
    intro y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      rcases hy with ⟨⟨hy0_lo, hy0_hi⟩, ⟨hy1_lo, hy1_hi⟩⟩
      have hsq0_lo : (49 / 100 : ℝ) ^ 2 ≤ (y 0) ^ 2 := by nlinarith
      have hsq0_hi : (y 0) ^ 2 ≤ (51 / 100 : ℝ) ^ 2 := by nlinarith
      have hsq1_hi : (y 1) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith
      have hsq1_lo : 0 ≤ (y 1) ^ 2 := sq_nonneg (y 1)
      have hnorm_lo : (2401 / 10000 : ℝ) ≤ ‖y‖ ^ 2 := by
        rw [norm_sq_fin2_sb]; linarith
      have hnorm_hi : ‖y‖ ^ 2 ≤ (2602 / 10000 : ℝ) := by
        rw [norm_sq_fin2_sb]; linarith
      have hdiff_abs : (‖y‖ ^ 2 - 1 / 4) ^ 2 ≤ (102 / 10000 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (‖y‖ ^ 2 - 1 / 4)]
      have harg_le : 1024 * (‖y‖ ^ 2 - 1 / 4) ^ 2 ≤ 1 / 4 := by nlinarith
      have hle1 : ringUnnorm2D y = (1 - 1024 * (‖y‖ ^ 2 - 1 / 4) ^ 2) ^ 3 := by
        simp only [ringUnnorm2D, ringBumpProfile,
          ite_eq_left (by linarith : 1024 * (‖y‖ ^ 2 - 1 / 4) ^ 2 ≤ 1)]
      rw [hle1]
      have hbase : (3 / 4 : ℝ) ≤ 1 - 1024 * (‖y‖ ^ 2 - 1 / 4) ^ 2 := by linarith
      calc
        (27 / 64 : ℝ) = (3 / 4 : ℝ) ^ 3 := by norm_num
        _ ≤ (1 - 1024 * (‖y‖ ^ 2 - 1 / 4) ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hbase 3
    · rw [Set.indicator_of_notMem hy]
      exact ringUnnorm2D_nonneg y
  have h_ind_int :
      MeasureTheory.Integrable (B.indicator fun _ : EuclideanSpace ℝ (Fin 2) ↦ (27 / 64 : ℝ)) :=
    (MeasureTheory.integrableOn_const (hs := hB_fin)).integrable_indicator hB_meas
  have h_le : (27 / 64 : ℝ) * (1 / 2500) ≤ ∫ y, ringUnnorm2D y := by
    have hint := MeasureTheory.integral_mono h_ind_int integrable_ringUnnorm2D h_ind_le
    rw [MeasureTheory.integral_indicator hB_meas, MeasureTheory.setIntegral_const,
      MeasureTheory.Measure.real, hB_vol] at hint
    simpa [mul_comm] using hint
  linarith

private lemma integral_ringUnnorm2D_le : ∫ y, ringUnnorm2D y ≤ 17 / 20 := by
  let B_out := rect2DSB (-11 / 20) (11 / 20) (-11 / 20) (11 / 20)
  let B_in := rect2DSB (-3 / 10) (3 / 10) (-3 / 10) (3 / 10)
  let A := B_out \ B_in
  have hBout_meas : MeasurableSet B_out := measurableSet_rect2DSB _ _ _ _
  have hBin_meas : MeasurableSet B_in := measurableSet_rect2DSB _ _ _ _
  have hA_meas : MeasurableSet A := hBout_meas.diff hBin_meas
  have hsub : B_in ⊆ B_out := by
    rintro y ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hBout_vol : MeasureTheory.volume B_out = ENNReal.ofReal (121 / 100) := by
    rw [volume_rect2DSB (by norm_num) (by norm_num)]
    norm_num
  have hBin_vol : MeasureTheory.volume B_in = ENNReal.ofReal (36 / 100) := by
    rw [volume_rect2DSB (by norm_num) (by norm_num)]
    norm_num
  have hA_vol : MeasureTheory.volume A = ENNReal.ofReal (17 / 20) := by
    rw [MeasureTheory.measure_sdiff hsub hBin_meas.nullMeasurableSet
      (by rw [hBin_vol]; exact ENNReal.ofReal_ne_top),
      hBout_vol, hBin_vol, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  have hA_fin : MeasureTheory.volume A ≠ ⊤ := by rw [hA_vol]; exact ENNReal.ofReal_ne_top
  have h_le_ind : ∀ y, ringUnnorm2D y ≤ A.indicator (fun _ ↦ (1 : ℝ)) y := by
    intro y
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      exact ringUnnorm2D_le_one y
    · rw [Set.indicator_of_notMem hy]
      have hzero : ringUnnorm2D y = 0 := by
        apply ringUnnorm2D_eq_zero_of_sq
        by_cases hy_out : y ∈ B_out
        · left
          have hy_in : y ∈ B_in := by
            by_contra hnot
            exact hy ⟨hy_out, hnot⟩
          rcases hy_in with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
          rw [norm_sq_fin2_sb]
          nlinarith
        · right
          change ¬(y 0 ∈ Set.Icc (-11 / 20 : ℝ) (11 / 20) ∧
            y 1 ∈ Set.Icc (-11 / 20 : ℝ) (11 / 20)) at hy_out
          simp only [Set.mem_Icc, not_and, not_le] at hy_out
          rw [norm_sq_fin2_sb]
          by_cases h0 : -11 / 20 ≤ y 0 ∧ y 0 ≤ 11 / 20
          · have h1 := hy_out h0
            by_cases h1l : -11 / 20 ≤ y 1
            · have h1u : 11 / 20 < y 1 := h1 h1l
              nlinarith [sq_nonneg (y 0)]
            · have h1l' : y 1 < -11 / 20 := lt_of_not_ge h1l
              nlinarith [sq_nonneg (y 0)]
          · have h0' : y 0 < -11 / 20 ∨ 11 / 20 < y 0 := by
              by_contra hnot
              push Not at hnot
              exact h0 hnot
            rcases h0' with h0l | h0u <;> nlinarith [sq_nonneg (y 1)]
      rw [hzero]
  have hA_int : MeasureTheory.Integrable (A.indicator fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) :=
    (MeasureTheory.integrableOn_const (hs := hA_fin)).integrable_indicator hA_meas
  have hint := MeasureTheory.integral_mono integrable_ringUnnorm2D hA_int h_le_ind
  rw [MeasureTheory.integral_indicator hA_meas, MeasureTheory.setIntegral_const,
    MeasureTheory.Measure.real, hA_vol, ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, mul_one] at hint
  exact hint

private noncomputable def ringKernel2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ringUnnorm2D x / ∫ y, ringUnnorm2D y

private lemma isInteractionKernel_ringKernel2D : IsInteractionKernel 2 ringKernel2D := by
  set Z : ℝ := ∫ y, ringUnnorm2D y
  have hZ_pos : 0 < Z := integral_ringUnnorm2D_pos
  have heq : ringKernel2D = fun x ↦ ringUnnorm2D x / Z := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heq]
    exact contDiff_ringUnnorm2D.div_const Z
  · intro x
    rw [heq]
    exact div_nonneg (ringUnnorm2D_nonneg x) hZ_pos.le
  · intro x hx
    dsimp only [ringKernel2D]
    rw [ringUnnorm2D_eq_zero_of_one_le hx, zero_div]
  · rw [heq, MeasureTheory.integral_div, div_self hZ_pos.ne']
  · refine ⟨fun r ↦ ringBumpProfile (1024 * (r ^ 2 - 1 / 4) ^ 2) / Z, fun x ↦ rfl⟩

private lemma ringKernel2D_at_quarter {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ^ 2 = 1 / 4) :
    ringKernel2D x = (∫ y, ringUnnorm2D y)⁻¹ := by
  simp only [ringKernel2D, ringUnnorm2D, hx, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, ringBumpProfile, zero_le_one, ↓reduceIte, sub_zero,
    one_pow, one_div]

private lemma ringKernel2D_eq_zero_of_sq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ ^ 2 ≤ 7 / 32 ∨ 9 / 32 ≤ ‖x‖ ^ 2) : ringKernel2D x = 0 := by
  simp only [ringKernel2D, ringUnnorm2D_eq_zero_of_sq hx, zero_div]

private lemma zmod4_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  have hv : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by
    have := ZMod.val_lt a
    omega
  rcases hv with h | h | h | h
  · exact Or.inl (by rw [← ZMod.natCast_zmod_val a, h]; decide)
  · exact Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val a, h]; decide))
  · exact Or.inr (Or.inr (Or.inl (by rw [← ZMod.natCast_zmod_val a, h]; decide)))
  · exact Or.inr (Or.inr (Or.inr (by rw [← ZMod.natCast_zmod_val a, h]; decide)))

private lemma zmod4_period_bound {c : ZMod 4} {k : ℤ} (hk : k ∈ Finset.Icc (-1 : ℤ) 1)
    (hlt : |(c.val : ℝ) * (1 / 2) + k * ((4 : ℕ) * (1 / 2))| < 1) :
    (c = 0 ∧ k = 0) ∨ (c = 1 ∧ k = 0) ∨ (c = 3 ∧ k = -1) := by
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by rw [Finset.mem_Icc] at hk; omega
  have h1v : (1 : ZMod 4).val = 1 := rfl
  have h2v : (2 : ZMod 4).val = 2 := by decide
  have h3v : (3 : ZMod 4).val = 3 := by decide
  rcases zmod4_cases c with rfl | rfl | rfl | rfl
  · rw [ZMod.val_zero] at hlt
    rcases hk_cases with rfl | rfl | rfl
    · exfalso; norm_num at hlt
    · exact Or.inl ⟨rfl, rfl⟩
    · exfalso; norm_num at hlt
  · rw [h1v] at hlt
    rcases hk_cases with rfl | rfl | rfl
    · exfalso; norm_num at hlt
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exfalso; norm_num at hlt
  · rw [h2v] at hlt
    rcases hk_cases with rfl | rfl | rfl <;> (exfalso; norm_num at hlt)
  · rw [h3v] at hlt
    rcases hk_cases with rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exfalso; norm_num at hlt
    · exfalso; norm_num at hlt

private lemma pointSample_ringKernel2D_eq (q : Grid2D 4) :
    pointSamplePeriodicKernel 4 (1 / 2) ringKernel2D q =
      if q = (1, 0) ∨ q = (3, 0) ∨ q = (0, 1) ∨ q = (0, 3) then
        (∫ y, ringUnnorm2D y)⁻¹
      else 0 := by
  rw [pointSamplePeriodicKernel_def, torusPeriodize_def]
  have h0v : (0 : ZMod 4).val = 0 := rfl
  have h1v : (1 : ZMod 4).val = 1 := rfl
  have h3v : (3 : ZMod 4).val = 3 := by decide
  have hterm_zero : ∀ k₁ ∈ Finset.Icc (-1 : ℤ) 1, ∀ k₂ ∈ Finset.Icc (-1 : ℤ) 1,
      ¬(((q.1 = 1 ∧ k₁ = 0) ∨ (q.1 = 3 ∧ k₁ = -1)) ∧ q.2 = 0 ∧ k₂ = 0) →
      ¬((q.1 = 0 ∧ k₁ = 0) ∧ ((q.2 = 1 ∧ k₂ = 0) ∨ (q.2 = 3 ∧ k₂ = -1))) →
      ringKernel2D (WithLp.toLp 2
        ![(q.1.val : ℝ) * (1 / 2) + k₁ * ((4 : ℕ) * (1 / 2)),
          (q.2.val : ℝ) * (1 / 2) + k₂ * ((4 : ℕ) * (1 / 2))]) = 0 := by
    intro k₁ hk₁ k₂ hk₂ hnotX hnotY
    set v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
      ![(q.1.val : ℝ) * (1 / 2) + k₁ * ((4 : ℕ) * (1 / 2)),
        (q.2.val : ℝ) * (1 / 2) + k₂ * ((4 : ℕ) * (1 / 2))]
    have hvsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := norm_sq_fin2_sb v
    by_cases hv0 : |v 0| < 1
    · by_cases hv1 : |v 1| < 1
      · have hc1 := zmod4_period_bound hk₁ (by simpa [v] using hv0)
        have hc2 := zmod4_period_bound hk₂ (by simpa [v] using hv1)
        rcases hc1 with ⟨hq1, hk1'⟩ | ⟨hq1, hk1'⟩ | ⟨hq1, hk1'⟩ <;>
          rcases hc2 with ⟨hq2, hk2'⟩ | ⟨hq2, hk2'⟩ | ⟨hq2, hk2'⟩
        · apply ringKernel2D_eq_zero_of_sq; left; rw [hvsq]; dsimp only [v]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hq1, hk1', hq2, hk2', h0v]
          norm_num
        · exfalso; exact hnotY ⟨⟨hq1, hk1'⟩, Or.inl ⟨hq2, hk2'⟩⟩
        · exfalso; exact hnotY ⟨⟨hq1, hk1'⟩, Or.inr ⟨hq2, hk2'⟩⟩
        · exfalso; exact hnotX ⟨Or.inl ⟨hq1, hk1'⟩, ⟨hq2, hk2'⟩⟩
        · apply ringKernel2D_eq_zero_of_sq; right; rw [hvsq]; dsimp only [v]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hq1, hk1', hq2, hk2', h1v]
          norm_num
        · apply ringKernel2D_eq_zero_of_sq; right; rw [hvsq]; dsimp only [v]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hq1, hk1', hq2, hk2', h1v, h3v]; norm_num
        · exfalso; exact hnotX ⟨Or.inr ⟨hq1, hk1'⟩, ⟨hq2, hk2'⟩⟩
        · apply ringKernel2D_eq_zero_of_sq; right; rw [hvsq]; dsimp only [v]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hq1, hk1', hq2, hk2', h3v, h1v]; norm_num
        · apply ringKernel2D_eq_zero_of_sq; right; rw [hvsq]; dsimp only [v]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hq1, hk1', hq2, hk2', h3v]
          norm_num
      · apply ringKernel2D_eq_zero_of_sq; right
        have hge1 : 1 ≤ |v 1| := le_of_not_gt hv1
        rw [hvsq]; nlinarith [sq_nonneg (v 0), sq_abs (v 1)]
    · apply ringKernel2D_eq_zero_of_sq; right
      have hge0 : 1 ≤ |v 0| := le_of_not_gt hv0
      rw [hvsq]; nlinarith [sq_nonneg (v 1), sq_abs (v 0)]
  have hmem0 : (0 : ℤ) ∈ Finset.Icc (-1 : ℤ) 1 := by decide
  have hmemN1 : (-1 : ℤ) ∈ Finset.Icc (-1 : ℤ) 1 := by decide
  rcases q with ⟨q1, q2⟩
  by_cases h10 : q1 = 1 ∧ q2 = 0
  · rcases h10 with ⟨rfl, rfl⟩
    rw [ite_eq_left (Or.inl rfl)]
    rw [Finset.sum_eq_single (0 : ℤ)
      (fun k₁ hk₁ hk₁0 ↦ Finset.sum_eq_zero fun k₂ hk₂ ↦ hterm_zero k₁ hk₁ k₂ hk₂
        (fun h ↦ by
          rcases h with ⟨⟨_, hk⟩ | ⟨h3, _⟩, _⟩
          · exact hk₁0 hk
          · revert h3; decide)
        (fun h ↦ by rcases h with ⟨⟨h0, _⟩, _⟩; revert h0; decide))
      (fun h ↦ absurd hmem0 h)]
    rw [Finset.sum_eq_single (0 : ℤ)
      (fun k₂ hk₂ hk₂0 ↦ hterm_zero 0 hmem0 k₂ hk₂
        (fun h ↦ by rcases h with ⟨_, _, hk⟩; exact hk₂0 hk)
        (fun h ↦ by rcases h with ⟨⟨h0, _⟩, _⟩; revert h0; decide))
      (fun h ↦ absurd hmem0 h)]
    apply ringKernel2D_at_quarter
    rw [norm_sq_fin2_sb]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h1v, h0v]; norm_num
  · by_cases h30 : q1 = 3 ∧ q2 = 0
    · rcases h30 with ⟨rfl, rfl⟩
      rw [ite_eq_left (Or.inr (Or.inl rfl))]
      rw [Finset.sum_eq_single (-1 : ℤ)
        (fun k₁ hk₁ hk₁m ↦ Finset.sum_eq_zero fun k₂ hk₂ ↦ hterm_zero k₁ hk₁ k₂ hk₂
          (fun h ↦ by
            rcases h with ⟨⟨h1, _⟩ | ⟨_, hk⟩, _⟩
            · revert h1; decide
            · exact hk₁m hk)
          (fun h ↦ by rcases h with ⟨⟨h0, _⟩, _⟩; revert h0; decide))
        (fun h ↦ absurd hmemN1 h)]
      rw [Finset.sum_eq_single (0 : ℤ)
        (fun k₂ hk₂ hk₂0 ↦ hterm_zero (-1) hmemN1 k₂ hk₂
          (fun h ↦ by rcases h with ⟨_, _, hk⟩; exact hk₂0 hk)
          (fun h ↦ by rcases h with ⟨⟨h0, _⟩, _⟩; revert h0; decide))
        (fun h ↦ absurd hmem0 h)]
      apply ringKernel2D_at_quarter
      rw [norm_sq_fin2_sb]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h3v, h0v]; norm_num
    · by_cases h01 : q1 = 0 ∧ q2 = 1
      · rcases h01 with ⟨rfl, rfl⟩
        rw [ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))]
        rw [Finset.sum_eq_single (0 : ℤ)
          (fun k₁ hk₁ hk₁0 ↦ Finset.sum_eq_zero fun k₂ hk₂ ↦ hterm_zero k₁ hk₁ k₂ hk₂
            (fun h ↦ by
              rcases h with ⟨⟨h1, _⟩ | ⟨h3, _⟩, _⟩ <;> [revert h1; revert h3] <;> decide)
            (fun h ↦ by rcases h with ⟨⟨_, hk⟩, _⟩; exact hk₁0 hk))
          (fun h ↦ absurd hmem0 h)]
        rw [Finset.sum_eq_single (0 : ℤ)
          (fun k₂ hk₂ hk₂0 ↦ hterm_zero 0 hmem0 k₂ hk₂
            (fun h ↦ by rcases h with ⟨_, h20, _⟩; revert h20; decide)
            (fun h ↦ by
              rcases h with ⟨_, ⟨_, hk⟩ | ⟨h3, _⟩⟩
              · exact hk₂0 hk
              · revert h3; decide))
          (fun h ↦ absurd hmem0 h)]
        apply ringKernel2D_at_quarter
        rw [norm_sq_fin2_sb]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [h0v, h1v]; norm_num
      · by_cases h03 : q1 = 0 ∧ q2 = 3
        · rcases h03 with ⟨rfl, rfl⟩
          rw [ite_eq_left (Or.inr (Or.inr (Or.inr rfl)))]
          rw [Finset.sum_eq_single (0 : ℤ)
            (fun k₁ hk₁ hk₁0 ↦ Finset.sum_eq_zero fun k₂ hk₂ ↦ hterm_zero k₁ hk₁ k₂ hk₂
              (fun h ↦ by
                rcases h with ⟨⟨h1, _⟩ | ⟨h3, _⟩, _⟩ <;> [revert h1; revert h3] <;> decide)
              (fun h ↦ by rcases h with ⟨⟨_, hk⟩, _⟩; exact hk₁0 hk))
            (fun h ↦ absurd hmem0 h)]
          rw [Finset.sum_eq_single (-1 : ℤ)
            (fun k₂ hk₂ hk₂m ↦ hterm_zero 0 hmem0 k₂ hk₂
              (fun h ↦ by rcases h with ⟨_, h20, _⟩; revert h20; decide)
              (fun h ↦ by
                rcases h with ⟨_, ⟨h1, _⟩ | ⟨_, hk⟩⟩
                · revert h1; decide
                · exact hk₂m hk))
            (fun h ↦ absurd hmemN1 h)]
          apply ringKernel2D_at_quarter
          rw [norm_sq_fin2_sb]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [h0v, h3v]; norm_num
        · have hnot_mem : ¬((q1, q2) = (1, 0) ∨ (q1, q2) = (3, 0) ∨
              (q1, q2) = (0, 1) ∨ (q1, q2) = (0, 3)) := by
            simp only [Prod.mk.injEq]
            tauto
          rw [ite_eq_right hnot_mem]
          refine Finset.sum_eq_zero fun k₁ hk₁ ↦ Finset.sum_eq_zero fun k₂ hk₂ ↦
            hterm_zero k₁ hk₁ k₂ hk₂ ?_ ?_
          · rintro ⟨⟨h1, _⟩ | ⟨h3, _⟩, h2, _⟩ <;> [exact h10 ⟨h1, h2⟩; exact h30 ⟨h3, h2⟩]
          · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩ | ⟨h2, _⟩⟩ <;> [exact h01 ⟨h1, h2⟩; exact h03 ⟨h1, h2⟩]

private def checkerboard4 (p : Grid2D 4) : ℝ :=
  (-1 : ℝ) ^ (p.1.val + p.2.val)

private lemma checkerboard4_sq (p : Grid2D 4) : checkerboard4 p ^ 2 = 1 := by
  rw [checkerboard4, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma checkerboard4_abs_le_one (p : Grid2D 4) : |checkerboard4 p| ≤ 1 := by
  rw [abs_le]
  have h1 : checkerboard4 p = 1 ∨ checkerboard4 p = -1 := by
    simpa [sq_eq_one_iff] using checkerboard4_sq p
  rcases h1 with h | h <;> exact ⟨by linarith, by linarith⟩

private lemma neg_one_pow_zmod4_succ (a : ZMod 4) :
    (-1 : ℝ) ^ (a + 1).val = -((-1 : ℝ) ^ a.val) := by
  rcases zmod4_cases a with rfl | rfl | rfl | rfl
  · rw [show ((0 : ZMod 4) + 1).val = 1 from by decide,
      show (0 : ZMod 4).val = 0 from rfl]; norm_num
  · rw [show ((1 : ZMod 4) + 1).val = 2 from by decide,
      show (1 : ZMod 4).val = 1 from rfl]; norm_num
  · rw [show ((2 : ZMod 4) + 1).val = 3 from by decide,
      show (2 : ZMod 4).val = 2 from by decide]; norm_num
  · rw [show ((3 : ZMod 4) + 1).val = 0 from by decide,
      show (3 : ZMod 4).val = 3 from by decide]; norm_num

private lemma neg_one_pow_zmod4_pred (a : ZMod 4) :
    (-1 : ℝ) ^ (a - 1).val = -((-1 : ℝ) ^ a.val) := by
  rcases zmod4_cases a with rfl | rfl | rfl | rfl
  · rw [show ((0 : ZMod 4) - 1).val = 3 from by decide,
      show (0 : ZMod 4).val = 0 from rfl]; norm_num
  · rw [show ((1 : ZMod 4) - 1).val = 0 from by decide,
      show (1 : ZMod 4).val = 1 from rfl]; norm_num
  · rw [show ((2 : ZMod 4) - 1).val = 1 from by decide,
      show (2 : ZMod 4).val = 2 from by decide]; norm_num
  · rw [show ((3 : ZMod 4) - 1).val = 2 from by decide,
      show (3 : ZMod 4).val = 3 from by decide]; norm_num

private lemma checkerboard4_shiftX (p : Grid2D 4) :
    checkerboard4 (shiftX p) = -checkerboard4 p := by
  simp only [checkerboard4, shiftX_fst, shiftX_snd, pow_add, neg_one_pow_zmod4_succ]
  ring

private lemma checkerboard4_shiftXInv (p : Grid2D 4) :
    checkerboard4 (shiftXInv p) = -checkerboard4 p := by
  simp only [checkerboard4, shiftXInv_fst, shiftXInv_snd, pow_add, neg_one_pow_zmod4_pred]
  ring

private lemma checkerboard4_shiftY (p : Grid2D 4) :
    checkerboard4 (shiftY p) = -checkerboard4 p := by
  simp only [checkerboard4, shiftY_fst, shiftY_snd, pow_add, neg_one_pow_zmod4_succ]
  ring

private lemma checkerboard4_shiftYInv (p : Grid2D 4) :
    checkerboard4 (shiftYInv p) = -checkerboard4 p := by
  simp only [checkerboard4, shiftYInv_fst, shiftYInv_snd, pow_add, neg_one_pow_zmod4_pred]
  ring

private lemma circConv_pointSample_ringKernel2D_checkerboard4 (p : Grid2D 4) :
    circConv (1 / 2) (pointSamplePeriodicKernel 4 (1 / 2) ringKernel2D) checkerboard4 p =
      -(∫ y, ringUnnorm2D y)⁻¹ * checkerboard4 p := by
  rw [circConv_def]
  let S : Finset (Grid2D 4) := {(1, 0), (3, 0), (0, 1), (0, 3)}
  have hsum : ∑ q : Grid2D 4, pointSamplePeriodicKernel 4 (1 / 2) ringKernel2D q *
      checkerboard4 (p - q) =
      ∑ q ∈ S, (∫ y, ringUnnorm2D y)⁻¹ * checkerboard4 (p - q) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [pointSample_ringKernel2D_eq]
      have hq' : q = (1, 0) ∨ q = (3, 0) ∨ q = (0, 1) ∨ q = (0, 3) := by
        simpa [S] using hq
      rw [ite_eq_left hq']
    · intro q _ hqnS
      rw [pointSample_ringKernel2D_eq]
      have hq' : ¬(q = (1, 0) ∨ q = (3, 0) ∨ q = (0, 1) ∨ q = (0, 3)) := by
        simpa [S] using hqnS
      rw [ite_eq_right hq', zero_mul]
  have h10 : p - ((1 : ZMod 4), (0 : ZMod 4)) = shiftXInv p := by
    ext <;> simp [shiftXInv_fst, shiftXInv_snd]
  have h30 : p - ((3 : ZMod 4), (0 : ZMod 4)) = shiftX p := by
    ext
    · rw [Prod.fst_sub, shiftX_fst, sub_eq_add_neg, show -(3 : ZMod 4) = 1 from by decide]
    · simp [shiftX_snd]
  have h01 : p - ((0 : ZMod 4), (1 : ZMod 4)) = shiftYInv p := by
    ext <;> simp [shiftYInv_fst, shiftYInv_snd]
  have h03 : p - ((0 : ZMod 4), (3 : ZMod 4)) = shiftY p := by
    ext
    · simp [shiftY_fst]
    · rw [Prod.snd_sub, shiftY_snd, sub_eq_add_neg, show -(3 : ZMod 4) = 1 from by decide]
  have hS_eval : ∑ q ∈ S, (∫ y, ringUnnorm2D y)⁻¹ * checkerboard4 (p - q) =
      (∫ y, ringUnnorm2D y)⁻¹ *
        (checkerboard4 (p - (1, 0)) + checkerboard4 (p - (3, 0)) +
          checkerboard4 (p - (0, 1)) + checkerboard4 (p - (0, 3))) := by
    have h1 : ((1 : ZMod 4), (0 : ZMod 4)) ∉
        ({((3 : ZMod 4), (0 : ZMod 4)), (0, 1), (0, 3)} : Finset (Grid2D 4)) := by decide
    have h2 : ((3 : ZMod 4), (0 : ZMod 4)) ∉
        ({((0 : ZMod 4), (1 : ZMod 4)), (0, 3)} : Finset (Grid2D 4)) := by decide
    have h3 : ((0 : ZMod 4), (1 : ZMod 4)) ∉
        ({((0 : ZMod 4), (3 : ZMod 4))} : Finset (Grid2D 4)) := by decide
    simp only [S]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    ring
  rw [hsum, hS_eval, h10, h30, h01, h03, checkerboard4_shiftXInv, checkerboard4_shiftX,
    checkerboard4_shiftYInv, checkerboard4_shiftY]
  ring

/-- On the $4 \times 4$ periodic grid ($N = 4$, $h = 1/2$, domain side $N h = 2$), there exists a
smooth compactly supported radial unit-mass interaction kernel $J$ satisfying `(J1)-(J3)`, a
time step $\Delta t > 0$, and an explicit bound-preserving two-step trajectory
$(\rho^{k-1}, \rho^k, \rho^{k+1})$ of the Ginzburg--Landau scheme using the point-sampled
kernel `pointSamplePeriodicKernel 4 (1 / 2) J` for which the literal pseudo-energy inequality of
Theorem 3.2 strictly fails (`README.md#formalization-notes`). -/
theorem exists_pointSample_theorem32_counterexample :
    ∃ (J : EuclideanSpace ℝ (Fin 2) → ℝ) (dt : ℝ)
      (ρ_prev ρ_curr ρ_next : Grid2D 4 → ℝ),
      IsInteractionKernel 2 J ∧
      0 < dt ∧
      (∀ p : Grid2D 4, |ρ_prev p| ≤ 1) ∧
      (∀ p : Grid2D 4, |ρ_curr p| ≤ 1) ∧
      (∀ p : Grid2D 4, |ρ_next p| ≤ 1) ∧
      IsSchemeStep 1 dt (1 / 2) ginzburgLandauConvexDeriv ginzburgLandauConcaveDeriv
        (pointSamplePeriodicKernel 4 (1 / 2) J) ρ_prev ρ_curr ∧
      IsSchemeStep 1 dt (1 / 2) ginzburgLandauConvexDeriv ginzburgLandauConcaveDeriv
        (pointSamplePeriodicKernel 4 (1 / 2) J) ρ_curr ρ_next ∧
      (discreteL2Norm (1 / 2) (ρ_next - ρ_curr)) ^ 2 <
        pseudoEnergy (1 / 2) ginzburgLandauConvex ginzburgLandauConcavePart
          (pointSamplePeriodicKernel 4 (1 / 2) J) ρ_next ρ_curr -
        pseudoEnergy (1 / 2) ginzburgLandauConvex ginzburgLandauConcavePart
          (pointSamplePeriodicKernel 4 (1 / 2) J) ρ_curr ρ_prev := by
  set Z : ℝ := ∫ y, ringUnnorm2D y
  have hZ_pos : 0 < Z := integral_ringUnnorm2D_pos
  have hZ_le : Z ≤ 17 / 20 := integral_ringUnnorm2D_le
  have hZinv_gt : 1 < Z⁻¹ := by
    rw [one_lt_inv₀ hZ_pos]
    linarith
  set dt : ℝ := 1 / (32 * (2 * Z⁻¹ - 1))
  have hdt_pos : 0 < dt := by
    have hden : 0 < 32 * (2 * Z⁻¹ - 1) := by linarith
    exact div_pos one_pos hden
  set J_pt := pointSamplePeriodicKernel 4 (1 / 2) ringKernel2D
  refine ⟨ringKernel2D, dt, checkerboard4, wellMixedState 4, wellMixedState 4,
    isInteractionKernel_ringKernel2D, hdt_pos, checkerboard4_abs_le_one,
    abs_wellMixedState_le_one 4, abs_wellMixedState_le_one 4, ?_,
    wellMixed_ginzburgLandau_schemeStep J_pt, ?_⟩
  · rw [isSchemeStep_iff]
    intro p
    set w := discreteChemPot (1 / 2) ginzburgLandauConvexDeriv ginzburgLandauConcaveDeriv
      J_pt (wellMixedState 4) checkerboard4
    have hw_eq : ∀ q : Grid2D 4, w q = (2 * Z⁻¹ - 1) * checkerboard4 q := fun q ↦ by
      dsimp only [w, J_pt]
      rw [discreteChemPot_def, wellMixedState_def, ginzburgLandauConvexDeriv_def,
        ginzburgLandauConcaveDeriv_def, circConv_pointSample_ringKernel2D_checkerboard4]
      ring
    have hmob : splitMobility 1 0 0 = 1 := by simp [splitMobility_def, posPart_def]
    have hup : ∀ u : ℝ, upwindFlux 1 0 0 u = u := fun u ↦ by
      simp [upwindFlux_def, hmob, posPart_add_negPart]
    have hvx : velX (1 / 2) w p = 4 * w p := by
      rw [velX_def, hw_eq (shiftX p), hw_eq p, checkerboard4_shiftX]
      ring
    have hvx_inv : velX (1 / 2) w (shiftXInv p) = -4 * w p := by
      rw [velX_def, shiftX_shiftXInv, hw_eq (shiftXInv p), hw_eq p, checkerboard4_shiftXInv]
      ring
    have hvy : velY (1 / 2) w p = 4 * w p := by
      rw [velY_def, hw_eq (shiftY p), hw_eq p, checkerboard4_shiftY]
      ring
    have hvy_inv : velY (1 / 2) w (shiftYInv p) = -4 * w p := by
      rw [velY_def, shiftY_shiftYInv, hw_eq (shiftYInv p), hw_eq p, checkerboard4_shiftYInv]
      ring
    have hdiv : fluxDiv 1 (1 / 2) (wellMixedState 4) w p = 32 * w p := by
      have h0 : ∀ q : Grid2D 4, wellMixedState 4 q = 0 := wellMixedState_def 4
      simp only [fluxDiv_def, fluxX_def, fluxY_def, h0, hup, hvx, hvx_inv, hvy, hvy_inv]
      ring
    rw [hdiv, hw_eq p]
    simp only [wellMixedState_def, dt]
    field_simp
    ring
  · have hnorm_zero : (discreteL2Norm (1 / 2) (wellMixedState 4 - wellMixedState 4)) ^ 2 = 0 := by
      simp
    have hself : pseudoEnergy (1 / 2) ginzburgLandauConvex ginzburgLandauConcavePart
        J_pt (wellMixedState 4) (wellMixedState 4) =
        discreteFreeEnergy (1 / 2) ginzburgLandauConvex ginzburgLandauConcavePart
          J_pt (wellMixedState 4) := by
      simp [pseudoEnergy_def]
    have hzero_sub : wellMixedState 4 - checkerboard4 = -checkerboard4 := by
      ext q
      simp [wellMixedState_def]
    have hprev : pseudoEnergy (1 / 2) ginzburgLandauConvex ginzburgLandauConcavePart
        J_pt (wellMixedState 4) checkerboard4 =
        discreteFreeEnergy (1 / 2) ginzburgLandauConvex ginzburgLandauConcavePart
          J_pt (wellMixedState 4) + (discreteL2Norm (1 / 2) (-checkerboard4)) ^ 2 +
          discreteInner (1 / 2) (circConv (1 / 2) J_pt (-checkerboard4)) (-checkerboard4) := by
      rw [pseudoEnergy_def, hzero_sub]
    have hinner_cb : discreteInner (1 / 2) checkerboard4 checkerboard4 = 4 := by
      rw [discreteInner_def]
      have hsum : ∑ p : Grid2D 4, checkerboard4 p * checkerboard4 p = 16 := by
        have hsq1 : ∀ p : Grid2D 4, checkerboard4 p * checkerboard4 p = 1 := fun p ↦ by
          simpa [sq] using checkerboard4_sq p
        simp [hsq1]
      rw [hsum]
      norm_num
    have hconv_cb : discreteInner (1 / 2) (circConv (1 / 2) J_pt (-checkerboard4))
        (-checkerboard4) = -4 * Z⁻¹ := by
      rw [circConv_neg, discreteInner_neg_left, discreteInner_neg_right, neg_neg]
      have hconv_eq : circConv (1 / 2) J_pt checkerboard4 = (-Z⁻¹) • checkerboard4 := by
        ext p
        exact circConv_pointSample_ringKernel2D_checkerboard4 p
      rw [hconv_eq, discreteInner_smul_left, hinner_cb]
      ring
    rw [hnorm_zero, hself, hprev, hconv_cb, discreteL2Norm_neg, discreteL2Norm_sq, hinner_cb]
    linarith

/-- Non-vacuity witness for Theorem 3.2 (`IsSchemeStep.pseudoEnergy_sub_le_of_cellAvg`) on
non-stationary initial data. -/
theorem exists_cellAvg_ginzburgLandau_pseudoEnergy_sub_le :
    ∃ (N : ℕ) (_ : NeZero N) (β dt h : ℝ) (J_cont : EuclideanSpace ℝ (Fin 2) → ℝ)
      (ρ_prev ρ_curr ρ_next : Grid2D N → ℝ),
      0 ≤ β ∧ 0 < dt ∧ 0 < h ∧ 2 ≤ N * h ∧
      IsInteractionKernel 2 J_cont ∧
      IsSchemeStep β dt h ginzburgLandauConvexDeriv ginzburgLandauConcaveDeriv
        (cellAvgPeriodicKernel N h J_cont) ρ_curr ρ_next ∧
      pseudoEnergy h ginzburgLandauConvex ginzburgLandauConcavePart
          (cellAvgPeriodicKernel N h J_cont) ρ_next ρ_curr -
        pseudoEnergy h ginzburgLandauConvex ginzburgLandauConcavePart
          (cellAvgPeriodicKernel N h J_cont) ρ_curr ρ_prev ≤
        (discreteL2Norm h (ρ_next - ρ_curr)) ^ 2 := by
  let ρ_curr : Grid2D 2 → ℝ := fun p ↦ if p = (0, 0) then 1 / 2 else 0
  have hbdd : ∀ p : Grid2D 2, |ρ_curr p| ≤ 1 := fun p ↦ by
    dsimp [ρ_curr]; split_ifs <;> norm_num
  obtain ⟨ρ_next, _, hstep⟩ := exists_ginzburgLandau_schemeStep (N := 2)
    (by norm_num : (0 : ℝ) ≤ 1) one_pos one_pos
    (cellAvgPeriodicKernel 2 1 stdRadialKernel2D) hbdd
  refine ⟨2, inferInstance, 1, 1, 1, stdRadialKernel2D, ρ_curr, ρ_curr, ρ_next,
    by norm_num, one_pos, one_pos, by norm_num, isInteractionKernel_stdRadialKernel2D, hstep, ?_⟩
  exact hstep.pseudoEnergy_sub_le_of_cellAvg (by norm_num) one_pos one_pos (by norm_num)
    isInteractionKernel_stdRadialKernel2D convexOn_ginzburgLandauConvex
    convexOn_ginzburgLandauConcavePart (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)
    (fun p ↦ hasDerivAt_ginzburgLandauConvex (ρ_next p))
    (fun p ↦ hasDerivAt_ginzburgLandauConcavePart (ρ_curr p))

/-- Non-vacuity witness for Remark 3.1 / Theorem 3.3 (`IsSemiDiscreteStep` and
`semiDiscrete_deriv_freeEnergy_nonpos`). -/
theorem exists_semiDiscrete_ginzburgLandau_dissipation :
    ∃ (N : ℕ) (_ : NeZero N) (β h t : ℝ) (f f' : ℝ → ℝ)
      (J : Grid2D N → ℝ) (ρ ρ' : ℝ → Grid2D N → ℝ),
      0 ≤ β ∧ IsSymmetricKernel J ∧
      (∀ p : Grid2D N, HasDerivAt (fun s ↦ ρ s p) (ρ' t p) t) ∧
      (∀ p : Grid2D N, HasDerivAt f (f' (ρ t p)) (ρ t p)) ∧
      IsSemiDiscreteStep β h f' J (ρ t) (ρ' t) ∧
      deriv (fun s ↦ semiDiscreteFreeEnergy h f J (ρ s)) t ≤ 0 := by
  let f := ginzburgLandauPotential
  let f' := fun r : ℝ ↦ ginzburgLandauConvexDeriv r - ginzburgLandauConcaveDeriv r
  let J := cellAvgPeriodicKernel 2 1 stdRadialKernel2D
  let ρ₀ : Grid2D 2 → ℝ := fun p ↦ if p = (0, 0) then 1 / 2 else 0
  let v : Grid2D 2 → ℝ := fun p ↦ -fluxDiv 1 1 ρ₀ (semiDiscreteChemPot 1 f' J ρ₀) p
  let ρ : ℝ → Grid2D 2 → ℝ := fun s p ↦ ρ₀ p + s * v p
  let ρ' : ℝ → Grid2D 2 → ℝ := fun _ p ↦ v p
  have hJ := isInteractionKernel_stdRadialKernel2D
  have hsymm : IsSymmetricKernel J :=
    isSymmetricKernel_cellAvgPeriodicKernel one_pos (by norm_num) hJ.support_subset hJ.even
  have hρ_deriv : ∀ p : Grid2D 2, HasDerivAt (fun s ↦ ρ s p) (ρ' 0 p) 0 := fun p ↦ by
    simpa [ρ, ρ'] using ((hasDerivAt_id (0 : ℝ)).mul_const (v p)).const_add (ρ₀ p)
  have hf_deriv : ∀ p : Grid2D 2, HasDerivAt f (f' (ρ 0 p)) (ρ 0 p) := fun p ↦
    hasDerivAt_ginzburgLandauPotential (ρ 0 p)
  have hsemi : IsSemiDiscreteStep 1 1 f' J (ρ 0) (ρ' 0) := by
    rw [isSemiDiscreteStep_iff]
    intro p
    simp [ρ, ρ', v]
  refine ⟨2, inferInstance, 1, 1, 0, f, f', J, ρ, ρ',
    by norm_num, hsymm, hρ_deriv, hf_deriv, hsemi, ?_⟩
  exact semiDiscrete_deriv_freeEnergy_nonpos (by norm_num) hsymm hρ_deriv hf_deriv hsemi

end PointSampleCounterexample

end Papers.arxiv_2404_03990
