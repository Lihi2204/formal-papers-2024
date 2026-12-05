module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Melander, Wojciech Laskowski,
   Spencer J. Sherwin, and Allan P. Engsig-Karup, "A p-Multigrid Accelerated Nodal Spectral
   Element Method for Free-Surface Incompressible Navier-Stokes Model of Nonlinear Water
   Waves", arXiv:2411.14977 (2024-11-22), https://arxiv.org/abs/2411.14977v1. Original paper
   copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and derivations translated and formalized in Lean 4 (licensed under Apache-2.0);
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.ContDiff.GlueHalfLine
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Wave Benchmarks, $O(n)$ Geometric $p$-Multigrid Scalability, and Relaxation Zones

Formalization of Section 6 and Appendix A of
Melander, Laskowski, Sherwin, and Engsig-Karup (`arXiv:2411.14977`, lines 684–846):

1. **Model verification $L^\infty$ error metric (`linfError`) and Battjes steepness
   (`battjesMaxSteepness`)**: guarded supremum norm on nonempty bounded sets, strict monotonicity,
   positivity, and certified numerical enclosures for shallow (`kh = 0.5`), bar (`kh = 0.67`),
   multigrid (`kh = 1`), intermediate (`kh = 2`), and deep (`kh = 2π`) water regimes.
2. **Exact linear Airy progressive wave solution (`airyPotential`, `airyVelX`, `airyVelZ`,
   `airySurface`)**: exact verification of the Laplace equation, incompressibility, bottom
   impermeability, and linearized kinematic and dynamic free-surface boundary conditions under the
   Airy dispersion relation $\omega^2 = g k \tanh(k h)$.
3. **Submerged bar parameters and $O(n)$ geometric $p$-multigrid complexity**: concrete spectral
   element configurations (`SemMesh`, `SubmergedBarParams`, `submergedBarParams`,
   `multigridTableMesh`) and instantiations of `Matrix.IsGeometricCoarsening` and
   `Matrix.vCycleWork` for isotropic $p$-coarsening (both element-local and global $C^0$ DOFs)
   and anisotropic semi-coarsening.
4. **Generation and absorption relaxation zones (`genPoly`, `absPoly`, `relaxedSolution`,
   `gammaGen`, `gammaAbs`, `zoneCoord`, `relaxCoord`)**: partition of unity on $(-\infty, 0)$,
   $[0, 1]$-range bounds, $C^1$ smoothness across $x = 0$, $C^4$ smoothness at $x = 25$, and
   continuity at $x = 35$.

## Main declarations (in `Papers.arxiv_2411_14977`)

- `linfError`, `linfError_nonneg`, `abs_sub_le_linfError`, `linfError_le_iff`,
  `linfError_eq_zero_iff`, `linfError_self`, `linfError_comm`.
- `battjesMaxSteepness`, `battjesMaxSteepness_pos`, `battjesMaxSteepness_strictMono`,
  `battjesMaxSteepness_lt_upper`, `battjesMaxSteepness_half_bounds`,
  `battjesMaxSteepness_bar_bounds`, `battjesMaxSteepness_one_bounds`,
  `thirty_percent_battjesMaxSteepness_one_bounds`, `thirty_percent_battjesMaxSteepness_one_lt`,
  `battjesMaxSteepness_two_bounds`, `battjesMaxSteepness_two_pi_bounds`.
- `airyPotential`, `airyVelX`, `airyVelZ`, `airySurface`, `airy_incompressible`,
  `airyPotential_laplace`, `airyVelZ_bottom`, `airy_kinematic_bc`, `airy_dynamic_bc`.
- `SemMesh`, `SubmergedBarParams`, `submergedBarParams`, `multigridTableMesh`, `semLocalDofs`,
  `semGlobalDofs`, `semSemiCoarseDofs`, `isGeometricCoarsening_semLocalDofs`,
  `isGeometricCoarsening_semGlobalDofs`, `isGeometricCoarsening_semSemiCoarseDofs`,
  `vCycleWork_semLocalDofs_le`, `vCycleWork_semGlobalDofs_le`, `vCycleWork_semSemiCoarseDofs_le`,
  `vCycleWork_submergedBar_le`, `vCycleWork_nxScaling_le`, `vCycleWork_pxScaling_le`.
- `genPoly`, `absPoly`, `relaxedSolution`, `gammaGen`, `gammaAbs`, `zoneCoord`, `relaxCoord`,
  `genPoly_add_symm`, `genPoly_zero`, `genPoly_one`, `hasDerivAt_genPoly`, `deriv_genPoly_zero`,
  `deriv_genPoly_one`, `genPoly_mem_Icc`, `absPoly_zero`, `absPoly_one`,
  `iteratedDeriv_absPoly_one_eq_zero`, `absPoly_mem_Icc`, `gammaAbs_add_gammaGen_of_neg`,
  `contDiffAt_gammaGen_zero`, `contDiffAt_gammaAbs_zero`, `contDiffAt_gammaAbs_twentyFive`,
  `continuousAt_gammaAbs_thirtyFive`, `continuousAt_gammaGen_thirtyFive`,
  `contDiffAt_gammaGen_relaxCoord_zero`, `contDiffAt_gammaAbs_relaxCoord_zero`,
  `contDiffAt_gammaAbs_relaxCoord_twentyFive`, `continuous_gammaGen_relaxCoord`,
  `continuous_gammaAbs_relaxCoord`.

## Source correspondence

- `sn-article.tex`:
  - Section 6.1 (`\label{sec:res}`, lines 685–731): `linfError` (Eq (65)), `battjesMaxSteepness`
    (Eq (66)), and the linear Airy progressive wave verification (`airyPotential`, `airyVelX`,
    `airyVelZ`, `airySurface`).
  - Section 6.2 (`\label{sec:bar}`, lines 733–774): `SemMesh`, `SubmergedBarParams`,
    `submergedBarParams`, and `submergedBarParams_steepness_lt_battjes`.
  - Section 6.3 (`lines 776–803`, Table 1): `multigridTableMesh`,
    `isGeometricCoarsening_semLocalDofs`, `isGeometricCoarsening_semGlobalDofs`,
    `isGeometricCoarsening_semSemiCoarseDofs`, `vCycleWork_semLocalDofs_le`,
    `vCycleWork_semGlobalDofs_le`, `vCycleWork_semSemiCoarseDofs_le`,
    `vCycleWork_nxScaling_le`, `vCycleWork_pxScaling_le`.
  - Appendix A (`\label{app:waveZones}`, lines 813–845): `relaxedSolution` (Eq (67)), `gammaGen`
    (Eq (68a)), `gammaAbs` (Eq (68b)), `genPoly` (Eq (69a)), `absPoly` (Eq (69b)), and
    interface regularity (`contDiffAt_gammaGen_zero`, `contDiffAt_gammaAbs_zero`,
    `contDiffAt_gammaAbs_twentyFive`, `continuousAt_gammaAbs_thirtyFive`,
    `continuousAt_gammaGen_thirtyFive`).

## Formalization Notes

- **Section 6.3 (`sn-article.tex` line 777)**: At $k h = 1$, Battjes' maximum steepness formula
  Eq (66) (`line 692`) evaluates to `0.30 * battjesMaxSteepness 1 < 0.0299 < 0.0301`
  (approximately `0.02982`), whereas line 777 lists `0.0301` as the `30%` steepness value
  (`thirty_percent_battjesMaxSteepness_one_lt`,
  `thirty_percent_battjesMaxSteepness_one_bounds`).
- **Section 6.2 (`sn-article.tex` line 737)**: For the submerged-bar test with wavelength
  $L = 3.74\text{ m}$ and dimensionless depth $k h = 0.67$, line 737 prints period
  $T = 0.02\text{ s}$ (matching the adjacent wave height $H = 0.02\text{ m}$). Under linear
  Airy dispersion $\omega^2 = g k \tanh(k h)$ with $g = 9.81\text{ m/s}^2$, $T = 0.02\text{ s}$
  violates the dispersion relation (`submergedBar_reported_period_dispersion_discrepancy`),
  whereas the dispersion period satisfies `2.0 < T < 2.04`
  (`airyDispersion_submergedBar_period_bounds`, consistent with the $2.02\text{ s}$
  Beji–Battjes benchmark).
-/

@[expose] public section

namespace Papers.arxiv_2411_14977

/-! ### 1. Model verification $L^\infty$ error metric (Section 6.1, Eq (65)) -/

section LInfError

/-- Uniform $L^\infty$ verification error `‖u - u_e‖_∞ = sup_{x ∈ S} |u x - ue x|` over a sample
or domain set `S : Set E`. Callers pass `S.Nonempty` and `BddAbove` hypotheses to guard `sSup`
against totalized `0` defaults. -/
noncomputable def linfError {E : Type*} (u ue : E → ℝ) (S : Set E) : ℝ :=
  sSup ((fun x ↦ |u x - ue x|) '' S)

/-- Definitional expansion of `Papers.arxiv_2411_14977.linfError`. -/
theorem linfError_def {E : Type*} (u ue : E → ℝ) (S : Set E) :
    linfError u ue S = sSup ((fun x ↦ |u x - ue x|) '' S) := rfl

/-- The $L^\infty$ error `linfError u ue S` is always nonnegative. -/
theorem linfError_nonneg {E : Type*} (u ue : E → ℝ) (S : Set E) :
    0 ≤ linfError u ue S :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _

/-- Pointwise error bound `|u x - ue x| ≤ linfError u ue S` for `x ∈ S`, guarded by boundedness
above of the pointwise errors on `S`. -/
theorem abs_sub_le_linfError {E : Type*} {u ue : E → ℝ} {S : Set E}
    (hBdd : BddAbove ((fun x ↦ |u x - ue x|) '' S)) {x : E} (hx : x ∈ S) :
    |u x - ue x| ≤ linfError u ue S :=
  le_csSup hBdd ⟨x, hx, rfl⟩

/-- Uniform-bound characterization `linfError u ue S ≤ ε ↔ ∀ x ∈ S, |u x - ue x| ≤ ε` on a
nonempty set `S` with bounded pointwise errors. -/
theorem linfError_le_iff {E : Type*} {u ue : E → ℝ} {S : Set E} (hNe : S.Nonempty)
    (hBdd : BddAbove ((fun x ↦ |u x - ue x|) '' S)) {ε : ℝ} :
    linfError u ue S ≤ ε ↔ ∀ x ∈ S, |u x - ue x| ≤ ε :=
  ⟨fun h _ hx ↦ (abs_sub_le_linfError hBdd hx).trans h,
    fun h ↦ csSup_le (hNe.image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ h x hx⟩

/-- Zero-error characterization `linfError u ue S = 0 ↔ ∀ x ∈ S, u x = ue x` on a nonempty set
`S` with bounded pointwise errors. -/
theorem linfError_eq_zero_iff {E : Type*} {u ue : E → ℝ} {S : Set E} (hNe : S.Nonempty)
    (hBdd : BddAbove ((fun x ↦ |u x - ue x|) '' S)) :
    linfError u ue S = 0 ↔ ∀ x ∈ S, u x = ue x := by
  rw [le_antisymm_iff, and_iff_left (linfError_nonneg u ue S), linfError_le_iff hNe hBdd]
  simp [sub_eq_zero]

/-- Self-comparison yields zero $L^\infty$ error. -/
@[simp, grind =]
theorem linfError_self {E : Type*} (u : E → ℝ) (S : Set E) :
    linfError u u S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hNe
  · simp [linfError_def]
  · refine le_antisymm ?_ (linfError_nonneg u u S)
    exact csSup_le (hNe.image _) fun _ ⟨x, _, hy⟩ ↦ by simp [← hy]

/-- Symmetry of `linfError` in `u` and `ue`. -/
theorem linfError_comm {E : Type*} (u ue : E → ℝ) (S : Set E) :
    linfError u ue S = linfError ue u S := by
  simp only [linfError_def, abs_sub_comm]

end LInfError

/-! ### 2. Battjes maximum wave steepness (Section 6.1, Eq (66)) -/

section BattjesSteepness

/-- Battjes breaking-limit wave steepness `(H / L)_max = 0.1401 * tanh (0.8863 * kh)`
(Eq (66), line 692). -/
noncomputable def battjesMaxSteepness (kh : ℝ) : ℝ :=
  0.1401 * Real.tanh (0.8863 * kh)

/-- Definitional expansion of `Papers.arxiv_2411_14977.battjesMaxSteepness`. -/
theorem battjesMaxSteepness_def (kh : ℝ) :
    battjesMaxSteepness kh = 0.1401 * Real.tanh (0.8863 * kh) := rfl

/-- At `kh = 0`, `battjesMaxSteepness 0 = 0`. -/
@[simp, grind =]
theorem battjesMaxSteepness_zero : battjesMaxSteepness 0 = 0 := by
  simp [battjesMaxSteepness_def]

/-- Odd parity of `battjesMaxSteepness`. -/
theorem battjesMaxSteepness_neg (kh : ℝ) :
    battjesMaxSteepness (-kh) = -battjesMaxSteepness kh := by
  simp [battjesMaxSteepness_def, Real.tanh_neg]

/-- `battjesMaxSteepness` is strictly monotone on `ℝ`. -/
theorem battjesMaxSteepness_strictMono : StrictMono battjesMaxSteepness := by
  intro a b hab
  rw [battjesMaxSteepness_def, battjesMaxSteepness_def]
  exact mul_lt_mul_of_pos_left (Real.tanh_strictMono (by linarith)) (by norm_num)

/-- Positivity of `battjesMaxSteepness kh` for positive dimensionless depth `0 < kh`. -/
theorem battjesMaxSteepness_pos {kh : ℝ} (hkh : 0 < kh) :
    0 < battjesMaxSteepness kh := by
  simpa only [battjesMaxSteepness_zero] using battjesMaxSteepness_strictMono hkh

/-- Deep-water asymptotic upper bound `battjesMaxSteepness kh < 0.1401` for all `kh : ℝ`. -/
theorem battjesMaxSteepness_lt_upper (kh : ℝ) :
    battjesMaxSteepness kh < 0.1401 := by
  rw [battjesMaxSteepness_def]
  simpa only [mul_one] using mul_lt_mul_of_pos_left (Real.tanh_lt_one (0.8863 * kh)) (by norm_num)

/-- Lower bound `-0.1401 < battjesMaxSteepness kh` for all `kh : ℝ`. -/
theorem neg_upper_lt_battjesMaxSteepness (kh : ℝ) :
    -0.1401 < battjesMaxSteepness kh := by
  rw [battjesMaxSteepness_def]
  have h := mul_lt_mul_of_pos_left (Real.neg_one_lt_tanh (0.8863 * kh))
    (by norm_num : (0 : ℝ) < 0.1401)
  linarith

private lemma tanh_bounds_of_exp_bounds {x lo hi : ℝ} (hlo_pos : 0 < lo) (hlo : lo ≤ Real.exp x)
    (hhi : Real.exp x ≤ hi) :
    (lo ^ 2 - 1) / (lo ^ 2 + 1) ≤ Real.tanh x ∧ Real.tanh x ≤ (hi ^ 2 - 1) / (hi ^ 2 + 1) := by
  have ht2 : Real.tanh x = 1 - 2 / (Real.exp x ^ 2 + 1) := by
    rw [Real.tanh_eq, Real.exp_neg]
    have hx := (Real.exp_pos x).ne'
    have hd : Real.exp x ^ 2 + 1 ≠ 0 := by positivity
    field_simp; ring
  have hsq_lo : lo ^ 2 ≤ Real.exp x ^ 2 := by nlinarith [Real.exp_pos x]
  have hsq_hi : Real.exp x ^ 2 ≤ hi ^ 2 := by nlinarith [Real.exp_pos x]
  rw [ht2]
  constructor
  · have hdiv : 2 / (Real.exp x ^ 2 + 1) ≤ 2 / (lo ^ 2 + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hrew : (lo ^ 2 - 1) / (lo ^ 2 + 1) = 1 - 2 / (lo ^ 2 + 1) := by
      have : lo ^ 2 + 1 ≠ 0 := by positivity
      field_simp; ring
    linarith
  · have hdiv : 2 / (hi ^ 2 + 1) ≤ 2 / (Real.exp x ^ 2 + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hrew : (hi ^ 2 - 1) / (hi ^ 2 + 1) = 1 - 2 / (hi ^ 2 + 1) := by
      have : hi ^ 2 + 1 ≠ 0 := by positivity
      field_simp; ring
    linarith

private lemma exp_bounds_of_unit_interval {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ}
    (hn : 0 < n) :
    (∑ m ∈ Finset.range n, x ^ m / m.factorial) - x ^ n * (n.succ / (n.factorial * n)) ≤
      Real.exp x ∧
      Real.exp x ≤
        (∑ m ∈ Finset.range n, x ^ m / m.factorial) + x ^ n * (n.succ / (n.factorial * n)) := by
  have hxabs : |x| ≤ 1 := by rwa [abs_of_nonneg hx0]
  have hb := Real.exp_bound hxabs hn
  rw [abs_of_nonneg hx0] at hb
  have hpair := abs_sub_le_iff.mp hb
  exact ⟨by linarith [hpair.2], by linarith [hpair.1]⟩

private lemma battjes_bounds_of_unit {kh : ℝ} (harg0 : 0 ≤ 0.8863 * kh)
    (harg1 : 0.8863 * kh ≤ 1) (n : ℕ) (hn : 0 < n) {a b : ℝ}
    (hpos : 0 < ∑ m ∈ Finset.range n, (0.8863 * kh) ^ m / m.factorial -
      (0.8863 * kh) ^ n * (n.succ / (n.factorial * n)))
    (hlo : a < 0.1401 * (((∑ m ∈ Finset.range n, (0.8863 * kh) ^ m / m.factorial -
      (0.8863 * kh) ^ n * (n.succ / (n.factorial * n))) ^ 2 - 1) /
      ((∑ m ∈ Finset.range n, (0.8863 * kh) ^ m / m.factorial -
      (0.8863 * kh) ^ n * (n.succ / (n.factorial * n))) ^ 2 + 1)))
    (hhi : 0.1401 * (((∑ m ∈ Finset.range n, (0.8863 * kh) ^ m / m.factorial +
      (0.8863 * kh) ^ n * (n.succ / (n.factorial * n))) ^ 2 - 1) /
      ((∑ m ∈ Finset.range n, (0.8863 * kh) ^ m / m.factorial +
      (0.8863 * kh) ^ n * (n.succ / (n.factorial * n))) ^ 2 + 1)) < b) :
    a < battjesMaxSteepness kh ∧ battjesMaxSteepness kh < b := by
  have hexp := exp_bounds_of_unit_interval harg0 harg1 hn
  have ht := tanh_bounds_of_exp_bounds hpos hexp.1 hexp.2
  rw [battjesMaxSteepness_def]
  constructor <;> nlinarith

/-- Shallow-water steepness enclosure (`kh = 0.5`): `0.0583 < battjesMaxSteepness 0.5 < 0.0584`. -/
theorem battjesMaxSteepness_half_bounds :
    0.0583 < battjesMaxSteepness 0.5 ∧ battjesMaxSteepness 0.5 < 0.0584 := by
  refine battjes_bounds_of_unit (by norm_num) (by norm_num) 6 (by decide) ?_ ?_ ?_ <;>
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Submerged-bar steepness enclosure (`kh = 0.67`):
`0.0746 < battjesMaxSteepness 0.67 < 0.0747`. -/
theorem battjesMaxSteepness_bar_bounds :
    0.0746 < battjesMaxSteepness 0.67 ∧ battjesMaxSteepness 0.67 < 0.0747 := by
  refine battjes_bounds_of_unit (by norm_num) (by norm_num) 6 (by decide) ?_ ?_ ?_ <;>
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Multigrid-benchmark steepness enclosure (`kh = 1`):
`0.0994 < battjesMaxSteepness 1 < 0.0995`. -/
theorem battjesMaxSteepness_one_bounds :
    0.0994 < battjesMaxSteepness 1 ∧ battjesMaxSteepness 1 < 0.0995 := by
  refine battjes_bounds_of_unit (by norm_num) (by norm_num) 7 (by decide) ?_ ?_ ?_ <;>
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Thirty percent of Battjes maximum steepness at `kh = 1`:
`0.0298 < 0.30 * battjesMaxSteepness 1 < 0.0299`. -/
theorem thirty_percent_battjesMaxSteepness_one_bounds :
    0.0298 < 0.30 * battjesMaxSteepness 1 ∧ 0.30 * battjesMaxSteepness 1 < 0.0299 := by
  obtain ⟨hlo, hhi⟩ := battjesMaxSteepness_one_bounds
  constructor <;> linarith

/-- Discrepancy witness for Section 6.3 (`line 777`): `0.30 * battjesMaxSteepness 1 < 0.0301`. -/
theorem thirty_percent_battjesMaxSteepness_one_lt :
    0.30 * battjesMaxSteepness 1 < 0.0301 :=
  thirty_percent_battjesMaxSteepness_one_bounds.2.trans (by norm_num)

/-- Intermediate-water steepness enclosure (`kh = 2`):
`0.1322 < battjesMaxSteepness 2 < 0.1323`. -/
theorem battjesMaxSteepness_two_bounds :
    0.1322 < battjesMaxSteepness 2 ∧ battjesMaxSteepness 2 < 0.1323 := by
  have hexp1 := exp_bounds_of_unit_interval (x := 0.8863) (by norm_num) (by norm_num)
    (n := 6) (by decide)
  set lo1 := (∑ m ∈ Finset.range 6, (0.8863 : ℝ) ^ m / m.factorial) -
    (0.8863 : ℝ) ^ 6 * ((6 : ℕ).succ / ((6 : ℕ).factorial * (6 : ℕ)))
  set hi1 := (∑ m ∈ Finset.range 6, (0.8863 : ℝ) ^ m / m.factorial) +
    (0.8863 : ℝ) ^ 6 * ((6 : ℕ).succ / ((6 : ℕ).factorial * (6 : ℕ)))
  have hlo1_pos : 0 < lo1 := by norm_num [lo1, Finset.sum_range_succ, Nat.factorial]
  have hexp2_eq : Real.exp (0.8863 * 2) = Real.exp 0.8863 ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hexp2_lo : lo1 ^ 2 ≤ Real.exp (0.8863 * 2) := by
    rw [hexp2_eq]; exact pow_le_pow_left₀ hlo1_pos.le hexp1.1 2
  have hexp2_hi : Real.exp (0.8863 * 2) ≤ hi1 ^ 2 := by
    rw [hexp2_eq]; exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1.2 2
  have ht := tanh_bounds_of_exp_bounds (pow_pos hlo1_pos 2) hexp2_lo hexp2_hi
  rw [battjesMaxSteepness_def]
  norm_num [lo1, hi1, Finset.sum_range_succ, Nat.factorial] at ht
  constructor <;> linarith

/-- Deep-water steepness enclosure (`kh = 2 * π`):
`0.140095 < battjesMaxSteepness (2 * Real.pi) < 0.1401`. -/
theorem battjesMaxSteepness_two_pi_bounds :
    0.140095 < battjesMaxSteepness (2 * Real.pi) ∧
      battjesMaxSteepness (2 * Real.pi) < 0.1401 := by
  refine ⟨?_, battjesMaxSteepness_lt_upper (2 * Real.pi)⟩
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have harg : (5.5 : ℝ) ≤ 0.8863 * (2 * Real.pi) := by linarith
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (2.7182818283 : ℝ) ^ 11 ≤ Real.exp (2 * 5.5) := by
    have h11 : Real.exp (2 * 5.5) = Real.exp 1 ^ 11 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h11]
    exact pow_le_pow_left₀ (by norm_num) he1.le 11
  have ht55 : Real.tanh 5.5 = 1 - 2 / (Real.exp (2 * 5.5) + 1) := by
    rw [Real.tanh_eq, Real.exp_neg]
    have h2 : Real.exp (2 * 5.5) = Real.exp 5.5 ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have hne : Real.exp 5.5 ≠ 0 := (Real.exp_pos _).ne'
    have hne2 : Real.exp 5.5 ^ 2 + 1 ≠ 0 := by positivity
    rw [h2]; field_simp; ring
  have hmono : Real.tanh 5.5 ≤ Real.tanh (0.8863 * (2 * Real.pi)) :=
    Real.tanh_strictMono.monotone harg
  rw [battjesMaxSteepness_def]
  have hnum : (0.140095 : ℝ) < 0.1401 * (1 - 2 / ((2.7182818283 : ℝ) ^ 11 + 1)) := by norm_num
  have hdiv : 2 / (Real.exp (2 * 5.5) + 1) ≤ 2 / ((2.7182818283 : ℝ) ^ 11 + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  nlinarith [ht55, hmono]

end BattjesSteepness

/-! ### 3. Linear Airy progressive wave solution (Section 6.1) -/

section AiryWave

/-- Velocity potential of a linear Airy progressive water wave of amplitude `A`, gravity `g`,
angular frequency `ω`, wavenumber `k`, and still-water depth `h`:
`φ(x, z, t) = (A * g / ω) * (cosh (k * (z + h)) / cosh (k * h)) * sin (k * x - ω * t)`. -/
noncomputable def airyPotential (A g ω k h x z t : ℝ) : ℝ :=
  (A * g / ω) * (Real.cosh (k * (z + h)) / Real.cosh (k * h)) * Real.sin (k * x - ω * t)

/-- Definitional expansion of `Papers.arxiv_2411_14977.airyPotential`. -/
theorem airyPotential_def (A g ω k h x z t : ℝ) :
    airyPotential A g ω k h x z t =
      (A * g / ω) * (Real.cosh (k * (z + h)) / Real.cosh (k * h)) *
        Real.sin (k * x - ω * t) := rfl

/-- Horizontal velocity `u = ∂_x φ` of the linear Airy progressive wave. -/
noncomputable def airyVelX (A g ω k h x z t : ℝ) : ℝ :=
  (A * g / ω) * (Real.cosh (k * (z + h)) / Real.cosh (k * h)) *
    (k * Real.cos (k * x - ω * t))

/-- Definitional expansion of `Papers.arxiv_2411_14977.airyVelX`. -/
theorem airyVelX_def (A g ω k h x z t : ℝ) :
    airyVelX A g ω k h x z t =
      (A * g / ω) * (Real.cosh (k * (z + h)) / Real.cosh (k * h)) *
        (k * Real.cos (k * x - ω * t)) := rfl

/-- Vertical velocity `w = ∂_z φ` of the linear Airy progressive wave. -/
noncomputable def airyVelZ (A g ω k h x z t : ℝ) : ℝ :=
  (A * g / ω) * (k * Real.sinh (k * (z + h)) / Real.cosh (k * h)) *
    Real.sin (k * x - ω * t)

/-- Definitional expansion of `Papers.arxiv_2411_14977.airyVelZ`. -/
theorem airyVelZ_def (A g ω k h x z t : ℝ) :
    airyVelZ A g ω k h x z t =
      (A * g / ω) * (k * Real.sinh (k * (z + h)) / Real.cosh (k * h)) *
        Real.sin (k * x - ω * t) := rfl

/-- Free-surface elevation `η(x, t) = A * cos (k * x - ω * t)` of the linear Airy wave. -/
noncomputable def airySurface (A ω k x t : ℝ) : ℝ :=
  A * Real.cos (k * x - ω * t)

/-- Definitional expansion of `Papers.arxiv_2411_14977.airySurface`. -/
theorem airySurface_def (A ω k x t : ℝ) :
    airySurface A ω k x t = A * Real.cos (k * x - ω * t) := rfl

private lemma hasDerivAt_mul_sub (k c x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ k * s - c) k x := by
  simpa only [mul_one] using (((hasDerivAt_id' x).const_mul k).sub_const c)

private lemma hasDerivAt_mul_add (k c z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ k * (s + c)) k z := by
  simpa only [mul_one] using (((hasDerivAt_id' z).add_const c).const_mul k)

/-- Exact `x`-derivative of `airyPotential`: `∂_x φ = u`. -/
theorem hasDerivAt_airyPotential_x (A g ω k h x z t : ℝ) :
    HasDerivAt (fun x' ↦ airyPotential A g ω k h x' z t)
      (airyVelX A g ω k h x z t) x := by
  have hsin := (hasDerivAt_mul_sub k (ω * t) x).sin.const_mul
    ((A * g / ω) * (Real.cosh (k * (z + h)) / Real.cosh (k * h)))
  rw [show (fun x' ↦ airyPotential A g ω k h x' z t) = _ from
    funext fun x' ↦ airyPotential_def A g ω k h x' z t]
  convert hsin using 1; rw [airyVelX_def]; ring

/-- Pointwise `deriv` identity `deriv (fun x' ↦ airyPotential ... x' z t) x = airyVelX ...`. -/
theorem deriv_airyPotential_x (A g ω k h x z t : ℝ) :
    deriv (fun x' ↦ airyPotential A g ω k h x' z t) x = airyVelX A g ω k h x z t :=
  (hasDerivAt_airyPotential_x A g ω k h x z t).deriv

/-- Exact `z`-derivative of `airyPotential`: `∂_z φ = w`. -/
theorem hasDerivAt_airyPotential_z (A g ω k h x z t : ℝ) :
    HasDerivAt (fun z' ↦ airyPotential A g ω k h x z' t)
      (airyVelZ A g ω k h x z t) z := by
  have hfull := (((hasDerivAt_mul_add k h z).cosh.div_const (Real.cosh (k * h))).const_mul
    (A * g / ω)).mul_const (Real.sin (k * x - ω * t))
  rw [show (fun z' ↦ airyPotential A g ω k h x z' t) = _ from
    funext fun z' ↦ airyPotential_def A g ω k h x z' t]
  convert hfull using 1; rw [airyVelZ_def]; ring

/-- Pointwise `deriv` identity `deriv (fun z' ↦ airyPotential ... x z' t) z = airyVelZ ...`. -/
theorem deriv_airyPotential_z (A g ω k h x z t : ℝ) :
    deriv (fun z' ↦ airyPotential A g ω k h x z' t) z = airyVelZ A g ω k h x z t :=
  (hasDerivAt_airyPotential_z A g ω k h x z t).deriv

/-- Exact `x`-derivative of the horizontal velocity `u`. -/
theorem hasDerivAt_airyVelX_x (A g ω k h x z t : ℝ) :
    HasDerivAt (fun x' ↦ airyVelX A g ω k h x' z t)
      (-(A * g / ω) * (Real.cosh (k * (z + h)) / Real.cosh (k * h)) *
        (k ^ 2 * Real.sin (k * x - ω * t))) x := by
  have hcos := ((hasDerivAt_mul_sub k (ω * t) x).cos.const_mul k).const_mul
    ((A * g / ω) * (Real.cosh (k * (z + h)) / Real.cosh (k * h)))
  rw [show (fun x' ↦ airyVelX A g ω k h x' z t) = _ from
    funext fun x' ↦ airyVelX_def A g ω k h x' z t]
  convert hcos using 1; ring

/-- Exact `z`-derivative of the vertical velocity `w`. -/
theorem hasDerivAt_airyVelZ_z (A g ω k h x z t : ℝ) :
    HasDerivAt (fun z' ↦ airyVelZ A g ω k h x z' t)
      ((A * g / ω) * (k ^ 2 * Real.cosh (k * (z + h)) / Real.cosh (k * h)) *
        Real.sin (k * x - ω * t)) z := by
  have hfull := ((((hasDerivAt_mul_add k h z).sinh.const_mul k).div_const
    (Real.cosh (k * h))).const_mul (A * g / ω)).mul_const (Real.sin (k * x - ω * t))
  rw [show (fun z' ↦ airyVelZ A g ω k h x z' t) = _ from
    funext fun z' ↦ airyVelZ_def A g ω k h x z' t]
  convert hfull using 1; ring

/-- Incompressibility of the linear Airy velocity field: `∂_x u + ∂_z w = 0`. -/
theorem airy_incompressible (A g ω k h x z t : ℝ) :
    deriv (fun x' ↦ airyVelX A g ω k h x' z t) x +
      deriv (fun z' ↦ airyVelZ A g ω k h x z' t) z = 0 := by
  rw [(hasDerivAt_airyVelX_x A g ω k h x z t).deriv,
    (hasDerivAt_airyVelZ_z A g ω k h x z t).deriv]
  ring

/-- Exact Laplace equation for the linear Airy velocity potential: `∂_xx φ + ∂_zz φ = 0`. -/
theorem airyPotential_laplace (A g ω k h x z t : ℝ) :
    deriv (fun x' ↦ deriv (fun x'' ↦ airyPotential A g ω k h x'' z t) x') x +
      deriv (fun z' ↦ deriv (fun z'' ↦ airyPotential A g ω k h x z'' t) z') z = 0 := by
  have hx_eq : (fun x' ↦ deriv (fun x'' ↦ airyPotential A g ω k h x'' z t) x') =
      fun x' ↦ airyVelX A g ω k h x' z t :=
    funext fun x' ↦ deriv_airyPotential_x A g ω k h x' z t
  have hz_eq : (fun z' ↦ deriv (fun z'' ↦ airyPotential A g ω k h x z'' t) z') =
      fun z' ↦ airyVelZ A g ω k h x z' t :=
    funext fun z' ↦ deriv_airyPotential_z A g ω k h x z' t
  rw [hx_eq, hz_eq]
  exact airy_incompressible A g ω k h x z t

/-- Flat-bottom impermeability `w|_{z = -h} = 0`. -/
@[simp, grind =]
theorem airyVelZ_bottom (A g ω k h x t : ℝ) :
    airyVelZ A g ω k h x (-h) t = 0 := by
  simp [airyVelZ_def]

/-- Flat-bottom impermeability written directly via `∂_z φ|_{z = -h} = 0`. -/
theorem airyPotential_deriv_z_bottom (A g ω k h x t : ℝ) :
    deriv (fun z' ↦ airyPotential A g ω k h x z' t) (-h) = 0 := by
  rw [deriv_airyPotential_z, airyVelZ_bottom]

/-- Exact time derivative of the Airy free-surface elevation `η`. -/
theorem hasDerivAt_airySurface_t (A ω k x t : ℝ) :
    HasDerivAt (fun t' ↦ airySurface A ω k x t')
      (A * ω * Real.sin (k * x - ω * t)) t := by
  have harg : HasDerivAt (fun t' : ℝ ↦ k * x - ω * t') (-ω) t := by
    have hid : HasDerivAt (fun t' : ℝ ↦ t') 1 t := hasDerivAt_id t
    simpa only [mul_one] using (hid.const_mul ω).const_sub (k * x)
  have hcos := harg.cos.const_mul A
  have hfn : (fun t' ↦ airySurface A ω k x t') = fun t' ↦ A * Real.cos (k * x - ω * t') :=
    funext fun t' ↦ airySurface_def A ω k x t'
  rw [hfn]
  convert hcos using 1
  ring

/-- Linearized kinematic free-surface boundary condition `∂_t η = w|_{z = 0}` under the linear
Airy dispersion relation `ω^2 = g * k * Real.tanh (k * h)` (with `ω ≠ 0`). -/
theorem airy_kinematic_bc {A g ω k h x t : ℝ} (hω : ω ≠ 0)
    (hdisp : ω ^ 2 = g * k * Real.tanh (k * h)) :
    deriv (fun t' ↦ airySurface A ω k x t') t = airyVelZ A g ω k h x 0 t := by
  rw [(hasDerivAt_airySurface_t A ω k x t).deriv, airyVelZ_def, zero_add]
  have hc : Real.cosh (k * h) ≠ 0 := (Real.cosh_pos _).ne'
  rw [Real.tanh_eq_sinh_div_cosh] at hdisp
  have hdisp' : ω ^ 2 * Real.cosh (k * h) = g * k * Real.sinh (k * h) := by
    have hmul := congrArg (· * Real.cosh (k * h)) hdisp
    simpa only [mul_assoc, div_mul_cancel₀ _ hc] using hmul
  have hkey : g * k * Real.sinh (k * h) / (ω * Real.cosh (k * h)) = ω := by
    field_simp
    linarith [hdisp']
  calc A * ω * Real.sin (k * x - ω * t)
    _ = A * (g * k * Real.sinh (k * h) / (ω * Real.cosh (k * h))) * Real.sin (k * x - ω * t) := by
          rw [hkey]
    _ = (A * g / ω) * (k * Real.sinh (k * h) / Real.cosh (k * h)) * Real.sin (k * x - ω * t) := by
          ring

/-- Linearized kinematic boundary condition expressed directly via `∂_z φ|_{z = 0}`. -/
theorem airyPotential_kinematic_bc {A g ω k h x t : ℝ} (hω : ω ≠ 0)
    (hdisp : ω ^ 2 = g * k * Real.tanh (k * h)) :
    deriv (fun t' ↦ airySurface A ω k x t') t =
      deriv (fun z' ↦ airyPotential A g ω k h x z' t) 0 := by
  rw [deriv_airyPotential_z]
  exact airy_kinematic_bc hω hdisp

/-- Exact time derivative of `airyPotential` at `z = 0`:
`∂_t φ|_{z = 0} = -A * g * cos (k x - ω t)` when `ω ≠ 0`. -/
theorem hasDerivAt_airyPotential_t (A g ω k h x t : ℝ) (hω : ω ≠ 0) :
    HasDerivAt (fun t' ↦ airyPotential A g ω k h x 0 t')
      (-(A * g) * Real.cos (k * x - ω * t)) t := by
  have hc : Real.cosh (k * h) ≠ 0 := (Real.cosh_pos _).ne'
  have harg : HasDerivAt (fun t' : ℝ ↦ k * x - ω * t') (-ω) t := by
    have hid : HasDerivAt (fun t' : ℝ ↦ t') 1 t := hasDerivAt_id t
    simpa only [mul_one] using (hid.const_mul ω).const_sub (k * x)
  have hsin := harg.sin.const_mul ((A * g / ω) * (Real.cosh (k * (0 + h)) / Real.cosh (k * h)))
  have hfn : (fun t' ↦ airyPotential A g ω k h x 0 t') =
      fun t' ↦ (A * g / ω) * (Real.cosh (k * (0 + h)) / Real.cosh (k * h)) *
        Real.sin (k * x - ω * t') :=
    funext fun t' ↦ airyPotential_def A g ω k h x 0 t'
  rw [hfn]
  convert hsin using 1
  simp only [zero_add, div_self hc, mul_one]
  field_simp

/-- Linearized dynamic free-surface boundary condition `∂_t φ|_{z = 0} + g * η = 0` for
`ω ≠ 0`. -/
theorem airy_dynamic_bc {A g ω k h x t : ℝ} (hω : ω ≠ 0) :
    deriv (fun t' ↦ airyPotential A g ω k h x 0 t') t +
      g * airySurface A ω k x t = 0 := by
  rw [(hasDerivAt_airyPotential_t A g ω k h x t hω).deriv, airySurface_def]
  ring

/-- Nonvanishing angular frequency from positive gravity, wavenumber, and depth under the linear
Airy dispersion relation `ω ^ 2 = g * k * Real.tanh (k * h)`. -/
theorem airyDispersion_ne_zero {g ω k h : ℝ} (hg : 0 < g) (hk : 0 < k) (hh : 0 < h)
    (hdisp : ω ^ 2 = g * k * Real.tanh (k * h)) : ω ≠ 0 := by
  have hth : 0 < Real.tanh (k * h) := by
    rw [← Real.tanh_zero]
    exact Real.tanh_strictMono (mul_pos hk hh)
  have hsq : 0 < ω ^ 2 := by
    rw [hdisp]
    exact mul_pos (mul_pos hg hk) hth
  intro h0
  rw [h0, sq, mul_zero] at hsq
  exact lt_irrefl 0 hsq

end AiryWave

/-! ### 4. Submerged bar parameters & $O(n)$ `p`-multigrid scaling (Subsections 6.2–6.3) -/

section MultigridBenchmarks

/-- Rectangular two-dimensional spectral-element mesh parameters `(P, N_x, N_z)`. -/
@[ext]
structure SemMesh where
  /-- Polynomial approximation order `P` per spatial coordinate inside each element. -/
  polyOrder : ℕ
  /-- Number of horizontal spectral elements `N_x`. -/
  nx : ℕ
  /-- Number of vertical spectral elements `N_z`. -/
  nz : ℕ

/-- Total number of spectral elements `N_x * N_z`. -/
def SemMesh.elementCount (m : SemMesh) : ℕ :=
  m.nx * m.nz

/-- Element-local nodal degrees of freedom `N_el * (P + 1)^2`. -/
def SemMesh.localDofCount (m : SemMesh) : ℕ :=
  m.elementCount * (m.polyOrder + 1) ^ 2

/-- Global continuous $C^0$ nodal degrees of freedom `(N_x * P + 1) * (N_z * P + 1)`. -/
def SemMesh.globalDofCount (m : SemMesh) : ℕ :=
  (m.nx * m.polyOrder + 1) * (m.nz * m.polyOrder + 1)

/-- Physical wave and spectral-element discretization parameters for the submerged bar benchmark
(Section 6.2). -/
@[ext]
structure SubmergedBarParams where
  /-- Incident wave height `H` `[m]`. -/
  waveHeight : ℝ
  /-- Incident wavelength `L` `[m]`. -/
  waveLength : ℝ
  /-- Dimensionless water depth `k h`. -/
  relDepth : ℝ
  /-- Spectral-element discretization mesh. -/
  mesh : SemMesh

/-- Wave steepness `H / L` (defined for positive `waveLength`). -/
noncomputable def SubmergedBarParams.steepness (p : SubmergedBarParams) : ℝ :=
  p.waveHeight / p.waveLength

/-- Concrete Beji–Battjes submerged-bar configuration from Section 6.2 (line 737):
`H = 0.02`, `L = 3.74`, `kh = 0.67`, `P = 8`, `Nx = 100`, `Nz = 2`. -/
def submergedBarParams : SubmergedBarParams where
  waveHeight := 0.02
  waveLength := 3.74
  relDepth := 0.67
  mesh := { polyOrder := 8, nx := 100, nz := 2 }

/-- Concrete Table 1 geometric $p$-multigrid mesh from Section 6.3 (line 777):
`P = 8`, `Nx = 102`, `Nz = 2`. -/
def multigridTableMesh : SemMesh where
  polyOrder := 8
  nx := 102
  nz := 2

/-- The submerged-bar benchmark mesh has `200` elements. -/
@[simp, grind =]
theorem submergedBarParams_elementCount : submergedBarParams.mesh.elementCount = 200 := by
  decide

/-- The submerged-bar benchmark mesh has `16200` element-local nodal DOFs. -/
@[simp, grind =]
theorem submergedBarParams_localDofCount : submergedBarParams.mesh.localDofCount = 16200 := by
  decide

/-- The submerged-bar benchmark mesh has `13617` global $C^0$ nodal DOFs. -/
@[simp, grind =]
theorem submergedBarParams_globalDofCount : submergedBarParams.mesh.globalDofCount = 13617 := by
  decide

/-- The Table 1 multigrid mesh has `204` elements, `16524` local DOFs, and `13889` global DOFs. -/
theorem multigridTableMesh_counts :
    multigridTableMesh.elementCount = 204 ∧
      multigridTableMesh.localDofCount = 16524 ∧
      multigridTableMesh.globalDofCount = 13889 := by
  decide

/-- The submerged-bar incident wave (`H = 0.02 m`, `L = 3.74 m`, `kh = 0.67`) is strictly below
the Battjes breaking steepness limit (`0.02 / 3.74 < 0.0746 < battjesMaxSteepness 0.67`). -/
theorem submergedBarParams_steepness_lt_battjes :
    submergedBarParams.steepness < battjesMaxSteepness submergedBarParams.relDepth := by
  have hbar : 0.0746 < battjesMaxSteepness 0.67 := battjesMaxSteepness_bar_bounds.1
  have hst : submergedBarParams.steepness < 0.0746 := by
    simp [SubmergedBarParams.steepness, submergedBarParams]
    norm_num
  simpa [submergedBarParams] using hst.trans hbar

/-- Discrepancy witness for Section 6.2 (`line 737`): the printed period `T = 0.02 s` fails the
linear Airy dispersion relation for `L = 3.74 m`, `kh = 0.67`, and `g = 9.81 m/s^2`. -/
theorem submergedBar_reported_period_dispersion_discrepancy :
    let g : ℝ := 9.81
    let k : ℝ := 2 * Real.pi / submergedBarParams.waveLength
    let ω_rep : ℝ := 2 * Real.pi / 0.02
    g * k * Real.tanh submergedBarParams.relDepth < ω_rep ^ 2 := by
  have hpi_lo : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have ht_lt : Real.tanh submergedBarParams.relDepth < 1 := Real.tanh_lt_one _
  have hL : submergedBarParams.waveLength = 3.74 := rfl
  have hk_lt : 2 * Real.pi / submergedBarParams.waveLength < 2 * 3.15 / 3.74 := by
    rw [hL]
    exact div_lt_div_of_pos_right (by linarith) (by norm_num)
  have hk_pos : 0 < 2 * Real.pi / submergedBarParams.waveLength := by
    rw [hL]; positivity
  have hlhs : 9.81 * (2 * Real.pi / submergedBarParams.waveLength) *
      Real.tanh submergedBarParams.relDepth < 17 := by
    nlinarith
  have hrep : 2 * Real.pi / (0.02 : ℝ) = 100 * Real.pi := by ring
  have h1 : (314 : ℝ) < 2 * Real.pi / (0.02 : ℝ) := by rw [hrep]; linarith
  have hrhs : (90000 : ℝ) < (2 * Real.pi / (0.02 : ℝ)) ^ 2 := by nlinarith
  linarith

/-- Linear Airy dispersion period enclosure for the submerged-bar parameters (`L = 3.74 m`,
`kh = 0.67`, `g = 9.81 m/s^2`): `2.0 < T < 2.04` (consistent with `T = 2.02 s`). -/
theorem airyDispersion_submergedBar_period_bounds {ω : ℝ} (hω : 0 < ω)
    (hdisp : ω ^ 2 = 9.81 * (2 * Real.pi / submergedBarParams.waveLength) *
      Real.tanh submergedBarParams.relDepth) :
    2.0 < 2 * Real.pi / ω ∧ 2 * Real.pi / ω < 2.04 := by
  have hpi_lo : 3.14 < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hexp := exp_bounds_of_unit_interval (x := (0.67 : ℝ)) (by norm_num) (by norm_num)
    (n := 6) (by decide)
  have ht := tanh_bounds_of_exp_bounds (by norm_num [Finset.sum_range_succ, Nat.factorial])
    hexp.1 hexp.2
  norm_num [Finset.sum_range_succ, Nat.factorial] at ht
  have hL : submergedBarParams.waveLength = 3.74 := rfl
  have hrel : submergedBarParams.relDepth = 0.67 := rfl
  rw [hL, hrel] at hdisp
  have hk_lo : 2 * 3.14 / 3.74 < 2 * Real.pi / 3.74 :=
    div_lt_div_of_pos_right (by linarith) (by norm_num)
  have hk_hi : 2 * Real.pi / 3.74 < 2 * 3.15 / 3.74 :=
    div_lt_div_of_pos_right (by linarith) (by norm_num)
  have ht_lo : (0.5848 : ℝ) < Real.tanh 0.67 := by linarith [ht.1]
  have ht_hi : Real.tanh 0.67 < (0.5852 : ℝ) := by linarith [ht.2]
  have ht0 : 0 < Real.tanh 0.67 := by
    rw [← Real.tanh_zero]; exact Real.tanh_strictMono (by norm_num)
  have hlo_sq : (9.55 : ℝ) < ω ^ 2 := by
    rw [hdisp]
    have hmul : 9.81 * (2 * 3.14 / 3.74) * 0.5848 <
        9.81 * (2 * Real.pi / 3.74) * Real.tanh 0.67 := by gcongr
    linarith
  have hhi_sq : ω ^ 2 < (9.76 : ℝ) := by
    rw [hdisp]
    have hmul : 9.81 * (2 * Real.pi / 3.74) * Real.tanh 0.67 <
        9.81 * (2 * 3.15 / 3.74) * 0.5852 := by gcongr
    linarith
  constructor
  · rw [lt_div_iff₀ hω]
    have hsq_gt : (2.0 * ω) ^ 2 < (2 * Real.pi) ^ 2 := by nlinarith
    nlinarith [Real.pi_pos]
  · rw [div_lt_iff₀ hω]
    have hsq_lt : (2 * Real.pi) ^ 2 < (2.04 * ω) ^ 2 := by nlinarith
    nlinarith [Real.pi_pos]

/-- Element-local spectral-element DOF sequence under geometric 2-coarsening of polynomial order
`p_k = 2 ^ (L - k)`: `n k = nel * (2 ^ (L - k) + 1) ^ 2`. -/
def semLocalDofs (nel L k : ℕ) : ℕ :=
  nel * (2 ^ (L - k) + 1) ^ 2

/-- Definitional expansion of `Papers.arxiv_2411_14977.semLocalDofs`. -/
theorem semLocalDofs_def (nel L k : ℕ) :
    semLocalDofs nel L k = nel * (2 ^ (L - k) + 1) ^ 2 := rfl

/-- Global continuous $C^0$ spectral-element DOF sequence on an `nx × nz` grid under geometric
2-coarsening `p_k = 2 ^ (L - k)`: `n k = (nx * 2 ^ (L - k) + 1) * (nz * 2 ^ (L - k) + 1)`. -/
def semGlobalDofs (nx nz L k : ℕ) : ℕ :=
  (nx * 2 ^ (L - k) + 1) * (nz * 2 ^ (L - k) + 1)

/-- Definitional expansion of `Papers.arxiv_2411_14977.semGlobalDofs`. -/
theorem semGlobalDofs_def (nx nz L k : ℕ) :
    semGlobalDofs nx nz L k = (nx * 2 ^ (L - k) + 1) * (nz * 2 ^ (L - k) + 1) := rfl

/-- Anisotropic semi-coarsening element-local DOF sequence for `P_x = 2 ^ (3 + m)` and fixed
`P_z = 8 = 2 ^ 3`: for `k ≤ m`, `p_x` halves down to `8` while `p_z = 8` (`9` nodes); for
`m < k ≤ m + 3`, both orders halve together (`8 → 4 → 2 → 1`). -/
def semSemiCoarseDofs (nel m k : ℕ) : ℕ :=
  if k ≤ m then nel * (2 ^ (3 + m - k) + 1) * 9 else nel * (2 ^ (3 + m - k) + 1) ^ 2

/-- Definitional expansion of `Papers.arxiv_2411_14977.semSemiCoarseDofs`. -/
theorem semSemiCoarseDofs_def (nel m k : ℕ) :
    semSemiCoarseDofs nel m k =
      if k ≤ m then nel * (2 ^ (3 + m - k) + 1) * 9 else nel * (2 ^ (3 + m - k) + 1) ^ 2 := rfl

/-- Element-local spectral-element DOFs satisfy `Matrix.IsGeometricCoarsening 2 L` for every
positive element count `nel > 0` and multigrid depth `L`. -/
theorem isGeometricCoarsening_semLocalDofs {nel : ℕ} (hnel : 0 < nel) (L : ℕ) :
    Matrix.IsGeometricCoarsening 2 L (semLocalDofs nel L) := by
  rw [Matrix.isGeometricCoarsening_iff]
  refine ⟨by norm_num, fun k hk ↦ ?_⟩
  set q : ℕ := 2 ^ (L - (k + 1))
  have hq : 1 ≤ q := Nat.one_le_pow _ 2 (by decide)
  have hpow : 2 ^ (L - k) = 2 * q := by
    have hsub : L - k = (L - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  have hnat : 2 * semLocalDofs nel L (k + 1) < semLocalDofs nel L k := by
    simp only [semLocalDofs_def, hpow]
    change 2 * (nel * (q + 1) ^ 2) < nel * (2 * q + 1) ^ 2
    have hstep : 2 * (q + 1) ^ 2 < (2 * q + 1) ^ 2 := by nlinarith
    have hmul := Nat.mul_lt_mul_of_pos_left hstep hnel
    linarith
  exact_mod_cast hnat

/-- Global continuous $C^0$ spectral-element DOFs satisfy `Matrix.IsGeometricCoarsening 2 L` for
all positive grid counts `nx > 0`, `nz > 0`, and multigrid depth `L`. -/
theorem isGeometricCoarsening_semGlobalDofs {nx nz : ℕ} (hnx : 0 < nx) (hnz : 0 < nz)
    (L : ℕ) :
    Matrix.IsGeometricCoarsening 2 L (semGlobalDofs nx nz L) := by
  rw [Matrix.isGeometricCoarsening_iff]
  refine ⟨by norm_num, fun k hk ↦ ?_⟩
  set q : ℕ := 2 ^ (L - (k + 1))
  have hq : 1 ≤ q := Nat.one_le_pow _ 2 (by decide)
  have hpow : 2 ^ (L - k) = 2 * q := by
    have hsub : L - k = (L - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  have ha : 1 ≤ nx * q := Nat.mul_pos hnx hq
  have hb : 1 ≤ nz * q := Nat.mul_pos hnz hq
  have hnat : 2 * semGlobalDofs nx nz L (k + 1) < semGlobalDofs nx nz L k := by
    simp only [semGlobalDofs_def, hpow]
    change 2 * ((nx * q + 1) * (nz * q + 1)) < (nx * (2 * q) + 1) * (nz * (2 * q) + 1)
    nlinarith
  exact_mod_cast hnat

/-- Anisotropic semi-coarsening DOFs (`P_x = 2 ^ (3 + m)`, `P_z = 8`) satisfy
`Matrix.IsGeometricCoarsening (3 / 2) (m + 3)`. -/
theorem isGeometricCoarsening_semSemiCoarseDofs {nel : ℕ} (hnel : 0 < nel) (m : ℕ) :
    Matrix.IsGeometricCoarsening (3 / 2) (m + 3) (semSemiCoarseDofs nel m) := by
  rw [Matrix.isGeometricCoarsening_iff]
  refine ⟨by norm_num, fun k hk ↦ ?_⟩
  set q : ℕ := 2 ^ (3 + m - (k + 1))
  have hq : 1 ≤ q := Nat.one_le_pow _ 2 (by decide)
  have hpow : 2 ^ (3 + m - k) = 2 * q := by
    have hsub : 3 + m - k = (3 + m - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  have hnelR : (0 : ℝ) < (nel : ℝ) := Nat.cast_pos.mpr hnel
  rcases lt_trichotomy k m with hkm | hkm | hmk
  · have hq8 : 8 ≤ q := by
      have hexp : 3 ≤ 3 + m - (k + 1) := by omega
      calc (8 : ℕ) = 2 ^ 3 := by decide
        _ ≤ 2 ^ (3 + m - (k + 1)) := Nat.pow_le_pow_right (by decide) hexp
    have hk_le : k ≤ m := le_of_lt hkm
    have hk1_le : k + 1 ≤ m := hkm
    simp only [semSemiCoarseDofs_def, hk_le, hk1_le, ↓reduceIte, hpow]
    change (3 / 2 : ℝ) * ((nel * (q + 1) * 9 : ℕ) : ℝ) < ((nel * (2 * q + 1) * 9 : ℕ) : ℝ)
    push_cast
    have hqR : (8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq8
    nlinarith [mul_pos hnelR (show (0 : ℝ) < (2 * (q : ℝ) + 1) * 9 -
      3 / 2 * ((q : ℝ) + 1) * 9 by nlinarith)]
  · subst hkm
    have hq4 : q = 4 := by
      dsimp only [q]
      rw [show 3 + k - (k + 1) = 2 by omega]
      decide
    have hle : k ≤ k := le_rfl
    have hnle : ¬ (k + 1 ≤ k) := by omega
    simp only [semSemiCoarseDofs_def, hle, hnle, ↓reduceIte, hpow, hq4]
    rw [show 3 + k - (k + 1) = 2 by omega]
    norm_num
    linarith
  · have hnle1 : ¬ (k ≤ m) := by omega
    have hnle2 : ¬ (k + 1 ≤ m) := by omega
    simp only [semSemiCoarseDofs_def, hnle1, hnle2, ↓reduceIte, hpow]
    change (3 / 2 : ℝ) * ((nel * (q + 1) ^ 2 : ℕ) : ℝ) < ((nel * (2 * q + 1) ^ 2 : ℕ) : ℝ)
    push_cast
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith [mul_pos hnelR (show (0 : ℝ) < (2 * (q : ℝ) + 1) ^ 2 -
      3 / 2 * ((q : ℝ) + 1) ^ 2 by nlinarith)]

/-- **$O(n)$ V-cycle work complexity for element-local SEM DOFs**: one V-cycle performs at most
`2 * max w_smooth w_coarse * n₀` arithmetic operations. -/
theorem vCycleWork_semLocalDofs_le {nel : ℕ} (hnel : 0 < nel) (L : ℕ) {w_smooth w_coarse : ℝ}
    (hw : 0 ≤ max w_smooth w_coarse) :
    Matrix.vCycleWork L (semLocalDofs nel L) w_smooth w_coarse ≤
      2 * max w_smooth w_coarse * (semLocalDofs nel L 0 : ℝ) :=
  (isGeometricCoarsening_semLocalDofs hnel L).vCycleWork_le_two_mul le_rfl hw

/-- **$O(n)$ V-cycle work complexity for global $C^0$ SEM DOFs**: one V-cycle performs at most
`2 * max w_smooth w_coarse * n₀` arithmetic operations. -/
theorem vCycleWork_semGlobalDofs_le {nx nz : ℕ} (hnx : 0 < nx) (hnz : 0 < nz) (L : ℕ)
    {w_smooth w_coarse : ℝ} (hw : 0 ≤ max w_smooth w_coarse) :
    Matrix.vCycleWork L (semGlobalDofs nx nz L) w_smooth w_coarse ≤
      2 * max w_smooth w_coarse * (semGlobalDofs nx nz L 0 : ℝ) :=
  (isGeometricCoarsening_semGlobalDofs hnx hnz L).vCycleWork_le_two_mul le_rfl hw

/-- **$O(n)$ V-cycle work complexity under anisotropic $p$-multigrid semi-coarsening**
(`P_x = 2 ^ (3 + m)`, `P_z = 8`): one V-cycle performs at most `3 * max w_smooth w_coarse * n₀`
arithmetic operations. -/
theorem vCycleWork_semSemiCoarseDofs_le {nel : ℕ} (hnel : 0 < nel) (m : ℕ)
    {w_smooth w_coarse : ℝ} (hw : 0 ≤ max w_smooth w_coarse) :
    Matrix.vCycleWork (m + 3) (semSemiCoarseDofs nel m) w_smooth w_coarse ≤
      3 * max w_smooth w_coarse * (semSemiCoarseDofs nel m 0 : ℝ) := by
  have hle := (isGeometricCoarsening_semSemiCoarseDofs hnel m).vCycleWork_le hw
  have hfac : ((3 / 2 : ℝ) / ((3 / 2 : ℝ) - 1)) = 3 := by norm_num
  rwa [hfac] at hle

/-- Submerged-bar $O(n)$ V-cycle work bound connecting `submergedBarParams.mesh` directly to
`Matrix.vCycleWork` for both local (`16200`) and global (`13617`) DOFs. -/
theorem vCycleWork_submergedBar_le {w_smooth w_coarse : ℝ} (hw : 0 ≤ max w_smooth w_coarse) :
    Matrix.vCycleWork 3 (semLocalDofs submergedBarParams.mesh.elementCount 3) w_smooth w_coarse ≤
      2 * max w_smooth w_coarse * (submergedBarParams.mesh.localDofCount : ℝ) ∧
    Matrix.vCycleWork 3
        (semGlobalDofs submergedBarParams.mesh.nx submergedBarParams.mesh.nz 3)
        w_smooth w_coarse ≤
      2 * max w_smooth w_coarse * (submergedBarParams.mesh.globalDofCount : ℝ) := by
  have hloc : semLocalDofs submergedBarParams.mesh.elementCount 3 0 =
      submergedBarParams.mesh.localDofCount := by decide
  have hglob : semGlobalDofs submergedBarParams.mesh.nx submergedBarParams.mesh.nz 3 0 =
      submergedBarParams.mesh.globalDofCount := by decide
  have h1 := vCycleWork_semLocalDofs_le (nel := submergedBarParams.mesh.elementCount)
    (by decide) 3 hw
  have h2 := vCycleWork_semGlobalDofs_le (nx := submergedBarParams.mesh.nx)
    (nz := submergedBarParams.mesh.nz) (by decide) (by decide) 3 hw
  rw [hloc] at h1
  rw [hglob] at h2
  exact ⟨h1, h2⟩

/-- Section 6.3 $N_x$-scaling theorem (`P = 8`, `N_z = 2`, arbitrary `N_x > 0`): V-cycle work scales
linearly in the finest-grid DOF count `n₀ = 162 * N_x`. -/
theorem vCycleWork_nxScaling_le {nx : ℕ} (hnx : 0 < nx) {w_smooth w_coarse : ℝ}
    (hw : 0 ≤ max w_smooth w_coarse) :
    Matrix.vCycleWork 3 (semLocalDofs (nx * 2) 3) w_smooth w_coarse ≤
      2 * max w_smooth w_coarse * ((162 * nx : ℕ) : ℝ) := by
  have h0 : semLocalDofs (nx * 2) 3 0 = 162 * nx := by
    simp only [semLocalDofs_def, Nat.sub_zero]
    ring
  have h1 := vCycleWork_semLocalDofs_le (by omega : 0 < nx * 2) 3 hw
  rwa [h0] at h1

/-- Section 6.3 $P_x$-scaling theorem (`N_x = 200`, `N_z = 2`, `P_z = 8`, `P_x = 2 ^ (3 + m)`):
V-cycle work scales linearly in the finest-grid DOF count `n₀ = 3600 * (2 ^ (3 + m) + 1)`. -/
theorem vCycleWork_pxScaling_le (m : ℕ) {w_smooth w_coarse : ℝ}
    (hw : 0 ≤ max w_smooth w_coarse) :
    Matrix.vCycleWork (m + 3) (semSemiCoarseDofs 400 m) w_smooth w_coarse ≤
      3 * max w_smooth w_coarse * ((3600 * (2 ^ (3 + m) + 1) : ℕ) : ℝ) := by
  have h0 : semSemiCoarseDofs 400 m 0 = 3600 * (2 ^ (3 + m) + 1) := by
    simp only [semSemiCoarseDofs_def, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    ring
  have h1 := vCycleWork_semSemiCoarseDofs_le (nel := 400) (by decide) m hw
  rwa [h0] at h1

end MultigridBenchmarks

/-! ### 5. Generation and absorption relaxation zones (Appendix A) -/

section RelaxationZones

/-- Generation relaxation polynomial `f_g(y) = -2 y^3 + 3 y^2` (Eq (69a), line 840). -/
def genPoly (y : ℝ) : ℝ := -2 * y ^ 3 + 3 * y ^ 2

/-- Definitional expansion of `Papers.arxiv_2411_14977.genPoly`. -/
theorem genPoly_def (y : ℝ) : genPoly y = -2 * y ^ 3 + 3 * y ^ 2 := rfl

/-- Endpoint value `genPoly 0 = 0`. -/
@[simp, grind =]
theorem genPoly_zero : genPoly 0 = 0 := by simp [genPoly_def]

/-- Endpoint value `genPoly 1 = 1`. -/
@[simp, grind =]
theorem genPoly_one : genPoly 1 = 1 := by simp [genPoly_def]; norm_num

/-- Complementary symmetry `genPoly y + genPoly (1 - y) = 1`. -/
theorem genPoly_add_symm (y : ℝ) : genPoly y + genPoly (1 - y) = 1 := by
  simp only [genPoly_def]; ring

/-- Exact derivative of `genPoly`: `f_g'(y) = 6 y (1 - y)`. -/
theorem hasDerivAt_genPoly (y : ℝ) : HasDerivAt genPoly (6 * y * (1 - y)) y := by
  have hp3 : HasDerivAt (fun t : ℝ ↦ -2 * t ^ 3) (-2 * (3 * y ^ 2)) y := by
    simpa using ((hasDerivAt_pow 3 y).const_mul (-2 : ℝ))
  have hp2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (3 * (2 * y ^ 1)) y := by
    simpa using ((hasDerivAt_pow 2 y).const_mul (3 : ℝ))
  have hsum := hp3.add hp2
  rw [← show genPoly = (fun t : ℝ ↦ -2 * t ^ 3) + fun t : ℝ ↦ 3 * t ^ 2 by
    ext t; simp [genPoly_def]] at hsum
  convert hsum using 1; ring

/-- Pointwise derivative `deriv genPoly y = 6 * y * (1 - y)`. -/
theorem deriv_genPoly (y : ℝ) : deriv genPoly y = 6 * y * (1 - y) :=
  (hasDerivAt_genPoly y).deriv

/-- Zero slope of `genPoly` at `y = 0`. -/
@[simp, grind =]
theorem deriv_genPoly_zero : deriv genPoly 0 = 0 := by simp [deriv_genPoly]

/-- Zero slope of `genPoly` at `y = 1`. -/
@[simp, grind =]
theorem deriv_genPoly_one : deriv genPoly 1 = 0 := by simp [deriv_genPoly]

/-- Range preservation: `genPoly y ∈ [0, 1]` whenever `y ∈ [0, 1]`. -/
theorem genPoly_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc 0 1) : genPoly y ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc] at hy ⊢; rw [genPoly_def]
  have h0 : 0 ≤ y ^ 2 * (3 - 2 * y) := mul_nonneg (sq_nonneg y) (by linarith)
  have h1 : 0 ≤ (1 - y) ^ 2 * (1 + 2 * y) := mul_nonneg (sq_nonneg (1 - y)) (by linarith)
  constructor <;> linarith

/-- Smoothness of `genPoly` to any order `n`. -/
theorem contDiff_genPoly {n : WithTop ℕ∞} : ContDiff ℝ n genPoly := by
  rw [show genPoly = fun y : ℝ ↦ -2 * y ^ 3 + 3 * y ^ 2 from funext genPoly_def]
  fun_prop

/-- Absorption relaxation polynomial `f_a(y) = 1 - (1 - y)^5` (Eq (69b), line 841). -/
def absPoly (y : ℝ) : ℝ :=
  1 - (1 - y) ^ 5

/-- Definitional expansion of `Papers.arxiv_2411_14977.absPoly`. -/
theorem absPoly_def (y : ℝ) : absPoly y = 1 - (1 - y) ^ 5 := rfl

/-- Endpoint value `absPoly 0 = 0`. -/
@[simp, grind =]
theorem absPoly_zero : absPoly 0 = 0 := by
  simp [absPoly_def]

/-- Endpoint value `absPoly 1 = 1`. -/
@[simp, grind =]
theorem absPoly_one : absPoly 1 = 1 := by
  simp [absPoly_def]

/-- Range preservation: `absPoly y ∈ [0, 1]` whenever `y ∈ [0, 1]`. -/
theorem absPoly_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    absPoly y ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc] at hy ⊢
  have h1y : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hpow0 : 0 ≤ (1 - y) ^ 5 := pow_nonneg h1y.1 5
  have hpow1 : (1 - y) ^ 5 ≤ 1 := pow_le_one₀ h1y.1 h1y.2
  rw [absPoly_def]
  constructor <;> linarith

/-- Smoothness of `absPoly` to any order `n`. -/
theorem contDiff_absPoly {n : WithTop ℕ∞} : ContDiff ℝ n absPoly := by
  rw [show absPoly = fun y : ℝ ↦ 1 - (1 - y) ^ 5 from funext absPoly_def]
  fun_prop

/-- Vanishing of derivatives of `absPoly` at `y = 1` for orders `1 ≤ k ≤ 4`. -/
theorem iteratedDeriv_absPoly_one_eq_zero {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    iteratedDeriv k absPoly 1 = 0 := by
  have heq : absPoly = fun z : ℝ ↦ 1 - (1 - z) ^ 5 := funext absPoly_def
  have hpos : 0 < k := hk1
  have hsub : 5 - k ≠ 0 := by omega
  rw [heq, iteratedDeriv_const_sub hpos 1, iteratedDeriv_neg,
    iteratedDeriv_comp_const_sub k (fun z : ℝ ↦ z ^ 5) 1]
  simp only [smul_eq_mul, iteratedDeriv_pow, sub_self, ne_eq, hsub,
    not_false_eq_true, zero_pow, mul_zero, neg_zero]

/-- Relaxed wave-tank solution `u*(x) = Γ_a(x) u(x) + Γ_g(x) u_e(x)` (Eq (67), line 817). -/
def relaxedSolution (Γ_a Γ_g u u_e : ℝ → ℝ) (x : ℝ) : ℝ :=
  Γ_a x * u x + Γ_g x * u_e x

/-- Definitional expansion of `Papers.arxiv_2411_14977.relaxedSolution`. -/
theorem relaxedSolution_def (Γ_a Γ_g u u_e : ℝ → ℝ) :
    relaxedSolution Γ_a Γ_g u u_e = fun x ↦ Γ_a x * u x + Γ_g x * u_e x := rfl

/-- Pointwise evaluation of `Papers.arxiv_2411_14977.relaxedSolution`. -/
@[simp, grind =]
theorem relaxedSolution_apply (Γ_a Γ_g u u_e : ℝ → ℝ) (x : ℝ) :
    relaxedSolution Γ_a Γ_g u u_e x = Γ_a x * u x + Γ_g x * u_e x := rfl

/-- Generation relaxation weight `Γ_g(x)` (Eq (68a), lines 822–827). -/
noncomputable def gammaGen (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then genPoly (1 - y x)
  else if x < 35 then 0
  else genPoly (y x)

/-- Definitional expansion of `Papers.arxiv_2411_14977.gammaGen`. -/
theorem gammaGen_def (y : ℝ → ℝ) (x : ℝ) :
    gammaGen y x = if x < 0 then genPoly (1 - y x) else if x < 35 then 0 else genPoly (y x) :=
  rfl

/-- Absorption relaxation weight `Γ_a(x)` (Eq (68b), lines 828–835). -/
noncomputable def gammaAbs (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then genPoly (y x)
  else if x < 25 then 1
  else if x < 35 then absPoly (1 - y x)
  else 0

/-- Definitional expansion of `Papers.arxiv_2411_14977.gammaAbs`. -/
theorem gammaAbs_def (y : ℝ → ℝ) (x : ℝ) :
    gammaAbs y x =
      if x < 0 then genPoly (y x)
      else if x < 25 then 1
      else if x < 35 then absPoly (1 - y x)
      else 0 := rfl

/-- Affine normalization mapping `[a, b] → [0, 1]`. -/
noncomputable def zoneCoord (a b x : ℝ) : ℝ :=
  (x - a) / (b - a)

/-- Definitional expansion of `Papers.arxiv_2411_14977.zoneCoord`. -/
theorem zoneCoord_def (a b x : ℝ) : zoneCoord a b x = (x - a) / (b - a) := rfl

/-- Left endpoint normalization `zoneCoord a b a = 0`. -/
@[simp, grind =]
theorem zoneCoord_left (a b : ℝ) : zoneCoord a b a = 0 := by
  simp [zoneCoord_def]

/-- Right endpoint normalization `zoneCoord a b b = 1` for `a ≠ b`. -/
@[simp, grind =]
theorem zoneCoord_right {a b : ℝ} (hab : a ≠ b) : zoneCoord a b b = 1 := by
  rw [zoneCoord_def, div_self (sub_ne_zero.mpr hab.symm)]

/-- Range preservation: `zoneCoord a b x ∈ [0, 1]` for `x ∈ [a, b]` with `a < b`. -/
theorem zoneCoord_mem_Icc {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    zoneCoord a b x ∈ Set.Icc 0 1 := by
  rw [Set.mem_Icc] at hx ⊢
  rw [zoneCoord_def]
  have hden : 0 < b - a := sub_pos.mpr hab
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) hden.le,
    (div_le_one hden).mpr (sub_le_sub_right hx.2 a)⟩

/-- Composite piecewise zone-normalized coordinate `y(x)` on domain `[x₁, x₂]` with generation
zone `[x₁, 0]` (`x₁ < 0`), absorption zone `[25, 35]`, and right zone `[35, x₂]` (`35 < x₂`). -/
noncomputable def relaxCoord (x₁ x₂ x : ℝ) : ℝ :=
  if x < 0 then zoneCoord x₁ 0 x
  else if x < 25 then 0
  else if x < 35 then zoneCoord 25 35 x
  else zoneCoord 35 x₂ x

/-- Definitional expansion of `Papers.arxiv_2411_14977.relaxCoord`. -/
theorem relaxCoord_def (x₁ x₂ x : ℝ) :
    relaxCoord x₁ x₂ x =
      if x < 0 then zoneCoord x₁ 0 x
      else if x < 25 then 0
      else if x < 35 then zoneCoord 25 35 x
      else zoneCoord 35 x₂ x := rfl

/-- Partition of unity `Γ_a(x) + Γ_g(x) = 1` on the generation zone `(-∞, 0)`. -/
theorem gammaAbs_add_gammaGen_of_neg (y : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    gammaAbs y x + gammaGen y x = 1 := by
  simp only [gammaAbs_def, gammaGen_def, hx, ↓reduceIte]
  exact genPoly_add_symm (y x)

/-- On the generation zone `(-∞, 0)`, the relaxed solution `u*` is a convex combination of `u` and
`u_e` whenever `y x ∈ [0, 1]`, and satisfies `|u*(x) - u_e(x)| = Γ_a(x) * |u(x) - u_e(x)|`. -/
theorem relaxedSolution_sub_exact_of_neg (y u u_e : ℝ → ℝ) {x : ℝ} (hx : x < 0)
    (hy : y x ∈ Set.Icc 0 1) :
    |relaxedSolution (gammaAbs y) (gammaGen y) u u_e x - u_e x| =
      gammaAbs y x * |u x - u_e x| := by
  have hsum : gammaGen y x = 1 - gammaAbs y x := by
    linarith [gammaAbs_add_gammaGen_of_neg y hx]
  have hnonneg : 0 ≤ gammaAbs y x := by
    simp only [gammaAbs_def, hx, ↓reduceIte]
    exact (genPoly_mem_Icc hy).1
  rw [relaxedSolution_apply, hsum]
  have hfac : gammaAbs y x * u x + (1 - gammaAbs y x) * u_e x - u_e x =
      gammaAbs y x * (u x - u_e x) := by ring
  rw [hfac, abs_mul, abs_of_nonneg hnonneg]

/-- On the interior propagation zone `[0, 25)`, `relaxedSolution` recovers `u` exactly. -/
theorem relaxedSolution_eq_of_Ico (y u u_e : ℝ → ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx25 : x < 25) :
    relaxedSolution (gammaAbs y) (gammaGen y) u u_e x = u x := by
  have hn0 : ¬ (x < 0) := not_lt.mpr hx0
  have hx35 : x < 35 := by linarith
  simp [relaxedSolution_apply, gammaAbs_def, gammaGen_def, hn0, hx25, hx35]

/-- On the absorption zone `[25, 35)`, `relaxedSolution` damps `u` by `absPoly (1 - y x)`. -/
theorem relaxedSolution_eq_of_absZone (y u u_e : ℝ → ℝ) {x : ℝ} (hx25 : 25 ≤ x)
    (hx35 : x < 35) :
    relaxedSolution (gammaAbs y) (gammaGen y) u u_e x = absPoly (1 - y x) * u x := by
  have hn0 : ¬ (x < 0) := by linarith
  have hn25 : ¬ (x < 25) := not_lt.mpr hx25
  simp [relaxedSolution_apply, gammaAbs_def, gammaGen_def, hn0, hn25, hx35]

private lemma contDiffAt_zero_of_piecewise_left {f g g' : ℝ → ℝ} (c : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hf_neg : ∀ x < 0, f x = g x)
    (hf_pos : ∀ x, 0 ≤ x → x < δ → f x = c)
    (hg0 : g 0 = c)
    (hg_deriv : ∀ x ∈ Metric.ball 0 δ, HasDerivAt g (g' x) x)
    (hg'0 : g' 0 = 0)
    (hg'_cont : ContinuousOn g' (Metric.ball 0 δ)) :
    ContDiffAt ℝ 1 f 0 := by
  let d : ℝ → ℝ := fun x ↦ if 0 ≤ x then 0 else g' x
  have hball_deriv : ∀ x ∈ Metric.ball (0 : ℝ) δ, HasDerivAt f (d x) x := by
    intro x hx
    have hx_lt : x < δ := (abs_lt.mp (by simpa [Real.dist_eq] using hx)).2
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · have heq : f =ᶠ[nhds x] g := by
        filter_upwards [eventually_lt_nhds hx0] with t ht
        exact hf_neg t ht
      simpa only [d, ite_eq_right (not_le.mpr hx0)] using
        (hg_deriv x hx).congr_of_eventuallyEq heq
    · have hpos : HasDerivWithinAt f 0 (Set.Ici 0) 0 := by
        rw [← hasDerivWithinAt_inter (t := Set.Iio δ) (Iio_mem_nhds hδ)]
        exact (hasDerivWithinAt_const 0 (Set.Ici 0 ∩ Set.Iio δ) c).congr
          (fun t ht ↦ hf_pos t ht.1 ht.2) (hf_pos 0 le_rfl hδ)
      have hneg : HasDerivWithinAt f 0 (Set.Iic 0) 0 := by
        have hg0' := (hg_deriv 0 (Metric.mem_ball_self hδ)).hasDerivWithinAt (s := Set.Iic 0)
        rw [hg'0] at hg0'
        refine hg0'.congr (fun t ht ↦ ?_) (by rw [hf_pos 0 le_rfl hδ, hg0])
        rcases lt_or_eq_of_le ht with hlt | rfl
        · exact hf_neg t hlt
        · rw [hf_pos 0 le_rfl hδ, hg0]
      have hunion := hpos.union hneg
      rw [Set.Ici_union_Iic, hasDerivWithinAt_univ] at hunion
      simpa only [d, le_refl, ↓reduceIte] using hunion
    · have heq : f =ᶠ[nhds x] fun _ ↦ c := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx_lt⟩] with t ht
        exact hf_pos t ht.1.le ht.2
      simpa only [d, ite_eq_left hx0.le] using
        (hasDerivAt_const x c).congr_of_eventuallyEq heq
  have hdiff : DifferentiableOn ℝ f (Metric.ball 0 δ) :=
    fun x hx ↦ (hball_deriv x hx).differentiableAt.differentiableWithinAt
  have hd_cont : ContinuousOn d (Metric.ball 0 δ) := by
    refine ContinuousOn.if (fun a ha ↦ ?_) continuousOn_const
      (hg'_cont.mono Set.inter_subset_left)
    have hfront : {x : ℝ | 0 ≤ x} = Set.Ici 0 := rfl
    have ha2 := ha.2
    rw [hfront, frontier_Ici, Set.mem_singleton_iff] at ha2
    rw [ha2, hg'0]
  have hderiv_cont : ContinuousOn (deriv f) (Metric.ball 0 δ) :=
    hd_cont.congr fun x hx ↦ (hball_deriv x hx).deriv
  have hC1 : ContDiffOn ℝ 1 f (Metric.ball 0 δ) :=
    (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) Metric.isOpen_ball).mpr
      ⟨hdiff, by simp, by simpa using hderiv_cont⟩
  exact hC1.contDiffAt (Metric.ball_mem_nhds 0 hδ)

private lemma contDiff_ball_of_contDiffAt {y : ℝ → ℝ} (hyC : ContDiffAt ℝ 1 y 0) :
    ∃ r > 0, ContDiffOn ℝ 1 y (Metric.ball 0 r) := by
  obtain ⟨U, hU, hyU⟩ := hyC.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨r, hr0, hrU⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨r, hr0, hyU.mono (by simpa [Metric.ball] using hrU)⟩

/-- `C¹` continuity of `gammaGen y` across `x = 0` whenever `y` is `C¹` at `0` with `y 0 = 1`. -/
theorem contDiffAt_gammaGen_zero {y : ℝ → ℝ} (hyC : ContDiffAt ℝ 1 y 0) (hy0 : y 0 = 1) :
    ContDiffAt ℝ 1 (gammaGen y) 0 := by
  obtain ⟨r, hr0, hyB⟩ := contDiff_ball_of_contDiffAt hyC
  let δ := min r 35
  have hδ : 0 < δ := lt_min hr0 (by norm_num)
  have hyBδ : ContDiffOn ℝ 1 y (Metric.ball 0 δ) :=
    hyB.mono (Metric.ball_subset_ball (min_le_left r 35))
  have hy_diff : ∀ x ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ y x := fun x hx ↦
    ((hyBδ.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero)
  have hy_cont : ContinuousOn y (Metric.ball 0 δ) := hyBδ.continuousOn
  have hy'_cont : ContinuousOn (deriv y) (Metric.ball 0 δ) :=
    hyBδ.continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl
  refine contDiffAt_zero_of_piecewise_left (g := fun x ↦ genPoly (1 - y x))
    (g' := fun x ↦ -(6 * (1 - y x) * (1 - (1 - y x)) * deriv y x)) 0 hδ
    (fun x hx ↦ by simp only [gammaGen_def, hx, ↓reduceIte])
    (fun x hx0 hxδ ↦ by
      have hn0 : ¬ (x < 0) := not_lt.mpr hx0
      have hx35 : x < 35 := lt_of_lt_of_le hxδ (min_le_right r 35)
      simp only [gammaGen_def, hn0, hx35, ↓reduceIte])
    (by simp [hy0]) ?_ (by simp [hy0]) (by fun_prop)
  intro x hx
  have h1y : HasDerivAt (fun t ↦ 1 - y t) (-deriv y x) x :=
    (hy_diff x hx).hasDerivAt.const_sub 1
  simpa only [Function.comp_def, mul_neg, neg_mul] using
    (hasDerivAt_genPoly (1 - y x)).comp x h1y

/-- `C¹` continuity of `gammaAbs y` across `x = 0` whenever `y` is `C¹` at `0` with `y 0 = 1`. -/
theorem contDiffAt_gammaAbs_zero {y : ℝ → ℝ} (hyC : ContDiffAt ℝ 1 y 0) (hy0 : y 0 = 1) :
    ContDiffAt ℝ 1 (gammaAbs y) 0 := by
  obtain ⟨r, hr0, hyB⟩ := contDiff_ball_of_contDiffAt hyC
  let δ := min r 25
  have hδ : 0 < δ := lt_min hr0 (by norm_num)
  have hyBδ : ContDiffOn ℝ 1 y (Metric.ball 0 δ) :=
    hyB.mono (Metric.ball_subset_ball (min_le_left r 25))
  have hy_diff : ∀ x ∈ Metric.ball (0 : ℝ) δ, DifferentiableAt ℝ y x := fun x hx ↦
    ((hyBδ.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero)
  have hy_cont : ContinuousOn y (Metric.ball 0 δ) := hyBδ.continuousOn
  have hy'_cont : ContinuousOn (deriv y) (Metric.ball 0 δ) :=
    hyBδ.continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl
  refine contDiffAt_zero_of_piecewise_left (g := fun x ↦ genPoly (y x))
    (g' := fun x ↦ 6 * y x * (1 - y x) * deriv y x) 1 hδ
    (fun x hx ↦ by simp only [gammaAbs_def, hx, ↓reduceIte])
    (fun x hx0 hxδ ↦ by
      have hn0 : ¬ (x < 0) := not_lt.mpr hx0
      have hx25 : x < 25 := lt_of_lt_of_le hxδ (min_le_right r 25)
      simp only [gammaAbs_def, hn0, hx25, ↓reduceIte])
    (by simp [hy0])
    (fun x hx ↦ (hasDerivAt_genPoly (y x)).comp x (hy_diff x hx).hasDerivAt)
    (by simp [hy0]) (by fun_prop)

/-- `C⁴` smoothness of `gammaAbs (fun t ↦ (t - 25) / 10)` across the interface `x = 25`. -/
theorem contDiffAt_gammaAbs_twentyFive :
    ContDiffAt ℝ 4 (gammaAbs (fun t ↦ (t - 25) / 10)) 25 := by
  let fR : ℝ → ℝ := fun s ↦ absPoly (1 - s / 10)
  let g25 : ℝ → ℝ := fun s ↦ if 0 ≤ s then fR s else 1
  have hfR_eq : fR = fun s : ℝ ↦ 1 - (10⁻¹ : ℝ) ^ 5 * s ^ 5 := by
    ext s; simp only [fR, absPoly_def]; ring
  have hfR_C4 : ContDiff ℝ 4 fR := by rw [hfR_eq]; fun_prop
  have hg25_C4 : ContDiff ℝ 4 g25 := by
    refine ContDiff.if_nonneg (n := 4) hfR_C4 contDiff_const fun i hi ↦ ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [fR]
    · have hsub : 5 - i ≠ 0 := by omega
      rw [hfR_eq, iteratedDeriv_const_sub hi0 1, iteratedDeriv_neg,
        iteratedDeriv_const_mul_field, iteratedDeriv_pow, iteratedDeriv_const]
      simp [hi0.ne', hsub]
  have hshift_C4 : ContDiffAt ℝ 4 (fun x : ℝ ↦ g25 (x - 25)) 25 :=
    (hg25_C4.comp (contDiff_id.sub contDiff_const)).contDiffAt
  refine hshift_C4.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 25) (by norm_num : (25 : ℝ) < 35)]
    with x hx
  have hx0 : (0 : ℝ) < x := hx.1
  have hx35 : x < 35 := hx.2
  have hn0 : ¬ (x < 0) := not_lt.mpr hx0.le
  rcases lt_or_ge x 25 with hx25 | hx25
  · simp [gammaAbs_def, g25, hn0, hx25, show ¬ (0 ≤ x - 25) by linarith]
  · simp [gammaAbs_def, g25, fR, hn0, not_lt.mpr hx25, hx35, sub_nonneg.mpr hx25]

private lemma tendsto_ite_of_tendsto_same {α : Type*} [TopologicalSpace α] {P : α → Prop}
    [DecidablePred P] {f g : α → ℝ} {a : α} {L : ℝ} (hP : (if P a then f a else g a) = L)
    (hf : Filter.Tendsto f (nhds a) (nhds L)) (hg : Filter.Tendsto g (nhds a) (nhds L)) :
    ContinuousAt (fun x ↦ if P x then f x else g x) a := by
  rw [ContinuousAt, hP]
  rw [Metric.tendsto_nhds] at hf hg ⊢
  intro ε hε
  filter_upwards [hf ε hε, hg ε hε] with x hfx hgx
  split_ifs <;> assumption

/-- Continuity of `gammaAbs y` at `x = 35` whenever `y` is continuous at `35` with `y 35 = 1`. -/
theorem continuousAt_gammaAbs_thirtyFive {y : ℝ → ℝ} (hyC : ContinuousAt y 35) (hy35 : y 35 = 1) :
    ContinuousAt (gammaAbs y) 35 := by
  let h : ℝ → ℝ := fun x ↦ if x < 35 then absPoly (1 - y x) else 0
  have hh : ContinuousAt h 35 := by
    refine tendsto_ite_of_tendsto_same (by simp) ?_ tendsto_const_nhds
    have hcont : ContinuousAt (fun x ↦ absPoly (1 - y x)) 35 :=
      (contDiff_absPoly (n := 1)).continuous.continuousAt.comp (continuousAt_const.sub hyC)
    simpa [ContinuousAt, hy35] using hcont
  refine hh.congr ?_
  filter_upwards [Ioi_mem_nhds (by norm_num : (25 : ℝ) < 35)] with x hx
  have hx25 : (25 : ℝ) < x := hx
  simp [gammaAbs_def, h, show ¬ (x < 0) by linarith, show ¬ (x < 25) by linarith]

/-- Continuity of `gammaGen y` at `x = 35` whenever `y` is continuous at `35` with `y 35 = 0`. -/
theorem continuousAt_gammaGen_thirtyFive {y : ℝ → ℝ} (hyC : ContinuousAt y 35) (hy35 : y 35 = 0) :
    ContinuousAt (gammaGen y) 35 := by
  let h : ℝ → ℝ := fun x ↦ if x < 35 then 0 else genPoly (y x)
  have hh : ContinuousAt h 35 := by
    refine tendsto_ite_of_tendsto_same (by simp [hy35]) tendsto_const_nhds ?_
    have hcont : ContinuousAt (fun x ↦ genPoly (y x)) 35 :=
      (contDiff_genPoly (n := 1)).continuous.continuousAt.comp hyC
    simpa [ContinuousAt, hy35] using hcont
  refine hh.congr ?_
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 35)] with x hx
  have hx0 : (0 : ℝ) < x := hx
  simp [gammaGen_def, h, show ¬ (x < 0) by linarith]

private lemma contDiff_zoneCoord {a b : ℝ} {n : WithTop ℕ∞} : ContDiff ℝ n (zoneCoord a b) := by
  rw [show zoneCoord a b = fun x : ℝ ↦ (x - a) / (b - a) from funext (zoneCoord_def a b)]
  fun_prop

/-- `C¹` continuity of `gammaGen (relaxCoord x₁ x₂)` at `x = 0` for `x₁ < 0`. -/
theorem contDiffAt_gammaGen_relaxCoord_zero {x₁ x₂ : ℝ} (hx₁ : x₁ < 0) :
    ContDiffAt ℝ 1 (gammaGen (relaxCoord x₁ x₂)) 0 := by
  have hC1 := contDiffAt_gammaGen_zero (y := zoneCoord x₁ 0)
    contDiff_zoneCoord.contDiffAt (zoneCoord_right (ne_of_lt hx₁))
  refine hC1.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 35)] with x hx
  have hx35 : x < 35 := hx
  by_cases h0 : x < 0 <;> simp [gammaGen_def, relaxCoord_def, h0, hx35]

/-- `C¹` continuity of `gammaAbs (relaxCoord x₁ x₂)` at `x = 0` for `x₁ < 0`. -/
theorem contDiffAt_gammaAbs_relaxCoord_zero {x₁ x₂ : ℝ} (hx₁ : x₁ < 0) :
    ContDiffAt ℝ 1 (gammaAbs (relaxCoord x₁ x₂)) 0 := by
  have hC1 := contDiffAt_gammaAbs_zero (y := zoneCoord x₁ 0)
    contDiff_zoneCoord.contDiffAt (zoneCoord_right (ne_of_lt hx₁))
  refine hC1.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 25)] with x hx
  have hx25 : x < 25 := hx
  by_cases h0 : x < 0 <;> simp [gammaAbs_def, relaxCoord_def, h0, hx25]

/-- `C⁴` smoothness of `gammaAbs (relaxCoord x₁ x₂)` at `x = 25`. -/
theorem contDiffAt_gammaAbs_relaxCoord_twentyFive (x₁ x₂ : ℝ) :
    ContDiffAt ℝ 4 (gammaAbs (relaxCoord x₁ x₂)) 25 := by
  refine contDiffAt_gammaAbs_twentyFive.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 25) (by norm_num : (25 : ℝ) < 35)]
    with x hx
  have hx0 : (0 : ℝ) < x := hx.1
  have hx35 : x < 35 := hx.2
  have hn0 : ¬ (x < 0) := by linarith
  by_cases h25 : x < 25
  · simp [gammaAbs_def, hn0, h25]
  · have hzc : zoneCoord 25 35 x = (x - 25) / 10 := by rw [zoneCoord_def]; norm_num
    simp [gammaAbs_def, relaxCoord_def, hn0, h25, hx35, hzc]

/-- Range preservation for `relaxCoord x₁ x₂` on `[x₁, x₂]` when `x₁ < 0` and `35 < x₂`. -/
theorem relaxCoord_mem_Icc {x₁ x₂ x : ℝ} (hx₁ : x₁ < 0) (hx₂ : 35 < x₂)
    (hx : x ∈ Set.Icc x₁ x₂) : relaxCoord x₁ x₂ x ∈ Set.Icc 0 1 := by
  rw [relaxCoord_def]
  split_ifs with h0 h25 h35
  · exact zoneCoord_mem_Icc hx₁ ⟨hx.1, h0.le⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact zoneCoord_mem_Icc (by norm_num) ⟨not_lt.mp h25, h35.le⟩
  · exact zoneCoord_mem_Icc hx₂ ⟨not_lt.mp h35, hx.2⟩

/-- Endpoint values of the relaxation weights on `[x₁, x₂]` for `x₁ < 0` and `35 < x₂`:
at the inlet `x₁`, `Γ_a = 0, Γ_g = 1`; at the outlet `x₂`, `Γ_a = 0, Γ_g = 1`. -/
theorem gamma_relaxCoord_endpoints {x₁ x₂ : ℝ} (hx₁ : x₁ < 0) (hx₂ : 35 < x₂) :
    gammaAbs (relaxCoord x₁ x₂) x₁ = 0 ∧ gammaGen (relaxCoord x₁ x₂) x₁ = 1 ∧
      gammaAbs (relaxCoord x₁ x₂) x₂ = 0 ∧ gammaGen (relaxCoord x₁ x₂) x₂ = 1 := by
  have hn0 : ¬ (x₂ < 0) := by linarith
  have hn25 : ¬ (x₂ < 25) := by linarith
  have hn35 : ¬ (x₂ < 35) := by linarith
  simp [gammaAbs_def, gammaGen_def, relaxCoord_def, hx₁, hn0, hn25, hn35,
    zoneCoord_right (ne_of_lt hx₂)]

/-- Global continuity of `gammaGen (relaxCoord x₁ x₂)` on `ℝ` for `x₁ < 0`. -/
theorem continuous_gammaGen_relaxCoord {x₁ : ℝ} (hx₁ : x₁ < 0) (x₂ : ℝ) :
    Continuous (gammaGen (relaxCoord x₁ x₂)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · refine ((contDiff_genPoly (n := 1)).continuous.continuousAt.comp
      ((continuousAt_const (y := (1 : ℝ))).sub
        (contDiff_zoneCoord (a := x₁) (b := 0) (n := 1)).continuous.continuousAt)).congr ?_
    filter_upwards [eventually_lt_nhds hx0] with t ht
    simp [gammaGen_def, relaxCoord_def, ht]
  · exact (contDiffAt_gammaGen_relaxCoord_zero hx₁).continuousAt
  · rcases lt_trichotomy x 35 with hx35 | rfl | hx35
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx35⟩] with t ht
      simp [gammaGen_def, not_lt.mpr ht.1.le, ht.2]
    · have hc35 := continuousAt_gammaGen_thirtyFive (y := zoneCoord 35 x₂)
        (contDiff_zoneCoord (n := 1)).continuous.continuousAt (zoneCoord_left 35 x₂)
      refine hc35.congr ?_
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 35)] with t ht
      have ht0 : (0 : ℝ) < t := ht
      have hn0 : ¬ (t < 0) := by linarith
      by_cases h35 : t < 35
      · simp [gammaGen_def, hn0, h35]
      · simp [gammaGen_def, relaxCoord_def, hn0, show ¬ (t < 25) by linarith, h35]
    · refine ((contDiff_genPoly (n := 1)).continuous.continuousAt.comp
        (contDiff_zoneCoord (a := 35) (b := x₂) (n := 1)).continuous.continuousAt).congr ?_
      filter_upwards [eventually_gt_nhds hx35] with t ht
      simp [gammaGen_def, relaxCoord_def, show ¬ (t < 0) by linarith,
        show ¬ (t < 25) by linarith, show ¬ (t < 35) by linarith]

/-- Global continuity of `gammaAbs (relaxCoord x₁ x₂)` on `ℝ` for `x₁ < 0`. -/
theorem continuous_gammaAbs_relaxCoord {x₁ x₂ : ℝ} (hx₁ : x₁ < 0) :
    Continuous (gammaAbs (relaxCoord x₁ x₂)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · refine ((contDiff_genPoly (n := 1)).continuous.continuousAt.comp
      (contDiff_zoneCoord (a := x₁) (b := 0) (n := 1)).continuous.continuousAt).congr ?_
    filter_upwards [eventually_lt_nhds hx0] with t ht
    simp [gammaAbs_def, relaxCoord_def, ht]
  · exact (contDiffAt_gammaAbs_relaxCoord_zero hx₁).continuousAt
  · rcases lt_trichotomy x 25 with hx25 | rfl | hx25
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hx0, hx25⟩] with t ht
      simp [gammaAbs_def, not_lt.mpr ht.1.le, ht.2]
    · exact ((contDiffAt_gammaAbs_relaxCoord_twentyFive x₁ x₂).of_le
        (by decide : (1 : WithTop ℕ∞) ≤ 4)).continuousAt
    · rcases lt_trichotomy x 35 with hx35 | rfl | hx35
      · refine ((contDiff_absPoly (n := 1)).continuous.continuousAt.comp
          ((continuousAt_const (y := (1 : ℝ))).sub
            (contDiff_zoneCoord (a := 25) (b := 35) (n := 1)).continuous.continuousAt)).congr ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx25, hx35⟩] with t ht
        simp [gammaAbs_def, relaxCoord_def, show ¬ (t < 0) by linarith [ht.1],
          not_lt.mpr ht.1.le, ht.2]
      · have h35 : ContinuousAt (gammaAbs (fun t ↦ (t - 25) / 10)) 35 :=
          continuousAt_gammaAbs_thirtyFive
            ((continuousAt_id.sub continuousAt_const).div_const 10) (by norm_num)
        refine h35.congr ?_
        filter_upwards [Ioi_mem_nhds (by norm_num : (25 : ℝ) < 35)] with t ht
        have ht25 : (25 : ℝ) < t := ht
        have hn0 : ¬ (t < 0) := by linarith
        have hn25 : ¬ (t < 25) := by linarith
        by_cases ht35 : t < 35
        · have hzc : zoneCoord 25 35 t = (t - 25) / 10 := by rw [zoneCoord_def]; norm_num
          simp [gammaAbs_def, relaxCoord_def, hn0, hn25, ht35, hzc]
        · simp [gammaAbs_def, hn0, hn25, ht35]
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [eventually_gt_nhds hx35] with t ht
        simp [gammaAbs_def, show ¬ (t < 0) by linarith,
          show ¬ (t < 25) by linarith, show ¬ (t < 35) by linarith]

end RelaxationZones

end Papers.arxiv_2411_14977
