module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ales Wodecki, Jakub Marecek, Vyacheslav
   Kungurtsev, Pavel Eichler, Georgios Korpas, Philip Intallura, "Spectral Methods for Quantum
   Optimal Control: Artificial Boundary Conditions", arXiv:2403.14436 (v1),
   https://arxiv.org/abs/2403.14436v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Problem Formulation, Unstructured Control Sets, and Full-Line Schrödinger Solutions

Formalization of Section 2 and the unstructured control sets of Section 2.1 of
`main.tex` (`arXiv:2403.14436v1`) under standard Lean axioms,
establishing the canonical spatial and temporal control function spaces, convex unstructured
control sets $C_{\mathrm{hom}}^{\widehat{x}_l, \widehat{x}_r}$ and
$C^{\widehat{x}_l, \widehat{x}_r}$, and the classical full-line Schrödinger problem with harmonic
standing-wave and free Gaussian wavepacket witnesses.

## Main declarations

- `Papers.arxiv_2403_14436.SpatialLInfSpace`,
  `Papers.arxiv_2403_14436.ControlPotentialSpace`,
  `Papers.arxiv_2403_14436.SpatialL2Space`,
  `Papers.arxiv_2403_14436.WaveTrajectorySpace`,
  `Papers.arxiv_2403_14436.ControlTimeL2Space`,
  `Papers.arxiv_2403_14436.CorrectionFieldSpace`,
  `Papers.arxiv_2403_14436.PotentialTrajectorySpace`
- `Papers.arxiv_2403_14436.constSpaceLInfCLM`,
  `Papers.arxiv_2403_14436.constSpaceLInfCLM_apply`,
  `Papers.arxiv_2403_14436.coeFn_constSpaceLInfCLM`,
  `Papers.arxiv_2403_14436.norm_constSpaceLInfCLM`
- `Papers.arxiv_2403_14436.homogeneousControlSet`,
  `Papers.arxiv_2403_14436.mem_homogeneousControlSet_iff`,
  `Papers.arxiv_2403_14436.convex_homogeneousControlSet`,
  `Papers.arxiv_2403_14436.exteriorConstantControlSet`,
  `Papers.arxiv_2403_14436.mem_exteriorConstantControlSet_iff`,
  `Papers.arxiv_2403_14436.convex_exteriorConstantControlSet`,
  `Papers.arxiv_2403_14436.homogeneousControlSet_subset_exteriorConstantControlSet`,
  `Papers.arxiv_2403_14436.exists_mem_exteriorConstantControlSet_notMem_homogeneous`
- `Papers.arxiv_2403_14436.IsExteriorConstantPotential`,
  `Papers.arxiv_2403_14436.isExteriorConstantPotential_iff`,
  `Papers.arxiv_2403_14436.IsFullLineSchrodingerSol`,
  `Papers.arxiv_2403_14436.isFullLineSchrodingerSol_def`,
  `Papers.arxiv_2403_14436.harmonicStandingWave`,
  `Papers.arxiv_2403_14436.harmonicStandingWave_isFullLineSchrodingerSol`,
  `Papers.arxiv_2403_14436.freeGaussianWavepacket`,
  `Papers.arxiv_2403_14436.freeGaussianWavepacket_isFullLineSchrodingerSol`

## Source correspondence

- `main.tex` (`arXiv:2403.14436v1`), Section 2:
  - `\label{Schrodinger_auto}`: `IsFullLineSchrodingerSol`, `isFullLineSchrodingerSol_def`,
    `harmonicStandingWave_isFullLineSchrodingerSol`,
    `freeGaussianWavepacket_isFullLineSchrodingerSol`.
  - `\label{key_condition_to_pinpoint_BC}`: `IsExteriorConstantPotential`,
    `isExteriorConstantPotential_iff`.
- `main.tex` (`arXiv:2403.14436v1`), Section 2.1:
  - `\label{control_1}`: `ControlPotentialSpace`, `WaveTrajectorySpace`,
    `homogeneousControlSet`, `convex_homogeneousControlSet`, `exteriorConstantControlSet`,
    `convex_exteriorConstantControlSet`,
    `homogeneousControlSet_subset_exteriorConstantControlSet`,
    `exists_mem_exteriorConstantControlSet_notMem_homogeneous`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_14436

open Filter MeasureTheory Set Topology

/-! ### 1. Control Potential Function Spaces and Unstructured Control Sets -/

/-- The space $L^\infty(\mathbb{R})$ of essentially bounded real-valued spatial potentials. -/
noncomputable abbrev SpatialLInfSpace :=
  MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume : MeasureTheory.Measure ℝ)

/-- The Banach space $C(\mathbb{R}_0^+, L^\infty(\mathbb{R}))$ of continuous trajectories in
$L^\infty(\mathbb{R})$ indexed by $t \in [0, \infty)$. -/
noncomputable abbrev ControlPotentialSpace :=
  ContinuousMap (Set.Ici (0 : ℝ)) SpatialLInfSpace

/-- The Hilbert space $L^2(\mathbb{R}, \mathbb{C})$ of complex-valued spatial wavefunctions. -/
noncomputable abbrev SpatialL2Space :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)

/-- The space $C(\mathbb{R}_0^+, L^2(\mathbb{R}))$ of continuous quantum state trajectories on
$[0, \infty)$. -/
noncomputable abbrev WaveTrajectorySpace :=
  ContinuousMap (Set.Ici (0 : ℝ)) SpatialL2Space

/-- The Hilbert space $L^2(\mathbb{R}_0^+)$ of square-integrable scalar drive functions on
$[0, \infty)$. -/
noncomputable abbrev ControlTimeL2Space :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ)))

/-- The space $L^\infty(\mathbb{R}_0^+, L^\infty(\mathbb{R}))$ of essentially bounded
$L^\infty(\mathbb{R})$-valued correction trajectories on $[0, \infty)$. -/
noncomputable abbrev CorrectionFieldSpace :=
  MeasureTheory.Lp SpatialLInfSpace ⊤ (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ)))

/-- The space of strongly measurable $L^\infty(\mathbb{R})$-valued trajectories on $[0, \infty)$
modulo almost-everywhere equality. -/
noncomputable abbrev PotentialTrajectorySpace :=
  MeasureTheory.AEEqFun ℝ SpatialLInfSpace (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ)))

private lemma norm_toLp_const (c : ℝ) :
    ‖(MeasureTheory.memLp_top_const
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) c).toLp
      (fun _ : ℝ ↦ c)‖ = ‖c‖ := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume
  have hμ : μ ≠ 0 := by
    intro h
    have huniv : μ Set.univ = 0 := by
      rw [h]
      rfl
    simp [μ] at huniv
  rw [MeasureTheory.Lp.norm_toLp,
    MeasureTheory.eLpNorm_exponent_top aestronglyMeasurable_const,
    MeasureTheory.eLpNormEssSup_const c hμ]
  exact toReal_eNorm (x := c)

/-- Continuous linear embedding $\mathbb{R} \hookrightarrow L^\infty(\mathbb{R})$ mapping a real
scalar to the corresponding almost-everywhere constant potential on $\mathbb{R}$. -/
noncomputable def constSpaceLInfCLM : ℝ →L[ℝ] SpatialLInfSpace where
  toFun c :=
    (MeasureTheory.memLp_top_const
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) c).toLp (fun _ : ℝ ↦ c)
  map_add' c₁ c₂ := by
    apply MeasureTheory.Lp.ext
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume
    have h0 := MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const (μ := μ) (c₁ + c₂))
    have h1 := MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const (μ := μ) c₁)
    have h2 := MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const (μ := μ) c₂)
    have hadd := MeasureTheory.Lp.coeFn_add
      ((MeasureTheory.memLp_top_const (μ := μ) c₁).toLp (fun _ : ℝ ↦ c₁))
      ((MeasureTheory.memLp_top_const (μ := μ) c₂).toLp (fun _ : ℝ ↦ c₂))
    filter_upwards [h0, h1, h2, hadd] with x hx0 hx1 hx2 hxadd
    rw [hx0, hxadd, Pi.add_apply, hx1, hx2]
  map_smul' r c := by
    apply MeasureTheory.Lp.ext
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume
    let f : SpatialLInfSpace := (MeasureTheory.memLp_top_const (μ := μ) c).toLp (fun _ : ℝ ↦ c)
    have h0 := MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const (μ := μ) (r • c))
    have h1 := MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const (μ := μ) c)
    have hsmul := MeasureTheory.Lp.coeFn_smul r f
    filter_upwards [h0, h1, hsmul] with x hx0 hx1 hxsmul
    rw [RingHom.id_apply, hx0, hxsmul, Pi.smul_apply, hx1]
  cont := by
    refine continuous_iff_continuousAt.2 fun c ↦ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {c'} hc' ↦ ?_⟩
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume
    have hsub : (MeasureTheory.memLp_top_const (μ := μ) c').toLp (fun _ : ℝ ↦ c') -
        (MeasureTheory.memLp_top_const (μ := μ) c).toLp (fun _ : ℝ ↦ c) =
        (MeasureTheory.memLp_top_const (μ := μ) (c' - c)).toLp (fun _ : ℝ ↦ c' - c) :=
      (MeasureTheory.MemLp.toLp_sub _ _).symm
    rw [dist_eq_norm, hsub, norm_toLp_const]
    exact hc'

/-- Evaluation of `constSpaceLInfCLM` as an $L^\infty(\mathbb{R})$ equivalence class. -/
theorem constSpaceLInfCLM_apply (c : ℝ) :
    constSpaceLInfCLM c =
      (MeasureTheory.memLp_top_const
        (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) c).toLp
        (fun _ : ℝ ↦ c) := by
  rfl

/-- Almost-everywhere constant representative of `constSpaceLInfCLM c`. -/
theorem coeFn_constSpaceLInfCLM (c : ℝ) :
    (constSpaceLInfCLM c : ℝ → ℝ) =ᵐ[MeasureTheory.volume] fun _ : ℝ ↦ c := by
  rw [constSpaceLInfCLM_apply]
  exact MeasureTheory.MemLp.coeFn_toLp (MeasureTheory.memLp_top_const c)

/-- Isometric property of `constSpaceLInfCLM`. -/
@[simp, grind =]
theorem norm_constSpaceLInfCLM (c : ℝ) :
    ‖constSpaceLInfCLM c‖ = ‖c‖ := by
  rw [constSpaceLInfCLM_apply]
  exact norm_toLp_const c

/-- The homogeneous unstructured control set $C_{\mathrm{hom}}^{x_l, x_r} \subseteq
C(\mathbb{R}_0^+, L^\infty(\mathbb{R}))$ consisting of potentials vanishing almost everywhere on
$(-\infty, x_l) \cup (x_r, +\infty)$ for every $t \ge 0$. -/
def homogeneousControlSet (x_l x_r : ℝ) : Set ControlPotentialSpace :=
  {V | ∀ t : Set.Ici (0 : ℝ),
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Iio x_l ∪ Set.Ioi x_r)), (V t : ℝ → ℝ) x = 0}

/-- Set-builder unfolding of `homogeneousControlSet`. -/
theorem homogeneousControlSet_def (x_l x_r : ℝ) :
    homogeneousControlSet x_l x_r =
      {V | ∀ t : Set.Ici (0 : ℝ),
        ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Iio x_l ∪ Set.Ioi x_r)),
          (V t : ℝ → ℝ) x = 0} := by
  rfl

/-- Membership characterization for `homogeneousControlSet`. -/
@[simp, grind =]
theorem mem_homogeneousControlSet_iff (x_l x_r : ℝ) (V : ControlPotentialSpace) :
    V ∈ homogeneousControlSet x_l x_r ↔
      ∀ t : Set.Ici (0 : ℝ),
        ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Iio x_l ∪ Set.Ioi x_r)),
          (V t : ℝ → ℝ) x = 0 := by
  rfl

private lemma ae_linear_combo_lp (a b : ℝ) (f g : SpatialLInfSpace) (s : Set ℝ) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict s),
      ((a • f + b • g : SpatialLInfSpace) : ℝ → ℝ) x =
        a * (f : ℝ → ℝ) x + b * (g : ℝ → ℝ) x := by
  have hadd := MeasureTheory.ae_restrict_of_ae (μ := MeasureTheory.volume) (s := s)
    (MeasureTheory.Lp.coeFn_add (a • f) (b • g))
  have hsmul1 := MeasureTheory.ae_restrict_of_ae (μ := MeasureTheory.volume) (s := s)
    (MeasureTheory.Lp.coeFn_smul a f)
  have hsmul2 := MeasureTheory.ae_restrict_of_ae (μ := MeasureTheory.volume) (s := s)
    (MeasureTheory.Lp.coeFn_smul b g)
  filter_upwards [hadd, hsmul1, hsmul2] with x hxadd hx1 hx2
  rw [hxadd, Pi.add_apply, hx1, hx2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- The homogeneous control set $C_{\mathrm{hom}}^{x_l, x_r}$ is convex in
$C(\mathbb{R}_0^+, L^\infty(\mathbb{R}))$. -/
theorem convex_homogeneousControlSet (x_l x_r : ℝ) :
    Convex ℝ (homogeneousControlSet x_l x_r) := by
  intro U hU V hV a b _ _ _
  rw [mem_homogeneousControlSet_iff] at hU hV ⊢
  intro t
  rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply]
  have hlin := ae_linear_combo_lp a b (U t) (V t) (Set.Iio x_l ∪ Set.Ioi x_r)
  filter_upwards [hU t, hV t, hlin] with x hxU hxV hxlin
  rw [hxlin, hxU, hxV]
  ring

/-- The exterior-constant unstructured control set $C^{x_l, x_r} \subseteq
C(\mathbb{R}_0^+, L^\infty(\mathbb{R}))$ consisting of potentials that are almost everywhere
spatially constant on $(-\infty, x_l)$ and on $(x_r, +\infty)$ for every $t \ge 0$. -/
def exteriorConstantControlSet (x_l x_r : ℝ) : Set ControlPotentialSpace :=
  {V | ∀ t : Set.Ici (0 : ℝ),
    (∃ c_l : ℝ, ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Iio x_l)), (V t : ℝ → ℝ) x = c_l) ∧
    (∃ c_r : ℝ, ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi x_r)), (V t : ℝ → ℝ) x = c_r)}

/-- Set-builder unfolding of `exteriorConstantControlSet`. -/
theorem exteriorConstantControlSet_def (x_l x_r : ℝ) :
    exteriorConstantControlSet x_l x_r =
      {V | ∀ t : Set.Ici (0 : ℝ),
        (∃ c_l : ℝ,
          ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Iio x_l)), (V t : ℝ → ℝ) x = c_l) ∧
        (∃ c_r : ℝ,
          ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi x_r)), (V t : ℝ → ℝ) x = c_r)} := by
  rfl

/-- Membership characterization for `exteriorConstantControlSet`. -/
@[simp, grind =]
theorem mem_exteriorConstantControlSet_iff (x_l x_r : ℝ) (V : ControlPotentialSpace) :
    V ∈ exteriorConstantControlSet x_l x_r ↔
      ∀ t : Set.Ici (0 : ℝ),
        (∃ c_l : ℝ,
          ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Iio x_l)), (V t : ℝ → ℝ) x = c_l) ∧
        (∃ c_r : ℝ,
          ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi x_r)), (V t : ℝ → ℝ) x = c_r) := by
  rfl

/-- The exterior-constant control set $C^{x_l, x_r}$ is convex in
$C(\mathbb{R}_0^+, L^\infty(\mathbb{R}))$. -/
theorem convex_exteriorConstantControlSet (x_l x_r : ℝ) :
    Convex ℝ (exteriorConstantControlSet x_l x_r) := by
  intro U hU V hV a b _ _ _
  rw [mem_exteriorConstantControlSet_iff] at hU hV ⊢
  intro t
  rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply]
  obtain ⟨⟨c_lU, hc_lU⟩, ⟨c_rU, hc_rU⟩⟩ := hU t
  obtain ⟨⟨c_lV, hc_lV⟩, ⟨c_rV, hc_rV⟩⟩ := hV t
  refine ⟨⟨a * c_lU + b * c_lV, ?_⟩, ⟨a * c_rU + b * c_rV, ?_⟩⟩
  · have hlin := ae_linear_combo_lp a b (U t) (V t) (Set.Iio x_l)
    filter_upwards [hc_lU, hc_lV, hlin] with x hxU hxV hxlin
    rw [hxlin, hxU, hxV]
  · have hlin := ae_linear_combo_lp a b (U t) (V t) (Set.Ioi x_r)
    filter_upwards [hc_rU, hc_rV, hlin] with x hxU hxV hxlin
    rw [hxlin, hxU, hxV]

/-- Every homogeneous control potential belongs to the exterior-constant control set. -/
theorem homogeneousControlSet_subset_exteriorConstantControlSet (x_l x_r : ℝ) :
    homogeneousControlSet x_l x_r ⊆ exteriorConstantControlSet x_l x_r := by
  intro V hV
  rw [mem_homogeneousControlSet_iff] at hV
  rw [mem_exteriorConstantControlSet_iff]
  intro t
  refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · exact MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.subset_union_left (hV t)
  · exact MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.subset_union_right (hV t)

/-- For $x_l < x_r$, the inclusion $C_{\mathrm{hom}}^{x_l, x_r} \subset C^{x_l, x_r}$ is
strict, witnessed by a nonzero spatially constant potential. -/
theorem exists_mem_exteriorConstantControlSet_notMem_homogeneous
    {x_l x_r : ℝ} (h : x_l < x_r) :
    ∃ V ∈ exteriorConstantControlSet x_l x_r, V ∉ homogeneousControlSet x_l x_r := by
  let c : ℝ := x_r - x_l
  let V : ControlPotentialSpace := ContinuousMap.const (Set.Ici (0 : ℝ)) (constSpaceLInfCLM c)
  have hf_ae : (constSpaceLInfCLM c : ℝ → ℝ) =ᵐ[MeasureTheory.volume] fun _ : ℝ ↦ c :=
    coeFn_constSpaceLInfCLM c
  refine ⟨V, ?_, ?_⟩
  · rw [mem_exteriorConstantControlSet_iff]
    exact fun _ ↦ ⟨⟨c, MeasureTheory.ae_restrict_of_ae hf_ae⟩,
      ⟨c, MeasureTheory.ae_restrict_of_ae hf_ae⟩⟩
  · intro hmem
    have ht := (mem_homogeneousControlSet_iff x_l x_r V).1 hmem ⟨0, le_rfl⟩
    have hIoi_zero :
        ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi x_r)), (V ⟨0, le_rfl⟩ : ℝ → ℝ) x = 0 :=
      MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.subset_union_right ht
    have hIoi_c :
        ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi x_r)), (V ⟨0, le_rfl⟩ : ℝ → ℝ) x = c :=
      MeasureTheory.ae_restrict_of_ae hf_ae
    have hae_false : ∀ᵐ _ ∂(MeasureTheory.volume.restrict (Set.Ioi x_r)), False := by
      filter_upwards [hIoi_c, hIoi_zero] with _ hxc hx0
      exact (sub_pos.mpr h).ne' (hxc.symm.trans hx0)
    rw [MeasureTheory.ae_iff] at hae_false
    simp at hae_false

/-! ### 2. Full-Line Schrödinger Problem and Exterior-Constant Potentials -/

/-- Pointwise exterior-constancy condition on a time-dependent potential $V(x, t)$: for every
$t \ge 0$, $V(\cdot, t)$ is constant on $(-\infty, x_l)$ and on $(x_r, +\infty)$. -/
def IsExteriorConstantPotential (V : ℝ → ℝ → ℝ) (x_l x_r : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (∃ c_l : ℝ, ∀ x : ℝ, x < x_l → V x t = c_l) ∧
    (∃ c_r : ℝ, ∀ x : ℝ, x_r < x → V x t = c_r)

/-- Pointwise characterization of `IsExteriorConstantPotential`. -/
@[simp, grind =]
theorem isExteriorConstantPotential_iff (V : ℝ → ℝ → ℝ) (x_l x_r : ℝ) :
    IsExteriorConstantPotential V x_l x_r ↔
      ∀ t : ℝ, 0 ≤ t →
        (∃ c_l : ℝ, ∀ x : ℝ, x < x_l → V x t = c_l) ∧
        (∃ c_r : ℝ, ∀ x : ℝ, x_r < x → V x t = c_r) := by
  rfl

/-- Classical full-line solution predicate for the one-dimensional time-dependent Schrödinger
equation $\mathrm{i}\,\partial_t \psi(x, t) = -\partial_x^2 \psi(x, t) + V(x, t)\psi(x, t)$ on
$\mathbb{R} \times (0, \infty)$ with spatial decay $\lim_{|x|\to\infty} \psi(x, t) = 0$ for
$t \ge 0$ and initial condition $\psi(x, 0) = \psi_{\mathrm{ini}}(x)$. -/
def IsFullLineSchrodingerSol
    (ψ : ℝ → ℝ → ℂ) (V : ℝ → ℝ → ℝ) (ψ_ini : ℝ → ℂ) : Prop :=
  (∀ x : ℝ, ∀ t : ℝ, 0 < t →
    DifferentiableAt ℝ (fun s ↦ ψ x s) t ∧
    DifferentiableAt ℝ (fun y ↦ ψ y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ z t) y) x ∧
    Complex.I * deriv (fun s ↦ ψ x s) t =
      -deriv (deriv (fun y ↦ ψ y t)) x + (V x t : ℂ) * ψ x t) ∧
  (∀ t : ℝ, 0 ≤ t →
    Filter.Tendsto (fun x : ℝ ↦ ψ x t) (Filter.cocompact ℝ) (nhds 0)) ∧
  (∀ x : ℝ, ψ x 0 = ψ_ini x)

/-- Unfolded characterization of `IsFullLineSchrodingerSol`. -/
theorem isFullLineSchrodingerSol_def
    (ψ : ℝ → ℝ → ℂ) (V : ℝ → ℝ → ℝ) (ψ_ini : ℝ → ℂ) :
    IsFullLineSchrodingerSol ψ V ψ_ini ↔
      (∀ x : ℝ, ∀ t : ℝ, 0 < t →
        DifferentiableAt ℝ (fun s ↦ ψ x s) t ∧
        DifferentiableAt ℝ (fun y ↦ ψ y t) x ∧
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ ψ z t) y) x ∧
        Complex.I * deriv (fun s ↦ ψ x s) t =
          -deriv (deriv (fun y ↦ ψ y t)) x + (V x t : ℂ) * ψ x t) ∧
      (∀ t : ℝ, 0 ≤ t →
        Filter.Tendsto (fun x : ℝ ↦ ψ x t) (Filter.cocompact ℝ) (nhds 0)) ∧
      (∀ x : ℝ, ψ x 0 = ψ_ini x) := by
  rfl

/-- Harmonic-oscillator ground-state standing wave
$\psi(x, t) = \mathrm{e}^{-\mathrm{i} t} \mathrm{e}^{-x^2 / 2}$. -/
noncomputable def harmonicStandingWave (x t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * t) * (Real.exp (-x ^ 2 / 2) : ℝ)

private lemma hasDerivAt_cexp_neg_I_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)))
      (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (-Complex.I * z))
      (Complex.exp (-Complex.I * t) * (-Complex.I)) (t : ℂ) :=
    (Complex.hasDerivAt_exp (-Complex.I * (t : ℂ))).comp (t : ℂ)
      (hasDerivAt_const_mul (-Complex.I))
  convert h1.comp_ofReal using 1
  ring

private lemma hasDerivAt_real_gaussian (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
    ring
  convert hpow.exp using 1
  ring

private lemma tendsto_neg_sq_div_pos_cocompact {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun x : ℝ ↦ -x ^ 2 / a) (Filter.cocompact ℝ) Filter.atBot := by
  have hdist : Filter.Tendsto (dist (0 : ℝ)) (Filter.cocompact ℝ) Filter.atTop :=
    tendsto_dist_left_cocompact_atTop 0
  have hsq : Filter.Tendsto (fun x : ℝ ↦ dist (0 : ℝ) x ^ 2 / a)
      (Filter.cocompact ℝ) Filter.atTop :=
    ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hdist).atTop_div_const ha
  convert Filter.tendsto_neg_atTop_atBot.comp hsq using 1
  ext x
  simp [Real.dist_eq, neg_div]

/-- Non-trivial standing-wave witness for `IsFullLineSchrodingerSol` with harmonic potential
$V(x, t) = x^2$. -/
theorem harmonicStandingWave_isFullLineSchrodingerSol :
    IsFullLineSchrodingerSol harmonicStandingWave (fun x _ ↦ x ^ 2)
      (fun x ↦ (Real.exp (-x ^ 2 / 2) : ℝ)) ∧ harmonicStandingWave 0 0 ≠ 0 := by
  rw [isFullLineSchrodingerSol_def]
  refine ⟨⟨?_, ?_, fun x ↦ by simp [harmonicStandingWave]⟩, by simp [harmonicStandingWave]⟩
  · intro x t _
    have ht_deriv : HasDerivAt (fun s : ℝ ↦ harmonicStandingWave x s)
        (-Complex.I * Complex.exp (-Complex.I * t) * (Real.exp (-x ^ 2 / 2) : ℝ)) t :=
      (hasDerivAt_cexp_neg_I_mul t).mul_const _
    have hx_deriv : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ harmonicStandingWave z t)
        (Complex.exp (-Complex.I * t) * ((-y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ)) y := fun y ↦
      (hasDerivAt_real_gaussian y).ofReal_comp.const_mul _
    have hderiv1 : (fun y : ℝ ↦ deriv (fun z : ℝ ↦ harmonicStandingWave z t) y) =
        fun y : ℝ ↦ Complex.exp (-Complex.I * t) * ((-y * Real.exp (-y ^ 2 / 2) : ℝ) : ℂ) :=
      funext fun y ↦ (hx_deriv y).deriv
    have hprod_real : HasDerivAt (fun y : ℝ ↦ -y * Real.exp (-y ^ 2 / 2))
        ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)) x :=
      ((hasDerivAt_id x).neg.mul (hasDerivAt_real_gaussian x)).congr_deriv (by simp; ring)
    have hxx_deriv : HasDerivAt (fun y : ℝ ↦ deriv (fun z : ℝ ↦ harmonicStandingWave z t) y)
        (Complex.exp (-Complex.I * t) * (((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ)) x := by
      rw [hderiv1]
      exact hprod_real.ofReal_comp.const_mul _
    refine ⟨ht_deriv.differentiableAt, (hx_deriv x).differentiableAt,
      hxx_deriv.differentiableAt, ?_⟩
    rw [ht_deriv.deriv, hxx_deriv.deriv]
    dsimp [harmonicStandingWave]
    push_cast
    calc Complex.I * (-Complex.I * Complex.exp (-Complex.I * t) * Complex.exp (-x ^ 2 / 2))
      _ = -(Complex.I * Complex.I) *
            (Complex.exp (-Complex.I * t) * Complex.exp (-x ^ 2 / 2)) := by ring
      _ = Complex.exp (-Complex.I * t) * Complex.exp (-x ^ 2 / 2) := by
        rw [Complex.I_mul_I]; ring
      _ = -(Complex.exp (-Complex.I * t) * ((x ^ 2 - 1) * Complex.exp (-x ^ 2 / 2))) +
            x ^ 2 * (Complex.exp (-Complex.I * t) * Complex.exp (-x ^ 2 / 2)) := by ring
  · intro t _
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun x : ℝ ↦ ‖harmonicStandingWave x t‖) =
        fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) := by
      ext x
      dsimp [harmonicStandingWave]
      rw [norm_mul, show -Complex.I * (t : ℂ) = (((-t : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_sq_div_pos_cocompact (by norm_num))

/-- Free-space complexified Gaussian wavepacket
$\psi(x, t) = (1 + 4\mathrm{i}t)^{-1/2} \exp(-x^2 / (1 + 4\mathrm{i}t))$ solving the zero-potential
full-line Schrödinger equation. -/
noncomputable def freeGaussianWavepacket (x t : ℝ) : ℂ :=
  ((1 : ℂ) + 4 * Complex.I * (t : ℂ)) ^ (-1 / 2 : ℂ) *
    Complex.exp (-(x : ℂ) ^ 2 / ((1 : ℂ) + 4 * Complex.I * (t : ℂ)))

private lemma slitPlane_one_add_four_I_mul (t : ℝ) :
    (1 : ℂ) + 4 * Complex.I * (t : ℂ) ∈ Complex.slitPlane :=
  Or.inl (by simp)

private lemma one_add_four_I_mul_ne_zero (t : ℝ) :
    (1 : ℂ) + 4 * Complex.I * (t : ℂ) ≠ 0 :=
  Complex.slitPlane_ne_zero (slitPlane_one_add_four_I_mul t)

private lemma hasDerivAt_one_add_four_I_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + 4 * Complex.I * (s : ℂ)) (4 * Complex.I) t := by
  have h1 : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) + 4 * Complex.I * z) (4 * Complex.I) (t : ℂ) := by
    simpa using (hasDerivAt_const_mul (4 * Complex.I)).const_add (1 : ℂ)
  exact h1.comp_ofReal

private lemma hasDerivAt_freeWavepacket_time (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ freeGaussianWavepacket x s)
      ((-2 * Complex.I * ((1 : ℂ) + 4 * Complex.I * t)⁻¹ +
        4 * Complex.I * (x : ℂ) ^ 2 * ((1 : ℂ) + 4 * Complex.I * t)⁻¹ ^ 2) *
        freeGaussianWavepacket x t) t := by
  let w : ℝ → ℂ := fun s ↦ (1 : ℂ) + 4 * Complex.I * (s : ℂ)
  have hw_ne := one_add_four_I_mul_ne_zero t
  have hw_deriv : HasDerivAt w (4 * Complex.I) t := hasDerivAt_one_add_four_I_mul t
  have hcp := (Complex.hasStrictDerivAt_cpow_const (c := (-1 / 2 : ℂ))
    (slitPlane_one_add_four_I_mul t)).hasDerivAt.comp t (hasDerivAt_one_add_four_I_mul t)
  have hf : HasDerivAt (fun s : ℝ ↦ w s ^ (-1 / 2 : ℂ))
      ((-2 * Complex.I * (w t)⁻¹) * w t ^ (-1 / 2 : ℂ)) t := by
    refine hcp.congr_deriv ?_
    have hexp : (-1 / 2 : ℂ) - 1 = (-1 / 2 : ℂ) + (-1 : ℂ) := by ring
    rw [hexp, Complex.cpow_add _ _ hw_ne, Complex.cpow_neg_one]
    dsimp [w]; ring
  have hg_arg : HasDerivAt (fun s : ℝ ↦ -(x : ℂ) ^ 2 * (w s)⁻¹)
      (4 * Complex.I * (x : ℂ) ^ 2 * (w t)⁻¹ ^ 2) t := by
    convert (hw_deriv.inv hw_ne).const_mul (-(x : ℂ) ^ 2) using 1
    rw [inv_pow]; ring
  have hg : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2 * (w s)⁻¹))
      ((4 * Complex.I * (x : ℂ) ^ 2 * (w t)⁻¹ ^ 2) *
        Complex.exp (-(x : ℂ) ^ 2 * (w t)⁻¹)) t := by
    convert hg_arg.cexp using 1; ring
  convert hf.mul hg using 1
  · ext s; simp [freeGaussianWavepacket, div_eq_mul_inv, w]
  · simp only [freeGaussianWavepacket, div_eq_mul_inv, w]; ring

private lemma hasDerivAt_freeWavepacket_space (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ freeGaussianWavepacket y t)
      ((-2 * (x : ℂ) * ((1 : ℂ) + 4 * Complex.I * t)⁻¹) *
        freeGaussianWavepacket x t) x := by
  let w : ℂ := (1 : ℂ) + 4 * Complex.I * (t : ℂ)
  have harg : HasDerivAt (fun y : ℝ ↦ -(y : ℂ) ^ 2 * w⁻¹) (-2 * (x : ℂ) * w⁻¹) x := by
    have h1 : HasDerivAt (fun z : ℂ ↦ -z ^ 2 * w⁻¹) (-2 * (x : ℂ) * w⁻¹) (x : ℂ) := by
      convert ((hasDerivAt_pow 2 (x : ℂ)).neg.mul_const w⁻¹) using 1; ring
    exact h1.comp_ofReal
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2 * w⁻¹))
      ((-2 * (x : ℂ) * w⁻¹) * Complex.exp (-(x : ℂ) ^ 2 * w⁻¹)) x := by
    convert harg.cexp using 1; ring
  convert hexp.const_mul (w ^ (-1 / 2 : ℂ)) using 1
  · ext y; simp [freeGaussianWavepacket, div_eq_mul_inv, w]
  · simp only [freeGaussianWavepacket, div_eq_mul_inv, w]; ring

/-- Zero-potential ($V = 0$, hence exterior-constant) wavepacket witness for
`IsFullLineSchrodingerSol`. -/
theorem freeGaussianWavepacket_isFullLineSchrodingerSol :
    IsFullLineSchrodingerSol freeGaussianWavepacket (fun _ _ ↦ 0)
      (fun x ↦ Complex.exp (-(x : ℂ) ^ 2)) ∧ freeGaussianWavepacket 0 0 ≠ 0 := by
  rw [isFullLineSchrodingerSol_def]
  refine ⟨⟨?_, ?_, fun x ↦ by simp [freeGaussianWavepacket]⟩, by simp [freeGaussianWavepacket]⟩
  · intro x t _
    let w : ℂ := (1 : ℂ) + 4 * Complex.I * (t : ℂ)
    have ht_deriv := hasDerivAt_freeWavepacket_time x t
    have hx_deriv := hasDerivAt_freeWavepacket_space x t
    have hderiv1 : (fun y : ℝ ↦ deriv (fun z : ℝ ↦ freeGaussianWavepacket z t) y) =
        fun y : ℝ ↦ (-2 * (y : ℂ) * w⁻¹) * freeGaussianWavepacket y t :=
      funext fun y ↦ (hasDerivAt_freeWavepacket_space y t).deriv
    have hlin : HasDerivAt (fun y : ℝ ↦ -2 * (y : ℂ) * w⁻¹) (-2 * w⁻¹) x := by
      have h1 : HasDerivAt (fun z : ℂ ↦ -2 * z * w⁻¹) (-2 * w⁻¹) (x : ℂ) := by
        simpa using ((hasDerivAt_id (x : ℂ)).const_mul (-2 : ℂ)).mul_const w⁻¹
      exact h1.comp_ofReal
    have hxx_deriv : HasDerivAt
        (fun y : ℝ ↦ deriv (fun z : ℝ ↦ freeGaussianWavepacket z t) y)
        ((-2 * w⁻¹ + 4 * (x : ℂ) ^ 2 * w⁻¹ ^ 2) * freeGaussianWavepacket x t) x := by
      rw [hderiv1]
      convert hlin.mul hx_deriv using 1; ring
    refine ⟨ht_deriv.differentiableAt, hx_deriv.differentiableAt,
      hxx_deriv.differentiableAt, ?_⟩
    rw [ht_deriv.deriv, hxx_deriv.deriv]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    dsimp [w]
    calc Complex.I * ((-2 * Complex.I * ((1 : ℂ) + 4 * Complex.I * t)⁻¹ +
            4 * Complex.I * (x : ℂ) ^ 2 * ((1 : ℂ) + 4 * Complex.I * t)⁻¹ ^ 2) *
            freeGaussianWavepacket x t)
      _ = (-(Complex.I * Complex.I) * 2 * ((1 : ℂ) + 4 * Complex.I * t)⁻¹ +
            (Complex.I * Complex.I) * 4 * (x : ℂ) ^ 2 *
              ((1 : ℂ) + 4 * Complex.I * t)⁻¹ ^ 2) * freeGaussianWavepacket x t := by ring
      _ = -((-2 * ((1 : ℂ) + 4 * Complex.I * t)⁻¹ +
            4 * (x : ℂ) ^ 2 * ((1 : ℂ) + 4 * Complex.I * t)⁻¹ ^ 2) *
            freeGaussianWavepacket x t) := by
        rw [Complex.I_mul_I]; ring
  · intro t _
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let w : ℂ := (1 : ℂ) + 4 * Complex.I * (t : ℂ)
    have hre : ∀ x : ℝ, (-(x : ℂ) ^ 2 / w).re = -x ^ 2 / (1 + 16 * t ^ 2) := fun x ↦ by
      have hnum : (-(x : ℂ) ^ 2).re * w.re + (-(x : ℂ) ^ 2).im * w.im = -x ^ 2 := by
        simp [w, sq]
      have hden : Complex.normSq w = 1 + 16 * t ^ 2 := by
        simp only [Complex.normSq_apply, w, Complex.add_re, Complex.one_re, Complex.mul_re,
          Complex.re_ofNat, Complex.I_re, mul_zero, Complex.im_ofNat, Complex.I_im, mul_one,
          sub_zero, Complex.ofReal_re, zero_mul, add_zero, Complex.add_im, Complex.one_im,
          Complex.mul_im, Complex.ofReal_im]
        ring
      rw [Complex.div_re, ← add_div, hnum, hden]
    have hnorm : (fun x : ℝ ↦ ‖freeGaussianWavepacket x t‖) =
        fun x : ℝ ↦ ‖w ^ (-1 / 2 : ℂ)‖ * Real.exp (-x ^ 2 / (1 + 16 * t ^ 2)) := by
      ext x
      dsimp [freeGaussianWavepacket, w]
      rw [norm_mul, Complex.norm_exp, hre x]
    rw [hnorm]
    have ha : 0 < 1 + 16 * t ^ 2 := by positivity
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_sq_div_pos_cocompact ha)).const_mul ‖w ^ (-1 / 2 : ℂ)‖

end Papers.arxiv_2403_14436
