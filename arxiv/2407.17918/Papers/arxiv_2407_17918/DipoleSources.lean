module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandra Koulouri, Mike Brookes, and Ville Rimpilainen, "Vector tomography for reconstructing
electric fields with non-zero divergence in bounded domains", arXiv:2407.17918 (v1),
https://arxiv.org/abs/2407.17918v1 (DOI: 10.1016/j.jcp.2016.10.037). Original paper copyright (c)
2016/2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_17918.TransverseSource
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Focal Dipole Current Sources, Sinogram Distributional Pairings, and Transverse Sparsity

Formalization of focal multi-dipole current distributions via canonical planar and one-dimensional
Dirac measures, the distributional sinogram derivation of the transverse $\Omega$-Radon
measurement for integrable and multi-dipole sources, PDE-to-sinogram and nascent-dipole weak-star
bridges on $B(0, R)$, and transverse-ray sparsity characterizations with a concrete unit-disk
witness from Alexandra Koulouri, Mike Brookes, and Ville Rimpiläinen, *Vector tomography for
reconstructing electric fields with non-zero divergence in bounded domains*
(`arXiv:2407.17918v1`), proved under standard Lean axioms.

## Main declarations

- **Dirac pushforward & spatial dipole pairing**: `map_inner_dirac`,
  `dirac_radonLine_eq_dirac_singleton`, `dipoleSpatialPairing`,
  `dipoleSpatialPairing_eq_sum_indicator`, `dipoleSpatialPairing_eq_zero_of_forall_notMem`,
  `dipoleSpatialPairing_eq_sum_of_mem`.
- **Offset domain & sinogram derivation**: `radonOffsetDomain`,
  `radonOffsetDomain_eq_Ioc_two_pi`, `setIntegral_transverseIntegral_mul_eq_integral`,
  `integral_transverseIntegral_mul_test`, `sinogramPairing_transverseIntegral_eq_spatial`,
  `sinogramPairing_radonOffsetDomain_eq_intervalIntegral`, `dipoleSinogramPairing`,
  `dipoleSpatialPairing_sinogram_eq_point_sum`,
  `dipolePointSum_integral_eq_sum_dirac_integral`,
  `sum_dirac_integral_eq_dipoleSinogramPairing`,
  `dipoleSpatialPairing_sinogram_eq_dipoleSinogramPairing`,
  `dipoleSinogramPairing_eq_intervalIntegral`.
- **Transverse dipole functional & PDE bridges**: `transverseDipoleFunctional`,
  `transverseIntegral_ball_sinogram_eq_neg_inv_mul_of_bdd`,
  `transverseIntegral_ball_sinogram_eq_neg_inv_mul`,
  `tendsto_transverseIntegral_ball_sinogram_of_nascent_dipoles`.
- **Transverse-ray sparsity & unit-disk witness**: `dipoleRayTransversePairing`,
  `dirac_offset_singleton_eq_zero_of_notMem_radonLine`,
  `dipoleRayTransversePairing_eq_zero_of_disjoint_tsupport`,
  `transverseDipoleFunctional_eq_zero_of_vanish_on_sinogram_locus`,
  `dipoleRayTransversePairing_eq_zero_of_parallel_moment`,
  `dipoleRayTransversePairing_single_perp_moment`, `integral_toSphere_inner_sq`,
  `exists_nonneg_hasCompactSupport_transverseDipoleFunctional_ne_zero`,
  `unitDisk_dipoleRay_sparsity_witness`.

## Source correspondence

From `UNMARKED_revision_koulouri.tex` (`arXiv:2407.17918v1`):
- Section 2.1 (lines 285–296): distributional test-function pairing $\langle f, \varphi \rangle$.
- Section 3.4 (`\label{fs}`, Equation 568, `\label{eq:DipoleSourceAndRadonIntegral}` lines
  572–602, `\label{eq:IL}` lines 605–608): multi-dipole source representation, projected offset
  set $U$, sinogram pairing derivation, and transverse dipole measurement identity.
- Section 3.4 & Figure 2 (`\label{fig:LineOrthogonalToVectorMoment}`, lines 628–640): transverse
  line-measurement sparsity across off-source, parallel-moment, and perpendicular-moment lines.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_17918

open InnerProductSpace MeasureTheory Real
open scoped Topology Interval

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "𝕊¹" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private noncomputable def coordCLM (i : Fin 2) : ℝ² →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i
private lemma inner_two_vec (x y : ℝ²) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma norm_sq_two_vec (x : ℝ²) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
private lemma integrable_toSphere_of_continuous {g : 𝕊¹ → ℝ} (hg : Continuous g) :
    Integrable g (Measure.toSphere (volume : Measure ℝ²)) := by
  have : IsFiniteMeasure (Measure.toSphere (volume : Measure ℝ²)) :=
    ⟨by rw [toSphere_volume_two_univ]; exact ENNReal.ofReal_lt_top⟩
  exact integrableOn_univ.mp (hg.continuousOn.integrableOn_compact isCompact_univ)
private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s)
    refine ⟨?_, by simp only [Finset.sum_insert ha]; rw [integral_add hfa hint_s, heq_s]⟩
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]; exact hfa.add hint_s

section DiracDipoleSpatial

/-- Pushforward of $\delta_{x_0}$ along $x \mapsto \langle x, \omega \rangle$ equals
$\delta_{\langle x_0, \omega \rangle}$. -/
theorem map_inner_dirac (x₀ : ℝ²) (ω : 𝕊¹) :
    Measure.map (fun x : ℝ² ↦ ⟪x, ω.1⟫_ℝ) (Measure.dirac x₀) = Measure.dirac ⟪x₀, ω.1⟫_ℝ :=
  Measure.map_dirac' (by fun_prop) x₀

/-- Planar Dirac mass of $L(l, \omega)$ equals the one-dimensional Dirac mass of $\{l\}$ at
$\langle x_0, \omega \rangle$. -/
theorem dirac_radonLine_eq_dirac_singleton (x₀ : ℝ²) (ω : 𝕊¹) (l : ℝ) :
    (Measure.dirac x₀) (radonLine ω l) = (Measure.dirac ⟪x₀, ω.1⟫_ℝ) {l} := by
  have hmeas : Measurable (fun x : ℝ² ↦ ⟪x, ω.1⟫_ℝ) := by fun_prop
  rw [← map_inner_dirac x₀ ω, Measure.map_apply hmeas (measurableSet_singleton l), radonLine_def]
  rfl

/-- Spatial distributional pairing of $j^s(x) = \sum_{i=1}^{N_s} q_i \delta(x - x_i)$ on
$\Omega \subseteq \mathbb{R}^2$ against $\Psi : \mathbb{R}^2 \to \mathbb{R}^2$ via
`Measure.dirac`. -/
noncomputable def dipoleSpatialPairing {N_s : ℕ} (Ω : Set ℝ²) (pos mom : Fin N_s → ℝ²)
    (Ψ : ℝ² → ℝ²) : ℝ := ∑ i : Fin N_s, ∫ x in Ω, ⟪mom i, Ψ x⟫_ℝ ∂Measure.dirac (pos i)
lemma dipoleSpatialPairing_def {N_s : ℕ} (Ω : Set ℝ²) (pos mom : Fin N_s → ℝ²) :
    dipoleSpatialPairing Ω pos mom =
      fun Ψ : ℝ² → ℝ² ↦ ∑ i : Fin N_s, ∫ x in Ω, ⟪mom i, Ψ x⟫_ℝ ∂Measure.dirac (pos i) := by rfl
@[simp, grind =] theorem dipoleSpatialPairing_apply {N_s : ℕ} (Ω : Set ℝ²)
    (pos mom : Fin N_s → ℝ²) (Ψ : ℝ² → ℝ²) : dipoleSpatialPairing Ω pos mom Ψ =
      ∑ i : Fin N_s, ∫ x in Ω, ⟪mom i, Ψ x⟫_ℝ ∂Measure.dirac (pos i) := by rfl

/-- Indicator-sum evaluation of `dipoleSpatialPairing`, filtering out dipoles outside $\Omega$. -/
theorem dipoleSpatialPairing_eq_sum_indicator {N_s : ℕ} (Ω : Set ℝ²) (pos mom : Fin N_s → ℝ²)
    (Ψ : ℝ² → ℝ²) : dipoleSpatialPairing Ω pos mom Ψ =
      ∑ i : Fin N_s, Ω.indicator (fun x ↦ ⟪mom i, Ψ x⟫_ℝ) (pos i) := by
  rw [dipoleSpatialPairing_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by classical rw [setIntegral_dirac, Set.indicator_apply]

/-- If all dipole locations lie outside $\Omega$, `dipoleSpatialPairing` vanishes identically. -/
theorem dipoleSpatialPairing_eq_zero_of_forall_notMem {N_s : ℕ} {Ω : Set ℝ²}
    {pos : Fin N_s → ℝ²} (mom : Fin N_s → ℝ²) (hpos : ∀ i, pos i ∉ Ω) (Ψ : ℝ² → ℝ²) :
    dipoleSpatialPairing Ω pos mom Ψ = 0 := by
  rw [dipoleSpatialPairing_eq_sum_indicator]
  exact Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (hpos i) _

/-- When every dipole location $x_i$ belongs to $\Omega$, `dipoleSpatialPairing` evaluates to
$\sum_{i=1}^{N_s} \langle q_i, \Psi(x_i) \rangle$. -/
theorem dipoleSpatialPairing_eq_sum_of_mem {N_s : ℕ} {Ω : Set ℝ²} {pos : Fin N_s → ℝ²}
    (mom : Fin N_s → ℝ²) (hpos : ∀ i, pos i ∈ Ω) (Ψ : ℝ² → ℝ²) :
    dipoleSpatialPairing Ω pos mom Ψ = ∑ i : Fin N_s, ⟪mom i, Ψ (pos i)⟫_ℝ := by
  rw [dipoleSpatialPairing_eq_sum_indicator]
  exact Finset.sum_congr rfl fun i _ ↦ Set.indicator_of_mem (hpos i) _
theorem dipoleSpatialPairing_zero {N_s : ℕ} (Ω : Set ℝ²) (pos mom : Fin N_s → ℝ²) :
    dipoleSpatialPairing Ω pos mom 0 = 0 := by simp
theorem dipoleSpatialPairing_add {N_s : ℕ} (Ω : Set ℝ²) (pos mom : Fin N_s → ℝ²)
    (Ψ₁ Ψ₂ : ℝ² → ℝ²) : dipoleSpatialPairing Ω pos mom (Ψ₁ + Ψ₂) =
      dipoleSpatialPairing Ω pos mom Ψ₁ + dipoleSpatialPairing Ω pos mom Ψ₂ := by
  simp only [dipoleSpatialPairing_eq_sum_indicator, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : pos i ∈ Ω <;> simp [hi, inner_add_right]
theorem dipoleSpatialPairing_smul {N_s : ℕ} (Ω : Set ℝ²) (pos mom : Fin N_s → ℝ²) (c : ℝ)
    (Ψ : ℝ² → ℝ²) : dipoleSpatialPairing Ω pos mom (c • Ψ) =
      c * dipoleSpatialPairing Ω pos mom Ψ := by
  simp only [dipoleSpatialPairing_eq_sum_indicator, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : pos i ∈ Ω <;> simp [hi, real_inner_smul_right]

end DiracDipoleSpatial

section SinogramDistributionalDerivation

/-- Projected Radon offset domain
$U(\Omega) = \{\langle x, \omega \rangle : x \in \Omega, \omega \in \mathbb{S}^1\}$. -/
def radonOffsetDomain (Ω : Set ℝ²) : Set ℝ := {l : ℝ | ∃ x ∈ Ω, ∃ ω : 𝕊¹, ⟪x, ω.1⟫_ℝ = l}
lemma radonOffsetDomain_def (Ω : Set ℝ²) :
    radonOffsetDomain Ω = {l : ℝ | ∃ x ∈ Ω, ∃ ω : 𝕊¹, ⟪x, ω.1⟫_ℝ = l} := by rfl
@[simp, grind =] theorem mem_radonOffsetDomain_iff {Ω : Set ℝ²} {l : ℝ} :
    l ∈ radonOffsetDomain Ω ↔ ∃ x ∈ Ω, ∃ ω : 𝕊¹, ⟪x, ω.1⟫_ℝ = l := by rfl
theorem mem_radonOffsetDomain_of_mem {Ω : Set ℝ²} {x : ℝ²} (hx : x ∈ Ω) (ω : 𝕊¹) :
    ⟪x, ω.1⟫_ℝ ∈ radonOffsetDomain Ω := ⟨x, hx, ω, rfl⟩

private lemma exists_mem_Ioc_two_pi_unitCircleMap (ω : 𝕊¹) :
    ∃ φ ∈ Set.Ioc (0 : ℝ) (2 * π), unitCircleMap φ = ω := by
  let a := ω.1.ofLp 0; let b := ω.1.ofLp 1
  have hsq : a ^ 2 + b ^ 2 = 1 := by
    linarith [norm_sq_two_vec ω.1, sq_eq_one_iff.mpr (Or.inl (show ‖ω.1‖ = 1 by simp))]
  have ha : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
  have hb_abs : |b| = √(1 - a ^ 2) := by
    rw [← sqrt_sq_eq_abs, show b ^ 2 = 1 - a ^ 2 by linarith]
  by_cases ha1 : a = 1
  · refine ⟨2 * π, ⟨by linarith [pi_pos], le_rfl⟩, Subtype.ext ?_⟩
    have hb0 : b = 0 := by nlinarith
    ext i; fin_cases i <;> simp [unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one, ha1, hb0, a, b]
  · have ha_lt : a < 1 := lt_of_le_of_ne ha.2 ha1
    by_cases hb_pos : 0 < b
    · refine ⟨arccos a, ⟨arccos_pos.mpr ha_lt,
        (arccos_le_pi a).trans (by linarith [pi_pos])⟩, Subtype.ext ?_⟩
      ext i; fin_cases i <;> simp [unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one,
        cos_arccos ha.1 ha.2, sin_arccos, ← hb_abs, abs_of_pos hb_pos, a, b]
    · push Not at hb_pos
      refine ⟨2 * π - arccos a, ⟨by linarith [arccos_le_pi a, pi_pos],
        by linarith [arccos_pos.mpr ha_lt]⟩, Subtype.ext ?_⟩
      ext i; fin_cases i
      · simp [unitCircleMap_ofLp_zero, cos_two_pi_sub, cos_arccos ha.1 ha.2, a]
      · have hsin : sin (2 * π - arccos a) = -sin (arccos a) := by
          rw [sub_eq_add_neg, add_comm, sin_add_two_pi, sin_neg]
        simp [unitCircleMap_ofLp_one, hsin, sin_arccos, ← hb_abs, abs_of_nonpos hb_pos, b]

/-- Parametrization of `radonOffsetDomain Ω` over angles $\phi \in (0, 2\pi]$ via
`unitCircleMap`. -/
theorem radonOffsetDomain_eq_Ioc_two_pi (Ω : Set ℝ²) : radonOffsetDomain Ω =
      {l : ℝ | ∃ x ∈ Ω, ∃ φ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
        ⟪x, (MeasureTheory.unitCircleMap φ).1⟫_ℝ = l} := by
  ext l; rw [mem_radonOffsetDomain_iff]
  refine ⟨fun ⟨x, hx, ω, hω⟩ ↦ ?_, fun ⟨x, hx, φ, _, hφ⟩ ↦ ⟨x, hx, _, hφ⟩⟩
  obtain ⟨φ, hφ_mem, rfl⟩ := exists_mem_Ioc_two_pi_unitCircleMap ω; exact ⟨x, hx, φ, hφ_mem, hω⟩

private lemma transverseIntegral_eq_zero_of_forall_inner_ne {Ω : Set ℝ²} (j_s : ℝ² → ℝ²) (ω : 𝕊¹)
    {l : ℝ} (hl : ∀ x ∈ Ω, ⟪x, ω.1⟫_ℝ ≠ l) : transverseIntegral Ω j_s ω l = 0 := by
  have hsc (f : ℝ² → ℝ) : omegaRadonScalar Ω f ω l = 0 := by
    have hind : (fun t : ℝ ↦ Ω.indicator f (l • ω.1 + t • perpUnit2 ω.1)) = 0 := funext fun t ↦
      Set.indicator_of_notMem (fun hm ↦ hl _ hm (inner_add_smul_perpUnit2 ω l t)) f
    rw [omegaRadonScalar_apply, realRadonTransform_apply, hind]; simp
  rw [transverseIntegral_apply, inner_two_vec, omegaRadonVec_ofLp, omegaRadonVec_ofLp,
    hsc _, hsc _]; ring

/-- Restricting the offset integral of `transverseIntegral Ω j_s ω l * φ (ω, l)` to any
$U \subseteq \mathbb{R}$ containing $\{\langle x, \omega \rangle : x \in \Omega\}$ preserves
its value. -/
theorem setIntegral_transverseIntegral_mul_eq_integral {Ω : Set ℝ²} {U : Set ℝ}
    (j_s : ℝ² → ℝ²) (φ : 𝕊¹ × ℝ → ℝ) (ω : 𝕊¹) (hU : ∀ x ∈ Ω, ⟪x, ω.1⟫_ℝ ∈ U) :
    (∫ l in U, transverseIntegral Ω j_s ω l * φ (ω, l)) =
      ∫ l : ℝ, transverseIntegral Ω j_s ω l * φ (ω, l) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hlU ↦ by
    rw [transverseIntegral_eq_zero_of_forall_inner_ne j_s ω
      (fun x hx hxl ↦ hlU (by rw [← hxl]; exact hU x hx)), zero_mul]
theorem setIntegral_radonOffsetDomain_transverseIntegral_mul {Ω : Set ℝ²}
    (j_s : ℝ² → ℝ²) (φ : 𝕊¹ × ℝ → ℝ) (ω : 𝕊¹) :
    (∫ l in radonOffsetDomain Ω, transverseIntegral Ω j_s ω l * φ (ω, l)) =
      ∫ l : ℝ, transverseIntegral Ω j_s ω l * φ (ω, l) :=
  setIntegral_transverseIntegral_mul_eq_integral j_s φ ω fun _ hx ↦
    mem_radonOffsetDomain_of_mem hx ω

/-- Fixed-direction Fubini–Radon duality between the offset pairing of `transverseIntegral Ω j_s`
and the spatial integral over $\Omega$ for bounded measurable test slices. -/
theorem integral_transverseIntegral_mul_test {Ω : Set ℝ²} (hΩ : MeasurableSet Ω)
    {j_s : ℝ² → ℝ²} {φ : 𝕊¹ × ℝ → ℝ} (hjs : IntegrableOn j_s Ω volume) (ω : 𝕊¹)
    (hφ_meas : Measurable (fun l : ℝ ↦ φ (ω, l))) {M : ℝ} (hφ_bdd : ∀ l : ℝ, |φ (ω, l)| ≤ M) :
    (∫ l : ℝ, transverseIntegral Ω j_s ω l * φ (ω, l)) =
      ∫ x in Ω, ⟪ω.1, j_s x⟫_ℝ * φ (ω, ⟪x, ω.1⟫_ℝ) := by
  have hint_x (i : Fin 2) :
      IntegrableOn (fun x : ℝ² ↦ (j_s x).ofLp i * φ (ω, ⟪x, ω.1⟫_ℝ)) Ω volume := by
    have hg : Integrable (fun x : ℝ² ↦ (j_s x).ofLp i) (volume.restrict Ω) :=
      (coordCLM i).integrable_comp hjs
    have hf_b : ∀ᵐ x ∂volume.restrict Ω, ‖φ (ω, ⟪x, ω.1⟫_ℝ)‖ ≤ M :=
      Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hφ_bdd ⟪x, ω.1⟫_ℝ
    simpa [IntegrableOn, mul_comm] using
      hg.bdd_mul (hφ_meas.comp (by fun_prop)).aestronglyMeasurable hf_b
  have hint_l (i : Fin 2) :
      Integrable (fun l : ℝ ↦ omegaRadonScalar Ω (fun x ↦ (j_s x).ofLp i) ω l * φ (ω, l))
        volume := by
    have hind : Ω.indicator (fun x : ℝ² ↦ (j_s x).ofLp i * φ (ω, ⟪x, ω.1⟫_ℝ)) =
        fun x : ℝ² ↦ Ω.indicator (fun y ↦ (j_s y).ofLp i) x * φ (ω, ⟪x, ω.1⟫_ℝ) := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    have h1 := (hint_x i).integrable_indicator hΩ
    rw [hind] at h1; simp only [omegaRadonScalar_apply]
    exact integrable_realRadonTransform_mul_test (f := Ω.indicator fun y ↦ (j_s y).ofLp i)
      (φ := fun l ↦ φ (ω, l)) ω h1
  have hdl : (fun l : ℝ ↦ transverseIntegral Ω j_s ω l * φ (ω, l)) =
      fun l : ℝ ↦ ω.1.ofLp 0 * (omegaRadonScalar Ω (fun x ↦ (j_s x).ofLp 0) ω l * φ (ω, l)) +
        ω.1.ofLp 1 * (omegaRadonScalar Ω (fun x ↦ (j_s x).ofLp 1) ω l * φ (ω, l)) :=
    funext fun l ↦ by
      rw [transverseIntegral_apply, inner_two_vec, omegaRadonVec_ofLp, omegaRadonVec_ofLp]; ring
  have hdx : (fun x : ℝ² ↦ ⟪ω.1, j_s x⟫_ℝ * φ (ω, ⟪x, ω.1⟫_ℝ)) =
      fun x : ℝ² ↦ ω.1.ofLp 0 * ((j_s x).ofLp 0 * φ (ω, ⟪x, ω.1⟫_ℝ)) +
        ω.1.ofLp 1 * ((j_s x).ofLp 1 * φ (ω, ⟪x, ω.1⟫_ℝ)) :=
    funext fun x ↦ by rw [inner_two_vec]; ring
  rw [hdl, integral_add ((hint_l 0).const_mul _) ((hint_l 1).const_mul _), integral_const_mul,
    integral_const_mul, integral_omegaRadonScalar_mul_test Ω hΩ ω (hint_x 0),
    integral_omegaRadonScalar_mul_test Ω hΩ ω (hint_x 1), hdx,
    integral_add ((hint_x 0).const_mul _) ((hint_x 1).const_mul _), integral_const_mul,
    integral_const_mul]

/-- Two-dimensional sinogram pairing of `transverseIntegral Ω j_s` against bounded measurable
$\varphi : \mathbb{S}^1 \times \mathbb{R} \to \mathbb{R}$. -/
theorem sinogramPairing_transverseIntegral_eq_spatial {Ω : Set ℝ²} (hΩ : MeasurableSet Ω)
    {j_s : ℝ² → ℝ²} {φ : 𝕊¹ × ℝ → ℝ} (hjs : IntegrableOn j_s Ω volume) (hφ_meas : Measurable φ)
    {M : ℝ} (hφ_bdd : ∀ p : 𝕊¹ × ℝ, |φ p| ≤ M) :
    (∫ ω, (∫ l : ℝ, transverseIntegral Ω j_s ω l * φ (ω, l)) ∂Measure.toSphere volume) =
      ∫ ω, (∫ x in Ω, ⟪ω.1, j_s x⟫_ℝ * φ (ω, ⟪x, ω.1⟫_ℝ)) ∂Measure.toSphere volume := by
  congr 1 with ω; exact integral_transverseIntegral_mul_test hΩ hjs ω
    (hφ_meas.comp (measurable_const.prodMk measurable_id)) fun l ↦ hφ_bdd (ω, l)

/-- Restricted-offset $U = \mathrm{radonOffsetDomain}(\Omega)$ and $[0, 2\pi]$ angular-integral
sinogram pairing identity for compactly supported continuous $\varphi$. -/
theorem sinogramPairing_radonOffsetDomain_eq_intervalIntegral {Ω : Set ℝ²} (hΩ : MeasurableSet Ω)
    {j_s : ℝ² → ℝ²} {φ : 𝕊¹ × ℝ → ℝ} (hjs : IntegrableOn j_s Ω volume) (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) :
    (∫ ω, (∫ l in radonOffsetDomain Ω, transverseIntegral Ω j_s ω l * φ (ω, l))
        ∂Measure.toSphere volume) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ x in Ω, ⟪(MeasureTheory.unitCircleMap θ).1, j_s x⟫_ℝ *
        φ (MeasureTheory.unitCircleMap θ, ⟪x, (MeasureTheory.unitCircleMap θ).1⟫_ℝ) := by
  obtain ⟨M, hM⟩ := hsupp.isCompact.bddAbove_image (continuous_abs.comp hφ).continuousOn
  have hbdd : ∀ p : 𝕊¹ × ℝ, |φ p| ≤ max M 0 := fun p ↦ by
    by_cases hp : p ∈ tsupport φ
    · exact (hM (Set.mem_image_of_mem _ hp)).trans (le_max_left M 0)
    · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]; exact le_max_right M 0
  calc (∫ ω, (∫ l in radonOffsetDomain Ω, transverseIntegral Ω j_s ω l * φ (ω, l))
          ∂Measure.toSphere volume)
      = ∫ ω, (∫ l : ℝ, transverseIntegral Ω j_s ω l * φ (ω, l)) ∂Measure.toSphere volume := by
        congr 1 with ω; exact setIntegral_radonOffsetDomain_transverseIntegral_mul j_s φ ω
    _ = ∫ ω, (∫ x in Ω, ⟪ω.1, j_s x⟫_ℝ * φ (ω, ⟪x, ω.1⟫_ℝ)) ∂Measure.toSphere volume :=
        sinogramPairing_transverseIntegral_eq_spatial hΩ hjs hφ.measurable hbdd
    _ = _ := integral_toSphere_two_eq_intervalIntegral _

/-- Sinogram distributional pairing
$\langle \sum_{i=1}^{N_s} (\hat{s}^\perp \cdot q_i) \delta(k - x_i \cdot \hat{s}^\perp),
\varphi \rangle$ via `Measure.toSphere volume` and one-dimensional `Measure.dirac`. -/
noncomputable def dipoleSinogramPairing {N_s : ℕ} (pos mom : Fin N_s → ℝ²)
    (φ : 𝕊¹ × ℝ → ℝ) : ℝ :=
  ∫ ω, (∑ i : Fin N_s, ∫ k : ℝ, ⟪ω.1, mom i⟫_ℝ * φ (ω, k) ∂Measure.dirac ⟪pos i, ω.1⟫_ℝ)
    ∂Measure.toSphere volume
lemma dipoleSinogramPairing_def {N_s : ℕ} (pos mom : Fin N_s → ℝ²) :
    dipoleSinogramPairing pos mom = fun φ : 𝕊¹ × ℝ → ℝ ↦
      ∫ ω, (∑ i : Fin N_s, ∫ k : ℝ, ⟪ω.1, mom i⟫_ℝ * φ (ω, k) ∂Measure.dirac ⟪pos i, ω.1⟫_ℝ)
        ∂Measure.toSphere volume := by rfl
@[simp, grind =] theorem dipoleSinogramPairing_apply {N_s : ℕ} (pos mom : Fin N_s → ℝ²)
    (φ : 𝕊¹ × ℝ → ℝ) : dipoleSinogramPairing pos mom φ =
      ∫ ω, (∑ i : Fin N_s, ∫ k : ℝ, ⟪ω.1, mom i⟫_ℝ * φ (ω, k) ∂Measure.dirac ⟪pos i, ω.1⟫_ℝ)
        ∂Measure.toSphere volume := by rfl
theorem dipoleSinogramPairing_eq_integral_sum {N_s : ℕ} (pos mom : Fin N_s → ℝ²)
    (φ : 𝕊¹ × ℝ → ℝ) : dipoleSinogramPairing pos mom φ =
      ∫ ω, (∑ i : Fin N_s, ⟪ω.1, mom i⟫_ℝ * φ (ω, ⟪pos i, ω.1⟫_ℝ)) ∂Measure.toSphere volume := by
  rw [dipoleSinogramPairing_apply]
  congr 1 with ω; exact Finset.sum_congr rfl fun i _ ↦ integral_dirac _ _

/-- Point-sum reduction of the spherical integral of `dipoleSpatialPairing` against sinogram
plane-wave fields $\varphi(\omega, \langle x, \omega \rangle)\omega$ when $x_i \in \Omega$. -/
theorem dipoleSpatialPairing_sinogram_eq_point_sum {N_s : ℕ} {Ω : Set ℝ²} {pos : Fin N_s → ℝ²}
    (mom : Fin N_s → ℝ²) (hpos : ∀ i, pos i ∈ Ω) (φ : 𝕊¹ × ℝ → ℝ) :
    (∫ ω, dipoleSpatialPairing Ω pos mom (fun x ↦ φ (ω, ⟪x, ω.1⟫_ℝ) • ω.1)
        ∂Measure.toSphere volume) =
      ∫ ω, (∑ i : Fin N_s, ⟪ω.1, mom i⟫_ℝ * φ (ω, ⟪pos i, ω.1⟫_ℝ)) ∂Measure.toSphere volume := by
  congr 1 with ω; rw [dipoleSpatialPairing_eq_sum_of_mem mom hpos]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_smul_right, real_inner_comm (mom i) ω.1, mul_comm]

/-- Sum-outside one-dimensional Dirac representation of the multi-dipole spherical pairing for
continuous $\varphi$. -/
theorem dipolePointSum_integral_eq_sum_dirac_integral {N_s : ℕ} (pos mom : Fin N_s → ℝ²)
    {φ : 𝕊¹ × ℝ → ℝ} (hφ : Continuous φ) :
    (∫ ω, (∑ i : Fin N_s, ⟪ω.1, mom i⟫_ℝ * φ (ω, ⟪pos i, ω.1⟫_ℝ)) ∂Measure.toSphere volume) =
      ∑ i : Fin N_s, ∫ ω, (∫ k : ℝ, ⟪ω.1, mom i⟫_ℝ * φ (ω, k) ∂Measure.dirac ⟪pos i, ω.1⟫_ℝ)
        ∂Measure.toSphere volume := by
  rw [(integral_finset_sum_real Finset.univ
    (fun _ _ ↦ integrable_toSphere_of_continuous (by fun_prop))).2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1 with ω
  exact (integral_dirac (fun k ↦ ⟪ω.1, mom i⟫_ℝ * φ (ω, k)) ⟪pos i, ω.1⟫_ℝ).symm

/-- Interchange of dipole summation and spherical integration into `dipoleSinogramPairing`. -/
theorem sum_dirac_integral_eq_dipoleSinogramPairing {N_s : ℕ} (pos mom : Fin N_s → ℝ²)
    {φ : 𝕊¹ × ℝ → ℝ} (hφ : Continuous φ) :
    (∑ i : Fin N_s, ∫ ω, (∫ k : ℝ, ⟪ω.1, mom i⟫_ℝ * φ (ω, k) ∂Measure.dirac ⟪pos i, ω.1⟫_ℝ)
        ∂Measure.toSphere volume) = dipoleSinogramPairing pos mom φ := by
  rw [← dipolePointSum_integral_eq_sum_dirac_integral pos mom hφ,
    dipoleSinogramPairing_eq_integral_sum]

/-- Spatial-to-sinogram distributional identity for multi-dipole sources inside $\Omega$. -/
theorem dipoleSpatialPairing_sinogram_eq_dipoleSinogramPairing {N_s : ℕ} {Ω : Set ℝ²}
    {pos : Fin N_s → ℝ²} (mom : Fin N_s → ℝ²) (hpos : ∀ i, pos i ∈ Ω) (φ : 𝕊¹ × ℝ → ℝ) :
    (∫ ω, dipoleSpatialPairing Ω pos mom (fun x ↦ φ (ω, ⟪x, ω.1⟫_ℝ) • ω.1)
        ∂Measure.toSphere volume) = dipoleSinogramPairing pos mom φ := by
  rw [dipoleSpatialPairing_sinogram_eq_point_sum mom hpos, dipoleSinogramPairing_eq_integral_sum]

/-- Angular $[0, 2\pi]$ interval-integral representation of `dipoleSinogramPairing`. -/
theorem dipoleSinogramPairing_eq_intervalIntegral {N_s : ℕ} (pos mom : Fin N_s → ℝ²)
    (φ : 𝕊¹ × ℝ → ℝ) : dipoleSinogramPairing pos mom φ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i : Fin N_s,
        ∫ k : ℝ, ⟪(unitCircleMap θ).1, mom i⟫_ℝ * φ (unitCircleMap θ, k)
          ∂Measure.dirac ⟪pos i, (unitCircleMap θ).1⟫_ℝ := by
  rw [dipoleSinogramPairing_apply, integral_toSphere_two_eq_intervalIntegral]
theorem dipoleSinogramPairing_add {N_s : ℕ} (pos mom : Fin N_s → ℝ²) {φ₁ φ₂ : 𝕊¹ × ℝ → ℝ}
    (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂) : dipoleSinogramPairing pos mom (φ₁ + φ₂) =
      dipoleSinogramPairing pos mom φ₁ + dipoleSinogramPairing pos mom φ₂ := by
  have hint (φ : 𝕊¹ × ℝ → ℝ) (hφ : Continuous φ) :
      Integrable (fun ω : 𝕊¹ ↦ ∑ i : Fin N_s, ⟪ω.1, mom i⟫_ℝ * φ (ω, ⟪pos i, ω.1⟫_ℝ))
        (Measure.toSphere volume) :=
    integrable_toSphere_of_continuous (continuous_finset_sum_real _ fun _ _ ↦ by fun_prop)
  simp only [dipoleSinogramPairing_eq_integral_sum]
  rw [← integral_add (hint φ₁ hφ₁) (hint φ₂ hφ₂)]; congr 1 with ω; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_add]
theorem dipoleSinogramPairing_smul {N_s : ℕ} (pos mom : Fin N_s → ℝ²) (c : ℝ)
    (φ : 𝕊¹ × ℝ → ℝ) :
    dipoleSinogramPairing pos mom (c • φ) = c * dipoleSinogramPairing pos mom φ := by
  simp only [dipoleSinogramPairing_eq_integral_sum, ← integral_const_mul]
  congr 1 with ω; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_left_comm]

end SinogramDistributionalDerivation

section TransverseDipolePDEBridge

/-- Distributional transverse dipole measurement functional
$I^\perp(\varphi) = -\sigma^{-1} \langle \sum_{i=1}^{N_s} (\hat{s}^\perp \cdot q_i)
\delta(k - x_i \cdot \hat{s}^\perp), \varphi \rangle$. -/
noncomputable def transverseDipoleFunctional (σ : ℝ) {N_s : ℕ} (pos mom : Fin N_s → ℝ²)
    (φ : 𝕊¹ × ℝ → ℝ) : ℝ := -σ⁻¹ * dipoleSinogramPairing pos mom φ
lemma transverseDipoleFunctional_def (σ : ℝ) {N_s : ℕ} (pos mom : Fin N_s → ℝ²) :
    transverseDipoleFunctional σ pos mom =
      fun φ : 𝕊¹ × ℝ → ℝ ↦ -σ⁻¹ * dipoleSinogramPairing pos mom φ := by rfl
@[simp, grind =] theorem transverseDipoleFunctional_apply (σ : ℝ) {N_s : ℕ}
    (pos mom : Fin N_s → ℝ²) (φ : 𝕊¹ × ℝ → ℝ) :
    transverseDipoleFunctional σ pos mom φ = -σ⁻¹ * dipoleSinogramPairing pos mom φ := by rfl
theorem transverseDipoleFunctional_add (σ : ℝ) {N_s : ℕ} (pos mom : Fin N_s → ℝ²)
    {φ₁ φ₂ : 𝕊¹ × ℝ → ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂) :
    transverseDipoleFunctional σ pos mom (φ₁ + φ₂) =
      transverseDipoleFunctional σ pos mom φ₁ + transverseDipoleFunctional σ pos mom φ₂ := by
  rw [transverseDipoleFunctional_apply, dipoleSinogramPairing_add pos mom hφ₁ hφ₂, mul_add]; rfl
theorem transverseDipoleFunctional_smul (σ : ℝ) {N_s : ℕ} (pos mom : Fin N_s → ℝ²) (c : ℝ)
    (φ : 𝕊¹ × ℝ → ℝ) : transverseDipoleFunctional σ pos mom (c • φ) =
      c * transverseDipoleFunctional σ pos mom φ := by
  rw [transverseDipoleFunctional_apply, dipoleSinogramPairing_smul,
    transverseDipoleFunctional_apply]; ring
theorem transverseDipoleFunctional_eq_spatial {N_s : ℕ} {Ω : Set ℝ²} (σ : ℝ)
    {pos : Fin N_s → ℝ²} (mom : Fin N_s → ℝ²) (hpos : ∀ i, pos i ∈ Ω) (φ : 𝕊¹ × ℝ → ℝ) :
    transverseDipoleFunctional σ pos mom φ =
      -σ⁻¹ * ∫ ω, dipoleSpatialPairing Ω pos mom (fun x ↦ φ (ω, ⟪x, ω.1⟫_ℝ) • ω.1)
        ∂Measure.toSphere volume := by
  rw [transverseDipoleFunctional_apply,
    dipoleSpatialPairing_sinogram_eq_dipoleSinogramPairing mom hpos]

/-- Smooth PDE-to-sinogram bridge on $B(0, R)$ ($R > 0$, $\sigma \neq 0$) for bounded measurable
$\varphi : \mathbb{S}^1 \times \mathbb{R} \to \mathbb{R}$. -/
theorem transverseIntegral_ball_sinogram_eq_neg_inv_mul_of_bdd {R σ : ℝ} (hR : 0 < R)
    (hσ : σ ≠ 0) {e j_s : ℝ² → ℝ²} (he : ContDiff ℝ 1 e) (hjs : ContDiff ℝ 1 j_s)
    (hpde : ∀ x ∈ Metric.ball (0 : ℝ²) R, σ * planarDiv e x = -planarDiv j_s x)
    (hbry_e : ∀ x, ‖x‖ = R → ⟪e x, x⟫_ℝ = 0) (hbry_js : ∀ x, ‖x‖ = R → ⟪j_s x, x⟫_ℝ = 0)
    {φ : 𝕊¹ × ℝ → ℝ} (hφ_meas : Measurable φ) {M : ℝ} (hφ_bdd : ∀ p : 𝕊¹ × ℝ, |φ p| ≤ M) :
    (∫ ω, (∫ l : ℝ, transverseIntegral (Metric.ball 0 R) e ω l * φ (ω, l))
        ∂Measure.toSphere volume) =
      -σ⁻¹ * ∫ ω, (∫ x in Metric.ball 0 R, ⟪ω.1, j_s x⟫_ℝ * φ (ω, ⟪x, ω.1⟫_ℝ))
        ∂Measure.toSphere volume := by
  have hjs_int : IntegrableOn j_s (Metric.ball 0 R) volume :=
    (hjs.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ²) R)).mono_set
      Metric.ball_subset_closedBall
  rw [← sinogramPairing_transverseIntegral_eq_spatial measurableSet_ball hjs_int hφ_meas hφ_bdd,
    ← integral_const_mul]
  congr 1 with ω; rw [← integral_const_mul]; congr 1 with l
  rw [transverseIntegral_ball_eq_neg_inv_mul hR hσ he hjs hpde hbry_e hbry_js ω l, mul_assoc]

/-- Smooth PDE-to-sinogram bridge on $B(0, R)$ ($R > 0$, $\sigma \neq 0$) for continuous
$\varphi : \mathbb{S}^1 \times \mathbb{R} \to \mathbb{R}$. -/
theorem transverseIntegral_ball_sinogram_eq_neg_inv_mul {R σ : ℝ} (hR : 0 < R) (hσ : σ ≠ 0)
    {e j_s : ℝ² → ℝ²} (he : ContDiff ℝ 1 e) (hjs : ContDiff ℝ 1 j_s)
    (hpde : ∀ x ∈ Metric.ball (0 : ℝ²) R, σ * planarDiv e x = -planarDiv j_s x)
    (hbry_e : ∀ x, ‖x‖ = R → ⟪e x, x⟫_ℝ = 0) (hbry_js : ∀ x, ‖x‖ = R → ⟪j_s x, x⟫_ℝ = 0)
    {φ : 𝕊¹ × ℝ → ℝ} (hφ : Continuous φ) :
    (∫ ω, (∫ l : ℝ, transverseIntegral (Metric.ball 0 R) e ω l * φ (ω, l))
        ∂Measure.toSphere volume) =
      -σ⁻¹ * ∫ ω, (∫ x in Metric.ball 0 R, ⟪ω.1, j_s x⟫_ℝ * φ (ω, ⟪x, ω.1⟫_ℝ))
        ∂Measure.toSphere volume := by
  let clampR : ℝ → ℝ := fun l ↦ max (-R) (min R l)
  let φ_R : 𝕊¹ × ℝ → ℝ := fun p ↦ φ (p.1, clampR p.2)
  have hφR_cont : Continuous φ_R := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_univ.prod (isCompact_Icc (a := -R) (b := R))).bddAbove_image
    (continuous_abs.comp hφ).continuousOn
  have hφR_bdd : ∀ p : 𝕊¹ × ℝ, |φ_R p| ≤ M := fun p ↦ hM (Set.mem_image_of_mem _
    ⟨trivial, le_max_left (-R) _, max_le (by linarith) (min_le_left R p.2)⟩)
  have hclamp_eq {l : ℝ} (hl : |l| ≤ R) : clampR l = l := by
    rcases abs_le.mp hl with ⟨h1, h2⟩; simp [clampR, min_eq_right h2, max_eq_right h1]
  have hlhs : (∫ ω, (∫ l : ℝ, transverseIntegral (Metric.ball 0 R) e ω l * φ (ω, l))
        ∂Measure.toSphere volume) =
      ∫ ω, (∫ l : ℝ, transverseIntegral (Metric.ball 0 R) e ω l * φ_R (ω, l))
        ∂Measure.toSphere volume := by
    congr 1 with ω; congr 1 with l; by_cases hl : |l| ≤ R
    · simp [φ_R, hclamp_eq hl]
    · rw [transverseIntegral_ball_eq_zero_of_le_abs hR.le e ω (le_of_not_ge hl),
        zero_mul, zero_mul]
  have hrhs : (∫ ω, (∫ x in Metric.ball 0 R, ⟪ω.1, j_s x⟫_ℝ * φ_R (ω, ⟪x, ω.1⟫_ℝ))
        ∂Measure.toSphere volume) =
      ∫ ω, (∫ x in Metric.ball 0 R, ⟪ω.1, j_s x⟫_ℝ * φ (ω, ⟪x, ω.1⟫_ℝ))
        ∂Measure.toSphere volume := by
    congr 1 with ω; refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hx_le : |⟪x, ω.1⟫_ℝ| ≤ R := (abs_real_inner_le_norm x ω.1).trans
      (by rw [show ‖ω.1‖ = 1 by simp, mul_one]; exact hxR.le)
    simp [φ_R, hclamp_eq hx_le]
  rw [hlhs, transverseIntegral_ball_sinogram_eq_neg_inv_mul_of_bdd hR hσ he hjs hpde hbry_e
    hbry_js hφR_cont.measurable hφR_bdd, hrhs]

/-- Nascent-dipole weak-star approximation bridge on $B(0, R)$ ($R > 0$, $\sigma \neq 0$). -/
theorem tendsto_transverseIntegral_ball_sinogram_of_nascent_dipoles {R σ : ℝ} (hR : 0 < R)
    (hσ : σ ≠ 0) {N_s : ℕ} (pos mom : Fin N_s → ℝ²) {e_seq j_seq : ℕ → ℝ² → ℝ²}
    (he : ∀ n, ContDiff ℝ 1 (e_seq n)) (hjs : ∀ n, ContDiff ℝ 1 (j_seq n))
    (hpde : ∀ n, ∀ x ∈ Metric.ball (0 : ℝ²) R,
      σ * planarDiv (e_seq n) x = -planarDiv (j_seq n) x)
    (hbry_e : ∀ n x, ‖x‖ = R → ⟪e_seq n x, x⟫_ℝ = 0)
    (hbry_js : ∀ n x, ‖x‖ = R → ⟪j_seq n x, x⟫_ℝ = 0) {φ : 𝕊¹ × ℝ → ℝ} (hφ : Continuous φ)
    (htend : Filter.Tendsto
      (fun n ↦ ∫ ω, (∫ x in Metric.ball 0 R, ⟪ω.1, j_seq n x⟫_ℝ * φ (ω, ⟪x, ω.1⟫_ℝ))
        ∂Measure.toSphere volume)
      Filter.atTop (nhds (dipoleSinogramPairing pos mom φ))) :
    Filter.Tendsto
      (fun n ↦ ∫ ω, (∫ l : ℝ, transverseIntegral (Metric.ball 0 R) (e_seq n) ω l * φ (ω, l))
        ∂Measure.toSphere volume)
      Filter.atTop (nhds (transverseDipoleFunctional σ pos mom φ)) := by
  have heq : (fun n ↦ ∫ ω, (∫ l : ℝ,
        transverseIntegral (Metric.ball 0 R) (e_seq n) ω l * φ (ω, l)) ∂Measure.toSphere volume) =
      fun n ↦ -σ⁻¹ * ∫ ω, (∫ x in Metric.ball 0 R, ⟪ω.1, j_seq n x⟫_ℝ * φ (ω, ⟪x, ω.1⟫_ℝ))
        ∂Measure.toSphere volume :=
    funext fun n ↦ transverseIntegral_ball_sinogram_eq_neg_inv_mul hR hσ (he n) (hjs n) (hpde n)
      (hbry_e n) (hbry_js n) hφ
  rw [heq, transverseDipoleFunctional_apply]; exact htend.const_mul (-σ⁻¹)

end TransverseDipolePDEBridge

section TransverseRaySparsity

/-- Single-direction one-dimensional transverse dipole ray pairing along $\omega \in \mathbb{S}^1$
against an offset test function $\psi : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def dipoleRayTransversePairing (σ : ℝ) {N_s : ℕ} (pos mom : Fin N_s → ℝ²)
    (ω : 𝕊¹) (ψ : ℝ → ℝ) : ℝ :=
  -σ⁻¹ * ∑ i : Fin N_s, ∫ k : ℝ, ⟪ω.1, mom i⟫_ℝ * ψ k ∂Measure.dirac ⟪pos i, ω.1⟫_ℝ
lemma dipoleRayTransversePairing_def (σ : ℝ) {N_s : ℕ} (pos mom : Fin N_s → ℝ²) (ω : 𝕊¹) :
    dipoleRayTransversePairing σ pos mom ω = fun ψ : ℝ → ℝ ↦
      -σ⁻¹ * ∑ i : Fin N_s, ∫ k : ℝ, ⟪ω.1, mom i⟫_ℝ * ψ k ∂Measure.dirac ⟪pos i, ω.1⟫_ℝ := by
  rfl
@[simp, grind =] theorem dipoleRayTransversePairing_apply (σ : ℝ) {N_s : ℕ}
    (pos mom : Fin N_s → ℝ²) (ω : 𝕊¹) (ψ : ℝ → ℝ) : dipoleRayTransversePairing σ pos mom ω ψ =
      -σ⁻¹ * ∑ i : Fin N_s, ∫ k : ℝ, ⟪ω.1, mom i⟫_ℝ * ψ k ∂Measure.dirac ⟪pos i, ω.1⟫_ℝ := by
  rfl
theorem dipoleRayTransversePairing_eq_sum (σ : ℝ) {N_s : ℕ} (pos mom : Fin N_s → ℝ²) (ω : 𝕊¹)
    (ψ : ℝ → ℝ) : dipoleRayTransversePairing σ pos mom ω ψ =
      -σ⁻¹ * ∑ i : Fin N_s, ⟪ω.1, mom i⟫_ℝ * ψ ⟪pos i, ω.1⟫_ℝ := by
  rw [dipoleRayTransversePairing_apply]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_dirac _ _
theorem transverseDipoleFunctional_eq_integral_ray (σ : ℝ) {N_s : ℕ} (pos mom : Fin N_s → ℝ²)
    (φ : 𝕊¹ × ℝ → ℝ) : transverseDipoleFunctional σ pos mom φ =
      ∫ ω, dipoleRayTransversePairing σ pos mom ω (fun k ↦ φ (ω, k))
        ∂Measure.toSphere volume := by
  simp only [transverseDipoleFunctional_apply, dipoleSinogramPairing_apply,
    dipoleRayTransversePairing_apply, integral_const_mul]

/-- Off-source line singleton vanishing: if no dipole position $x_i$ lies on $L(l, \omega)$, then
$\delta_{\langle x_i, \omega \rangle}(\{l\}) = 0$. -/
theorem dirac_offset_singleton_eq_zero_of_notMem_radonLine {N_s : ℕ} {pos : Fin N_s → ℝ²}
    {ω : 𝕊¹} {l : ℝ} (hoff : ∀ i, pos i ∉ radonLine ω l) (i : Fin N_s) :
    (Measure.dirac ⟪pos i, ω.1⟫_ℝ) {l} = 0 := by
  have hne : ⟪pos i, ω.1⟫_ℝ ≠ l := by simpa [mem_radonLine_iff] using hoff i
  rw [Measure.dirac_apply' _ (measurableSet_singleton l),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
theorem dipoleRayTransversePairing_eq_zero_of_vanish_on_offsets (σ : ℝ) {N_s : ℕ}
    {pos : Fin N_s → ℝ²} (mom : Fin N_s → ℝ²) {ω : 𝕊¹} {ψ : ℝ → ℝ}
    (hψ : ∀ i, ψ ⟪pos i, ω.1⟫_ℝ = 0) : dipoleRayTransversePairing σ pos mom ω ψ = 0 := by
  rw [dipoleRayTransversePairing_eq_sum]; simp [hψ]

/-- Off-source topological-support disjointness implies zero transverse ray pairing. -/
theorem dipoleRayTransversePairing_eq_zero_of_disjoint_tsupport (σ : ℝ) {N_s : ℕ}
    {pos : Fin N_s → ℝ²} (mom : Fin N_s → ℝ²) {ω : 𝕊¹} {ψ : ℝ → ℝ}
    (hdisj : Disjoint (tsupport ψ) (Set.range fun i ↦ ⟪pos i, ω.1⟫_ℝ)) :
    dipoleRayTransversePairing σ pos mom ω ψ = 0 :=
  dipoleRayTransversePairing_eq_zero_of_vanish_on_offsets σ mom fun i ↦
    image_eq_zero_of_notMem_tsupport (Set.disjoint_right.mp hdisj (Set.mem_range_self i))

/-- Off-source sinogram vanishing when $\varphi$ vanishes along every dipole sinusoid
$k = \langle x_i, \omega \rangle$. -/
theorem transverseDipoleFunctional_eq_zero_of_vanish_on_sinogram_locus (σ : ℝ) {N_s : ℕ}
    {pos : Fin N_s → ℝ²} (mom : Fin N_s → ℝ²) {φ : 𝕊¹ × ℝ → ℝ}
    (hφ : ∀ i ω, φ (ω, ⟪pos i, ω.1⟫_ℝ) = 0) : transverseDipoleFunctional σ pos mom φ = 0 := by
  rw [transverseDipoleFunctional_eq_integral_ray]
  rw [show (fun ω : 𝕊¹ ↦ dipoleRayTransversePairing σ pos mom ω (fun k ↦ φ (ω, k))) = 0 from
    funext fun ω ↦ dipoleRayTransversePairing_eq_zero_of_vanish_on_offsets σ mom fun i ↦ hφ i ω]
  simp

/-- Parallel-moment vanishing: if every $q_i$ is parallel to $\hat{s} = \omega^\perp$, then
`dipoleRayTransversePairing σ pos mom ω ψ = 0` for all $\psi$. -/
theorem dipoleRayTransversePairing_eq_zero_of_parallel_moment (σ : ℝ) {N_s : ℕ}
    (pos : Fin N_s → ℝ²) {mom : Fin N_s → ℝ²} {ω : 𝕊¹} {c : Fin N_s → ℝ}
    (hmom : ∀ i, mom i = c i • MeasureTheory.perpUnit2 ω.1) (ψ : ℝ → ℝ) :
    dipoleRayTransversePairing σ pos mom ω ψ = 0 := by
  rw [dipoleRayTransversePairing_eq_sum]
  have hsum : (∑ i : Fin N_s, ⟪ω.1, mom i⟫_ℝ * ψ ⟪pos i, ω.1⟫_ℝ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [hmom i, real_inner_smul_right, inner_perpUnit2_sphere_right, mul_zero, zero_mul]
  rw [hsum, mul_zero]
theorem mem_radonLine_self_inner (x₀ : ℝ²) (ω : 𝕊¹) : x₀ ∈ radonLine ω ⟪x₀, ω.1⟫_ℝ :=
  (mem_radonLine_iff _ _ _).mpr rfl

/-- Perpendicular-moment evaluation through a single dipole with moment $q_0 = c \omega$. -/
theorem dipoleRayTransversePairing_single_perp_moment (σ c : ℝ) (x₀ : ℝ²) (ω : 𝕊¹) (ψ : ℝ → ℝ) :
    dipoleRayTransversePairing σ ![x₀] ![c • ω.1] ω ψ = -(c / σ) * ψ ⟪x₀, ω.1⟫_ℝ := by
  rw [dipoleRayTransversePairing_eq_sum, Fin.sum_univ_one]
  simp only [Matrix.cons_val_fin_one, real_inner_smul_right, real_inner_self_eq_norm_sq,
    show ‖ω.1‖ = 1 by simp, one_pow, mul_one]; ring
theorem dipoleRayTransversePairing_single_perp_moment_ne_zero {σ c : ℝ} (hσ : σ ≠ 0) (hc : c ≠ 0)
    (x₀ : ℝ²) (ω : 𝕊¹) {ψ : ℝ → ℝ} (hψ : ψ ⟪x₀, ω.1⟫_ℝ ≠ 0) :
    dipoleRayTransversePairing σ ![x₀] ![c • ω.1] ω ψ ≠ 0 := by
  rw [dipoleRayTransversePairing_single_perp_moment]
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hc hσ)) hψ

/-- Exact spherical integral identity
$\int_{\mathbb{S}^1} \langle \omega, q_0 \rangle^2 \, d\omega = \pi \|q_0\|^2$. -/
theorem integral_toSphere_inner_sq (q₀ : ℝ²) :
    (∫ ω : 𝕊¹, ⟪ω.1, q₀⟫_ℝ ^ 2 ∂Measure.toSphere volume) = Real.pi * ‖q₀‖ ^ 2 := by
  rw [integral_toSphere_two_eq_intervalIntegral]
  let a := q₀.ofLp 0; let b := q₀.ofLp 1
  have hexpand : (fun θ : ℝ ↦ ⟪(unitCircleMap θ).1, q₀⟫_ℝ ^ 2) =
      fun θ : ℝ ↦ (a ^ 2 * cos θ ^ 2 + b ^ 2 * sin θ ^ 2) + (2 * a * b) * (sin θ * cos θ) :=
    funext fun θ ↦ by rw [inner_two_vec, unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]; ring
  have hcos2 : IntervalIntegrable (fun θ : ℝ ↦ cos θ ^ 2) volume 0 (2 * π) :=
    (continuous_cos.pow 2).intervalIntegrable 0 (2 * π)
  have hsin2 : IntervalIntegrable (fun θ : ℝ ↦ sin θ ^ 2) volume 0 (2 * π) :=
    (continuous_sin.pow 2).intervalIntegrable 0 (2 * π)
  have hsc : IntervalIntegrable (fun θ : ℝ ↦ sin θ * cos θ) volume 0 (2 * π) :=
    (continuous_sin.mul continuous_cos).intervalIntegrable 0 (2 * π)
  have hint_sc : (∫ θ in (0 : ℝ)..(2 * π), sin θ * cos θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ (1 / 2 : ℝ) * sin t ^ 2)
      (fun θ _ ↦ by convert ((hasDerivAt_sin θ).pow 2).const_mul (1 / 2 : ℝ) using 1; ring)
      hsc]; simp
  rw [hexpand, intervalIntegral.integral_add ((hcos2.const_mul _).add (hsin2.const_mul _))
      (hsc.const_mul _), intervalIntegral.integral_add (hcos2.const_mul _) (hsin2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq, hint_sc,
    norm_sq_two_vec q₀]
  simp only [sin_zero, cos_zero, sin_two_pi, cos_two_pi, a, b]; ring
theorem transverseDipoleFunctional_single_inner (σ : ℝ) (x₀ q₀ : ℝ²) :
    transverseDipoleFunctional σ ![x₀] ![q₀] (fun p ↦ ⟪p.1.1, q₀⟫_ℝ) =
      -σ⁻¹ * (Real.pi * ‖q₀‖ ^ 2) := by
  rw [transverseDipoleFunctional_apply, dipoleSinogramPairing_eq_integral_sum]
  rw [show (fun ω : 𝕊¹ ↦ ∑ i : Fin 1, ⟪ω.1, (![q₀] : Fin 1 → ℝ²) i⟫_ℝ * ⟪ω.1, q₀⟫_ℝ) =
    fun ω : 𝕊¹ ↦ ⟪ω.1, q₀⟫_ℝ ^ 2 from funext fun _ ↦ by rw [Fin.sum_univ_one]; simp [sq],
    integral_toSphere_inner_sq]

/-- Existence of a nonnegative, compactly supported, continuous test function $\varphi$ on which
`transverseDipoleFunctional` is non-zero whenever $q_0 \neq 0$ and $\sigma \neq 0$. -/
theorem exists_nonneg_hasCompactSupport_transverseDipoleFunctional_ne_zero {σ : ℝ} (hσ : σ ≠ 0)
    (x₀ : ℝ²) {q₀ : ℝ²} (hq₀ : q₀ ≠ 0) :
    ∃ φ : 𝕊¹ × ℝ → ℝ, Continuous φ ∧ HasCompactSupport φ ∧ (∀ p, 0 ≤ φ p) ∧
      transverseDipoleFunctional σ ![x₀] ![q₀] φ ≠ 0 := by
  let R₀ : ℝ := ‖x₀‖ + 2; let cutoff : ℝ → ℝ := fun k ↦ min 1 (max 0 (R₀ - |k|))
  let φ : 𝕊¹ × ℝ → ℝ := fun p ↦ (‖q₀‖ + ⟪p.1.1, q₀⟫_ℝ) * cutoff p.2
  have hφ_supp : HasCompactSupport φ := HasCompactSupport.intro
    (isCompact_univ.prod (isCompact_Icc (a := -R₀) (b := R₀))) fun p hp ↦ by
      have habs : R₀ < |p.2| := lt_of_not_ge (abs_le.not.mpr fun h ↦ hp ⟨trivial, h⟩)
      simp [φ, cutoff, max_eq_left (show R₀ - |p.2| ≤ 0 by linarith)]
  have hφ_nn (p : 𝕊¹ × ℝ) : 0 ≤ φ p := by
    have hcs : |⟪p.1.1, q₀⟫_ℝ| ≤ ‖q₀‖ := (abs_real_inner_le_norm p.1.1 q₀).trans
      (by rw [show ‖p.1.1‖ = 1 by simp, one_mul])
    exact mul_nonneg (by linarith [(abs_le.mp hcs).1]) (le_min zero_le_one (le_max_left 0 _))
  have hcut_one (ω : 𝕊¹) : cutoff ⟪x₀, ω.1⟫_ℝ = 1 := by
    have habs : |⟪x₀, ω.1⟫_ℝ| ≤ ‖x₀‖ := (abs_real_inner_le_norm x₀ ω.1).trans
      (by rw [show ‖ω.1‖ = 1 by simp, mul_one])
    simp [cutoff, max_eq_right (show (0 : ℝ) ≤ R₀ - |⟪x₀, ω.1⟫_ℝ| by dsimp [R₀]; linarith),
      min_eq_left (show (1 : ℝ) ≤ R₀ - |⟪x₀, ω.1⟫_ℝ| by dsimp [R₀]; linarith)]
  have hint0 : (∫ ω : 𝕊¹, ⟪ω.1, q₀⟫_ℝ ∂Measure.toSphere volume) = 0 := by
    rw [integral_toSphere_two_eq_intervalIntegral,
      show (fun θ : ℝ ↦ ⟪(unitCircleMap θ).1, q₀⟫_ℝ) =
        fun θ : ℝ ↦ q₀.ofLp 0 * cos θ + q₀.ofLp 1 * sin θ from funext fun θ ↦ by
        rw [inner_two_vec, unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]; ring,
      intervalIntegral.integral_add ((continuous_cos.intervalIntegrable 0 (2 * π)).const_mul _)
        ((continuous_sin.intervalIntegrable 0 (2 * π)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos, integral_sin]; simp
  have hval : (∫ ω : 𝕊¹, ⟪ω.1, q₀⟫_ℝ * (‖q₀‖ + ⟪ω.1, q₀⟫_ℝ) ∂Measure.toSphere volume) =
      π * ‖q₀‖ ^ 2 := by
    rw [show (fun ω : 𝕊¹ ↦ ⟪ω.1, q₀⟫_ℝ * (‖q₀‖ + ⟪ω.1, q₀⟫_ℝ)) =
        fun ω : 𝕊¹ ↦ ‖q₀‖ * ⟪ω.1, q₀⟫_ℝ + ⟪ω.1, q₀⟫_ℝ ^ 2 from funext fun _ ↦ by ring,
      integral_add (integrable_toSphere_of_continuous (by fun_prop))
        (integrable_toSphere_of_continuous (by fun_prop)),
      integral_const_mul, hint0, mul_zero, zero_add, integral_toSphere_inner_sq]
  refine ⟨φ, by fun_prop, hφ_supp, hφ_nn, ?_⟩
  rw [transverseDipoleFunctional_apply, dipoleSinogramPairing_eq_integral_sum,
    show (fun ω : 𝕊¹ ↦ ∑ i : Fin 1, ⟪ω.1, (![q₀] : Fin 1 → ℝ²) i⟫_ℝ *
      φ (ω, ⟪(![x₀] : Fin 1 → ℝ²) i, ω.1⟫_ℝ)) =
      fun ω : 𝕊¹ ↦ ⟪ω.1, q₀⟫_ℝ * (‖q₀‖ + ⟪ω.1, q₀⟫_ℝ) from funext fun ω ↦ by
      rw [Fin.sum_univ_one]; simp only [Matrix.cons_val_fin_one, φ, hcut_one ω, mul_one], hval]
  exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hσ))
    (mul_pos pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hq₀))).ne'

/-- Joint unit-disk transverse-ray sparsity witness on $B(0, 1)$ with dipole at $x_0 = (1/4, 0)$,
moment $q_0 = (1, 0)$, and $\sigma = 1$, simultaneously realizing perpendicular-moment
non-vanishing, parallel-moment cancellation, off-source vanishing, and non-zero sinogram
pairing. -/
theorem unitDisk_dipoleRay_sparsity_witness :
    let x₀ : ℝ² := WithLp.toLp 2 ![1 / 4, 0]
    let q₀ : ℝ² := WithLp.toLp 2 ![1, 0]
    let ψ_dash : ℝ → ℝ := fun k ↦ max 0 (1 - 2 * |k + 1 / 2|)
    let ω_black := MeasureTheory.unitCircleMap 0
    let ω_gray := MeasureTheory.unitCircleMap (Real.pi / 2)
    x₀ ∈ Metric.ball (0 : ℝ²) 1 ∧ q₀ ≠ 0 ∧
      (x₀ ∈ radonLine ω_black (1 / 4) ∧ q₀ = (1 : ℝ) • ω_black.1 ∧
        dipoleRayTransversePairing 1 ![x₀] ![q₀] ω_black (fun _ ↦ 1) = -1) ∧
      (x₀ ∈ radonLine ω_gray 0 ∧ q₀ = (-1 : ℝ) • MeasureTheory.perpUnit2 ω_gray.1 ∧
        ∀ ψ : ℝ → ℝ, dipoleRayTransversePairing 1 ![x₀] ![q₀] ω_gray ψ = 0) ∧
      (x₀ ∉ radonLine ω_black (-1 / 2) ∧ (Measure.dirac ⟪x₀, ω_black.1⟫_ℝ) {-1 / 2} = 0 ∧
        ψ_dash (-1 / 2) = 1 ∧ dipoleRayTransversePairing 1 ![x₀] ![q₀] ω_black ψ_dash = 0) ∧
      transverseDipoleFunctional 1 ![x₀] ![q₀] (fun p ↦ ⟪p.1.1, q₀⟫_ℝ) = -Real.pi := by
  intro x₀ q₀ ψ_dash ω_black ω_gray
  have hpos_ball : x₀ ∈ Metric.ball (0 : ℝ²) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; nlinarith [norm_nonneg x₀,
      (show ‖x₀‖ ^ 2 = (1 / 4 : ℝ) ^ 2 by rw [norm_sq_two_vec]; simp [x₀])]
  have hmom_ne : q₀ ≠ 0 := fun h ↦ by simpa [q₀] using congrArg (fun v : ℝ² ↦ v.ofLp 0) h
  have hinner_black : ⟪x₀, ω_black.1⟫_ℝ = 1 / 4 := by
    rw [inner_two_vec]; simp [x₀, ω_black, unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]
  have hmom_black : q₀ = (1 : ℝ) • ω_black.1 := by
    ext i; fin_cases i <;> simp [q₀, ω_black, unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]
  have hinner_gray : ⟪x₀, ω_gray.1⟫_ℝ = 0 := by
    rw [inner_two_vec]; simp [x₀, ω_gray, unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]
  have hmom_gray : q₀ = (-1 : ℝ) • perpUnit2 ω_gray.1 := by
    ext i; fin_cases i <;> simp [q₀, ω_gray]
  have hnot_dashed : x₀ ∉ radonLine ω_black (-1 / 2) := by
    rw [mem_radonLine_iff, hinner_black]; norm_num
  refine ⟨hpos_ball, hmom_ne, ⟨(mem_radonLine_iff _ _ _).mpr hinner_black, hmom_black, ?_⟩,
    ⟨(mem_radonLine_iff _ _ _).mpr hinner_gray, hmom_gray, fun ψ ↦ ?_⟩,
    ⟨hnot_dashed, ?_, by dsimp [ψ_dash]; norm_num, ?_⟩, ?_⟩
  · rw [hmom_black, dipoleRayTransversePairing_single_perp_moment]; norm_num
  · exact dipoleRayTransversePairing_eq_zero_of_parallel_moment 1 ![x₀]
      (c := ![-1]) (fun i ↦ by fin_cases i; exact hmom_gray) ψ
  · exact dirac_offset_singleton_eq_zero_of_notMem_radonLine (pos := ![x₀])
      (fun i ↦ by fin_cases i; exact hnot_dashed) 0
  · refine dipoleRayTransversePairing_eq_zero_of_vanish_on_offsets 1 ![q₀] fun i ↦ ?_
    fin_cases i; simp only [Matrix.cons_val_fin_one, hinner_black, ψ_dash]
    rw [show |(1 / 4 : ℝ) + 1 / 2| = 3 / 4 by norm_num]; exact max_eq_left (by norm_num)
  · rw [transverseDipoleFunctional_single_inner, (show ‖q₀‖ ^ 2 = 1 by
      rw [norm_sq_two_vec]; simp [q₀])]; ring

end TransverseRaySparsity

end Papers.arxiv_2407_17918
