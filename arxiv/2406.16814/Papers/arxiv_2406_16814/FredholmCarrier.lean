module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinian Jin and Yanjun Liu,
"Convergence analysis of a stochastic heavy-ball method for linear ill-posed problems",
arXiv:2406.16814 (v1), https://arxiv.org/abs/2406.16814. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2406_16814.BanachConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Discretized Fredholm Integral-Equation Carrier and Joint Non-Vacuity Witnesses

Discretized first-kind Fredholm integral-equation operators
$A_i x = \int_a^b \kappa(s_i, t) x(t) \, dt$ on $L^2([a, b])$ and $L^1([a, b])$, the
Boltzmann–Shannon negative entropy functional on the $L^1([a, b])$ probability simplex, and
concrete joint non-vacuity witnesses for the Hilbert- and Banach-space convergence theorems.

## Main declarations

- **Fredholm integral-equation carrier**: `Papers.arxiv_2406_16814.uniformSamplePoints`,
  `Papers.arxiv_2406_16814.fredholmKernelSlice`, `Papers.arxiv_2406_16814.fredholmSampleOp`,
  `Papers.arxiv_2406_16814.fredholmSampleOpL2`, `Papers.arxiv_2406_16814.fredholmSampleOpL1`.
- **Boltzmann–Shannon negative entropy on $L^1([a, b])$**:
  `Papers.arxiv_2406_16814.probSimplexL1`,
  `Papers.arxiv_2406_16814.boltzmannShannonEntropy`.
- **Joint non-vacuity witnesses**: `Papers.arxiv_2406_16814.nonvacuity_hilbert_shb_witness`,
  `Papers.arxiv_2406_16814.nonvacuity_banach_shb_rate_witness`.

## Source correspondence

Formalizes the carrier and functional definitions of Section 4 (`\label{sect4}`, lines
1222–1358) of Qinian Jin and Yanjun Liu, "Convergence analysis of a
stochastic heavy-ball method for linear ill-posed problems", `arXiv:2406.16814v1`
(`main-2024.tex`):
- `\label{IES}` (lines 1225–1235, 1340–1341): `uniformSamplePoints`, `fredholmKernelSlice`,
  `fredholmSampleOp`, `fredholmSampleOpL2`, `fredholmSampleOpL1`.
- `\label{entropy}` (lines 1343–1358): `probSimplexL1`, `boltzmannShannonEntropy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_16814

open Filter MeasureTheory Metric PaperLib.Optimization ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 4: Discretized Fredholm Integral-Equation Carrier -/

section FredholmIntegralCarrier

/-- Uniform grid of $p$ sample points $s_i = a + i (b - a) / (p - 1)$ ($i = 0, \dots, p - 1$)
in $[a, b]$ for $p \ge 2$ and $a \le b$ (Section 4, lines 1230–1231). -/
noncomputable def uniformSamplePoints (p : ℕ) (hp : 2 ≤ p) (a b : ℝ) (hab : a ≤ b) :
    Fin p → Set.Icc a b := fun i ↦
  ⟨a + (i.1 : ℝ) * (b - a) / ((p : ℝ) - 1), by
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
      linarith
    have hi_le : (i.1 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (i.1 : ℝ) + 1 ≤ p := by exact_mod_cast i.2
      linarith
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (i.1 : ℝ) * (b - a) / ((p : ℝ) - 1) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hab)) hp1.le
      linarith
    · have hfrac : (i.1 : ℝ) * (b - a) / ((p : ℝ) - 1) ≤ b - a := by
        rw [div_le_iff₀ hp1]
        nlinarith [sub_nonneg.mpr hab]
      linarith⟩

/-- Zero-extended kernel slice $t \mapsto \kappa(s_0, t) \mathbf{1}_{[a, b]}(t)$ on $\mathbb{R}$. -/
noncomputable def fredholmKernelSlice {a b : ℝ}
    (κ : C(Set.Icc a b × Set.Icc a b, ℝ)) (s₀ : Set.Icc a b) (t : ℝ) : ℝ :=
  @dite ℝ (t ∈ Set.Icc a b) (Classical.propDecidable _) (fun ht ↦ κ (s₀, ⟨t, ht⟩)) (fun _ ↦ 0)
theorem fredholmKernelSlice_def {a b : ℝ}
    (κ : C(Set.Icc a b × Set.Icc a b, ℝ)) (s₀ : Set.Icc a b) (t : ℝ) :
    fredholmKernelSlice κ s₀ t =
      @dite ℝ (t ∈ Set.Icc a b) (Classical.propDecidable _)
        (fun ht ↦ κ (s₀, ⟨t, ht⟩)) (fun _ ↦ 0) := rfl

/-- Strong measurability of the zero-extended kernel slice `fredholmKernelSlice κ s₀`. -/
lemma stronglyMeasurable_fredholmKernelSlice {a b : ℝ}
    (κ : C(Set.Icc a b × Set.Icc a b, ℝ)) (s₀ : Set.Icc a b) :
    StronglyMeasurable (fredholmKernelSlice κ s₀) := by
  have hmeas_sub : Measurable (fun u : Set.Icc a b ↦ κ (s₀, u)) :=
    (κ.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have heq : fredholmKernelSlice κ s₀ =
      Function.extend Subtype.val (fun u : Set.Icc a b ↦ κ (s₀, u)) (fun _ : ℝ ↦ 0) := by
    ext t
    rw [fredholmKernelSlice_def]
    split_ifs with ht
    · exact (Subtype.val_injective.extend_apply
        (fun u : Set.Icc a b ↦ κ (s₀, u)) (fun _ : ℝ ↦ 0) ⟨t, ht⟩).symm
    · exact (Function.extend_apply' (fun u : Set.Icc a b ↦ κ (s₀, u)) (fun _ : ℝ ↦ 0) t
        (fun ⟨u, hu⟩ ↦ ht (hu ▸ u.2))).symm
  rw [heq]
  exact ((MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_extend
    hmeas_sub measurable_const).stronglyMeasurable

/-- Uniform sup-norm bound `‖fredholmKernelSlice κ s₀ t‖ ≤ ‖κ‖`. -/
lemma norm_fredholmKernelSlice_le {a b : ℝ}
    (κ : C(Set.Icc a b × Set.Icc a b, ℝ)) (s₀ : Set.Icc a b) (t : ℝ) :
    ‖fredholmKernelSlice κ s₀ t‖ ≤ ‖κ‖ := by
  classical
  dsimp only [fredholmKernelSlice]
  split_ifs with ht
  · exact κ.norm_coe_le_norm (s₀, ⟨t, ht⟩)
  · simp [norm_nonneg κ]

/-- Continuous linear evaluation functional $x \mapsto \int_a^b \kappa(s_i, t) x(t) \, dt$ on
$L^q([a, b])$ ($1 \le q < \infty$) induced by a continuous kernel
$\kappa \in C([a, b] \times [a, b])$ at sample points $s_1, \dots, s_p \in [a, b]$. -/
noncomputable def fredholmSampleOp {p : ℕ} {a b : ℝ} (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))]
    (κ : C(Set.Icc a b × Set.Icc a b, ℝ)) (s : Fin p → Set.Icc a b) :
    Fin p → (Lp ℝ (q : ℝ≥0∞) (volume.restrict (Set.Icc a b)) →L[ℝ] ℝ) := fun i ↦
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) := ⟨by simp [Real.volume_Icc]⟩
  have hq1 : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := Fact.out
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (ENNReal.coe_le_coe.mp hq1)
  have hexp_nn : 0 ≤ 1 - (q : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hq_real)
  let Cμ : ℝ := ((volume.restrict (Set.Icc a b)) Set.univ).toReal ^ (1 - (q : ℝ)⁻¹)
  have hbnd : ∀ f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Set.Icc a b)),
      Integrable (fun t ↦ fredholmKernelSlice κ (s i) t * (f : ℝ → ℝ) t)
        (volume.restrict (Set.Icc a b)) := fun f ↦
    ((Lp.memLp f).integrable hq1).bdd_mul
      (stronglyMeasurable_fredholmKernelSlice κ (s i)).aestronglyMeasurable
      (ae_of_all _ (norm_fredholmKernelSlice_le κ (s i)))
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ t in Set.Icc a b, fredholmKernelSlice κ (s i) t * (f : ℝ → ℝ) t
      map_add' := fun f g ↦ by
        have hfg :
            (fun t ↦ fredholmKernelSlice κ (s i) t *
              ((f + g : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Set.Icc a b))) : ℝ → ℝ) t) =ᵐ[
                volume.restrict (Set.Icc a b)]
            fun t ↦ fredholmKernelSlice κ (s i) t * (f : ℝ → ℝ) t +
              fredholmKernelSlice κ (s i) t * (g : ℝ → ℝ) t := by
          filter_upwards [Lp.coeFn_add f g] with t ht
          simp only [ht, Pi.add_apply, mul_add]
        rw [integral_congr_ae hfg, integral_add (hbnd f) (hbnd g)]
      map_smul' := fun c f ↦ by
        have hcf :
            (fun t ↦ fredholmKernelSlice κ (s i) t *
              ((c • f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Set.Icc a b))) : ℝ → ℝ) t) =ᵐ[
                volume.restrict (Set.Icc a b)]
            fun t ↦ c * (fredholmKernelSlice κ (s i) t * (f : ℝ → ℝ) t) := by
          filter_upwards [Lp.coeFn_smul c f] with t ht
          simp only [ht, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcf, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    (‖κ‖ * Cμ)
    fun f ↦ by
      have hf1 : Integrable (f : ℝ → ℝ) (volume.restrict (Set.Icc a b)) :=
        (Lp.memLp f).integrable hq1
      have hL1 : ∫ t in Set.Icc a b, ‖(f : ℝ → ℝ) t‖ ≤ Cμ * ‖f‖ := by
        have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1 hf1.aestronglyMeasurable
        have h1 : (∫ t in Set.Icc a b, ‖(f : ℝ → ℝ) t‖) =
            (eLpNorm (f : ℝ → ℝ) 1 (volume.restrict (Set.Icc a b))).toReal := by
          rw [integral_norm_eq_lintegral_eNorm hf1.aestronglyMeasurable,
            eLpNorm_one_eq_lintegral_eNorm hf1.aestronglyMeasurable]
        rw [h1, mul_comm Cμ]
        have htoReal := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (ENNReal.rpow_ne_top_of_nonneg
            (by simpa using hexp_nn) (measure_ne_top _ Set.univ))) hcomp
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Lp.norm_def f] at htoReal
        simpa [Cμ] using htoReal
      calc
        ‖∫ t in Set.Icc a b, fredholmKernelSlice κ (s i) t * (f : ℝ → ℝ) t‖
          ≤ ∫ t in Set.Icc a b, ‖fredholmKernelSlice κ (s i) t * (f : ℝ → ℝ) t‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Icc a b, ‖κ‖ * ‖(f : ℝ → ℝ) t‖ :=
            integral_mono (hbnd f).norm (hf1.norm.const_mul ‖κ‖) fun t ↦ by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right
                (norm_fredholmKernelSlice_le κ (s i) t) (norm_nonneg _)
        _ = ‖κ‖ * ∫ t in Set.Icc a b, ‖(f : ℝ → ℝ) t‖ := integral_const_mul _ _
        _ ≤ ‖κ‖ * (Cμ * ‖f‖) := mul_le_mul_of_nonneg_left hL1 (norm_nonneg κ)
        _ = ‖κ‖ * Cμ * ‖f‖ := by ring

/-- Pointwise integral evaluation of `fredholmSampleOp` over $[a, b]$. -/
theorem fredholmSampleOp_apply {p : ℕ} {a b : ℝ} (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))]
    (κ : C(Set.Icc a b × Set.Icc a b, ℝ)) (s : Fin p → Set.Icc a b) (i : Fin p)
    (f : Lp ℝ (q : ℝ≥0∞) (volume.restrict (Set.Icc a b))) :
    fredholmSampleOp q κ s i f =
      ∫ t in Set.Icc a b, fredholmKernelSlice κ (s i) t * (f : ℝ → ℝ) t := rfl

/-- Discretized Fredholm integral operator $A_i : L^2([a, b]) \to \mathbb{R}$ at sample points
$s_1, \dots, s_p \in [a, b]$ (Section 4, Example 1). -/
noncomputable def fredholmSampleOpL2 {p : ℕ} {a b : ℝ}
    (κ : C(Set.Icc a b × Set.Icc a b, ℝ)) (s : Fin p → Set.Icc a b) :
    Fin p → (Lp ℝ 2 (volume.restrict (Set.Icc a b)) →L[ℝ] ℝ) :=
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  fredholmSampleOp (2 : ℝ≥0) κ s

theorem fredholmSampleOpL2_apply {p : ℕ} {a b : ℝ}
    (κ : C(Set.Icc a b × Set.Icc a b, ℝ)) (s : Fin p → Set.Icc a b) (i : Fin p)
    (f : Lp ℝ 2 (volume.restrict (Set.Icc a b))) :
    fredholmSampleOpL2 κ s i f =
      ∫ t in Set.Icc a b, fredholmKernelSlice κ (s i) t * (f : ℝ → ℝ) t := by
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  exact fredholmSampleOp_apply (2 : ℝ≥0) κ s i f

/-- Discretized Fredholm integral operator $A_i : L^1([a, b]) \to \mathbb{R}$ at sample points
$s_1, \dots, s_p \in [a, b]$ (Section 4, Example 2). -/
noncomputable def fredholmSampleOpL1 {p : ℕ} {a b : ℝ}
    (κ : C(Set.Icc a b × Set.Icc a b, ℝ)) (s : Fin p → Set.Icc a b) :
    Fin p → (Lp ℝ 1 (volume.restrict (Set.Icc a b)) →L[ℝ] ℝ) :=
  have : Fact (1 ≤ ((1 : ℝ≥0) : ℝ≥0∞)) := ⟨le_rfl⟩
  fredholmSampleOp (1 : ℝ≥0) κ s

theorem fredholmSampleOpL1_apply {p : ℕ} {a b : ℝ}
    (κ : C(Set.Icc a b × Set.Icc a b, ℝ)) (s : Fin p → Set.Icc a b) (i : Fin p)
    (f : Lp ℝ 1 (volume.restrict (Set.Icc a b))) :
    fredholmSampleOpL1 κ s i f =
      ∫ t in Set.Icc a b, fredholmKernelSlice κ (s i) t * (f : ℝ → ℝ) t := by
  have : Fact (1 ≤ ((1 : ℝ≥0) : ℝ≥0∞)) := ⟨le_rfl⟩
  exact fredholmSampleOp_apply (1 : ℝ≥0) κ s i f

/-- Probability density simplex $\Delta := \{x \in L^1([a, b]) : x \ge 0 \text{ a.e. on } [a, b],\,
\int_a^b x(t) \, dt = 1\}$ (Section 4, Example 2, lines 1355–1358). -/
def probSimplexL1 (a b : ℝ) : Set (Lp ℝ 1 (volume.restrict (Set.Icc a b))) :=
  {x | (∀ᵐ t ∂(volume.restrict (Set.Icc a b)), 0 ≤ (x : ℝ → ℝ) t) ∧
    ∫ t in Set.Icc a b, (x : ℝ → ℝ) t = 1}
theorem probSimplexL1_def (a b : ℝ) :
    probSimplexL1 a b =
      {x : Lp ℝ 1 (volume.restrict (Set.Icc a b)) |
        (∀ᵐ t ∂(volume.restrict (Set.Icc a b)), 0 ≤ (x : ℝ → ℝ) t) ∧
          ∫ t in Set.Icc a b, (x : ℝ → ℝ) t = 1} := rfl
@[simp, grind =] theorem mem_probSimplexL1_iff {a b : ℝ}
    {x : Lp ℝ 1 (volume.restrict (Set.Icc a b))} :
    x ∈ probSimplexL1 a b ↔
      (∀ᵐ t ∂(volume.restrict (Set.Icc a b)), 0 ≤ (x : ℝ → ℝ) t) ∧
        ∫ t in Set.Icc a b, (x : ℝ → ℝ) t = 1 := Iff.rfl

/-- Boltzmann–Shannon negative entropy functional $\mathcal{R}(x) = f(x) + \iota_\Delta(x)$
on $L^1([a, b])$, equal to $\int_a^b x(t) \log x(t) \, dt$ when $x \in \Delta$ and
$x \log x \in L^1([a, b])$, and $+\infty$ otherwise (Section 4, Example 2). -/
noncomputable def boltzmannShannonEntropy (a b : ℝ)
    (x : Lp ℝ 1 (volume.restrict (Set.Icc a b))) : EReal :=
  @dite EReal
    (x ∈ probSimplexL1 a b ∧
      Integrable (fun t ↦ (x : ℝ → ℝ) t * Real.log ((x : ℝ → ℝ) t))
        (volume.restrict (Set.Icc a b)))
    (Classical.propDecidable _)
    (fun _ ↦ ((∫ t in Set.Icc a b, (x : ℝ → ℝ) t * Real.log ((x : ℝ → ℝ) t) : ℝ) : EReal))
    (fun _ ↦ ⊤)
theorem boltzmannShannonEntropy_def (a b : ℝ)
    (x : Lp ℝ 1 (volume.restrict (Set.Icc a b))) :
    boltzmannShannonEntropy a b x =
      @dite EReal
        (x ∈ probSimplexL1 a b ∧
          Integrable (fun t ↦ (x : ℝ → ℝ) t * Real.log ((x : ℝ → ℝ) t))
            (volume.restrict (Set.Icc a b)))
        (Classical.propDecidable _)
        (fun _ ↦ ((∫ t in Set.Icc a b, (x : ℝ → ℝ) t * Real.log ((x : ℝ → ℝ) t) : ℝ) : EReal))
        (fun _ ↦ ⊤) := rfl

end FredholmIntegralCarrier

/-! ### Concrete Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private noncomputable def witnessCoordOp : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0))

private lemma witnessCoordOp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessCoordOp x = x 0 := by simp [witnessCoordOp, PiLp.inner_apply]

private noncomputable def witnessOpFamily :
    Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun _ ↦ witnessCoordOp

private noncomputable def witnessSol : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)

private noncomputable def witnessAltSol : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))

/-- Concrete joint non-vacuity witness for the Hilbert-space stochastic heavy-ball model on
$\mathbb{R}^2$ ($p = 2$) with underdetermined system $A_0 x = A_1 x = x_0$:
both `IsMinimalNormSolution` and `IsUniformIIDSeq (samplePathMeasure 2) (samplePathIdx 2)` hold
simultaneously while distinct solutions exist. -/
theorem nonvacuity_hilbert_shb_witness :
    ∃ (A : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (y : Fin 2 → ℝ)
      (x₀ xDag xAlt : EuclideanSpace ℝ (Fin 2)),
      xAlt ≠ xDag ∧
      (∀ i, A i xAlt = y i) ∧
      IsMinimalNormSolution A y x₀ xDag ∧
      IsUniformIIDSeq (samplePathMeasure 2) (samplePathIdx 2) := by
  refine ⟨witnessOpFamily, fun _ ↦ (1 : ℝ), 0, witnessSol, witnessAltSol, ?_, ?_, ?_,
    isUniformIIDSeq_samplePathMeasure 2⟩
  · intro h; have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [witnessAltSol, witnessSol] at h1
  · intro i; simp [witnessOpFamily, witnessCoordOp_apply, witnessAltSol]
  · rw [isMinimalNormSolution_iff]
    refine ⟨fun i ↦ by simp [witnessOpFamily, witnessCoordOp_apply, witnessSol], fun x hx ↦ ?_⟩
    have hx0 : x 0 = 1 := by simpa [witnessOpFamily, witnessCoordOp_apply] using hx 0
    have hnorm_dag : ‖witnessSol - 0‖ ^ 2 = 1 := by simp [witnessSol, PiLp.norm_sq_eq_of_L2]
    have hnorm_x : 1 ≤ ‖x - 0‖ ^ 2 := by
      simp only [sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hx0, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (x 1)]
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
      (by simpa [sq] using hnorm_dag.le.trans hnorm_x)

/-- Concrete joint non-vacuity witness for the Banach-space Section 3 convergence theorem on
$\mathbb{R}^2$ ($p = 2$) with quadratic potential $\mathcal{R}(x) = \frac{1}{2} \|x\|^2$,
verifying strong convexity, `IsRMinimizingSolution`, the benchmark source condition
`HasBanachSourceCondition`, step-size stability, and `banach_shb_rate` on the canonical
sample-path space. -/
theorem nonvacuity_banach_shb_rate_witness :
    let R : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    ∃ (A : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (y : Fin 2 → ℝ) (η : Fin 2 → ℝ)
      (xDag : EuclideanSpace ℝ (Fin 2)) (lamDag : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (C : ℝ),
      IsRMinimizingSolution R A y xDag ∧
      HasBanachSourceCondition R A xDag lamDag ∧
      0 < C ∧
      ∀ {yδ : Fin 2 → ℝ} {δ : Fin 2 → ℝ},
        (∀ i, ‖yδ i - y i‖ ≤ δ i) → ∀ n : ℕ,
          ∫ ω, ‖banachShbPrimalX R A yδ η (samplePathIdx 2) n ω - xDag‖ ^ 2
            ∂(samplePathMeasure 2) ≤
            C * ((2 * (∑ i : Fin 2, (1 / η i) * ‖lamDag i‖ ^ 2)) / ((n : ℝ) + 1) +
              (1 / 2 : ℝ) * ((n : ℝ) + 1) * totalNoise δ ^ 2 + totalNoise δ ^ 2) := by
  let R : EuclideanSpace ℝ (Fin 2) → EReal :=
    fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
  let A := witnessOpFamily
  let y : Fin 2 → ℝ := fun _ ↦ 1
  let η : Fin 2 → ℝ := fun _ ↦ 1 / 4
  let xDag := witnessSol
  let lamDag : PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  have hμ : (0 : ℝ) < 1 / 2 := by norm_num
  have hR : IsERealStronglyConvex (1 / 2) R := isERealStronglyConvex_half_norm_sq
  have hdom : ∃ x, R x ≠ ⊤ := ⟨0, EReal.coe_ne_top _⟩
  have hlsc : LowerSemicontinuous R :=
    (continuous_coe_real_ereal.comp
      (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous
  have hidx := isUniformIIDSeq_samplePathMeasure 2
  have hη_pos : ∀ i : Fin 2, 0 < η i := fun _ ↦ by norm_num [η]
  have hAnorm_sq : ‖bundledOp A‖ ^ 2 ≤ 2 := by
    have hcoord_norm : ‖witnessCoordOp‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [witnessCoordOp_apply, Real.norm_eq_abs, one_mul]
      have hsq : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [sq_abs, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (x 1)]
      exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by simpa [sq] using hsq)
    have h0 : ‖A 0‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (by simpa [A, witnessOpFamily] using hcoord_norm)
    have h1' : ‖A 1‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (by simpa [A, witnessOpFamily] using hcoord_norm)
    exact (norm_bundledOp_sq_le_sum_norm_sq A).trans (by rw [Fin.sum_univ_two]; linarith)
  have hη_lt : ∀ i : Fin 2, η i * ‖bundledOp A‖ ^ 2 < 2 * (1 / 2 : ℝ) := fun _ ↦ by
    dsimp only [η]; linarith
  have hxDag_sol : ∀ i : Fin 2, A i xDag = y i := fun i ↦ by
    simp [A, witnessOpFamily, witnessCoordOp_apply, xDag, witnessSol, y]
  have hRmin : IsRMinimizingSolution R A y xDag := by
    refine ⟨EReal.coe_ne_top _, hxDag_sol, fun x hx ↦ ?_⟩
    dsimp only [R]; rw [EReal.coe_le_coe_iff]
    have hx0 : x 0 = 1 := by simpa [A, witnessOpFamily, witnessCoordOp_apply, y] using hx 0
    have hnorm_dag : ‖xDag‖ ^ 2 = 1 := by simp [xDag, witnessSol, PiLp.norm_sq_eq_of_L2]
    have hnorm_x : 1 ≤ ‖x‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hx0, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (x 1)]
    linarith
  have hsc : HasBanachSourceCondition R A xDag lamDag := by
    rw [hasBanachSourceCondition_iff,
      TauCeti.mem_subdifferential_iff_forall_toReal_add_le TauCeti.strongDualPairing
        hR.ne_bot (EReal.coe_ne_top _)]
    intro z _
    rw [TauCeti.strongDualPairing_apply]
    dsimp only [R]; simp only [EReal.toReal_coe]
    have hadj_apply : bundledBanachAdjoint A lamDag (z - xDag) = z 0 - xDag 0 := by
      rw [bundledBanachAdjoint_apply, Fin.sum_univ_two]
      simp [A, witnessOpFamily, witnessCoordOp_apply, lamDag]
    rw [hadj_apply]
    have hxDag0 : xDag 0 = 1 := by simp [xDag, witnessSol]
    have hnorm_dag : ‖xDag‖ ^ 2 = 1 := by simp [xDag, witnessSol, PiLp.norm_sq_eq_of_L2]
    have hnorm_z : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith [sq_nonneg (z 0 - 1), sq_nonneg (z 1)]
  obtain ⟨C, hC_pos, hrate⟩ :=
    banach_shb_rate hμ hR hdom hlsc hidx hη_pos hη_lt hxDag_sol hsc
  refine ⟨A, y, η, xDag, lamDag, C, hRmin, hsc, hC_pos, fun {yδ δ} hnoise n ↦ ?_⟩
  simpa [R] using hrate hnoise n

end NonVacuityWitnesses

end Papers.arxiv_2406_16814
