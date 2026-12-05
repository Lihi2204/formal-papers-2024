module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cunningham, Jérémie Roland,
   "Eigenpath traversal by Poisson-distributed phase randomisation", arXiv:2406.03972,
   https://arxiv.org/abs/2406.03972, DOI: https://doi.org/10.4230/LIPIcs.TQC.2024.7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03972.Defs
public import Papers.arxiv_2406_03972.ProjectorBounds
public import Papers.arxiv_2406_03972.PhaseRandomisation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Marginalised ODE, Existence/Uniqueness, and Infidelity Error Bounds (Section 2.1)

This module formalizes the marginalised density-matrix differential equation (`eq:diffEq`,
`main.tex:162`), establishes global existence, uniqueness, and density-matrix preservation via the
Dyson/Poisson jump series, proves **Lemma 2** (`\label{lemma:errorBound}`, `main.tex:171-201`),
and proves the sharp variation-of-constants infidelity bound
`1 - Tr(P(1) ρ(1)) ≤ 4 ∫₀¹ ‖P'(s)‖² / λ(s) ds ≤ 4 ∫₀¹ ‖H'(s)‖² / (Δ(s)² λ(s)) ds`.

## Main definitions

* `Papers.arxiv_2406_03972.SatisfiesPhaseRandomisationODE`: The marginalised ODE (`eq:diffEq`)
  along `[0, 1]` with initial state in the `P(0)` eigenspace.

## Main results

* `Papers.arxiv_2406_03972.exists_unique_phaseRandomisationODE`: Global existence, uniqueness,
  and density-matrix preservation on `[0, 1]`.
* `Papers.arxiv_2406_03972.lemma_errorBound`: Lemma 2 (`main.tex:171-201`).
* `Papers.arxiv_2406_03972.infidelity_le_four_mul_integral_deriv_sq_div_rate`: Sharp
  variation-of-constants bound used to prove Theorem 5 unconditionally.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder BigOperators
open MeasureTheory Filter Topology

namespace Papers.arxiv_2406_03972

section MarginalisedODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRealEB : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- A path of density matrices `ρ : ℝ → Matrix ι ι ℂ` satisfies the marginalised Poisson
phase-randomisation differential equation (`eq:diffEq`, `main.tex:162`) on `[0, 1]`. -/
public structure SatisfiesPhaseRandomisationODE
    (H : ℝ → Matrix ι ι ℂ) (ω₀ Δ : ℝ → ℝ) (Δ_m : ℝ)
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    (lam : ℝ → ℝ) (ρ : ℝ → Matrix ι ι ℂ) : Prop where
  /-- The initial state `ρ(0)` is a density matrix. -/
  init_density : Cslib.Quantum.IsDensityMatrix (ρ 0)
  /-- The initial state lies in the target eigenspace: `Tr(P(0) ρ(0)) = 1`. -/
  init_in_eigenspace : (Matrix.trace (hA.projector 0 * ρ 0)).re = 1
  /-- `ρ(s)` remains a density matrix for every `s ∈ [0, 1]`. -/
  density : ∀ s ∈ Set.Icc (0 : ℝ) 1, Cslib.Quantum.IsDensityMatrix (ρ s)
  /-- `ρ` satisfies `ρ'(s) = λ(s) (Φ_{Δ(s), H(s)}(ρ(s)) - ρ(s))` on `[0, 1]`. -/
  hasDeriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt ρ
      ((lam s : ℂ) • (phaseRandomisationChannel (Δ s) (H s) (ρ s) - ρ s))
      (Set.Icc (0 : ℝ) 1) s

/-- Helper: `Matrix.trace` as a continuous `ℝ`-linear map `Matrix ι ι ℂ →L[ℝ] ℂ`. -/
private noncomputable def traceCLM : Matrix ι ι ℂ →L[ℝ] ℂ :=
  let L : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun r M => by simp [Matrix.trace_smul] }
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Helper: `(fun M => Mᴴ)` as a continuous `ℝ`-linear map. -/
private noncomputable def conjTransposeCLM : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  let L : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M => by
        ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Helper: quadratic form `M ↦ star x ⬝ᵥ M *ᵥ x` as a continuous `ℝ`-linear map. -/
private noncomputable def quadFormCLM (x : ι → ℂ) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  let L : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => star x ⬝ᵥ M *ᵥ x
      map_add' := fun A B => by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r A => by simp [Matrix.smul_mulVec, dotProduct_smul] }
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Integral of continuous `PosSemidef` matrices over `[a, b]` (`a ≤ b`) is `PosSemidef`. -/
private lemma intervalIntegral_posSemidef {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → Matrix ι ι ℂ} (hF_cont : ContinuousOn F (Set.Icc a b))
    (hF_psd : ∀ u ∈ Set.Icc a b, (F u).PosSemidef) :
    (∫ u in a..b, F u).PosSemidef := by
  have hInt : IntervalIntegrable F volume a b := by
    rw [← Set.uIcc_of_le hab] at hF_cont
    exact hF_cont.intervalIntegrable
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · change conjTransposeCLM (∫ u in a..b, F u) = ∫ u in a..b, F u
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm conjTransposeCLM hInt]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hab] at hu
    exact (hF_psd u hu).isHermitian.eq
  · change 0 ≤ quadFormCLM x (∫ u in a..b, F u)
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm (quadFormCLM x) hInt]
    have hq_int : IntervalIntegrable (fun u => quadFormCLM x (F u)) volume a b := by
      have hcont : ContinuousOn (fun u => quadFormCLM x (F u)) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab]
        exact (quadFormCLM x).continuous.comp_continuousOn hF_cont
      exact hcont.intervalIntegrable
    rw [Complex.le_def]
    constructor
    · change 0 ≤ Complex.reCLM (∫ u in a..b, quadFormCLM x (F u))
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hq_int]
      refine intervalIntegral.integral_nonneg hab fun u hu => ?_
      exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hF_psd u hu)).2 x)).1
    · change 0 = Complex.imCLM (∫ u in a..b, quadFormCLM x (F u))
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM hq_int]
      symm
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
        rw [Set.uIcc_of_le hab] at hu
        exact (Complex.le_def.mp
          ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hF_psd u hu)).2 x)).2.symm]
      exact intervalIntegral.integral_zero

/-- `tsum` of a summable sequence of `PosSemidef` matrices is `PosSemidef`. -/
private lemma tsum_posSemidef {α : Type*} [Finite α] {F : ℕ → Matrix α α ℂ} (hsum : Summable F)
    (hpsd : ∀ n, (F n).PosSemidef) : (∑' n, F n).PosSemidef := by
  have := Fintype.ofFinite α
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · change conjTransposeCLM (∑' n, F n) = ∑' n, F n
    rw [conjTransposeCLM.map_tsum hsum]
    exact congrArg (fun g : ℕ → Matrix α α ℂ => ∑' n, g n)
      (funext fun n => (hpsd n).isHermitian.eq)
  · change 0 ≤ quadFormCLM x (∑' n, F n)
    rw [(quadFormCLM x).map_tsum hsum]
    have hq_sum : Summable (fun n => quadFormCLM x (F n)) :=
      (hsum.hasSum.map (quadFormCLM x) (quadFormCLM x).continuous).summable
    rw [Complex.le_def]
    constructor
    · change 0 ≤ Complex.reCLM (∑' n, quadFormCLM x (F n))
      rw [Complex.reCLM.map_tsum hq_sum]
      exact tsum_nonneg fun n =>
        (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd n)).2 x)).1
    · change 0 = Complex.imCLM (∑' n, quadFormCLM x (F n))
      rw [Complex.imCLM.map_tsum hq_sum]
      have hz : ∀ n, Complex.imCLM (quadFormCLM x (F n)) = 0 := fun n =>
        (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd n)).2 x)).2.symm
      simp_rw [hz]
      rw [tsum_zero]

/-- Helper: FTC-2 on a subinterval `[a, b] ⊆ [0, 1]` from `HasDerivWithinAt` on `[0, 1]`. -/
private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Icc (0 : ℝ) 1) t)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ t in a..b, f' t = f b - f a := by
  have hcont_Icc : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hf t ht).continuousWithinAt
  have hcont : ContinuousOn f (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact hcont_Icc.mono (Set.Icc_subset_Icc ha0 hb1)
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont (fun t ht => ?_) hint
  rw [min_eq_left hab, max_eq_right hab] at ht
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 (le_of_lt ht.1), le_trans (le_of_lt ht.2) hb1⟩
  have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ioi t] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, lt_of_lt_of_le ht.2 hb1,
      fun x ⟨hx1, hxt⟩ => ⟨le_trans (le_trans ha0 (le_of_lt ht.1)) (le_of_lt hxt), le_of_lt hx1⟩⟩
  exact (hf t ht1).mono_of_mem_nhdsWithin hmem

/-- Helper: FTC-1 on `[0, 1]` for a function continuous on `[0, 1]`. -/
private lemma integral_hasDerivWithinAt_right_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => ∫ u in (0 : ℝ)..t, g u) (g s) (Set.Icc (0 : ℝ) 1) s := by
  let clamp : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_id : ∀ t ∈ Set.Icc (0 : ℝ) 1, clamp t = t := fun t ht => by
    dsimp only [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hg_ext_cont : Continuous (fun t => g (clamp t)) :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hg_ext_cont.intervalIntegrable 0 s)
    (hg_ext_cont.stronglyMeasurableAtFilter volume (𝓝 s))
    hg_ext_cont.continuousAt).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
  rw [hclamp_id s hs] at hd
  refine hd.congr (fun t ht => ?_) ?_
  · refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le ht.1] at hu
    exact congrArg g (hclamp_id u ⟨hu.1, le_trans hu.2 ht.2⟩).symm
  · refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hs.1] at hu
    exact congrArg g (hclamp_id u ⟨hu.1, le_trans hu.2 hs.2⟩).symm

/-- For `f : ℝ → E` differentiable on `[0, 1]`, if `f'(s) = 0` on `[0, 1]`, then
`f s = f 0` for all `s ∈ [0, 1]`. -/
private lemma eq_const_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Set.Icc (0 : ℝ) 1) s)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : f s = f 0 := by
  have h1 := integral_eq_sub_of_hasDerivWithinAt_Icc (le_refl 0) hs.1 hs.2 hf
    (continuous_const.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_zero] at h1
  exact sub_eq_zero.mp h1.symm

/-- Global existence and uniqueness of the marginalised phase-randomisation ODE solution on
`[0, 1]` via the Poisson/Dyson jump series, automatically preserving `IsDensityMatrix`. -/
public theorem exists_unique_phaseRandomisationODE
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    (hΔ_cont : ContinuousOn Δ (Set.Icc (0 : ℝ) 1))
    {lam : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Set.Icc (0 : ℝ) 1))
    (hlam_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lam s)
    {ρ₀ : Matrix ι ι ℂ} (hρ₀ : Cslib.Quantum.IsDensityMatrix ρ₀)
    (hρ₀_init : (Matrix.trace (hA.projector 0 * ρ₀)).re = 1) :
    (∃ ρ : ℝ → Matrix ι ι ℂ, ρ 0 = ρ₀ ∧ SatisfiesPhaseRandomisationODE H ω₀ Δ Δ_m hA lam ρ) ∧
    ∀ ρ₁ ρ₂ : ℝ → Matrix ι ι ℂ,
      ρ₁ 0 = ρ₀ → ρ₂ 0 = ρ₀ →
      SatisfiesPhaseRandomisationODE H ω₀ Δ Δ_m hA lam ρ₁ →
      SatisfiesPhaseRandomisationODE H ω₀ Δ Δ_m hA lam ρ₂ →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ρ₁ s = ρ₂ s := by
  have hH_cont : ContinuousOn H (Set.Icc 0 1) := hA.contDiff_H.continuousOn
  -- Cumulative rate `Λ s = ∫₀ˢ λ(u) du`
  let Λ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, lam u
  have hlam_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable lam volume 0 s := fun s hs => by
    have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
    exact (hlam_cont.mono hsub).intervalIntegrable
  have hΛ_cont : ContinuousOn Λ (Set.Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (hlam_int 1 ⟨zero_le_one, le_refl 1⟩) (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    rwa [Set.uIcc_of_le zero_le_one] at h
  have hΛ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Λ (lam s) (Set.Icc 0 1) s :=
    fun s hs => integral_hasDerivWithinAt_right_Icc hlam_cont hs
  have hΛ_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Λ s := fun s hs =>
    intervalIntegral.integral_nonneg hs.1 fun u hu =>
      hlam_nonneg u ⟨hu.1, le_trans hu.2 hs.2⟩
  have hΛ_mono : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
    Λ a ≤ Λ b := by
    intro a b ha hb hab
    have hsub : Set.uIcc a b ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha.1 hb.2
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hlam_int a ha)
      ((hlam_cont.mono hsub).intervalIntegrable)
    have hnn : 0 ≤ ∫ u in a..b, lam u :=
      intervalIntegral.integral_nonneg hab fun u hu =>
        hlam_nonneg u (Set.Icc_subset_Icc ha.1 hb.2 hu)
    dsimp only [Λ]; linarith
  -- Helper: `∫ u in 0..s, lam u * (Λ u)^n = (Λ s)^(n + 1) / (n + 1)`
  have hΛ_pow_int : ∀ (n : ℕ) {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      ∫ u in (0 : ℝ)..s, lam u * Λ u ^ n = Λ s ^ (n + 1) / (n + 1) := by
    intro n s hs
    have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t => Λ t ^ (n + 1) / ((n : ℝ) + 1))
          (lam u * Λ u ^ n) (Set.Icc 0 1) u := by
      intro u hu
      have hd := ((hΛ_deriv u hu).fun_pow (n + 1)).div_const ((n : ℝ) + 1)
      convert hd using 1
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]; push_cast; ring
    have hint_rhs : IntervalIntegrable (fun u => lam u * Λ u ^ n) volume 0 s := by
      have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 1 := by
        rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
      exact ((hlam_cont.mono hsub).mul ((hΛ_cont.mono hsub).pow n)).intervalIntegrable
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc (le_refl 0) hs.1 hs.2 hderiv hint_rhs
    have hΛ0 : Λ 0 = 0 := by simp [Λ]
    rw [hftc, hΛ0, zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero]
  -- Define Dyson jump terms `J n s`
  let J : ℕ → ℝ → Matrix ι ι ℂ := Nat.rec
    (fun s => (Real.exp (-Λ s) : ℝ) • ρ₀)
    (fun _ prev s => ∫ u in (0 : ℝ)..s,
      (Real.exp (-(Λ s - Λ u)) * lam u : ℝ) • phaseRandomisationChannel (Δ u) (H u) (prev u))
  -- Prove simultaneously by induction: continuity on `[0, 1]`, `PosSemidef`, and norm bound
  have hJ_props : ∀ n : ℕ,
      ContinuousOn (J n) (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, (J n s).PosSemidef) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖J n s‖ ≤ ‖ρ₀‖ * Λ s ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · exact (Real.continuous_exp.comp_continuousOn hΛ_cont.neg).smul continuousOn_const
      · intro s _
        exact hρ₀.1.smul (le_of_lt (Real.exp_pos _))
      · intro s hs
        change ‖Real.exp (-Λ s) • ρ₀‖ ≤ ‖ρ₀‖ * Λ s ^ 0 / (Nat.factorial 0 : ℝ)
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), pow_zero, mul_one,
          Nat.factorial_zero, Nat.cast_one, div_one]
        have hexp : Real.exp (-Λ s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hΛ_nonneg s hs])
        nlinarith [norm_nonneg ρ₀]
    | succ n ih =>
      rcases ih with ⟨hcont_n, hpsd_n, hnorm_n⟩
      have hΦ_cont : ContinuousOn (fun u => phaseRandomisationChannel (Δ u) (H u) (J n u))
          (Set.Icc 0 1) :=
        continuousOn_phaseRandomisationChannel hΔ_cont (fun u hu => hA.Δ_pos hu) hH_cont
          hA.hermitian hcont_n ⟨‖ρ₀‖ * Λ 1 ^ n / (n.factorial : ℝ), fun u hu => by
            calc ‖J n u‖ ≤ ‖ρ₀‖ * Λ u ^ n / (n.factorial : ℝ) := hnorm_n u hu
              _ ≤ ‖ρ₀‖ * Λ 1 ^ n / (n.factorial : ℝ) := by
                  gcongr
                  · exact hΛ_nonneg u hu
                  · exact hΛ_mono hu ⟨zero_le_one, le_refl 1⟩ hu.2⟩
      -- Factor `exp(-Λ s)` out of `J (n + 1) s` for continuity
      let G : ℝ → Matrix ι ι ℂ := fun u =>
        (Real.exp (Λ u) * lam u : ℝ) • phaseRandomisationChannel (Δ u) (H u) (J n u)
      have hG_cont : ContinuousOn G (Set.Icc 0 1) :=
        ((Real.continuous_exp.comp_continuousOn hΛ_cont).mul hlam_cont).smul hΦ_cont
      have hJ_eq : ∀ s : ℝ, J (n + 1) s = Real.exp (-Λ s) • ∫ u in (0 : ℝ)..s, G u := fun s => by
        change ∫ u in (0 : ℝ)..s,
            (Real.exp (-(Λ s - Λ u)) * lam u : ℝ) • phaseRandomisationChannel (Δ u) (H u) (J n u) =
          Real.exp (-Λ s) • ∫ u in (0 : ℝ)..s,
            (Real.exp (Λ u) * lam u : ℝ) • phaseRandomisationChannel (Δ u) (H u) (J n u)
        rw [← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [smul_smul, show -(Λ s - Λ u) = -Λ s + Λ u by ring, Real.exp_add, mul_assoc]
      refine ⟨?_, ?_, ?_⟩
      · have hG_int : IntervalIntegrable G volume 0 1 :=
          (hG_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
        have hprim := intervalIntegral.continuousOn_primitive_interval'
          hG_int (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
        rw [Set.uIcc_of_le zero_le_one] at hprim
        have hcont_rhs := (Real.continuous_exp.comp_continuousOn hΛ_cont.neg).smul hprim
        exact hcont_rhs.congr fun s _ => hJ_eq s
      · intro s hs
        rw [hJ_eq s]
        refine (intervalIntegral_posSemidef hs.1
          (hG_cont.mono (Set.Icc_subset_Icc_right hs.2)) fun u hu => ?_).smul
          (le_of_lt (Real.exp_pos _))
        have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, le_trans hu.2 hs.2⟩
        exact (phaseRandomisationChannel_posSemidef (hA.hermitian u hu1) (hpsd_n u hu1)).smul
          (mul_nonneg (le_of_lt (Real.exp_pos _)) (hlam_nonneg u hu1))
      · intro s hs
        have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 1 := by
          rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
        have hInt1 : IntervalIntegrable (fun u =>
            (Real.exp (-(Λ s - Λ u)) * lam u : ℝ) •
              phaseRandomisationChannel (Δ u) (H u) (J n u)) volume 0 s := by
          have hc : ContinuousOn (fun u =>
              (Real.exp (-(Λ s - Λ u)) * lam u : ℝ) •
                phaseRandomisationChannel (Δ u) (H u) (J n u)) (Set.uIcc 0 s) :=
            ((Real.continuous_exp.comp_continuousOn
              ((continuousOn_const.sub (hΛ_cont.mono hsub)).neg)).mul (hlam_cont.mono hsub)).smul
              (hΦ_cont.mono hsub)
          exact hc.intervalIntegrable
        have hInt2 : IntervalIntegrable
            (fun u => (‖ρ₀‖ / (n.factorial : ℝ)) * (lam u * Λ u ^ n)) volume 0 s :=
          (continuousOn_const.mul ((hlam_cont.mono hsub).mul
            ((hΛ_cont.mono hsub).pow n))).intervalIntegrable
        calc
          ‖J (n + 1) s‖
              ≤ ∫ u in (0 : ℝ)..s, ‖(Real.exp (-(Λ s - Λ u)) * lam u : ℝ) •
                  phaseRandomisationChannel (Δ u) (H u) (J n u)‖ :=
                intervalIntegral.norm_integral_le_integral_norm hs.1
          _ ≤ ∫ u in (0 : ℝ)..s, (‖ρ₀‖ / (n.factorial : ℝ)) * (lam u * Λ u ^ n) := by
                refine intervalIntegral.integral_mono_on hs.1 hInt1.norm hInt2 fun u hu => ?_
                have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, le_trans hu.2 hs.2⟩
                have hcoeff_nn : 0 ≤ Real.exp (-(Λ s - Λ u)) * lam u :=
                  mul_nonneg (le_of_lt (Real.exp_pos _)) (hlam_nonneg u hu1)
                have hexp_le : Real.exp (-(Λ s - Λ u)) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by linarith [hΛ_mono hu1 hs hu.2])
                rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
                have hΦ_le := phaseRandomisationChannel_l2_opNorm_le (Δ := Δ u) (A := J n u)
                  (hA.hermitian u hu1)
                have hJn_le := hnorm_n u hu1
                calc
                  Real.exp (-(Λ s - Λ u)) * lam u * ‖phaseRandomisationChannel (Δ u) (H u) (J n u)‖
                      ≤ 1 * lam u * (‖ρ₀‖ * Λ u ^ n / (n.factorial : ℝ)) := by
                        refine mul_le_mul (mul_le_mul_of_nonneg_right hexp_le (hlam_nonneg u hu1))
                          (le_trans hΦ_le hJn_le) (norm_nonneg _) (by linarith [hlam_nonneg u hu1])
                  _ = (‖ρ₀‖ / (n.factorial : ℝ)) * (lam u * Λ u ^ n) := by ring
          _ = (‖ρ₀‖ / (n.factorial : ℝ)) * (Λ s ^ (n + 1) / (n + 1)) := by
                rw [intervalIntegral.integral_const_mul, hΛ_pow_int n hs]
          _ = ‖ρ₀‖ * Λ s ^ (n + 1) / ((n + 1).factorial : ℝ) := by
                rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
                field_simp
  -- Define `ρ s := ∑' n, J n s`
  let ρ : ℝ → Matrix ι ι ℂ := fun s => ∑' n, J n s
  have hM_sum : Summable (fun n : ℕ => ‖ρ₀‖ * Λ 1 ^ n / (n.factorial : ℝ)) := by
    simpa [mul_div_assoc] using
      (Real.summable_pow_div_factorial (Λ 1)).mul_left ‖ρ₀‖
  have hJ_bound_unif : ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖J n s‖ ≤ ‖ρ₀‖ * Λ 1 ^ n / (n.factorial : ℝ) := fun n s hs => by
    calc ‖J n s‖ ≤ ‖ρ₀‖ * Λ s ^ n / (n.factorial : ℝ) := (hJ_props n).2.2 s hs
      _ ≤ ‖ρ₀‖ * Λ 1 ^ n / (n.factorial : ℝ) := by
          gcongr
          · exact hΛ_nonneg s hs
          · exact hΛ_mono hs ⟨zero_le_one, le_refl 1⟩ hs.2
  have hJ_summable : ∀ s ∈ Set.Icc (0 : ℝ) 1, Summable (fun n => J n s) := fun s hs =>
    Summable.of_norm_bounded hM_sum fun n => hJ_bound_unif n s hs
  have hρ_cont : ContinuousOn ρ (Set.Icc 0 1) :=
    continuousOn_tsum (fun n => (hJ_props n).1) hM_sum hJ_bound_unif
  have hρ_psd : ∀ s ∈ Set.Icc (0 : ℝ) 1, (ρ s).PosSemidef := fun s hs =>
    tsum_posSemidef (hJ_summable s hs) fun n => (hJ_props n).2.1 s hs
  have hρ_zero : ρ 0 = ρ₀ := by
    have hJ0 : J 0 0 = ρ₀ := by simp [J, Λ]
    have hJs : ∀ n : ℕ, J (n + 1) 0 = 0 := fun n => by simp [J]
    dsimp only [ρ]
    rw [(hJ_summable 0 ⟨le_refl 0, zero_le_one⟩).tsum_eq_zero_add, hJ0]
    simp [hJs]
  -- Volterra identity: `e^{Λ s} • ρ s = ρ₀ + ∫ u in 0..s, (e^{Λ u} * lam u) • Φ_u(ρ u)`
  have hρ_bdd : ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖ρ s‖ ≤ M :=
    ⟨∑' n : ℕ, ‖ρ₀‖ * Λ 1 ^ n / (n.factorial : ℝ), fun s hs =>
      norm_tsum_le_tsum_norm (hJ_summable s hs).norm |>.trans
        (Summable.tsum_le_tsum (fun n => hJ_bound_unif n s hs) (hJ_summable s hs).norm hM_sum)⟩
  have hΦρ_cont : ContinuousOn (fun u => phaseRandomisationChannel (Δ u) (H u) (ρ u))
      (Set.Icc 0 1) :=
    continuousOn_phaseRandomisationChannel hΔ_cont (fun u hu => hA.Δ_pos hu) hH_cont
      hA.hermitian hρ_cont hρ_bdd
  -- Interchange `phaseRandomisationChannel` with `∑'` via `ContinuousLinearMap`
  have hΦ_tsum : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      phaseRandomisationChannel (Δ u) (H u) (ρ u) =
        ∑' n, phaseRandomisationChannel (Δ u) (H u) (J n u) := by
    intro u hu
    let ΦL : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
      LinearMap.mkContinuous
        { toFun := phaseRandomisationChannel (Δ u) (H u)
          map_add' := phaseRandomisationChannel_add (hA.hermitian u hu)
          map_smul' := fun r A => by
            simpa [Complex.real_smul] using
              phaseRandomisationChannel_smul (Δ := Δ u) (H := H u) (r : ℂ) A }
        1 (fun A => by
          simpa using phaseRandomisationChannel_l2_opNorm_le (Δ := Δ u) (A :=
            A) (hA.hermitian u hu))
    exact ΦL.map_tsum (hJ_summable u hu)
  have hvolterra : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (Λ s) • ρ s = ρ₀ +
        ∫ u in (0 : ℝ)..s, (Real.exp (Λ u) * lam u : ℝ) •
          phaseRandomisationChannel (Δ u) (H u) (ρ u) := by
    intro s hs
    have hsum_scaled : Real.exp (Λ s) • ρ s = ∑' n, Real.exp (Λ s) • J n s := by
      dsimp only [ρ]
      exact (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℝ) |> fun _ =>
        ((LinearMap.lsmul ℝ (Matrix ι ι ℂ) (Real.exp (Λ s))).toContinuousLinearMap).map_tsum
          (hJ_summable s hs))
    rw [hsum_scaled, ((hJ_summable s hs).const_smul (Real.exp (Λ s))).tsum_eq_zero_add]
    have h0 : Real.exp (Λ s) • J 0 s = ρ₀ := by
      change Real.exp (Λ s) • (Real.exp (-Λ s) • ρ₀) = ρ₀
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    rw [h0]; congr 1
    -- Interchange `∑'` and `∫ u in 0..s` via dominated convergence (`integral_tsum`)
    have hterm : ∀ n : ℕ, Real.exp (Λ s) • J (n + 1) s =
        ∫ u in (0 : ℝ)..s, (Real.exp (Λ u) * lam u : ℝ) •
          phaseRandomisationChannel (Δ u) (H u) (J n u) := by
      intro n
      change Real.exp (Λ s) • ∫ u in (0 : ℝ)..s,
          (Real.exp (-(Λ s - Λ u)) * lam u : ℝ) • phaseRandomisationChannel (Δ u) (H u) (J n u) = _
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [smul_smul, ← mul_assoc, ← Real.exp_add, show Λ s + -(Λ s - Λ u) = Λ u by ring]
    simp_rw [hterm]
    have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
    -- Convert to `setIntegral` on `Set.Ioc 0 s` and apply `integral_tsum`
    simp_rw [intervalIntegral.integral_of_le hs.1]
    have hcongr_rhs : ∫ u in Set.Ioc (0 : ℝ) s,
        (Real.exp (Λ u) * lam u : ℝ) • phaseRandomisationChannel (Δ u) (H u) (ρ u) =
        ∫ u in Set.Ioc (0 : ℝ) s, ∑' n,
          (Real.exp (Λ u) * lam u : ℝ) • phaseRandomisationChannel (Δ u) (H u) (J n u) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, le_trans hu.2 hs.2⟩
      rw [hΦ_tsum u hu1]
      let ΦL : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
        LinearMap.mkContinuous
          { toFun := phaseRandomisationChannel (Δ u) (H u)
            map_add' := phaseRandomisationChannel_add (hA.hermitian u hu1)
            map_smul' := fun r A => by
              simpa [Complex.real_smul] using
                phaseRandomisationChannel_smul (Δ := Δ u) (H := H u) (r : ℂ) A }
          1 (fun A => by
            simpa using phaseRandomisationChannel_l2_opNorm_le (Δ := Δ u) (A := A)
              (hA.hermitian u hu1))
      exact ((LinearMap.lsmul ℝ (Matrix ι ι ℂ)
        (Real.exp (Λ u) * lam u)).toContinuousLinearMap).map_tsum
        (((hJ_summable u hu1).hasSum.map ΦL ΦL.continuous).summable)
    rw [hcongr_rhs]
    have hC_lam : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, Real.exp (Λ u) * lam u ≤ C := by
      obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_refl 0, zero_le_one⟩
        ((Real.continuous_exp.comp_continuousOn hΛ_cont).mul hlam_cont)
      exact ⟨max (Real.exp (Λ u₀) * lam u₀) 0, le_max_right _ _, fun u hu =>
        le_trans (hu₀ hu) (le_max_left _ _)⟩
    rcases hC_lam with ⟨C, hC_nn, hC⟩
    symm
    refine MeasureTheory.integral_tsum (fun n => ?_) ?_
    · have hΦn_cont : ContinuousOn (fun u => phaseRandomisationChannel (Δ u) (H u) (J n u))
          (Set.Icc 0 1) :=
        continuousOn_phaseRandomisationChannel hΔ_cont (fun u hu => hA.Δ_pos hu) hH_cont
          hA.hermitian (hJ_props n).1 ⟨_, hJ_bound_unif n⟩
      exact (((Real.continuous_exp.comp_continuousOn hΛ_cont).mul hlam_cont).smul hΦn_cont
        |>.mono (t := Set.Ioc (0 : ℝ) s)
          (fun u hu => ⟨le_of_lt hu.1, le_trans hu.2 hs.2⟩)).aestronglyMeasurable
        measurableSet_Ioc
    · have hle_n : ∀ n : ℕ, ∫⁻ u in Set.Ioc (0 : ℝ) s,
          ‖(Real.exp (Λ u) * lam u : ℝ) • phaseRandomisationChannel (Δ u) (H u) (J n u)‖ₑ ≤
          ENNReal.ofReal (C * (‖ρ₀‖ * Λ 1 ^ n / (n.factorial : ℝ))) * volume (Set.Ioc (0 : ℝ) s)
            := by
        intro n
        refine (setLIntegral_mono_ae'
          (g := fun _ => ENNReal.ofReal (C * (‖ρ₀‖ * Λ 1 ^ n / (n.factorial : ℝ))))
          measurableSet_Ioc (ae_of_all _ fun u hu => ?_)).trans ?_
        · have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, le_trans hu.2 hs.2⟩
          rw [← ofReal_norm, norm_smul,
            Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (hlam_nonneg u hu1))]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul (hC u hu1)
            ((phaseRandomisationChannel_l2_opNorm_le (hA.hermitian u hu1)).trans
              (hJ_bound_unif n u hu1)) (norm_nonneg _) hC_nn)
        · rw [setLIntegral_const]
      refine ne_of_lt ((tsum_le_tsum hle_n).trans_lt ?_)
      rw [ENNReal.tsum_mul_right]
      refine ENNReal.mul_lt_top ?_ measure_Ioc_lt_top
      have hsum_C := hM_sum.mul_left C
      have heq_of : (∑' n : ℕ, ENNReal.ofReal (C * (‖ρ₀‖ * Λ 1 ^ n / (n.factorial : ℝ)))) =
          ENNReal.ofReal (∑' n : ℕ, C * (‖ρ₀‖ * Λ 1 ^ n / (n.factorial : ℝ))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by
          have := hΛ_nonneg 1 ⟨zero_le_one, le_refl 1⟩; positivity) hsum_C).symm
      rw [heq_of]
      exact ENNReal.ofReal_lt_top
  -- Differentiate the Volterra identity on `[0, 1]` to get `HasDerivWithinAt`
  have hρ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt ρ
        ((lam s : ℂ) • (phaseRandomisationChannel (Δ s) (H s) (ρ s) - ρ s))
        (Set.Icc (0 : ℝ) 1) s := by
    intro s hs
    let F : ℝ → Matrix ι ι ℂ := fun t => Real.exp (Λ t) • ρ t
    have hF_deriv : HasDerivWithinAt F
        ((Real.exp (Λ s) * lam s : ℝ) • phaseRandomisationChannel (Δ s) (H s) (ρ s))
        (Set.Icc 0 1) s := by
      have hG_cont : ContinuousOn (fun u =>
          (Real.exp (Λ u) * lam u : ℝ) • phaseRandomisationChannel (Δ u) (H u) (ρ u))
          (Set.Icc 0 1) :=
        ((Real.continuous_exp.comp_continuousOn hΛ_cont).mul hlam_cont).smul hΦρ_cont
      have hI := integral_hasDerivWithinAt_right_Icc hG_cont hs
      have hadd := (hasDerivWithinAt_const s (Set.Icc (0 : ℝ) 1) ρ₀).add hI
      rw [zero_add] at hadd
      exact hadd.congr (fun t ht => hvolterra t ht) (hvolterra s hs)
    have hexp_neg : HasDerivWithinAt (fun t => Real.exp (-Λ t))
        (-lam s * Real.exp (-Λ s)) (Set.Icc 0 1) s := by
      have h1 := ((hΛ_deriv s hs).neg).exp
      convert h1 using 1
      dsimp only [Pi.neg_apply]; ring
    have hprod := hexp_neg.smul hF_deriv
    have hρ_eq_prod : ∀ t : ℝ, Real.exp (-Λ t) • F t = ρ t := fun t => by
      dsimp only [F]; rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    have hfinal := hprod.congr (fun t _ => (hρ_eq_prod t).symm) (hρ_eq_prod s).symm
    convert hfinal using 1
    dsimp only [F]
    have hcancel : Real.exp (-Λ s) * Real.exp (Λ s) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_neg]
    have hc : (Real.exp (-Λ s) : ℂ) * (Real.exp (Λ s) : ℂ) = 1 := by exact_mod_cast hcancel
    linear_combination (lam s : ℂ) *
      (phaseRandomisationChannel (Δ s) (H s) (ρ s) i j - ρ s i j) * (-hc)
  -- Trace preservation: `Tr(ρ s) = 1` on `[0, 1]`
  have hρ_tr : ∀ s ∈ Set.Icc (0 : ℝ) 1, Matrix.trace (ρ s) = 1 := by
    intro s hs
    have htr0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun u => Matrix.trace (ρ u)) 0 (Set.Icc 0 1) t := by
      intro t ht
      have h := (traceCLM.hasFDerivAt.comp_hasDerivWithinAt t (hρ_deriv t ht)).congr
        (f₁ := fun u => Matrix.trace (ρ u)) (fun _ _ => rfl) rfl
      convert h using 1
      change (0 : ℂ) = Matrix.trace ((lam t : ℂ) •
        (phaseRandomisationChannel (Δ t) (H t) (ρ t) - ρ t))
      rw [Matrix.trace_smul, Matrix.trace_sub, phaseRandomisationChannel_trace (hA.hermitian t ht),
        sub_self, smul_zero]
    rw [eq_const_of_hasDerivWithinAt_zero htr0 hs, hρ_zero, hρ₀.2]
  have hODE : SatisfiesPhaseRandomisationODE H ω₀ Δ Δ_m hA lam ρ :=
    ⟨by rwa [hρ_zero], by rwa [hρ_zero], fun s hs => ⟨hρ_psd s hs, hρ_tr s hs⟩, hρ_deriv⟩
  -- Uniqueness on `[0, 1]` via iterated integral bound
  refine ⟨⟨ρ, hρ_zero, hODE⟩, ?_⟩
  intro ρ₁ ρ₂ h10 h20 hODE₁ hODE₂ s hs
  let D : ℝ → Matrix ι ι ℂ := fun t => ρ₁ t - ρ₂ t
  have hD_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt D ((lam t : ℂ) • (phaseRandomisationChannel (Δ t) (H t) (D t) - D t))
        (Set.Icc 0 1) t := by
    intro t ht
    have h := (hODE₁.hasDeriv t ht).sub (hODE₂.hasDeriv t ht)
    convert h using 1
    rw [← smul_sub]
    congr 1
    have hadd := phaseRandomisationChannel_add (Δ := Δ t) (hA.hermitian t ht) (D t) (ρ₂ t)
    have hsub_ch : phaseRandomisationChannel (Δ t) (H t) (ρ₁ t) -
        phaseRandomisationChannel (Δ t) (H t) (ρ₂ t) =
        phaseRandomisationChannel (Δ t) (H t) (D t) := by
      have : D t + ρ₂ t = ρ₁ t := sub_add_cancel _ _
      rw [this] at hadd; exact (eq_sub_of_add_eq hadd.symm).symm
    rw [← hsub_ch]; dsimp only [D]; abel
  have hD_cont : ContinuousOn D (Set.Icc 0 1) := fun t ht => (hD_deriv t ht).continuousWithinAt
  have hD_bdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖D t‖ ≤ K := by
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_refl 0, zero_le_one⟩ hD_cont.norm
    exact ⟨max ‖D t₀‖ 0, le_max_right _ _, fun t ht => le_trans (ht₀ ht) (le_max_left _ _)⟩
  rcases hD_bdd with ⟨K, hK_nn, hK⟩
  have hM_lam : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, lam t ≤ M := by
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_refl 0, zero_le_one⟩ hlam_cont
    exact ⟨max (lam t₀) 0, le_max_right _ _, fun t ht => le_trans (ht₀ ht) (le_max_left _ _)⟩
  rcases hM_lam with ⟨M, hM_nn, hM⟩
  have hΦD_cont : ContinuousOn (fun t => phaseRandomisationChannel (Δ t) (H t) (D t))
      (Set.Icc 0 1) :=
    continuousOn_phaseRandomisationChannel hΔ_cont (fun t ht => hA.Δ_pos ht) hH_cont
      hA.hermitian hD_cont ⟨K, hK⟩
  have hD_int_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      D t = ∫ u in (0 : ℝ)..t, (lam u : ℂ) • (phaseRandomisationChannel (Δ u) (H u) (D u) -
        D u) := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
    have hrhs_cont : ContinuousOn (fun u =>
        (lam u : ℂ) • (phaseRandomisationChannel (Δ u) (H u) (D u) - D u)) (Set.uIcc 0 t) := by
      have hsc : ContinuousOn (fun u : ℝ => lam u) (Set.uIcc 0 t) := hlam_cont.mono hsub
      have hdiff_c : ContinuousOn (fun u => phaseRandomisationChannel (Δ u) (H u) (D u) - D u)
          (Set.uIcc 0 t) := (hΦD_cont.mono hsub).sub (hD_cont.mono hsub)
      have heq : (fun u => (lam u : ℂ) • (phaseRandomisationChannel (Δ u) (H u) (D u) - D u)) =
          fun u => (lam u : ℝ) • (phaseRandomisationChannel (Δ u) (H u) (D u) - D u) := by
        ext u i j; simp [Complex.real_smul]
      rw [heq]; exact hsc.smul hdiff_c
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc (le_refl 0) ht.1 ht.2 hD_deriv
      hrhs_cont.intervalIntegrable
    have hD0 : D 0 = 0 := by simp [D, h10, h20]
    rw [hD0, sub_zero] at hftc
    exact hftc.symm
  have hiter : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖D t‖ ≤ K * (2 * M * t) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero => intro t ht; simpa using hK t ht
    | succ n ih =>
      intro t ht
      have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 1 := by
        rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
      have hrhs_cont : ContinuousOn (fun u =>
          (lam u : ℂ) • (phaseRandomisationChannel (Δ u) (H u) (D u) - D u)) (Set.uIcc 0 t) := by
        have heq : (fun u => (lam u : ℂ) • (phaseRandomisationChannel (Δ u) (H u) (D u) - D u)) =
            fun u => (lam u : ℝ) • (phaseRandomisationChannel (Δ u) (H u) (D u) - D u) := by
          ext u i j; simp [Complex.real_smul]
        rw [heq]; exact (hlam_cont.mono hsub).smul ((hΦD_cont.mono hsub).sub (hD_cont.mono hsub))
      rw [hD_int_eq t ht]
      calc
        ‖∫ u in (0 : ℝ)..t, (lam u : ℂ) • (phaseRandomisationChannel (Δ u) (H u) (D u) - D u)‖
            ≤ ∫ u in (0 : ℝ)..t, ‖(lam u : ℂ) • (phaseRandomisationChannel (Δ u) (H u) (D u) -
              D u)‖ :=
              intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ u in (0 : ℝ)..t, (2 * M * K * (2 * M) ^ n / (n.factorial : ℝ)) * u ^ n := by
              refine intervalIntegral.integral_mono_on ht.1 hrhs_cont.intervalIntegrable.norm
                ((continuous_const.mul (continuous_pow n)).intervalIntegrable _ _) fun u hu => ?_
              have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, le_trans hu.2 ht.2⟩
              have hsc : (lam u : ℂ) • (phaseRandomisationChannel (Δ u) (H u) (D u) - D u) =
                  (lam u : ℝ) • (phaseRandomisationChannel (Δ u) (H u) (D u) - D u) := by
                ext i j; simp [Complex.real_smul]
              rw [hsc, norm_smul, Real.norm_of_nonneg (hlam_nonneg u hu1)]
              have hdiff_le : ‖phaseRandomisationChannel (Δ u) (H u) (D u) - D u‖ ≤ 2 * ‖D u‖ := by
                calc
                  ‖phaseRandomisationChannel (Δ u) (H u) (D u) - D u‖
                      ≤ ‖phaseRandomisationChannel (Δ u) (H u) (D u)‖ + ‖D u‖ := norm_sub_le _ _
                  _ ≤ ‖D u‖ + ‖D u‖ := by
                        gcongr; exact phaseRandomisationChannel_l2_opNorm_le (hA.hermitian u hu1)
                  _ = 2 * ‖D u‖ := by ring
              have h1 := mul_le_mul (hM u hu1) hdiff_le (norm_nonneg _) hM_nn
              have h2 := ih u hu1
              calc
                lam u * ‖phaseRandomisationChannel (Δ u) (H u) (D u) - D u‖
                    ≤ M * (2 * ‖D u‖) := h1
                _ ≤ M * (2 * (K * (2 * M * u) ^ n / (n.factorial : ℝ))) := by
                      gcongr
                _ = (2 * M * K * (2 * M) ^ n / (n.factorial : ℝ)) * u ^ n := by
                      rw [mul_pow]; ring
        _ = (2 * M * K * (2 * M) ^ n / (n.factorial : ℝ)) * (t ^ (n + 1) / (n + 1)) := by
              rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
                sub_zero]
        _ = K * (2 * M * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
              rw [mul_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              field_simp; ring
  have hD_zero : ‖D s‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    have htend : Tendsto (fun n : ℕ => K * (2 * M * s) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
      have h := (Real.summable_pow_div_factorial (2 * M * s)).tendsto_atTop_zero.const_mul K
      simpa [mul_div_assoc] using h
    exact ge_of_tendsto' htend fun n => hiter n s hs
  exact sub_eq_zero.mp (norm_eq_zero.mp hD_zero)

end MarginalisedODE

section ErrorBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Local `NormedAlgebra ℝ` instance on `Matrix ι ι ℂ` with the `ℓ²` operator norm. -/
noncomputable local instance instL2OpNormedAlgebraRealErrBounds :
    NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-- Key identity (`eq:firstPartPrho`, `main.tex:182`): `Tr(P(s) ρ'(s)) = 0` along the ODE. -/
private lemma trace_projector_mul_deriv_eq_zero
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) {lam : ℝ → ℝ} {ρ : ℝ → Matrix ι ι ℂ}
    (_hODE : SatisfiesPhaseRandomisationODE H ω₀ Δ Δ_m hA lam ρ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Matrix.trace (hA.projector s *
      ((lam s : ℂ) • (phaseRandomisationChannel (Δ s) (H s) (ρ s) - ρ s))) = 0 := by
  let P := hA.projector s
  let Q := hA.complProjector s
  have hP := hA.isOrthogonalProjector hs
  have hdeph := phaseRandomisationChannel_dephasing (hA.Δ_pos hs) (hA.hermitian s hs)
    (fun i hi => by
      by_contra hlt; push Not at hlt
      exact hi (hA.gap_isolated s hs i hlt)) (ρ s)
  have hP_eq : eigenprojector (H s) (hA.hermitian s hs) (ω₀ s) = P :=
    (hA.projector_of_mem hs).symm
  have hQ_eq : eigenprojectorCompl (H s) (hA.hermitian s hs) (ω₀ s) = Q := by
    dsimp only [Q]
    rw [eigenprojectorCompl_eq_one_sub, hP_eq, hA.complProjector_eq_one_sub]
  dsimp only at hdeph
  rw [hP_eq, hQ_eq] at hdeph
  rw [hdeph, Matrix.mul_smul, Matrix.trace_smul]
  have hPQ : P * Q = 0 := by
    dsimp only [Q]; rw [hA.complProjector_eq_one_sub]; exact hP.mul_complement
  have hinner : P * (P * ρ s * P + Q * phaseRandomisationChannel (Δ s) (H s) (ρ s) * Q - ρ s) =
      P * ρ s * P - P * ρ s := by
    rw [Matrix.mul_sub, Matrix.mul_add]
    have h1 : P * (P * ρ s * P) = P * ρ s * P := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP.mul_self]
    have h2 : P * (Q * phaseRandomisationChannel (Δ s) (H s) (ρ s) * Q) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, Matrix.zero_mul, Matrix.zero_mul]
    rw [h1, h2, add_zero]
  rw [hinner, Matrix.trace_sub, Matrix.trace_mul_cycle, hP.mul_self, sub_self, smul_zero]

/-- Key identity (`eq:secondPartPrho`, `main.tex:186-188`):
`Tr(P'(s) ρ(s)) = -λ(s)⁻¹ Tr(P'(s) ρ'(s))` when `λ(s) ≠ 0`. -/
private lemma trace_projectorDeriv_mul_rho_eq
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m) {lam : ℝ → ℝ} {ρ : ℝ → Matrix ι ι ℂ}
    (_hODE : SatisfiesPhaseRandomisationODE H ω₀ Δ Δ_m hA lam ρ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hlam : lam s ≠ 0) :
    Matrix.trace (pathDeriv hA.projector s * ρ s) =
      -((lam s)⁻¹ : ℂ) * Matrix.trace (pathDeriv hA.projector s *
        ((lam s : ℂ) • (phaseRandomisationChannel (Δ s) (H s) (ρ s) - ρ s))) := by
  let P := hA.projector s
  let Q := hA.complProjector s
  have hP := hA.isOrthogonalProjector hs
  have hreg := hA.projector_regularity
  have hPP'P : P * pathDeriv hA.projector s * P = 0 :=
    projector_mul_deriv_mul_projector (fun t ht => (hA.isOrthogonalProjector ht).mul_self) hs
      (hreg.1 s hs)
  have hQP'Q : Q * pathDeriv hA.projector s * Q = 0 := by
    dsimp only [Q]
    rw [hA.complProjector_eq_one_sub]
    exact complProjector_mul_deriv_mul_complProjector
      (fun t ht => (hA.isOrthogonalProjector ht).mul_self) hs (hreg.1 s hs)
  have hdeph := phaseRandomisationChannel_dephasing (hA.Δ_pos hs) (hA.hermitian s hs)
    (fun i hi => by
      by_contra hlt; push Not at hlt
      exact hi (hA.gap_isolated s hs i hlt)) (ρ s)
  have hP_eq : eigenprojector (H s) (hA.hermitian s hs) (ω₀ s) = P :=
    (hA.projector_of_mem hs).symm
  have hQ_eq : eigenprojectorCompl (H s) (hA.hermitian s hs) (ω₀ s) = Q := by
    dsimp only [Q]
    rw [eigenprojectorCompl_eq_one_sub, hP_eq, hA.complProjector_eq_one_sub]
  dsimp only at hdeph
  rw [hP_eq, hQ_eq] at hdeph
  rw [hdeph, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
  have hinv : -((lam s : ℂ)⁻¹) * (lam s : ℂ) = -1 := by
    rw [neg_mul, inv_mul_cancel₀ (by exact_mod_cast hlam)]
  rw [hinv, neg_one_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add]
  have ht1 : Matrix.trace (pathDeriv hA.projector s * (P * ρ s * P)) = 0 := by
    calc
      Matrix.trace (pathDeriv hA.projector s * (P * ρ s * P))
          = Matrix.trace ((pathDeriv hA.projector s * P * ρ s) * P) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (P * (pathDeriv hA.projector s * P * ρ s)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((P * pathDeriv hA.projector s * P) * ρ s) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPP'P, Matrix.zero_mul, Matrix.trace_zero]
  have ht2 : Matrix.trace (pathDeriv hA.projector s *
      (Q * phaseRandomisationChannel (Δ s) (H s) (ρ s) * Q)) = 0 := by
    calc
      Matrix.trace (pathDeriv hA.projector s *
          (Q * phaseRandomisationChannel (Δ s) (H s) (ρ s) * Q))
          = Matrix.trace ((pathDeriv hA.projector s * Q *
              phaseRandomisationChannel (Δ s) (H s) (ρ s)) * Q) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Q * (pathDeriv hA.projector s * Q *
              phaseRandomisationChannel (Δ s) (H s) (ρ s))) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Q * pathDeriv hA.projector s * Q) *
              phaseRandomisationChannel (Δ s) (H s) (ρ s)) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQP'Q, Matrix.zero_mul, Matrix.trace_zero]
  rw [ht1, ht2, add_zero, zero_sub, neg_neg]

/-- **Lemma 2** (`\label{lemma:errorBound}`, `main.tex:171-201`):
Under `SpectralAssumptions`, Algorithm 1 with positive `C¹` rate `λ(s)` produces a state with
infidelity bounded by
`‖λ(0)⁻¹ P'(0)‖ + ‖λ(1)⁻¹ P'(1)‖ + ∫₀¹ (‖λ(s)⁻¹ P''(s)‖ + |(1/λ)'(s)| ‖P'(s)‖) ds`. -/
public theorem lemma_errorBound
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    {lam : ℝ → ℝ} (hlam_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < lam s)
    (hlam_diff : DifferentiableOn ℝ lam (Set.Icc (0 : ℝ) 1))
    (hlam'_cont : ContinuousOn (pathDeriv lam) (Set.Icc (0 : ℝ) 1))
    {ρ : ℝ → Matrix ι ι ℂ}
    (hODE : SatisfiesPhaseRandomisationODE H ω₀ Δ Δ_m hA lam ρ) :
    1 - (Matrix.trace (hA.projector 1 * ρ 1)).re ≤
      ‖(lam 0)⁻¹ • pathDeriv hA.projector 0‖ + ‖(lam 1)⁻¹ • pathDeriv hA.projector 1‖ +
        ∫ s in (0 : ℝ)..1,
          (‖(lam s)⁻¹ • pathDeriv₂ hA.projector s‖ +
           |pathDeriv (fun t => (lam t)⁻¹) s| * ‖pathDeriv hA.projector s‖) := by
  let P := hA.projector
  let P' := pathDeriv P
  let P'' := pathDeriv₂ P
  have hreg := hA.projector_regularity
  have hP''_cont : ContinuousOn P'' (Set.Icc 0 1) := hA.projector_second_deriv_continuousOn
  have hlam_cont : ContinuousOn lam (Set.Icc 0 1) := hlam_diff.continuousOn
  have hinv_diff : DifferentiableOn ℝ (fun t => (lam t)⁻¹) (Set.Icc 0 1) :=
    hlam_diff.inv fun t ht => ne_of_gt (hlam_pos t ht)
  have hinv_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => (lam t)⁻¹) (pathDeriv (fun t => (lam t)⁻¹) s) (Set.Icc 0 1) s :=
    fun s hs => (hinv_diff s hs).hasDerivWithinAt
  have hinv'_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      pathDeriv (fun t => (lam t)⁻¹) s = -(pathDeriv lam s) / lam s ^ 2 := by
    intro s hs
    have hu := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs
    have hd := (hlam_diff s hs).hasDerivWithinAt.inv (ne_of_gt (hlam_pos s hs))
    exact hd.derivWithin hu
  have hinv'_cont : ContinuousOn (pathDeriv (fun t => (lam t)⁻¹)) (Set.Icc 0 1) := by
    refine ContinuousOn.congr ?_ hinv'_eq
    exact hlam'_cont.neg.div (hlam_cont.pow 2) fun s hs => pow_ne_zero 2 (ne_of_gt (hlam_pos s hs))
  have hρ_cont : ContinuousOn ρ (Set.Icc 0 1) := fun s hs => (hODE.hasDeriv s hs).continuousWithinAt
  -- Step 1: Derivative of `f(s) = Tr(P(s) ρ(s))` equals `-Tr(λ(s)⁻¹ P'(s) ρ'(s))`
  let f : ℝ → ℂ := fun s => Matrix.trace (P s * ρ s)
  let g : ℝ → ℂ := fun s => Matrix.trace ((lam s)⁻¹ • P' s * ρ s)
  let h : ℝ → ℂ := fun s =>
    Matrix.trace (((lam s)⁻¹ • P'' s + pathDeriv (fun t => (lam t)⁻¹) s • P' s) * ρ s)
  have hf_add_g : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => f t + g t) (h s)
      (Set.Icc 0 1) s := by
    intro s hs
    let ρ's : Matrix ι ι ℂ := (lam s : ℂ) • (phaseRandomisationChannel (Δ s) (H s) (ρ s) - ρ s)
    have hP_d : HasDerivWithinAt P (P' s) (Set.Icc 0 1) s := (hreg.1 s hs).hasDerivWithinAt
    have hP'_d : HasDerivWithinAt P' (P'' s) (Set.Icc 0 1) s := (hreg.2.1 s hs).hasDerivWithinAt
    have hρ_d : HasDerivWithinAt ρ ρ's (Set.Icc 0 1) s := hODE.hasDeriv s hs
    have hf_d : HasDerivWithinAt f (Matrix.trace (P' s * ρ s)) (Set.Icc 0 1) s := by
      have hd := (traceCLM.hasFDerivAt.comp_hasDerivWithinAt s (hP_d.mul hρ_d)).congr
        (f₁ := f) (fun _ _ => rfl) rfl
      convert hd using 1
      change Matrix.trace (P' s * ρ s) = Matrix.trace (P' s * ρ s + P s * ρ's)
      rw [Matrix.trace_add, trace_projector_mul_deriv_eq_zero hA hODE hs, add_zero]
    have hsc_d : HasDerivWithinAt (fun t => (lam t)⁻¹ • P' t)
        ((lam s)⁻¹ • P'' s + pathDeriv (fun t => (lam t)⁻¹) s • P' s) (Set.Icc 0 1) s :=
      (hinv_deriv s hs).smul hP'_d
    have hg_d : HasDerivWithinAt g
        (Matrix.trace (((lam s)⁻¹ • P'' s + pathDeriv (fun t => (lam t)⁻¹) s • P' s) * ρ s +
          ((lam s)⁻¹ • P' s) * ρ's)) (Set.Icc 0 1) s :=
      (traceCLM.hasFDerivAt.comp_hasDerivWithinAt s (hsc_d.mul hρ_d)).congr
        (f₁ := g) (fun _ _ => rfl) rfl
    have hsum_d := hf_d.add hg_d
    convert hsum_d using 1
    dsimp only [h]
    have hcancel : Matrix.trace (P' s * ρ s) + Matrix.trace (((lam s)⁻¹ • P' s) * ρ's) = 0 := by
      dsimp only [P', P, ρ's]
      rw [trace_projectorDeriv_mul_rho_eq hA hODE hs (ne_of_gt (hlam_pos s hs)), Matrix.smul_mul,
        Matrix.trace_smul, Complex.real_smul, Complex.ofReal_inv]
      ring
    rw [Matrix.trace_add]
    linear_combination -hcancel
  -- Step 2: Integrate `f + g` from `0` to `1`
  have hh_cont : ContinuousOn h (Set.Icc 0 1) := by
    have hinv_cont : ContinuousOn (fun t => (lam t)⁻¹) (Set.Icc 0 1) := hinv_diff.continuousOn
    have hm : ContinuousOn (fun s =>
        ((lam s)⁻¹ • P'' s + pathDeriv (fun t => (lam t)⁻¹) s • P' s) * ρ s) (Set.Icc 0 1) :=
      ((hinv_cont.smul hP''_cont).add (hinv'_cont.smul hreg.2.2.2)).mul hρ_cont
    exact traceCLM.continuous.comp_continuousOn hm
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc (le_refl 0) zero_le_one (le_refl 1) hf_add_g
    (by rw [← Set.uIcc_of_le zero_le_one] at hh_cont; exact hh_cont.intervalIntegrable)
  -- `f 0 - f 1 = g 1 - g 0 - ∫₀¹ h(s) ds`
  have hf_diff : f 0 - f 1 = g 1 - g 0 - ∫ s in (0 : ℝ)..1, h s := by linear_combination hftc
  have hf0_re : (f 0).re = 1 := hODE.init_in_eigenspace
  have hre_le : 1 - (Matrix.trace (P 1 * ρ 1)).re ≤ ‖f 0 - f 1‖ := by
    calc
      1 - (Matrix.trace (P 1 * ρ 1)).re = (f 0 - f 1).re := by
        rw [Complex.sub_re, hf0_re]
      _ ≤ ‖f 0 - f 1‖ := Complex.re_le_norm _
  have hbound_cont : ContinuousOn (fun s =>
      ‖(lam s)⁻¹ • P'' s‖ + |pathDeriv (fun t => (lam t)⁻¹) s| * ‖P' s‖) (Set.Icc 0 1) :=
    ((hinv_diff.continuousOn.smul hP''_cont).norm).add (hinv'_cont.abs.mul hreg.2.2.2.norm)
  calc
    1 - (Matrix.trace (P 1 * ρ 1)).re ≤ ‖f 0 - f 1‖ := hre_le
    _ = ‖g 1 - g 0 - ∫ s in (0 : ℝ)..1, h s‖ := by rw [hf_diff]
    _ ≤ ‖g 1 - g 0‖ + ‖∫ s in (0 : ℝ)..1, h s‖ := norm_sub_le _ _
    _ ≤ (‖g 1‖ + ‖g 0‖) + ∫ s in (0 : ℝ)..1, ‖h s‖ := by
          gcongr
          · exact norm_sub_le _ _
          · exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ (‖(lam 1)⁻¹ • P' 1‖ + ‖(lam 0)⁻¹ • P' 0‖) +
        ∫ s in (0 : ℝ)..1, (‖(lam s)⁻¹ • P'' s‖ +
          |pathDeriv (fun t => (lam t)⁻¹) s| * ‖P' s‖) := by
          gcongr
          · exact norm_trace_mul_le_of_isDensityMatrix _ (hODE.density 1 ⟨zero_le_one, le_refl 1⟩)
          · exact norm_trace_mul_le_of_isDensityMatrix _ (hODE.density 0 ⟨le_refl 0, zero_le_one⟩)
          · refine intervalIntegral.integral_mono_on zero_le_one
              (by rw [← Set.uIcc_of_le zero_le_one] at hh_cont
                  exact hh_cont.intervalIntegrable.norm)
              (by rw [← Set.uIcc_of_le zero_le_one] at hbound_cont
                  exact hbound_cont.intervalIntegrable) fun s hs => ?_
            calc
              ‖h s‖ ≤ ‖(lam s)⁻¹ • P'' s + pathDeriv (fun t => (lam t)⁻¹) s • P' s‖ :=
                norm_trace_mul_le_of_isDensityMatrix _ (hODE.density s hs)
              _ ≤ ‖(lam s)⁻¹ • P'' s‖ + ‖pathDeriv (fun t => (lam t)⁻¹) s • P' s‖ :=
                norm_add_le _ _
              _ = ‖(lam s)⁻¹ • P'' s‖ + |pathDeriv (fun t => (lam t)⁻¹) s| * ‖P' s‖ := by
                congr 1; rw [norm_smul, Real.norm_eq_abs]
    _ = _ := by ring

/-- Sharp variation-of-constants infidelity bound for Algorithm 1:
for any continuous positive rate `λ(s) > 0` on `[0, 1]`,
`1 - Re Tr(P(1) ρ(1)) ≤ 4 ∫₀¹ ‖P'(s)‖² / λ(s) ds`. -/
public theorem infidelity_le_four_mul_integral_deriv_sq_div_rate
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    {lam : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Set.Icc (0 : ℝ) 1))
    (hlam_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < lam s)
    {ρ : ℝ → Matrix ι ι ℂ}
    (hODE : SatisfiesPhaseRandomisationODE H ω₀ Δ Δ_m hA lam ρ) :
    1 - (Matrix.trace (hA.projector 1 * ρ 1)).re ≤
      4 * ∫ s in (0 : ℝ)..1, ‖pathDeriv hA.projector s‖ ^ 2 / lam s := by
  let P := hA.projector
  let Q := hA.complProjector
  let P' := pathDeriv P
  have hreg := hA.projector_regularity
  have hρ_cont : ContinuousOn ρ (Set.Icc 0 1) := fun s hs => (hODE.hasDeriv s hs).continuousWithinAt
  -- Cumulative rate `Λ s = ∫₀ˢ λ(u) du`
  let Λ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, lam u
  have hlam_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable lam volume 0 s := fun s hs => by
    have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
    exact (hlam_cont.mono hsub).intervalIntegrable
  have hΛ_cont : ContinuousOn Λ (Set.Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (hlam_int 1 ⟨zero_le_one, le_refl 1⟩) (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    rwa [Set.uIcc_of_le zero_le_one] at h
  have hΛ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt Λ (lam s) (Set.Icc 0 1) s :=
    fun s hs => integral_hasDerivWithinAt_right_Icc hlam_cont hs
  -- Off-diagonal block `X(s) = P(s) ρ(s) Q(s)` satisfies `X(0) = 0` and
  -- `(e^{Λ(s)} X(s))' = e^{Λ(s)} (P'(s) ρ(s) Q(s) - P(s) ρ(s) P'(s))`
  let X : ℝ → Matrix ι ι ℂ := fun s => P s * ρ s * Q s
  let B : ℝ → Matrix ι ι ℂ := fun s => P' s * ρ s * Q s - P s * ρ s * P' s
  have hX0 : X 0 = 0 := by
    dsimp only [X, Q]
    rw [hA.complProjector_eq_one_sub]
    have hP0 := hA.isOrthogonalProjector ⟨le_refl 0, zero_le_one⟩
    have htr0 : Matrix.trace (hA.projector 0 * ρ 0) = Matrix.trace (ρ 0) := by
      have him := (trace_mul_projector_isReal_and_bounds hP0 hODE.init_density).1
      rw [hODE.init_density.2]
      exact Complex.ext (by simpa using hODE.init_in_eigenspace) (by simpa using him)
    exact projector_mul_density_mul_compl_eq_zero hP0 hODE.init_density.1 htr0
  have hX_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => Real.exp (Λ t) • X t) (Real.exp (Λ s) • B s) (Set.Icc 0 1) s := by
    intro s hs
    have hP_d : HasDerivWithinAt P (P' s) (Set.Icc 0 1) s := (hreg.1 s hs).hasDerivWithinAt
    have hQ_d : HasDerivWithinAt Q (-P' s) (Set.Icc 0 1) s := by
      have h := (hasDerivWithinAt_const s (Set.Icc (0 : ℝ) 1) (1 : Matrix ι ι ℂ)).sub hP_d
      rw [zero_sub] at h
      exact h.congr (fun t _ => by dsimp only [Q, P]; exact hA.complProjector_eq_one_sub t)
        (by dsimp only [Q, P]; exact hA.complProjector_eq_one_sub s)
    have hρ_d := hODE.hasDeriv s hs
    have hXd := ((hP_d.mul hρ_d).mul hQ_d)
    have hPρ'Q : P s * ((lam s : ℂ) •
        (phaseRandomisationChannel (Δ s) (H s) (ρ s) - ρ s)) * Q s = -(lam s : ℝ) • X s := by
      have hP := hA.isOrthogonalProjector hs
      have hPQ : P s * Q s = 0 := by
        dsimp only [Q]; rw [hA.complProjector_eq_one_sub]; exact hP.mul_complement
      have hdeph := phaseRandomisationChannel_dephasing (hA.Δ_pos hs) (hA.hermitian s hs)
        (fun i hi => by
          by_contra hlt; push Not at hlt; exact hi (hA.gap_isolated s hs i hlt)) (ρ s)
      have hP_eq : eigenprojector (H s) (hA.hermitian s hs) (ω₀ s) = P s :=
        (hA.projector_of_mem hs).symm
      have hQ_eq : eigenprojectorCompl (H s) (hA.hermitian s hs) (ω₀ s) = Q s := by
        dsimp only [Q]; rw [eigenprojectorCompl_eq_one_sub, hP_eq, hA.complProjector_eq_one_sub]
      dsimp only at hdeph; rw [hP_eq, hQ_eq] at hdeph
      rw [hdeph, Matrix.mul_smul, Matrix.smul_mul]
      have hinner : P s * (P s * ρ s * P s +
          Q s * phaseRandomisationChannel (Δ s) (H s) (ρ s) * Q s - ρ s) * Q s = -X s := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
        have h1 : P s * (P s * ρ s * P s) * Q s = 0 := by
          calc P s * (P s * ρ s * P s) * Q s = P s * P s * ρ s * (P s * Q s) := by
                simp [Matrix.mul_assoc]
            _ = 0 := by rw [hPQ, Matrix.mul_zero]
        have h2 : P s * (Q s * phaseRandomisationChannel (Δ s) (H s) (ρ s) * Q s) * Q s = 0 := by
          calc P s * (Q s * phaseRandomisationChannel (Δ s) (H s) (ρ s) * Q s) * Q s =
                (P s * Q s) * phaseRandomisationChannel (Δ s) (H s) (ρ s) * Q s * Q s := by
                simp [Matrix.mul_assoc]
            _ = 0 := by rw [hPQ, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
        rw [h1, h2, add_zero, zero_sub]
      rw [hinner]
      ext i j; simp [Complex.real_smul]
    have hXd' : HasDerivWithinAt X (B s - lam s • X s) (Set.Icc 0 1) s := by
      convert hXd using 1
      dsimp only [B, X]
      rw [Matrix.add_mul, hPρ'Q, Matrix.mul_neg]
      ext i j; simp [Complex.real_smul]; ring
    have hexp_d : HasDerivWithinAt (fun t => Real.exp (Λ t)) (lam s * Real.exp (Λ s))
        (Set.Icc 0 1) s := by
      have h := (hΛ_deriv s hs).exp
      convert h using 1; ring
    have hcomb := hexp_d.smul hXd'
    convert hcomb using 1
    ext i j; simp [Complex.real_smul]; ring
  -- Integral formula for `X s`
  have hB_cont : ContinuousOn B (Set.Icc 0 1) := by
    have hQ_cont : ContinuousOn Q (Set.Icc 0 1) :=
      (continuousOn_const.sub hreg.1.continuousOn).congr fun t _ => by
        dsimp only [Q, P]; exact hA.complProjector_eq_one_sub t
    exact ((hreg.2.2.2.mul hρ_cont).mul hQ_cont).sub
      ((hreg.1.continuousOn.mul hρ_cont).mul hreg.2.2.2)
  have hX_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      X s = ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) • B u := by
    intro s hs
    have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
    have heB_cont : ContinuousOn (fun u => Real.exp (Λ u) • B u) (Set.uIcc 0 s) :=
      (Real.continuous_exp.comp_continuousOn (hΛ_cont.mono hsub)).smul (hB_cont.mono hsub)
    have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc (le_refl 0) hs.1 hs.2 hX_deriv
      heB_cont.intervalIntegrable
    rw [hX0, smul_zero, sub_zero] at hftc
    have hscaled := congrArg (fun M => Real.exp (-Λ s) • M) hftc.symm
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
      ← intervalIntegral.integral_smul] at hscaled
    rw [hscaled]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [smul_smul, ← Real.exp_add, show -Λ s + Λ u = -(Λ s - Λ u) by ring]
  -- Pointwise bound on `|Tr(P'(s) ρ(s))| = |2 Re Tr(P'(s) X(s))|`
  have hP'_herm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (P' s).IsHermitian := by
    intro s hs
    have hu := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs
    have hd1 : HasDerivWithinAt P (P' s) (Set.Icc 0 1) s := (hreg.1 s hs).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (fun t => (P t)ᴴ) ((P' s)ᴴ) (Set.Icc 0 1) s :=
      (conjTransposeCLM.hasFDerivAt.comp_hasDerivWithinAt s hd1).congr
        (f₁ := fun t => (P t)ᴴ) (fun _ _ => rfl) rfl
    have hd2' : HasDerivWithinAt (fun t => (P t)ᴴ) (P' s) (Set.Icc 0 1) s :=
      hd1.congr (fun t ht => (hA.isOrthogonalProjector ht).isHermitian.eq)
        (hA.isOrthogonalProjector hs).isHermitian.eq
    exact (hd2.derivWithin hu).symm.trans (hd2'.derivWithin hu)
  have htr_P'ρ_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖Matrix.trace (P' s * ρ s)‖ ≤
        4 * ‖P' s‖ * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * ‖P' u‖ := by
    intro s hs
    have hP := hA.isOrthogonalProjector hs
    have hPP'P : P s * P' s * P s = 0 :=
      projector_mul_deriv_mul_projector
        (fun t ht => (hA.isOrthogonalProjector ht).mul_self) hs (hreg.1 s hs)
    have hQP'Q : Q s * P' s * Q s = 0 := by
      dsimp only [Q]
      rw [hA.complProjector_eq_one_sub]
      exact complProjector_mul_deriv_mul_complProjector
        (fun t ht => (hA.isOrthogonalProjector ht).mul_self) hs (hreg.1 s hs)
    have hP'_split : P' s = P s * P' s * Q s + Q s * P' s * P s := by
      have h1 : P' s = (P s + Q s) * P' s * (P s + Q s) := by
        dsimp only [P, Q]
        rw [hA.projector_add_complProjector, Matrix.one_mul, Matrix.mul_one]
      calc
        P' s = (P s + Q s) * P' s * (P s + Q s) := h1
        _ = P s * P' s * P s + P s * P' s * Q s + (Q s * P' s * P s + Q s * P' s * Q s) := by
              rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
              abel
        _ = P s * P' s * Q s + Q s * P' s * P s := by rw [hPP'P, hQP'Q, zero_add, add_zero]
    have htr_X : Matrix.trace (P' s * ρ s) =
        Matrix.trace (P' s * X s) + starRingEnd ℂ (Matrix.trace (P' s * X s)) := by
      have h1 : Matrix.trace (P' s * ρ s) =
          Matrix.trace (Q s * P' s * P s * ρ s) + Matrix.trace (P s * P' s * Q s * ρ s) := by
        conv_lhs => rw [hP'_split]
        rw [Matrix.add_mul, Matrix.trace_add, add_comm]
      have ht1 : Matrix.trace (Q s * P' s * P s * ρ s) = Matrix.trace (P' s * X s) := by
        calc
          Matrix.trace (Q s * P' s * P s * ρ s)
              = Matrix.trace (Q s * (P' s * P s * ρ s)) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((P' s * P s * ρ s) * Q s) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (P' s * (P s * ρ s * Q s)) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace (P' s * X s) := rfl
      have ht2 : Matrix.trace (P s * P' s * Q s * ρ s) =
          starRingEnd ℂ (Matrix.trace (P' s * X s)) := by
        have hadj : (P' s * X s)ᴴ = Q s * ρ s * P s * P' s := by
          dsimp only [X]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            (hP'_herm s hs).eq, (hA.isOrthogonalProjector_compl hs).isHermitian.eq,
            (hODE.density s hs).1.isHermitian.eq, hP.isHermitian.eq]
          simp only [Matrix.mul_assoc]
          rfl
        calc
          Matrix.trace (P s * P' s * Q s * ρ s)
              = Matrix.trace ((P s * P' s) * (Q s * ρ s)) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((Q s * ρ s) * (P s * P' s)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (Q s * ρ s * P s * P' s) := by simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((P' s * X s)ᴴ) := by rw [hadj]
          _ = starRingEnd ℂ (Matrix.trace (P' s * X s)) := Matrix.trace_conjTranspose _
      rw [h1, ht1, ht2]
    have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
    -- Bound `‖Tr(P' s * X s)‖ ≤ 2 ‖P' s‖ ∫₀ˢ e^{-(Λ s - Λ u)} ‖P' u‖ du`
    let Llin : Matrix ι ι ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun M => Matrix.trace (P' s * M)
        map_add' := fun A B => by simp [Matrix.mul_add]
        map_smul' := fun r A => by simp [Matrix.trace_smul] }
    let L : Matrix ι ι ℂ →L[ℝ] ℂ := ⟨Llin, Llin.continuous_of_finiteDimensional⟩
    have hContB : ContinuousOn (fun u => Real.exp (-(Λ s - Λ u)) • B u) (Set.uIcc 0 s) :=
      (Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.sub (hΛ_cont.mono hsub)).neg)).smul (hB_cont.mono hsub)
    have hIntB : IntervalIntegrable (fun u => Real.exp (-(Λ s - Λ u)) • B u) volume 0 s :=
      hContB.intervalIntegrable
    have hX_tr : Matrix.trace (P' s * X s) =
        ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) • Matrix.trace (P' s * B u) := by
      change L (X s) = _
      rw [hX_eq s hs, ← L.intervalIntegral_comp_comm hIntB]
      refine intervalIntegral.integral_congr fun u _ => ?_
      exact L.map_smul (Real.exp (-(Λ s - Λ u))) (B u)
    have hB_tr_le : ∀ u ∈ Set.Icc (0 : ℝ) s,
        ‖Matrix.trace (P' s * B u)‖ ≤ 2 * ‖P' s‖ * ‖P' u‖ := by
      intro u hu
      have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, le_trans hu.2 hs.2⟩
      dsimp only [B]
      rw [Matrix.mul_sub, Matrix.trace_sub]
      have h1 : ‖Matrix.trace (P' s * (P' u * ρ u * Q u))‖ ≤ ‖P' s‖ * ‖P' u‖ := by
        have hcyc : Matrix.trace (P' s * (P' u * ρ u * Q u)) =
            Matrix.trace ((Q u * P' s * P' u) * ρ u) := by
          calc
            Matrix.trace (P' s * (P' u * ρ u * Q u))
                = Matrix.trace ((P' s * P' u * ρ u) * Q u) := by simp only [Matrix.mul_assoc]
            _ = Matrix.trace (Q u * (P' s * P' u * ρ u)) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace ((Q u * P' s * P' u) * ρ u) := by simp only [Matrix.mul_assoc]
        rw [hcyc]
        calc
          ‖Matrix.trace ((Q u * P' s * P' u) * ρ u)‖ ≤ ‖Q u * P' s * P' u‖ :=
            norm_trace_mul_le_of_isDensityMatrix _ (hODE.density u hu1)
          _ ≤ ‖Q u‖ * ‖P' s‖ * ‖P' u‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * ‖P' s‖ * ‖P' u‖ := by
            gcongr; exact (hA.isOrthogonalProjector_compl hu1).l2_opNorm_le_one
          _ = ‖P' s‖ * ‖P' u‖ := by ring
      have h2 : ‖Matrix.trace (P' s * (P u * ρ u * P' u))‖ ≤ ‖P' s‖ * ‖P' u‖ := by
        have hcyc : Matrix.trace (P' s * (P u * ρ u * P' u)) =
            Matrix.trace ((P' u * P' s * P u) * ρ u) := by
          calc
            Matrix.trace (P' s * (P u * ρ u * P' u))
                = Matrix.trace ((P' s * P u * ρ u) * P' u) := by simp only [Matrix.mul_assoc]
            _ = Matrix.trace (P' u * (P' s * P u * ρ u)) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace ((P' u * P' s * P u) * ρ u) := by simp only [Matrix.mul_assoc]
        rw [hcyc]
        calc
          ‖Matrix.trace ((P' u * P' s * P u) * ρ u)‖ ≤ ‖P' u * P' s * P u‖ :=
            norm_trace_mul_le_of_isDensityMatrix _ (hODE.density u hu1)
          _ ≤ ‖P' u‖ * ‖P' s‖ * ‖P u‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ ‖P' u‖ * ‖P' s‖ * 1 := by
            gcongr; exact (hA.isOrthogonalProjector hu1).l2_opNorm_le_one
          _ = ‖P' s‖ * ‖P' u‖ := by ring
      linarith [norm_sub_le (Matrix.trace (P' s * (P' u * ρ u * Q u)))
        (Matrix.trace (P' s * (P u * ρ u * P' u)))]
    have hnorm_X : ‖Matrix.trace (P' s * X s)‖ ≤
        2 * ‖P' s‖ * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * ‖P' u‖ := by
      rw [hX_tr, ← intervalIntegral.integral_const_mul]
      calc
        ‖∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) • Matrix.trace (P' s * B u)‖
            ≤ ∫ u in (0 : ℝ)..s, ‖Real.exp (-(Λ s - Λ u)) • Matrix.trace (P' s * B u)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hs.1
        _ ≤ ∫ u in (0 : ℝ)..s, 2 * ‖P' s‖ * (Real.exp (-(Λ s - Λ u)) * ‖P' u‖) := by
              have hIntL : IntervalIntegrable
                  (fun u => Real.exp (-(Λ s - Λ u)) • Matrix.trace (P' s * B u)) volume 0 s :=
                ((L.continuous.comp_continuousOn hContB).congr fun u _ =>
                  (L.map_smul (Real.exp (-(Λ s - Λ u))) (B u)).symm).intervalIntegrable
              refine intervalIntegral.integral_mono_on hs.1 hIntL.norm
                ((continuousOn_const.mul
                  ((Real.continuous_exp.comp_continuousOn
                    ((continuousOn_const.sub (hΛ_cont.mono hsub)).neg)).mul
                    (hreg.2.2.2.mono hsub).norm)).intervalIntegrable) fun u hu => ?_
              rw [norm_smul, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
              have hb := hB_tr_le u hu
              have hexp := le_of_lt (Real.exp_pos (-(Λ s - Λ u)))
              nlinarith
    calc
      ‖Matrix.trace (P' s * ρ s)‖
          = ‖Matrix.trace (P' s * X s) + starRingEnd ℂ (Matrix.trace (P' s * X s))‖ := by
            rw [htr_X]
      _ ≤ ‖Matrix.trace (P' s * X s)‖ + ‖starRingEnd ℂ (Matrix.trace (P' s * X s))‖ :=
            norm_add_le _ _
      _ = 2 * ‖Matrix.trace (P' s * X s)‖ := by rw [Complex.norm_conj]; ring
      _ ≤ 4 * ‖P' s‖ * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * ‖P' u‖ := by linarith
  -- Integrate `Tr(P ρ)' = Tr(P' ρ)` from `0` to `1` and apply AM-GM + Fubini
  have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => Matrix.trace (P t * ρ t)) (Matrix.trace (P' s * ρ s))
        (Set.Icc 0 1) s := by
    intro s hs
    have hd := (traceCLM.hasFDerivAt.comp_hasDerivWithinAt s
      ((hreg.1 s hs).hasDerivWithinAt.mul (hODE.hasDeriv s hs))).congr
      (f₁ := fun t => Matrix.trace (P t * ρ t)) (fun _ _ => rfl) rfl
    convert hd using 1
    change Matrix.trace (P' s * ρ s) = Matrix.trace (P' s * ρ s + P s *
      ((lam s : ℂ) • (phaseRandomisationChannel (Δ s) (H s) (ρ s) - ρ s)))
    rw [Matrix.trace_add, trace_projector_mul_deriv_eq_zero hA hODE hs, add_zero]
  have htr_cont : ContinuousOn (fun s => Matrix.trace (P' s * ρ s)) (Set.Icc 0 1) :=
    traceCLM.continuous.comp_continuousOn (hreg.2.2.2.mul hρ_cont)
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc (le_refl 0) zero_le_one (le_refl 1) hf_deriv
    (by rw [← Set.uIcc_of_le zero_le_one] at htr_cont; exact htr_cont.intervalIntegrable)
  -- Helper exponential-rate integrals
  have hexp_int_u : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * lam u = 1 - Real.exp (-Λ s) := by
    intro s hs
    have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
    have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t => Real.exp (-(Λ s - Λ t)))
          (Real.exp (-(Λ s - Λ u)) * lam u) (Set.Icc 0 1) u := by
      intro u hu
      have hd := (((hasDerivWithinAt_const u (Set.Icc (0 : ℝ) 1) (Λ s)).sub
        (hΛ_deriv u hu)).neg).exp
      convert hd using 1
      dsimp only [Pi.neg_apply, Pi.sub_apply]; ring
    have hint_rhs : IntervalIntegrable (fun u => Real.exp (-(Λ s - Λ u)) * lam u) volume 0 s :=
      ((Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.sub (hΛ_cont.mono hsub)).neg)).mul
        (hlam_cont.mono hsub)).intervalIntegrable
    rw [integral_eq_sub_of_hasDerivWithinAt_Icc (le_refl 0) hs.1 hs.2 hderiv hint_rhs]
    have hΛ0 : Λ 0 = 0 := by simp [Λ]
    simp [hΛ0]
  have hexp_int_s : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∫ s in u..1, Real.exp (-(Λ s - Λ u)) * lam s = 1 - Real.exp (-(Λ 1 - Λ u)) := by
    intro u hu
    have hsub : Set.uIcc u 1 ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hu.2]; exact Set.Icc_subset_Icc_left hu.1
    have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t => -Real.exp (-(Λ t - Λ u)))
          (Real.exp (-(Λ s - Λ u)) * lam s) (Set.Icc 0 1) s := by
      intro s hs
      have hd := ((((hΛ_deriv s hs).sub_const (Λ u)).neg).exp).neg
      convert hd using 1
      dsimp only [Pi.neg_apply, Pi.sub_apply]; ring
    have hint_rhs : IntervalIntegrable (fun s => Real.exp (-(Λ s - Λ u)) * lam s) volume u 1 :=
      ((Real.continuous_exp.comp_continuousOn
        (((hΛ_cont.mono hsub).sub continuousOn_const).neg)).mul
        (hlam_cont.mono hsub)).intervalIntegrable
    rw [integral_eq_sub_of_hasDerivWithinAt_Icc hu.1 hu.2 (le_refl 1) hderiv hint_rhs]
    simp; ring
  -- Apply AM-GM inside the double integral and swap integrals on the second term
  let A : ℝ → ℝ := fun s => ‖P' s‖ ^ 2 / lam s
  have hA_cont : ContinuousOn A (Set.Icc 0 1) :=
    (hreg.2.2.2.norm.pow 2).div hlam_cont fun s hs => ne_of_gt (hlam_pos s hs)
  have hA_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ A s := fun s hs =>
    div_nonneg (sq_nonneg _) (le_of_lt (hlam_pos s hs))
  have hAMGM : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) s,
      4 * ‖P' s‖ * (Real.exp (-(Λ s - Λ u)) * ‖P' u‖) ≤
        2 * Real.exp (-(Λ s - Λ u)) * (A s * lam u + A u * lam s) := by
    intro s hs u hu
    have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, le_trans hu.2 hs.2⟩
    have hls : 0 < lam s := hlam_pos s hs
    have hlu : 0 < lam u := hlam_pos u hu1
    have hsq : 0 ≤ (‖P' s‖ * lam u - ‖P' u‖ * lam s) ^ 2 / (lam s * lam u) := by positivity
    have h1 : 2 * ‖P' s‖ * ‖P' u‖ ≤ A s * lam u + A u * lam s := by
      dsimp only [A]
      have hne1 : lam s ≠ 0 := ne_of_gt hls
      have hne2 : lam u ≠ 0 := ne_of_gt hlu
      have hdiff : A s * lam u + A u * lam s - 2 * ‖P' s‖ * ‖P' u‖ =
          (‖P' s‖ * lam u - ‖P' u‖ * lam s) ^ 2 / (lam s * lam u) := by
        dsimp only [A]; field_simp [hne1, hne2]; ring
      linarith
    have hexp := le_of_lt (Real.exp_pos (-(Λ s - Λ u)))
    nlinarith
  have hterm_le : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      4 * ‖P' s‖ * (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * ‖P' u‖) ≤
        2 * A s + 2 * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * A u * lam s := by
    intro s hs
    have hsub : Set.uIcc 0 s ⊆ Set.Icc 0 1 := by
      rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2
    have hI1 : IntervalIntegrable (fun u => 4 * ‖P' s‖ * (Real.exp (-(Λ s - Λ u)) * ‖P' u‖))
        volume 0 s :=
      (continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.sub (hΛ_cont.mono hsub)).neg)).mul
        (hreg.2.2.2.mono hsub).norm)).intervalIntegrable
    have hI2a : IntervalIntegrable (fun u => 2 * A s * (Real.exp (-(Λ s - Λ u)) * lam u))
        volume 0 s :=
      (continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.sub (hΛ_cont.mono hsub)).neg)).mul
        (hlam_cont.mono hsub))).intervalIntegrable
    have hI2b : IntervalIntegrable (fun u => 2 * (Real.exp (-(Λ s - Λ u)) * A u * lam s))
        volume 0 s :=
      (continuousOn_const.mul (((Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.sub (hΛ_cont.mono hsub)).neg)).mul (hA_cont.mono hsub)).mul
        continuousOn_const)).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul]
    calc
      ∫ u in (0 : ℝ)..s, 4 * ‖P' s‖ * (Real.exp (-(Λ s - Λ u)) * ‖P' u‖)
          ≤ ∫ u in (0 : ℝ)..s,
              (2 * A s * (Real.exp (-(Λ s - Λ u)) * lam u) +
                2 * (Real.exp (-(Λ s - Λ u)) * A u * lam s)) := by
            refine intervalIntegral.integral_mono_on hs.1 hI1 (hI2a.add hI2b) fun u hu => ?_
            linarith [hAMGM s hs u hu]
      _ = 2 * A s * (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * lam u) +
            2 * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * A u * lam s := by
            rw [intervalIntegral.integral_add hI2a hI2b, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul]
      _ = 2 * A s * (1 - Real.exp (-Λ s)) +
            2 * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * A u * lam s := by
            rw [hexp_int_u s hs]
      _ ≤ 2 * A s + 2 * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * A u * lam s := by
            have hAs := hA_nonneg s hs
            have hexp := le_of_lt (Real.exp_pos (-Λ s))
            nlinarith
  -- Fubini swap on the second term:
  -- `∫ s in 0..1, ∫ u in 0..s, e^{-(Λ s - Λ u)} A(u) lam(s) du ds ≤ ∫ u in 0..1, A(u) du`
  have hfubini : ∫ s in (0 : ℝ)..1,
      (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * A u * lam s) ≤
      ∫ u in (0 : ℝ)..1, A u := by
    let F : ℝ × ℝ → ℝ :=
      {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => Real.exp (-(Λ p.1 - Λ p.2)) * A p.2 * lam p.1)
    have hF_int : IntegrableOn F (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) (volume.prod volume) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
        measurableSet_le measurable_snd measurable_fst
      have hcont_body : ContinuousOn (fun p : ℝ × ℝ =>
          Real.exp (-(Λ p.1 - Λ p.2)) * A p.2 * lam p.1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ => Λ p.1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
          hΛ_cont.comp continuousOn_fst fun p hp => hp.1
        have h2 : ContinuousOn (fun p : ℝ × ℝ => Λ p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
          hΛ_cont.comp continuousOn_snd fun p hp => hp.2
        have h3 : ContinuousOn (fun p : ℝ × ℝ => A p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
          hA_cont.comp continuousOn_snd fun p hp => hp.2
        have h4 : ContinuousOn (fun p : ℝ × ℝ => lam p.1) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
          hlam_cont.comp continuousOn_fst fun p hp => hp.1
        exact ((Real.continuous_exp.comp_continuousOn ((h1.sub h2).neg)).mul h3).mul h4
      have hint_body : IntegrableOn (fun p : ℝ × ℝ =>
          Real.exp (-(Λ p.1 - Λ p.2)) * A p.2 * lam p.1) (Set.Ioc 0 1 ×ˢ Set.Ioc 0 1)
          (volume.prod volume) :=
        (hcont_body.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      exact hint_body.indicator hset
    have hLHS_eq : ∫ s in (0 : ℝ)..1, (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * A u * lam s) =
        ∫ s in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1, F (s, u) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      rw [intervalIntegral.integral_of_le (le_of_lt hs.1)]
      have h1 : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
          F (s, u) = (Set.Iic s).indicator (fun u => Real.exp (-(Λ s - Λ u)) * A u * lam s) u := by
        intro u _; dsimp only [F, Set.indicator]
        by_cases hle : u ≤ s <;> simp [Set.mem_Iic, hle]
      rw [setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_indicator measurableSet_Iic]
      have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Iic s = Set.Ioc (0 : ℝ) s := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        constructor
        · intro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
        · intro ⟨h1, h2⟩; exact ⟨⟨h1, le_trans h2 hs.2⟩, h2⟩
      rw [hinter]
    have hRHS_eq : ∫ u in Set.Ioc (0 : ℝ) 1, ∫ s in Set.Ioc (0 : ℝ) 1, F (s, u) =
        ∫ u in (0 : ℝ)..1, A u * (1 - Real.exp (-(Λ 1 - Λ u))) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
      have h1 : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          F (s, u) = (Set.Ici u).indicator (fun s => Real.exp (-(Λ s - Λ u)) * A u * lam s) s := by
        intro s _; dsimp only [F, Set.indicator]
        by_cases hle : u ≤ s <;> simp [Set.mem_Ici, hle]
      rw [setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_indicator measurableSet_Ici]
      have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ici u = Set.Icc u 1 := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        constructor
        · intro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · intro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le hu.1 h1, h2⟩, h1⟩
      rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hu.2]
      have hpull : (fun s => Real.exp (-(Λ s - Λ u)) * A u * lam s) =
          fun s => A u * (Real.exp (-(Λ s - Λ u)) * lam s) := funext fun s => by ring
      rw [hpull, intervalIntegral.integral_const_mul, hexp_int_s u hu1]
    have hswap : ∫ s in Set.Ioc (0 : ℝ) 1, ∫ u in Set.Ioc (0 : ℝ) 1, F (s, u) =
        ∫ u in Set.Ioc (0 : ℝ) 1, ∫ s in Set.Ioc (0 : ℝ) 1, F (s, u) := by
      have h := MeasureTheory.integral_integral_swap (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
        (ν := volume.restrict (Set.Ioc (0 : ℝ) 1)) (f := fun s u => F (s, u))
      rw [Measure.prod_restrict] at h
      exact h hF_int
    rw [hLHS_eq, hswap, hRHS_eq]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hA_cont.mul (continuousOn_const.sub
        (Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.sub hΛ_cont).neg)))).mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      ((hA_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable) fun u hu => ?_
    have hAu := hA_nonneg u hu
    have hexp := le_of_lt (Real.exp_pos (-(Λ 1 - Λ u)))
    nlinarith
  -- Assemble the final inequality
  have h1_le : 1 - (Matrix.trace (P 1 * ρ 1)).re ≤
    ∫ s in (0 : ℝ)..1, ‖Matrix.trace (P' s * ρ s)‖ := by
    calc
      1 - (Matrix.trace (P 1 * ρ 1)).re
          = (Matrix.trace (P 0 * ρ 0) - Matrix.trace (P 1 * ρ 1)).re := by
            rw [Complex.sub_re, hODE.init_in_eigenspace]
      _ ≤ ‖Matrix.trace (P 0 * ρ 0) - Matrix.trace (P 1 * ρ 1)‖ := Complex.re_le_norm _
      _ = ‖-(∫ s in (0 : ℝ)..1, Matrix.trace (P' s * ρ s))‖ := by
            rw [hftc, neg_sub]
      _ = ‖∫ s in (0 : ℝ)..1, Matrix.trace (P' s * ρ s)‖ := norm_neg _
      _ ≤ ∫ s in (0 : ℝ)..1, ‖Matrix.trace (P' s * ρ s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hterm_cont : ContinuousOn (fun s =>
      2 * A s + 2 * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * A u * lam s) (Set.Icc 0 1) := by
    have hfactor : ∀ s : ℝ, (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * A u * lam s) =
        (Real.exp (-Λ s) * lam s) * ∫ u in (0 : ℝ)..s, Real.exp (Λ u) * A u := fun s => by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [show -(Λ s - Λ u) = -Λ s + Λ u by ring, Real.exp_add]; ring
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      ((((Real.continuous_exp.comp_continuousOn hΛ_cont).mul hA_cont).mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable (μ := volume))
      (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
    rw [Set.uIcc_of_le zero_le_one] at hprim
    have h2 : ContinuousOn (fun s =>
        (Real.exp (-Λ s) * lam s) * ∫ u in (0 : ℝ)..s, Real.exp (Λ u) * A u) (Set.Icc 0 1) :=
      ((Real.continuous_exp.comp_continuousOn hΛ_cont.neg).mul hlam_cont).mul hprim
    exact (continuousOn_const.mul hA_cont).add
      (continuousOn_const.mul (h2.congr fun s _ => hfactor s))
  have hI_A : IntervalIntegrable A volume 0 1 :=
    (hA_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hI_sec : IntervalIntegrable (fun s =>
      ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * A u * lam s) volume 0 1 := by
    have h1 := ((hterm_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable).sub
      (hI_A.const_mul 2)
    have h2 := h1.const_mul (1 / 2 : ℝ)
    exact h2.congr fun s _ => by ring
  calc
    1 - (Matrix.trace (P 1 * ρ 1)).re
        ≤ ∫ s in (0 : ℝ)..1, ‖Matrix.trace (P' s * ρ s)‖ := h1_le
    _ ≤ ∫ s in (0 : ℝ)..1,
          (2 * A s + 2 * ∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * A u * lam s) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (by rw [← Set.uIcc_of_le zero_le_one] at htr_cont
                exact htr_cont.intervalIntegrable.norm)
            (by rw [← Set.uIcc_of_le zero_le_one] at hterm_cont
                exact hterm_cont.intervalIntegrable)
            fun s hs => (htr_P'ρ_bound s hs).trans (hterm_le s hs)
    _ = 2 * (∫ s in (0 : ℝ)..1, A s) +
          2 * ∫ s in (0 : ℝ)..1, (∫ u in (0 : ℝ)..s, Real.exp (-(Λ s - Λ u)) * A u * lam s) := by
          rw [intervalIntegral.integral_add (hI_A.const_mul 2) (hI_sec.const_mul 2),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ 2 * (∫ s in (0 : ℝ)..1, A s) + 2 * (∫ s in (0 : ℝ)..1, A s) := by linarith [hfubini]
    _ = 4 * ∫ s in (0 : ℝ)..1, ‖P' s‖ ^ 2 / lam s := by ring

/-- Constant-Hamiltonian edge case: if `H'(s) = 0` on `[0, 1]`, then the infidelity is `0`. -/
public theorem infidelity_eq_zero_of_pathDeriv_H_eq_zero
    {H : ℝ → Matrix ι ι ℂ} {ω₀ Δ : ℝ → ℝ} {Δ_m : ℝ}
    (hA : SpectralAssumptions H ω₀ Δ Δ_m)
    {lam : ℝ → ℝ} {ρ : ℝ → Matrix ι ι ℂ}
    (hODE : SatisfiesPhaseRandomisationODE H ω₀ Δ Δ_m hA lam ρ)
    (hH'0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, pathDeriv H s = 0) :
    1 - (Matrix.trace (hA.projector 1 * ρ 1)).re = 0 := by
  have hP'0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, pathDeriv hA.projector s = 0 := by
    intro s hs
    have hle := hA.projector_deriv_norm_le_sharp hs
    rw [hH'0 s hs, norm_zero, zero_div] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hf_d : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => Matrix.trace (hA.projector t * ρ t)) 0 (Set.Icc 0 1) s := by
    intro s hs
    have hd := (traceCLM.hasFDerivAt.comp_hasDerivWithinAt s
      ((hA.projector_regularity.1 s hs).hasDerivWithinAt.mul (hODE.hasDeriv s hs))).congr
      (f₁ := fun t => Matrix.trace (hA.projector t * ρ t)) (fun _ _ => rfl) rfl
    convert hd using 1
    change (0 : ℂ) = Matrix.trace (pathDeriv hA.projector s * ρ s + hA.projector s *
      ((lam s : ℂ) • (phaseRandomisationChannel (Δ s) (H s) (ρ s) - ρ s)))
    rw [Matrix.trace_add, hP'0 s hs, Matrix.zero_mul, Matrix.trace_zero, zero_add,
      trace_projector_mul_deriv_eq_zero hA hODE hs]
  have heq := eq_const_of_hasDerivWithinAt_zero hf_d ⟨zero_le_one, le_refl 1⟩
  rw [heq, hODE.init_in_eigenspace, sub_self]

end ErrorBounds

end Papers.arxiv_2406_03972
