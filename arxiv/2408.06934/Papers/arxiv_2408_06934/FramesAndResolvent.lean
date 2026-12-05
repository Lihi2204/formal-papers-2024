module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Carlos Cabrelli, Ursula
   Molter, "Periodic Source Detection in Discrete Dynamical Systems via space-time sampling",
   arXiv:2408.06934, https://arxiv.org/abs/2408.06934, DOI:
   https://doi.org/10.1016/j.exmath.2025.125730. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Frames, Dual Frames, and Resolvent Operators

This module formalizes the Hilbert space frame theory and resolvent operators used in
Aldroubi, Cabrelli, and Molter (*Periodic Source Detection in Discrete Dynamical Systems via
space-time sampling*, Section 1.1 and Section 3.4):

* `SeqL2`: the sequence Hilbert space `ℓ²(J, ℂ)` modeled via Mathlib's `lp`.
* `IsBesselSequence`, `IsFrame`, `IsDualFrame`: Bessel sequences, Hilbert space frames, and
  canonical/general dual frame pairs in a complex Hilbert space `H`.
* `analysisCLM` and `synthesisCLM`: boundedness and unconditional convergence of the analysis
  and synthesis operators associated with a Bessel sequence, together with the existence of a
  canonical dual frame (`IsFrame.exists_dualFrame`) via invertibility of the frame operator.
* `resolventOp`: the periodic-frequency resolvent operators `T_s = (e^{2π i s / N} I - A)⁻¹`
  for `‖A‖ < 1` (`\eqref{Ts}`).
* `isFrame_proj_adjoint_iff_isFrame_proj_image`: equivalence between `{P_V (T* g_j)}_{j ∈ J}`
  being a frame for `V` and `{P_{T V} g_j}_{j ∈ J}` being a frame for `T V`
  (`Lemma \ref{equiv2-3}`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2408_06934

open scoped InnerProductSpace ENNReal Topology

/-! ### Sequence Spaces, Bessel Sequences, Frames, and Dual Frames -/

/-- The sequence Hilbert space `ℓ²(J, ℂ)` of square-summable complex-valued families indexed by
`J`. -/
noncomputable abbrev SeqL2 (J : Type*) := lp (fun _ : J ↦ ℂ) 2

/-- A family `g : J → H` in a complex inner product space `H` is a *Bessel sequence* if there
exists `B > 0` such that `∑' j, ‖⟪g j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2` for all `x : H`. -/
def IsBesselSequence {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : J → H) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ x : H,
    Summable (fun j ↦ ‖⟪g j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪g j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2

/-- A family `g : J → H` in a complex inner product space `H` is a *frame* for `H` if there exist
frame bounds `0 < A ≤ B` such that `A * ‖x‖ ^ 2 ≤ ∑' j, ‖⟪g j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2` for all
`x : H`. -/
def IsFrame {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : J → H) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ x : H,
    Summable (fun j ↦ ‖⟪g j, x⟫_ℂ‖ ^ 2) ∧
      A * ‖x‖ ^ 2 ≤ ∑' j, ‖⟪g j, x⟫_ℂ‖ ^ 2 ∧
      ∑' j, ‖⟪g j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2

/-- Two frames `g, f : J → H` in a complex inner product space `H` form a *dual frame pair* if
`x = ∑' j, ⟪g j, x⟫_ℂ • f j` unconditionally in `H` for every `x : H`. -/
def IsDualFrame {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g f : J → H) : Prop :=
  IsFrame g ∧ IsFrame f ∧ ∀ x : H, HasSum (fun j ↦ ⟪g j, x⟫_ℂ • f j) x

/-- Every frame is a Bessel sequence with the same upper frame bound. -/
theorem IsFrame.isBesselSequence {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {g : J → H} (hg : IsFrame g) : IsBesselSequence g := by
  obtain ⟨A, B, hA, hAB, hB⟩ := hg
  exact ⟨B, lt_of_lt_of_le hA hAB, fun x ↦ ⟨(hB x).1, (hB x).2.2⟩⟩

/-! ### Analysis and Synthesis Operators -/

/-- The bounded linear *analysis operator* `x ↦ (⟪g j, x⟫_ℂ)_{j ∈ J}` from `H` into `ℓ²(J, ℂ)`
associated with a Bessel sequence `g : J → H`. -/
noncomputable def analysisCLM {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {g : J → H} (hg : IsBesselSequence g) : H →L[ℂ] SeqL2 J :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun j ↦ ⟪g j, x⟫_ℂ, memℓp_gen (by simpa using (hg.choose_spec.2 x).1)⟩
      map_add' := fun x y ↦ by
        ext j
        simp only [lp.coeFn_add, Pi.add_apply, inner_add_right]
      map_smul' := fun c x ↦ by
        ext j
        simp only [lp.coeFn_smul, Pi.smul_apply, inner_smul_right, RingHom.id_apply,
          smul_eq_mul] }
    (Real.sqrt hg.choose)
    (fun x ↦ by
      have hB0 : 0 ≤ hg.choose := le_of_lt hg.choose_spec.1
      set v : SeqL2 J := ⟨fun j ↦ ⟪g j, x⟫_ℂ, memℓp_gen (by simpa using (hg.choose_spec.2 x).1)⟩
      have hsq : ‖v‖ ^ 2 = ∑' j, ‖⟪g j, x⟫_ℂ‖ ^ 2 := by
        have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
        simpa [v] using lp.norm_rpow_eq_tsum hp v
      have hle : ‖v‖ ^ 2 ≤ (Real.sqrt hg.choose * ‖x‖) ^ 2 := by
        rw [hsq, mul_pow, Real.sq_sqrt hB0]
        exact (hg.choose_spec.2 x).2
      exact (sq_le_sq₀ (norm_nonneg v) (by positivity)).mp hle)

@[simp]
theorem analysisCLM_apply {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {g : J → H} (hg : IsBesselSequence g) (x : H) (j : J) :
    analysisCLM hg x j = ⟪g j, x⟫_ℂ :=
  rfl

private theorem norm_finset_sum_smul_le {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {g : J → H} {B : ℝ} (hB : 0 < B)
    (hgB : ∀ x : H, Summable (fun j ↦ ‖⟪g j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪g j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (c : J → ℂ) (s : Finset J) :
    ‖∑ j ∈ s, c j • g j‖ ≤ Real.sqrt B * Real.sqrt (∑ j ∈ s, ‖c j‖ ^ 2) := by
  set y : H := ∑ j ∈ s, c j • g j
  have hS_nonneg : 0 ≤ ∑ j ∈ s, ‖c j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0]
    exact mul_nonneg (Real.sqrt_nonneg B) (Real.sqrt_nonneg _)
  · have hinner : ⟪y, y⟫_ℂ = ∑ j ∈ s, starRingEnd ℂ (c j) * ⟪g j, y⟫_ℂ := by
      simp only [y, sum_inner, inner_smul_left]
    have hre : ‖y‖ ^ 2 ≤ ∑ j ∈ s, ‖c j‖ * ‖⟪g j, y⟫_ℂ‖ := by
      have h1 : ‖y‖ ^ 2 = Complex.re ⟪y, y⟫_ℂ := by
        simpa [y] using (inner_self_eq_norm_sq (𝕜 := ℂ) y).symm
      rw [h1, hinner]
      calc
        Complex.re (∑ j ∈ s, starRingEnd ℂ (c j) * ⟪g j, y⟫_ℂ)
            ≤ ‖∑ j ∈ s, starRingEnd ℂ (c j) * ⟪g j, y⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ∑ j ∈ s, ‖starRingEnd ℂ (c j) * ⟪g j, y⟫_ℂ‖ := norm_sum_le _ _
        _ = ∑ j ∈ s, ‖c j‖ * ‖⟪g j, y⟫_ℂ‖ := by simp
    have hcs : (∑ j ∈ s, ‖c j‖ * ‖⟪g j, y⟫_ℂ‖) ^ 2 ≤
        (∑ j ∈ s, ‖c j‖ ^ 2) * (∑ j ∈ s, ‖⟪g j, y⟫_ℂ‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun j ↦ ‖c j‖) (fun j ↦ ‖⟪g j, y⟫_ℂ‖)
    have htail : ∑ j ∈ s, ‖⟪g j, y⟫_ℂ‖ ^ 2 ≤ B * ‖y‖ ^ 2 :=
      ((hgB y).1.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)).trans (hgB y).2
    have hpow4 : (‖y‖ ^ 2) ^ 2 ≤ (B * ∑ j ∈ s, ‖c j‖ ^ 2) * ‖y‖ ^ 2 := by
      calc
        (‖y‖ ^ 2) ^ 2 ≤ (∑ j ∈ s, ‖c j‖ * ‖⟪g j, y⟫_ℂ‖) ^ 2 :=
          (sq_le_sq₀ (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr hre
        _ ≤ (∑ j ∈ s, ‖c j‖ ^ 2) * (∑ j ∈ s, ‖⟪g j, y⟫_ℂ‖ ^ 2) := hcs
        _ ≤ (∑ j ∈ s, ‖c j‖ ^ 2) * (B * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htail hS_nonneg
        _ = (B * ∑ j ∈ s, ‖c j‖ ^ 2) * ‖y‖ ^ 2 := by ring
    have hy2_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero hy0
    have hsq_le : ‖y‖ ^ 2 ≤ (Real.sqrt B * Real.sqrt (∑ j ∈ s, ‖c j‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hB), Real.sq_sqrt hS_nonneg]
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg y) (by positivity)).mp hsq_le

private theorem summable_synthesis_of_bound {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {g : J → H} {B : ℝ} (hB : 0 < B)
    (hgB : ∀ x : H, Summable (fun j ↦ ‖⟪g j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪g j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (c : SeqL2 J) : Summable (fun j ↦ c j • g j) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hc_sum : Summable (fun j ↦ ‖c j‖ ^ 2) := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    simpa using (lp.memℓp c).summable hp
  have hsqrtB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  set δ : ℝ := (ε / Real.sqrt B) ^ 2
  have hδ : 0 < δ := sq_pos_of_pos (div_pos hε hsqrtB)
  obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.mp hc_sum δ hδ
  refine ⟨s₀, fun t ht ↦ ?_⟩
  have hsum_lt : ∑ j ∈ t, ‖c j‖ ^ 2 < δ := by
    have := hs₀ t ht
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at this
  calc
    ‖∑ j ∈ t, c j • g j‖ ≤ Real.sqrt B * Real.sqrt (∑ j ∈ t, ‖c j‖ ^ 2) :=
      norm_finset_sum_smul_le hB hgB c t
    _ < Real.sqrt B * Real.sqrt δ :=
      mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt)
        hsqrtB
    _ = ε := by
      rw [Real.sqrt_sq (by positivity)]
      field_simp

/-- Upper norm bound for the unconditional series `∑' j, c j • g j` given a Bessel bound `B > 0`. -/
theorem norm_tsum_synthesis_le {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {g : J → H} {B : ℝ} (hB : 0 < B)
    (hgB : ∀ x : H, Summable (fun j ↦ ‖⟪g j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪g j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (c : SeqL2 J) : ‖∑' j, c j • g j‖ ≤ Real.sqrt B * ‖c‖ := by
  have hsum : Summable (fun j ↦ c j • g j) := summable_synthesis_of_bound hB hgB c
  have hc_norm : ∑' j, ‖c j‖ ^ 2 = ‖c‖ ^ 2 := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    simpa using (lp.norm_rpow_eq_tsum hp c).symm
  have hc_sum : Summable (fun j ↦ ‖c j‖ ^ 2) := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    simpa using (lp.memℓp c).summable hp
  refine le_of_tendsto (hsum.hasSum.norm) (Filter.Eventually.of_forall fun s ↦ ?_)
  calc
    ‖∑ j ∈ s, c j • g j‖ ≤ Real.sqrt B * Real.sqrt (∑ j ∈ s, ‖c j‖ ^ 2) :=
      norm_finset_sum_smul_le hB hgB c s
    _ ≤ Real.sqrt B * Real.sqrt (∑' j, ‖c j‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hc_sum.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)))
        (Real.sqrt_nonneg B)
    _ = Real.sqrt B * ‖c‖ := by
      rw [hc_norm, Real.sqrt_sq (norm_nonneg c)]

/-- The bounded linear *synthesis operator* `c ↦ ∑' j, c j • g j` from `ℓ²(J, ℂ)` into `H`
associated with a Bessel sequence `g : J → H`. -/
noncomputable def synthesisCLM {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {g : J → H} (hg : IsBesselSequence g) : SeqL2 J →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ∑' j, c j • g j
      map_add' := fun c₁ c₂ ↦ by
        have h1 := summable_synthesis_of_bound hg.choose_spec.1 hg.choose_spec.2 c₁
        have h2 := summable_synthesis_of_bound hg.choose_spec.1 hg.choose_spec.2 c₂
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact h1.tsum_add h2
      map_smul' := fun a c ↦ by
        have h1 := summable_synthesis_of_bound hg.choose_spec.1 hg.choose_spec.2 c
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply]
        exact h1.tsum_const_smul a }
    (Real.sqrt hg.choose)
    (fun c ↦ norm_tsum_synthesis_le hg.choose_spec.1 hg.choose_spec.2 c)

@[simp]
theorem synthesisCLM_apply {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {g : J → H} (hg : IsBesselSequence g) (c : SeqL2 J) :
    synthesisCLM hg c = ∑' j, c j • g j :=
  rfl

/-- Unconditional summability of `∑' j, c j • g j` for any `c ∈ ℓ²(J, ℂ)` and Bessel sequence
`g`. -/
theorem summable_synthesis {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {g : J → H} (hg : IsBesselSequence g) (c : SeqL2 J) :
    Summable (fun j ↦ c j • g j) :=
  summable_synthesis_of_bound hg.choose_spec.1 hg.choose_spec.2 c

/-- Norm bound `‖synthesisCLM hg c‖ ≤ √B * ‖c‖` given any Bessel bound `B > 0` for `g`. -/
theorem norm_synthesisCLM_apply_le_of_bound {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {g : J → H} (hg : IsBesselSequence g)
    {B : ℝ} (hB : 0 < B)
    (hgB : ∀ x : H, Summable (fun j ↦ ‖⟪g j, x⟫_ℂ‖ ^ 2) ∧ ∑' j, ‖⟪g j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (c : SeqL2 J) : ‖synthesisCLM hg c‖ ≤ Real.sqrt B * ‖c‖ := by
  rw [synthesisCLM_apply]
  exact norm_tsum_synthesis_le hB hgB c

/-- Existence of a positive Bessel constant `B > 0` bounding `‖synthesisCLM hg c‖ ≤ √B * ‖c‖`. -/
theorem norm_synthesisCLM_apply_le {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {g : J → H} (hg : IsBesselSequence g) :
    ∃ B : ℝ, 0 < B ∧ ∀ c : SeqL2 J, ‖synthesisCLM hg c‖ ≤ Real.sqrt B * ‖c‖ :=
  ⟨hg.choose, hg.choose_spec.1, fun c ↦
    norm_synthesisCLM_apply_le_of_bound hg hg.choose_spec.1 hg.choose_spec.2 c⟩

/-! ### Frame Operator and Canonical Dual Frame -/

/-- Every frame `g : J → H` in a complex Hilbert space admits a dual frame `f : J → H` (namely the
canonical dual frame `f j = S⁻¹ (g j)` obtained by inverting the frame operator `S`). -/
theorem IsFrame.exists_dualFrame {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {g : J → H} (hg : IsFrame g) :
    ∃ f : J → H, IsDualFrame g f := by
  obtain ⟨A, B, hA, hAB, hBounds⟩ := hg
  have hB : 0 < B := lt_of_lt_of_le hA hAB
  have hgBessel : IsBesselSequence g := ⟨B, hB, fun x ↦ ⟨(hBounds x).1, (hBounds x).2.2⟩⟩
  set S : H →L[ℂ] H := (synthesisCLM hgBessel).comp (analysisCLM hgBessel)
  have hS_hasSum : ∀ x : H, HasSum (fun j ↦ ⟪g j, x⟫_ℂ • g j) (S x) := fun x ↦
    (summable_synthesis hgBessel (analysisCLM hgBessel x)).hasSum
  have hinner_S : ∀ x y : H, ⟪x, S y⟫_ℂ = ∑' j, ⟪x, g j⟫_ℂ * ⟪g j, y⟫_ℂ := by
    intro x y
    have h1 := (innerSL ℂ x).hasSum (hS_hasSum y)
    simpa [innerSL_apply_apply, inner_smul_right, mul_comm] using h1.tsum_eq.symm
  have hS_symm : ∀ x y : H, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ := by
    intro x y
    calc
      ⟪S x, y⟫_ℂ = starRingEnd ℂ ⟪y, S x⟫_ℂ := (inner_conj_symm (S x) y).symm
      _ = starRingEnd ℂ (∑' j, ⟪y, g j⟫_ℂ * ⟪g j, x⟫_ℂ) := by rw [hinner_S y x]
      _ = ∑' j, starRingEnd ℂ (⟪y, g j⟫_ℂ * ⟪g j, x⟫_ℂ) := Complex.conjCLE.map_tsum
      _ = ∑' j, ⟪x, g j⟫_ℂ * ⟪g j, y⟫_ℂ := by
        congr 1; ext j
        simp [map_mul, mul_comm]
      _ = ⟪x, S y⟫_ℂ := (hinner_S x y).symm
  have hS_coercive : ∀ x : H, A * ‖x‖ ^ 2 ≤ Complex.re ⟪x, S x⟫_ℂ := by
    intro x
    have hdiag : ⟪x, S x⟫_ℂ = ∑' j, ((‖⟪g j, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hinner_S x x]
      congr 1; ext j
      rw [← inner_conj_symm (g j) x]
      simpa [Complex.normSq_eq_norm_sq, sq] using Complex.conj_mul' ⟪g j, x⟫_ℂ
    have hre_tsum : Complex.re ⟪x, S x⟫_ℂ = ∑' j, ‖⟪g j, x⟫_ℂ‖ ^ 2 := by
      rw [hdiag]
      have h1 := Complex.reCLM.map_tsum (Complex.ofRealCLM.summable (hBounds x).1)
      simpa [← Complex.ofReal_pow] using h1
    rw [hre_tsum]
    exact (hBounds x).2.1
  have hS_lower : ∀ x : H, A * ‖x‖ ≤ ‖S x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have h1 : A * ‖x‖ ^ 2 ≤ ‖x‖ * ‖S x‖ :=
        (hS_coercive x).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
      nlinarith
  have hS_ker : LinearMap.ker (S : H →ₗ[ℂ] H) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h1 : A * ‖x‖ ≤ 0 := by
      have hx' : S x = 0 := hx
      have h0 := hS_lower x
      rw [hx', norm_zero] at h0
      exact h0
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h1 hA)
  have hS_range_closed : IsClosed ((LinearMap.range (S : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hy
    choose v hv using hu
    have hv_app : ∀ n : ℕ, S (v n) = u n := hv
    have hvcauchy : CauchySeq v := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (A * ε) (mul_pos hA hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdiff : A * dist (v m) (v n) ≤ dist (S (v m)) (S (v n)) := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        exact hS_lower (v m - v n)
      have hlt : dist (S (v m)) (S (v n)) < A * ε := by
        rw [hv_app m, hv_app n]
        exact hN m hm n hn
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hdiff hlt) (le_of_lt hA)
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hvcauchy
    have hv' : (fun n ↦ S (v n)) = u := funext hv
    have hux : Filter.Tendsto u Filter.atTop (𝓝 (S x)) := by
      rw [← hv']
      exact (S.continuous.tendsto x).comp hx
    rw [tendsto_nhds_unique hy hux]
    exact ⟨x, rfl⟩
  have hS_range : LinearMap.range (S : H →ₗ[ℂ] H) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    have : IsClosed ((LinearMap.range (S : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
      hS_range_closed
    obtain ⟨u, hu, hv⟩ :=
      Submodule.HasOrthogonalProjection.exists_orthogonal
        (K := LinearMap.range (S : H →ₗ[ℂ] H)) y
    have hv0 : y - u = 0 := by
      have horth : ⟪y - u, S (y - u)⟫_ℂ = 0 := by
        rw [inner_eq_zero_symm]
        exact hv (S (y - u)) ⟨y - u, rfl⟩
      have h1 : A * ‖y - u‖ ^ 2 ≤ 0 := by
        have h0 := hS_coercive (y - u)
        rw [horth, Complex.zero_re] at h0
        exact h0
      have h2 : ‖y - u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hA
      exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg (y - u)])
    have hyu : y = u := sub_eq_zero.mp hv0
    rwa [hyu]
  let SEquiv : H ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective S hS_ker hS_range
  have hSSymm : ∀ v : H, S (SEquiv.symm v) = v := SEquiv.apply_symm_apply
  have hSymmS : ∀ x : H, SEquiv.symm (S x) = x := SEquiv.symm_apply_apply
  have hSEquiv_symm_symm : ∀ u v : H, ⟪SEquiv.symm u, v⟫_ℂ = ⟪u, SEquiv.symm v⟫_ℂ := by
    intro u v
    calc
      ⟪SEquiv.symm u, v⟫_ℂ = ⟪SEquiv.symm u, S (SEquiv.symm v)⟫_ℂ := by rw [hSSymm]
      _ = ⟪S (SEquiv.symm u), SEquiv.symm v⟫_ℂ := (hS_symm _ _).symm
      _ = ⟪u, SEquiv.symm v⟫_ℂ := by rw [hSSymm]
  refine ⟨fun j ↦ SEquiv.symm (g j), ⟨A, B, hA, hAB, hBounds⟩, ?_, ?_⟩
  · refine ⟨1 / B, B / A ^ 2, one_div_pos.mpr hB, ?_, fun x ↦ ?_⟩
    · rw [div_le_div_iff₀ hB (sq_pos_of_pos hA)]
      nlinarith
    · have hinner_eq : ∀ j : J, ⟪SEquiv.symm (g j), x⟫_ℂ = ⟪g j, SEquiv.symm x⟫_ℂ := fun j ↦
        hSEquiv_symm_symm (g j) x
      have hf_sum : Summable (fun j ↦ ‖⟪SEquiv.symm (g j), x⟫_ℂ‖ ^ 2) := by
        simpa only [hinner_eq] using (hBounds (SEquiv.symm x)).1
      have hsymm_norm : ‖SEquiv.symm x‖ ≤ A⁻¹ * ‖x‖ := by
        have h1 : A * ‖SEquiv.symm x‖ ≤ ‖x‖ := by
          simpa [hSSymm] using hS_lower (SEquiv.symm x)
        calc
          ‖SEquiv.symm x‖ = A⁻¹ * (A * ‖SEquiv.symm x‖) := by rw [inv_mul_cancel_left₀ hA.ne']
          _ ≤ A⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hA))
      have hf_upper : ∑' j, ‖⟪SEquiv.symm (g j), x⟫_ℂ‖ ^ 2 ≤ (B / A ^ 2) * ‖x‖ ^ 2 := by
        simp only [hinner_eq]
        calc
          ∑' j, ‖⟪g j, SEquiv.symm x⟫_ℂ‖ ^ 2 ≤ B * ‖SEquiv.symm x‖ ^ 2 :=
            (hBounds (SEquiv.symm x)).2.2
          _ ≤ B * (A⁻¹ * ‖x‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsymm_norm) (le_of_lt hB)
          _ = (B / A ^ 2) * ‖x‖ ^ 2 := by ring
      have hrec : HasSum (fun j ↦ ⟪g j, x⟫_ℂ • SEquiv.symm (g j)) x := by
        simpa [hSymmS] using (SEquiv.symm : H →L[ℂ] H).hasSum (hS_hasSum x)
      have hf_lower : (1 / B) * ‖x‖ ^ 2 ≤ ∑' j, ‖⟪SEquiv.symm (g j), x⟫_ℂ‖ ^ 2 := by
        by_cases hx : x = 0
        · simp [hx]
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have hpair : HasSum (fun j ↦ ⟪g j, x⟫_ℂ * ⟪x, SEquiv.symm (g j)⟫_ℂ) ⟪x, x⟫_ℂ := by
            simpa [innerSL_apply_apply, inner_smul_right, mul_comm] using
              (innerSL ℂ x).hasSum hrec
          have hnorm_sum : Summable (fun j ↦ ‖⟪g j, x⟫_ℂ‖ * ‖⟪SEquiv.symm (g j), x⟫_ℂ‖) := by
            simpa [norm_inner_symm] using hpair.summable.norm
          have hx_le : ‖x‖ ^ 2 ≤ ∑' j, ‖⟪g j, x⟫_ℂ‖ * ‖⟪SEquiv.symm (g j), x⟫_ℂ‖ := by
            have h1 : ‖x‖ ^ 2 = Complex.re ⟪x, x⟫_ℂ := by
              simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
            rw [h1, ← hpair.tsum_eq]
            calc
              Complex.re (∑' j, ⟪g j, x⟫_ℂ * ⟪x, SEquiv.symm (g j)⟫_ℂ)
                  ≤ ‖∑' j, ⟪g j, x⟫_ℂ * ⟪x, SEquiv.symm (g j)⟫_ℂ‖ := Complex.re_le_norm _
              _ ≤ ∑' j, ‖⟪g j, x⟫_ℂ * ⟪x, SEquiv.symm (g j)⟫_ℂ‖ :=
                norm_tsum_le_tsum_norm hpair.summable.norm
              _ = ∑' j, ‖⟪g j, x⟫_ℂ‖ * ‖⟪SEquiv.symm (g j), x⟫_ℂ‖ := by simp [norm_inner_symm]
          have hcs_fin : ∀ s : Finset J,
              (∑ j ∈ s, ‖⟪g j, x⟫_ℂ‖ * ‖⟪SEquiv.symm (g j), x⟫_ℂ‖) ^ 2 ≤
                (B * ‖x‖ ^ 2) * ∑' j, ‖⟪SEquiv.symm (g j), x⟫_ℂ‖ ^ 2 := by
            intro s
            have h1 := Finset.sum_mul_sq_le_sq_mul_sq s
              (fun j ↦ ‖⟪g j, x⟫_ℂ‖) (fun j ↦ ‖⟪SEquiv.symm (g j), x⟫_ℂ‖)
            have h2 : ∑ j ∈ s, ‖⟪g j, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2 :=
              ((hBounds x).1.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)).trans (hBounds x).2.2
            have h3 : ∑ j ∈ s, ‖⟪SEquiv.symm (g j), x⟫_ℂ‖ ^ 2 ≤
                ∑' j, ‖⟪SEquiv.symm (g j), x⟫_ℂ‖ ^ 2 :=
              hf_sum.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
            exact h1.trans (mul_le_mul h2 h3
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
          have hcs_tsum : (∑' j, ‖⟪g j, x⟫_ℂ‖ * ‖⟪SEquiv.symm (g j), x⟫_ℂ‖) ^ 2 ≤
              (B * ‖x‖ ^ 2) * ∑' j, ‖⟪SEquiv.symm (g j), x⟫_ℂ‖ ^ 2 :=
            le_of_tendsto ((hnorm_sum.hasSum).pow 2) (Filter.Eventually.of_forall hcs_fin)
          have hpow4 : (‖x‖ ^ 2) ^ 2 ≤
              (B * ∑' j, ‖⟪SEquiv.symm (g j), x⟫_ℂ‖ ^ 2) * ‖x‖ ^ 2 := by
            calc
              (‖x‖ ^ 2) ^ 2 ≤ (∑' j, ‖⟪g j, x⟫_ℂ‖ * ‖⟪SEquiv.symm (g j), x⟫_ℂ‖) ^ 2 :=
                (sq_le_sq₀ (sq_nonneg _) (tsum_nonneg fun _ ↦ by positivity)).mpr hx_le
              _ ≤ (B * ‖x‖ ^ 2) * ∑' j, ‖⟪SEquiv.symm (g j), x⟫_ℂ‖ ^ 2 := hcs_tsum
              _ = (B * ∑' j, ‖⟪SEquiv.symm (g j), x⟫_ℂ‖ ^ 2) * ‖x‖ ^ 2 := by ring
          have hx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
          have hmul : ‖x‖ ^ 2 ≤ B * ∑' j, ‖⟪SEquiv.symm (g j), x⟫_ℂ‖ ^ 2 := by nlinarith
          rw [one_div_mul_eq_div, div_le_iff₀ hB]
          linarith
      exact ⟨hf_sum, hf_lower, hf_upper⟩
  · intro x
    simpa [hSymmS] using (SEquiv.symm : H →L[ℂ] H).hasSum (hS_hasSum x)

/-! ### Resolvent Operators `T_s = (e^{2π i s / N} I - A)⁻¹` -/

/-- The periodic-frequency resolvent operator `T_s = (e^{2π i s / N} I - A)⁻¹` for a contraction
`A : H →L[ℂ] H` with `‖A‖ < 1` (`\eqref{Ts}`). -/
noncomputable def resolventOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1) (N : ℕ) (s : Fin N) :
    H ≃L[ℂ] H :=
  have harg : 2 * Real.pi * Complex.I * (s.1 : ℂ) / (N : ℂ) =
      ((2 * Real.pi * (s.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hω_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (N : ℂ))‖ = 1 := by
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hω : Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (N : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hB : ‖(Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (N : ℂ)))⁻¹ • A‖ < 1 := by
    rw [norm_smul, norm_inv, hω_norm, inv_one, one_mul]
    exact hA
  (ContinuousLinearEquiv.ofUnit
    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (N : ℂ))) hω •
      Units.oneSub ((Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (N : ℂ)))⁻¹ • A)
        hB)).symm

@[simp]
theorem resolventOp_symm_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : ‖A‖ < 1) (N : ℕ) (s : Fin N) (x : H) :
    (resolventOp A hA N s).symm x =
      Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) / (N : ℂ)) • x - A x := by
  rw [resolventOp, ContinuousLinearEquiv.symm_symm]
  simp [ContinuousLinearEquiv.ofUnit, smul_sub, smul_smul]

/-! ### Frame Equivalence Under Invertible Transformations (`Lemma \ref{equiv2-3}`) -/

/-- The image of a closed submodule under a continuous linear equivalence is closed. -/
theorem isClosed_map_continuousLinearEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {V : Submodule ℂ H} (hV : IsClosed (V : Set H))
    (T : H ≃L[ℂ] H) :
    IsClosed ((V.map (T : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) := by
  have heq : ((V.map (T : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) = T.symm ⁻¹' (V : Set H) := by
    ext x
    simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_preimage]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simpa using hv
    · intro hx
      exact ⟨T.symm x, hx, T.apply_symm_apply x⟩
  rw [heq]
  exact hV.preimage T.symm.continuous

private theorem inner_orthogonalProjectionOnto_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : Submodule ℂ H) [IsClosed (U : Set H)]
    (x : H) (u : U) :
    ⟪U.orthogonalProjectionOnto x, u⟫_ℂ = ⟪x, (u : H)⟫_ℂ := by
  have h1 : ⟪x - U.starProjection x, (u : H)⟫_ℂ = 0 :=
    U.starProjection_inner_eq_zero x (u : H) u.2
  rw [inner_sub_left, sub_eq_zero] at h1
  simp [h1]

/-- Equivalence between `{P_V (T* g_j)}_{j ∈ J}` being a frame for `V` and `{P_{T V} g_j}_{j ∈ J}`
being a frame for `T V` (`Lemma \ref{equiv2-3}`). -/
theorem isFrame_proj_adjoint_iff_isFrame_proj_image {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : Submodule ℂ H) [hV : IsClosed (V : Set H)]
    {g : J → H} (hg : IsBesselSequence g) (T : H ≃L[ℂ] H) :
    have : IsClosed ((V.map (T : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
      isClosed_map_continuousLinearEquiv hV T
    IsFrame (fun j ↦ V.orthogonalProjectionOnto
      (ContinuousLinearMap.adjoint (T : H →L[ℂ] H) (g j))) ↔
    IsFrame (fun j ↦ (V.map (T : H →ₗ[ℂ] H)).orthogonalProjectionOnto (g j)) := by
  have hTV : IsClosed ((V.map (T : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
    isClosed_map_continuousLinearEquiv hV T
  let W : Submodule ℂ H := V.map (T : H →ₗ[ℂ] H)
  obtain ⟨B, hB, hgB⟩ := hg
  have hid : ∀ (v : V) (j : J),
      ⟪V.orthogonalProjectionOnto (ContinuousLinearMap.adjoint (T : H →L[ℂ] H) (g j)), v⟫_ℂ =
        ⟪g j, T (v : H)⟫_ℂ := by
    intro v j
    rw [inner_orthogonalProjectionOnto_eq V _ v, ContinuousLinearMap.adjoint_inner_left]
    rfl
  constructor
  · rintro ⟨m, _, hm, _, hVBounds⟩
    set C : ℝ := max 1 ‖(T : H →L[ℂ] H)‖
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨min (m / C ^ 2) B, B, lt_min (div_pos hm (sq_pos_of_pos hC)) hB,
      min_le_right _ _, fun w ↦ ?_⟩
    have hinnerW : ∀ j : J, ⟪W.orthogonalProjectionOnto (g j), w⟫_ℂ = ⟪g j, (w : H)⟫_ℂ := fun j ↦
      inner_orthogonalProjectionOnto_eq W (g j) w
    have hsumW : Summable (fun j ↦ ‖⟪W.orthogonalProjectionOnto (g j), w⟫_ℂ‖ ^ 2) := by
      simpa only [hinnerW] using (hgB (w : H)).1
    have hupperW : ∑' j, ‖⟪W.orthogonalProjectionOnto (g j), w⟫_ℂ‖ ^ 2 ≤ B * ‖w‖ ^ 2 := by
      simp only [hinnerW]
      exact (hgB (w : H)).2
    obtain ⟨v₀, hv₀, hTv₀⟩ := Submodule.mem_map.mp w.2
    let v : V := ⟨v₀, hv₀⟩
    have hTv : T (v : H) = (w : H) := hTv₀
    have hinner_eq : ∀ j : J,
        ⟪W.orthogonalProjectionOnto (g j), w⟫_ℂ =
          ⟪V.orthogonalProjectionOnto
            (ContinuousLinearMap.adjoint (T : H →L[ℂ] H) (g j)), v⟫_ℂ := by
      intro j
      rw [hinnerW j, hid v j, hTv]
    have hnorm_w : ‖w‖ ≤ C * ‖v‖ := by
      calc
        ‖w‖ = ‖T (v : H)‖ := by change ‖(w : H)‖ = _; rw [← hTv]
        _ ≤ ‖(T : H →L[ℂ] H)‖ * ‖(v : H)‖ := (T : H →L[ℂ] H).le_opNorm (v : H)
        _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    have hlowerW : min (m / C ^ 2) B * ‖w‖ ^ 2 ≤
        ∑' j, ‖⟪W.orthogonalProjectionOnto (g j), w⟫_ℂ‖ ^ 2 := by
      simp only [hinner_eq]
      calc
        min (m / C ^ 2) B * ‖w‖ ^ 2 ≤ (m / C ^ 2) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        _ ≤ (m / C ^ 2) * (C * ‖v‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm_w)
            (div_nonneg (le_of_lt hm) (sq_nonneg _))
        _ = m * ‖v‖ ^ 2 := by field_simp
        _ ≤ ∑' j, ‖⟪V.orthogonalProjectionOnto
              (ContinuousLinearMap.adjoint (T : H →L[ℂ] H) (g j)), v⟫_ℂ‖ ^ 2 :=
          (hVBounds v).2.1
    exact ⟨hsumW, hlowerW, hupperW⟩
  · rintro ⟨m, _, hm, _, hWBounds⟩
    set C : ℝ := max 1 ‖(T : H →L[ℂ] H)‖
    set Cinv : ℝ := max 1 ‖(T.symm : H →L[ℂ] H)‖
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hCinv : 0 < Cinv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set B' : ℝ := B * C ^ 2
    have hB' : 0 < B' := mul_pos hB (sq_pos_of_pos hC)
    refine ⟨min (m / Cinv ^ 2) B', B', lt_min (div_pos hm (sq_pos_of_pos hCinv)) hB',
      min_le_right _ _, fun v ↦ ?_⟩
    have hsumV : Summable
        (fun j ↦ ‖⟪V.orthogonalProjectionOnto
          (ContinuousLinearMap.adjoint (T : H →L[ℂ] H) (g j)), v⟫_ℂ‖ ^ 2) := by
      simpa only [hid v] using (hgB (T (v : H))).1
    have hnorm_Tv : ‖T (v : H)‖ ≤ C * ‖v‖ := by
      calc
        ‖T (v : H)‖ ≤ ‖(T : H →L[ℂ] H)‖ * ‖(v : H)‖ := (T : H →L[ℂ] H).le_opNorm (v : H)
        _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    have hupperV : ∑' j, ‖⟪V.orthogonalProjectionOnto
        (ContinuousLinearMap.adjoint (T : H →L[ℂ] H) (g j)), v⟫_ℂ‖ ^ 2 ≤ B' * ‖v‖ ^ 2 := by
      simp only [hid v]
      calc
        ∑' j, ‖⟪g j, T (v : H)⟫_ℂ‖ ^ 2 ≤ B * ‖T (v : H)‖ ^ 2 := (hgB (T (v : H))).2
        _ ≤ B * (C * ‖v‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm_Tv) (le_of_lt hB)
        _ = B' * ‖v‖ ^ 2 := by simp only [B']; ring
    let w : W := ⟨T (v : H), Submodule.mem_map_of_mem v.2⟩
    have hinner_eq : ∀ j : J,
        ⟪V.orthogonalProjectionOnto (ContinuousLinearMap.adjoint (T : H →L[ℂ] H) (g j)), v⟫_ℂ =
          ⟪W.orthogonalProjectionOnto (g j), w⟫_ℂ := by
      intro j
      rw [hid v j, inner_orthogonalProjectionOnto_eq W (g j) w]
    have hnorm_v : ‖v‖ ≤ Cinv * ‖w‖ := by
      calc
        ‖v‖ = ‖T.symm (w : H)‖ := by
          change ‖(v : H)‖ = _
          congr 1
          exact (T.symm_apply_apply (v : H)).symm
        _ ≤ ‖(T.symm : H →L[ℂ] H)‖ * ‖(w : H)‖ := (T.symm : H →L[ℂ] H).le_opNorm (w : H)
        _ ≤ Cinv * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    have hlowerV : min (m / Cinv ^ 2) B' * ‖v‖ ^ 2 ≤
        ∑' j, ‖⟪V.orthogonalProjectionOnto
          (ContinuousLinearMap.adjoint (T : H →L[ℂ] H) (g j)), v⟫_ℂ‖ ^ 2 := by
      simp only [hinner_eq]
      calc
        min (m / Cinv ^ 2) B' * ‖v‖ ^ 2 ≤ (m / Cinv ^ 2) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        _ ≤ (m / Cinv ^ 2) * (Cinv * ‖w‖) ^ 2 :=
          mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm_v)
            (div_nonneg (le_of_lt hm) (sq_nonneg _))
        _ = m * ‖w‖ ^ 2 := by field_simp
        _ ≤ ∑' j, ‖⟪W.orthogonalProjectionOnto (g j), w⟫_ℂ‖ ^ 2 := (hWBounds w).2.1
    exact ⟨hsumV, hlowerV, hupperV⟩

end Papers.arxiv_2408_06934
