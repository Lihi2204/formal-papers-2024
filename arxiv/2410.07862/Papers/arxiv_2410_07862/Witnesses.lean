module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne,
"Dynamical and invariance algebras of the d-dimensional Dunkl-Coulomb problem",
arXiv:2410.07862 (v2; Rep. Math. Phys. 96 (2025) 147-158), https://arxiv.org/abs/2410.07862v2.
Original paper copyright (c) 2024-2025 Christiane Quesne, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2410_07862/README.md.
-/

public import Papers.arxiv_2410_07862.Adjointness
public import Papers.arxiv_2410_07862.SchrodingerLRLQuadratic

/-!
# Shared-Carrier Counterexamples and General-Dimension Non-Vacuity Witnesses

Shared-carrier counterexamples refuting the printed `\sum_j \mu_j D_j` expansions in
`\label{eq:B}` (Section 4, lines 323–326 of `arXiv:2410.07862v2`) under all standing assumptions
(`d ≥ 1`, `∀ j, 0 < μ j`, `E : ℝ`, `i : Fin d`), together with polynomial and compactly supported
smooth test-function non-vacuity witnesses for arbitrary dimension `d ≥ 2` and positive pairwise
distinct Dunkl multiplicities `μ_j > 0`, proved under standard Lean axioms.

## Main declarations

- `\label{eq:B}` discrepancy & counterexamples:
  `Papers.arxiv_2410_07862.sturmBPrintedLeft`,
  `Papers.arxiv_2410_07862.sturmBPrintedRight`,
  `Papers.arxiv_2410_07862.sturmBPrintedLeft_sub_sturmB`,
  `Papers.arxiv_2410_07862.sturmBPrintedRight_sub_sturmB`,
  `Papers.arxiv_2410_07862.counterexample_sturmB_printed_right`,
  `Papers.arxiv_2410_07862.counterexample_sturmB_printed_left`,
  `Papers.arxiv_2410_07862.exists_mem_range_testFunction_sturmBPrintedRight_ne_sturmB`,
  `Papers.arxiv_2410_07862.exists_mem_range_testFunction_sturmBPrintedLeft_ne_sturmB`.
- General-dimension (`d ≥ 2`) and 3D non-vacuity witnesses:
  `Papers.arxiv_2410_07862.nonvacuity_dunklCoulomb_polynomial`,
  `Papers.arxiv_2410_07862.nonvacuity_dunklCoulomb_testFunction`,
  `Papers.arxiv_2410_07862.exists_three_dim_dunklCoulomb_nonvacuity`.

## Formalization notes

- Section 4 (`\label{eq:B}`, lines 323–326): prints `\sum_j \mu_j D_j` in place of `reflSum μ`,
  refuted on `LinearMap.range (testFunctionToSmoothMap d)` by
  `counterexample_sturmB_printed_right` and `counterexample_sturmB_printed_left`, and repaired in
  `sturmB_eq_left_dunklOp` and `sturmB_eq_right_dunklOp` (see `## Formalization Notes` in
  `Papers/arxiv_2410_07862/README.md`).
-/

public section
noncomputable section

namespace Papers.arxiv_2410_07862

open DunklCalculus QuantumInformation

/-! ### Part 1: Sign-Flip Orbit Localization on `LinearMap.range (testFunctionToSmoothMap d)` -/

private def signFlipVec {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (s : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun k ↦ if s k then -y k else y k

private def signFlipOrbit {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) := Set.range (signFlipVec y)

private theorem self_mem_signFlipOrbit {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ signFlipOrbit y := ⟨fun _ ↦ false, by ext k; simp [signFlipVec]⟩

private theorem signFlipOrbit_subset_regularLocus {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ regularLocus d) : signFlipOrbit y ⊆ regularLocus d := by
  rintro _ ⟨s, rfl⟩
  refine mem_regularLocus_iff.mpr fun k ↦ ?_
  cases hsk : s k <;> simp [signFlipVec, hsk, mem_regularLocus_iff.mp hy k]

private theorem coordRefl_mem_signFlipOrbit {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ signFlipOrbit y) :
    coordRefl d j x ∈ signFlipOrbit y := by
  rcases hx with ⟨s, rfl⟩
  refine ⟨fun m ↦ if m = j then !s m else s m, ?_⟩
  ext k
  by_cases hkj : k = j
  · subst hkj; cases hsk : s k <;> simp [signFlipVec, coordRefl_apply, hsk]
  · simp [signFlipVec, coordRefl_apply, hkj]

private def AgreeOnOrbit {d : ℕ} (y : EuclideanSpace ℝ (Fin d))
    (f g : SmoothMap (regularLocusOpens d) ℂ) : Prop :=
  ∀ x ∈ signFlipOrbit y, f.extend =ᶠ[nhds x] g.extend

private theorem AgreeOnOrbit.eval_at {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hyo : y ∈ regularLocusOpens d) {f g : SmoothMap (regularLocusOpens d) ℂ}
    (h : AgreeOnOrbit y f g) : f ⟨y, hyo⟩ = g ⟨y, hyo⟩ := by
  rw [← SmoothMap.extend_coe f ⟨y, hyo⟩, ← SmoothMap.extend_coe g ⟨y, hyo⟩]
  exact (h y (self_mem_signFlipOrbit y)).eq_of_nhds

private theorem AgreeOnOrbit.add {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    {f₁ f₂ g₁ g₂ : SmoothMap (regularLocusOpens d) ℂ}
    (h₁ : AgreeOnOrbit y f₁ g₁) (h₂ : AgreeOnOrbit y f₂ g₂) :
    AgreeOnOrbit y (f₁ + f₂) (g₁ + g₂) := fun x hx ↦ by
  rw [SmoothMap.extend_add, SmoothMap.extend_add]
  exact (h₁ x hx).add (h₂ x hx)

private theorem AgreeOnOrbit.sub {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    {f₁ f₂ g₁ g₂ : SmoothMap (regularLocusOpens d) ℂ}
    (h₁ : AgreeOnOrbit y f₁ g₁) (h₂ : AgreeOnOrbit y f₂ g₂) :
    AgreeOnOrbit y (f₁ - f₂) (g₁ - g₂) := fun x hx ↦ by
  rw [SmoothMap.extend_sub, SmoothMap.extend_sub]
  exact (h₁ x hx).sub (h₂ x hx)

private theorem AgreeOnOrbit.neg {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    {f g : SmoothMap (regularLocusOpens d) ℂ} (h : AgreeOnOrbit y f g) :
    AgreeOnOrbit y (-f) (-g) := fun x hx ↦ by
  rw [SmoothMap.extend_neg, SmoothMap.extend_neg]
  exact (h x hx).neg

private theorem AgreeOnOrbit.smul {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} (c : ℂ)
    {f g : SmoothMap (regularLocusOpens d) ℂ} (h : AgreeOnOrbit y f g) :
    AgreeOnOrbit y (c • f) (c • g) := fun x hx ↦ by
  rw [SmoothMap.extend_smul, SmoothMap.extend_smul]
  exact (Filter.EventuallyEq.refl _ _).mul (h x hx)

private theorem AgreeOnOrbit.sum {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} {ι : Type*}
    (s : Finset ι) {f g : ι → SmoothMap (regularLocusOpens d) ℂ}
    (h : ∀ i ∈ s, AgreeOnOrbit y (f i) (g i)) :
    AgreeOnOrbit y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _; rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem AgreeOnOrbit.coordOp {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    {f g : SmoothMap (regularLocusOpens d) ℂ} (h : AgreeOnOrbit y f g) :
    AgreeOnOrbit y (DunklCalculus.coordOp d i f) (DunklCalculus.coordOp d i g) := fun x hx ↦ by
  have hfun (u : SmoothMap (regularLocusOpens d) ℂ) :
      (DunklCalculus.coordOp d i u).extend = fun z ↦ (z i : ℂ) * u.extend z :=
    funext (extend_coordOp d i u)
  rw [hfun f, hfun g]
  exact (Filter.EventuallyEq.refl _ (fun z : EuclideanSpace ℝ (Fin d) ↦ (z i : ℂ))).mul (h x hx)

private theorem AgreeOnOrbit.coordInvOp {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    {f g : SmoothMap (regularLocusOpens d) ℂ} (h : AgreeOnOrbit y f g) :
    AgreeOnOrbit y (DunklCalculus.coordInvOp d i f) (DunklCalculus.coordInvOp d i g) :=
    fun x hx ↦ by
  have hfun (u : SmoothMap (regularLocusOpens d) ℂ) :
      (DunklCalculus.coordInvOp d i u).extend = fun z ↦ (z i : ℂ)⁻¹ * u.extend z :=
    funext (extend_coordInvOp d i u)
  rw [hfun f, hfun g]
  exact (Filter.EventuallyEq.refl _ (fun z : EuclideanSpace ℝ (Fin d) ↦ (z i : ℂ)⁻¹)).mul (h x hx)

private theorem AgreeOnOrbit.radialOp {d : ℕ} [NeZero d] {y : EuclideanSpace ℝ (Fin d)}
    {f g : SmoothMap (regularLocusOpens d) ℂ} (h : AgreeOnOrbit y f g) :
    AgreeOnOrbit y (DunklCalculus.radialOp d f) (DunklCalculus.radialOp d g) :=
    fun x hx ↦ by
  have hfun (u : SmoothMap (regularLocusOpens d) ℂ) :
      (DunklCalculus.radialOp d u).extend = fun z ↦ (‖z‖ : ℂ) * u.extend z :=
    funext (extend_radialOp d u)
  rw [hfun f, hfun g]
  exact (Filter.EventuallyEq.refl _ (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z‖ : ℂ))).mul (h x hx)

private theorem AgreeOnOrbit.radialInvOp {d : ℕ} [NeZero d] {y : EuclideanSpace ℝ (Fin d)}
    {f g : SmoothMap (regularLocusOpens d) ℂ} (h : AgreeOnOrbit y f g) :
    AgreeOnOrbit y (DunklCalculus.radialInvOp d f) (DunklCalculus.radialInvOp d g) :=
    fun x hx ↦ by
  have hfun (u : SmoothMap (regularLocusOpens d) ℂ) :
      (DunklCalculus.radialInvOp d u).extend = fun z ↦ (‖z‖ : ℂ)⁻¹ * u.extend z :=
    funext (extend_radialInvOp d u)
  rw [hfun f, hfun g]
  exact (Filter.EventuallyEq.refl _ (fun z : EuclideanSpace ℝ (Fin d) ↦ (‖z‖ : ℂ)⁻¹)).mul (h x hx)

private theorem AgreeOnOrbit.reflOp {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} (i : Fin d)
    {f g : SmoothMap (regularLocusOpens d) ℂ} (h : AgreeOnOrbit y f g) :
    AgreeOnOrbit y (DunklCalculus.reflOp d i f) (DunklCalculus.reflOp d i g) := fun x hx ↦ by
  have hfun (u : SmoothMap (regularLocusOpens d) ℂ) :
      (DunklCalculus.reflOp d i u).extend = fun z ↦ u.extend (coordRefl d i z) :=
    funext (extend_reflOp d i u)
  rw [hfun f, hfun g]
  exact (h (coordRefl d i x) (coordRefl_mem_signFlipOrbit y i hx)).comp_tendsto
    (coordRefl d i).continuous.continuousAt

private theorem AgreeOnOrbit.partialOp {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ regularLocus d) (i : Fin d) {f g : SmoothMap (regularLocusOpens d) ℂ}
    (h : AgreeOnOrbit y f g) :
    AgreeOnOrbit y (partialOp d i f) (partialOp d i g) := by
  intro x hx
  obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp (h x hx)
  have hV_open : IsOpen (U ∩ regularLocus d) := hU_open.inter (isOpen_regularLocus d)
  have hxV : x ∈ U ∩ regularLocus d := ⟨hxU, signFlipOrbit_subset_regularLocus hy hx⟩
  refine Filter.eventuallyEq_of_mem (hV_open.mem_nhds hxV) fun z hz ↦ ?_
  have hzo : z ∈ regularLocusOpens d := mem_regularLocusOpens_iff_mem_regularLocus.mpr hz.2
  have heq_z : f.extend =ᶠ[nhds z] g.extend :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds hz.1) hU_sub
  rw [SmoothMap.extend_apply_of_mem _ hzo, SmoothMap.extend_apply_of_mem _ hzo,
    partialOp_apply, partialOp_apply, heq_z.fderiv_eq]

private theorem AgreeOnOrbit.dunklOp {d : ℕ} (μ : Fin d → ℝ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ regularLocus d) (i : Fin d) {f g : SmoothMap (regularLocusOpens d) ℂ}
    (h : AgreeOnOrbit y f g) : AgreeOnOrbit y (dunklOp μ i f) (dunklOp μ i g) := by
  rw [dunklOp_def]; simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    LinearMap.sub_apply, one_apply_eq_self]
  exact (h.partialOp hy i).add (((h.sub (h.reflOp i)).coordInvOp i).smul _)

private theorem AgreeOnOrbit.dunklLaplacian {d : ℕ} (μ : Fin d → ℝ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ regularLocus d)
    {f g : SmoothMap (regularLocusOpens d) ℂ} (h : AgreeOnOrbit y f g) :
    AgreeOnOrbit y (dunklLaplacian μ f) (dunklLaplacian μ g) := by
  rw [dunklLaplacian_def, LinearMap.sum_apply, LinearMap.sum_apply]
  refine AgreeOnOrbit.sum Finset.univ fun i _ ↦ ?_
  rw [sq, mul_apply_eq_comp, mul_apply_eq_comp]; exact (h.dunklOp μ hy i).dunklOp μ hy i

private theorem AgreeOnOrbit.dunklEuler {d : ℕ} (μ : Fin d → ℝ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ regularLocus d)
    {f g : SmoothMap (regularLocusOpens d) ℂ} (h : AgreeOnOrbit y f g) :
    AgreeOnOrbit y (dunklEuler μ f) (dunklEuler μ g) := by
  rw [dunklEuler_def, LinearMap.sum_apply, LinearMap.sum_apply]
  refine AgreeOnOrbit.sum Finset.univ fun i _ ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp]; exact (h.dunklOp μ hy i).coordOp i

private theorem AgreeOnOrbit.reflSum {d : ℕ} (μ : Fin d → ℝ) {y : EuclideanSpace ℝ (Fin d)}
    {f g : SmoothMap (regularLocusOpens d) ℂ} (h : AgreeOnOrbit y f g) :
    AgreeOnOrbit y (reflSum μ f) (reflSum μ g) := by
  rw [reflSum_def, LinearMap.sum_apply, LinearMap.sum_apply]
  refine AgreeOnOrbit.sum Finset.univ fun i _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply]; exact (h.reflOp i).smul _

private theorem exists_cutoff_agreeOnOrbit {d : ℕ} (P : SmoothMap (regularLocusOpens d) ℂ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ regularLocus d) :
    ∃ ψ : SmoothMap (regularLocusOpens d) ℂ,
      ψ ∈ LinearMap.range (testFunctionToSmoothMap d) ∧ AgreeOnOrbit y ψ P :=
  exists_mem_range_testFunction_eventuallyEq_on_isCompact P
    (Set.finite_range (signFlipVec y)).isCompact (signFlipOrbit_subset_regularLocus hy)

/-! ### Part 2: Discrepancy 2 (Counterexamples to Printed `\sum_j \mu_j D_j` Formulas for `B_i`) -/

section DiscrepancyTwo

/-- First printed coordinate-Dunkl formula for `B_i`, replacing `reflSum μ` in
`sturmB_eq_left_dunklOp` by `∑ j, (μ j : ℂ) • dunklOp μ j`. -/
def sturmBPrintedLeft {d : ℕ} (μ : Fin d → ℝ) (E : ℝ) (i : Fin d) :
    Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  ((2 : ℂ)⁻¹) • (-(coordOp d i * dunklLaplacian μ) +
    (2 : ℂ) • (dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 +
      ∑ j : Fin d, (μ j : ℂ) • dunklOp μ j)) +
    (2 * (E : ℂ)) • coordOp d i)

/-- Definitional expansion of `sturmBPrintedLeft`. -/
theorem sturmBPrintedLeft_def {d : ℕ} (μ : Fin d → ℝ) (E : ℝ) (i : Fin d) :
    sturmBPrintedLeft μ E i =
      ((2 : ℂ)⁻¹) • (-(coordOp d i * dunklLaplacian μ) +
        (2 : ℂ) • (dunklOp μ i * (dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 +
          ∑ j : Fin d, (μ j : ℂ) • dunklOp μ j)) +
        (2 * (E : ℂ)) • coordOp d i) := by rfl

/-- Second printed coordinate-Dunkl formula for `B_i`, replacing `reflSum μ` in
`sturmB_eq_right_dunklOp` by `∑ j, (μ j : ℂ) • dunklOp μ j`. -/
def sturmBPrintedRight {d : ℕ} (μ : Fin d → ℝ) (E : ℝ) (i : Fin d) :
    Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
  ((2 : ℂ)⁻¹) • (-(coordOp d i * dunklLaplacian μ) +
    (2 : ℂ) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 +
      ∑ j : Fin d, (μ j : ℂ) • dunklOp μ j) * dunklOp μ i) +
    (2 * (E : ℂ)) • coordOp d i)

/-- Definitional expansion of `sturmBPrintedRight`. -/
theorem sturmBPrintedRight_def {d : ℕ} (μ : Fin d → ℝ) (E : ℝ) (i : Fin d) :
    sturmBPrintedRight μ E i =
      ((2 : ℂ)⁻¹) • (-(coordOp d i * dunklLaplacian μ) +
        (2 : ℂ) • ((dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 +
          ∑ j : Fin d, (μ j : ℂ) • dunklOp μ j) * dunklOp μ i) +
        (2 * (E : ℂ)) • coordOp d i) := by rfl

/-- Exact operator discrepancy between `sturmBPrintedRight` and `sturmB`. -/
theorem sturmBPrintedRight_sub_sturmB {d : ℕ} (μ : Fin d → ℝ) (E : ℝ) (i : Fin d) :
    sturmBPrintedRight μ E i - sturmB μ E i =
      ((∑ j : Fin d, (μ j : ℂ) • dunklOp μ j) - reflSum μ) * dunklOp μ i := by
  have hc : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
  rw [sturmBPrintedRight_def, sturmB_eq_right_dunklOp, ← smul_sub]
  set A : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) := -(coordOp d i * dunklLaplacian μ)
  set C : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) := (2 * (E : ℂ)) • coordOp d i
  set P : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) - 1) / 2) • 1
  set Dsum : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    ∑ j : Fin d, (μ j : ℂ) • dunklOp μ j
  have hmid : (A + (2 : ℂ) • ((P + Dsum) * dunklOp μ i) + C) -
      (A + (2 : ℂ) • ((P + reflSum μ) * dunklOp μ i) + C) =
      (2 : ℂ) • ((Dsum - reflSum μ) * dunklOp μ i) := by
    have hsub : ∀ X Y : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ),
        (A + (2 : ℂ) • X + C) - (A + (2 : ℂ) • Y + C) = (2 : ℂ) • (X - Y) :=
      fun X Y ↦ by rw [smul_sub]; abel
    rw [hsub, add_mul P Dsum (dunklOp μ i), add_mul P (reflSum μ) (dunklOp μ i),
      sub_mul Dsum (reflSum μ) (dunklOp μ i)]
    congr 1; abel
  rw [hmid, smul_smul, hc, one_smul]

/-- Exact operator discrepancy between `sturmBPrintedLeft` and `sturmB`. -/
theorem sturmBPrintedLeft_sub_sturmB {d : ℕ} (μ : Fin d → ℝ) (E : ℝ) (i : Fin d) :
    sturmBPrintedLeft μ E i - sturmB μ E i =
      dunklOp μ i * ((∑ j : Fin d, (μ j : ℂ) • dunklOp μ j) - reflSum μ) := by
  have hc : (2 : ℂ)⁻¹ * 2 = 1 := by norm_num
  rw [sturmBPrintedLeft_def, sturmB_eq_left_dunklOp, ← smul_sub]
  set A : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) := -(coordOp d i * dunklLaplacian μ)
  set C : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) := (2 * (E : ℂ)) • coordOp d i
  set P : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) - 3) / 2) • 1
  set Dsum : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    ∑ j : Fin d, (μ j : ℂ) • dunklOp μ j
  have hmid : (A + (2 : ℂ) • (dunklOp μ i * (P + Dsum)) + C) -
      (A + (2 : ℂ) • (dunklOp μ i * (P + reflSum μ)) + C) =
      (2 : ℂ) • (dunklOp μ i * (Dsum - reflSum μ)) := by
    have hsub : ∀ X Y : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ),
        (A + (2 : ℂ) • X + C) - (A + (2 : ℂ) • Y + C) = (2 : ℂ) • (X - Y) :=
      fun X Y ↦ by rw [smul_sub]; abel
    rw [hsub, mul_add (dunklOp μ i) P Dsum, mul_add (dunklOp μ i) P (reflSum μ),
      mul_sub (dunklOp μ i) Dsum (reflSum μ)]
    congr 1; abel
  rw [hmid, smul_smul, hc, one_smul]

private theorem dunklOp_apply_coordOp_one {d : ℕ} (μ : Fin d → ℝ) (j i : Fin d) :
    dunklOp μ j (coordOp d i 1) = if j = i then (1 + 2 * (μ i : ℂ)) • 1 else 0 := by
  have h := congrArg (fun L : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) ↦ L 1)
    (dunklOp_mul_coordOp μ j i)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, dunklOp_one, map_zero, zero_add] at h
  rw [h]
  split_ifs with hji
  · subst hji
    rw [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, reflOp_one, add_smul,
      one_smul]
  · rfl

private theorem partialOp_apply_coordOp_one {d : ℕ} (i : Fin d) :
    partialOp d i (coordOp d i 1) = 1 := by
  have h := congrArg (fun L : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) ↦ L 1)
    (commutatorOp_partialOp_coordOp d i i)
  simp only [commutatorOp_apply, ↓reduceIte, one_apply_eq_self, partialOp_one, map_zero,
    sub_zero] at h
  exact h

private theorem dunklOp_apply_coordOp_sq_one {d : ℕ} (μ : Fin d → ℝ) (j i : Fin d) :
    dunklOp μ j ((coordOp d i ^ 2) 1) = if j = i then (2 : ℂ) • coordOp d i 1 else 0 := by
  rw [sq, mul_apply_eq_comp]
  have h := congrArg
    (fun L : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) ↦ L (coordOp d i 1))
    (dunklOp_mul_coordOp μ j i)
  simp only [mul_apply_eq_comp, LinearMap.add_apply] at h
  rw [h, dunklOp_apply_coordOp_one]
  split_ifs with hji
  · subst hji
    have hr : reflOp d j (coordOp d j 1) = -coordOp d j 1 := by
      have hrc := congrArg (fun L : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) ↦ L 1)
        (reflOp_mul_coordOp_self d j)
      simpa only [mul_apply_eq_comp, LinearMap.neg_apply, reflOp_one] using hrc
    rw [map_smul, LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, hr, smul_neg,
      add_smul, one_smul, two_smul]
    abel
  · rw [map_zero, zero_add]; rfl

private theorem reflSum_apply_coordOp_sq_one {d : ℕ} (μ : Fin d → ℝ) (i : Fin d) :
    reflSum μ ((coordOp d i ^ 2) 1) = (∑ j : Fin d, (μ j : ℂ)) • ((coordOp d i ^ 2) 1) := by
  have hr : ∀ j : Fin d, reflOp d j ((coordOp d i ^ 2) 1) = (coordOp d i ^ 2) 1 := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      have hcomm := (commutatorOp_eq_zero_iff_mul _ _).mp
        (commutatorOp_sq_of_anticommutatorOp_eq_zero (anticommutatorOp_reflOp_coordOp d j))
      have h1 := congrArg (fun L : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) ↦ L 1) hcomm
      simpa only [mul_apply_eq_comp, reflOp_one] using h1
    · have hcomm : reflOp d j * coordOp d i = coordOp d i * reflOp d j :=
        reflOp_mul_coordOp_of_ne hji
      calc reflOp d j ((coordOp d i ^ 2) 1)
          = ((reflOp d j * coordOp d i) * coordOp d i) 1 := by simp [sq, mul_apply_eq_comp]
        _ = ((coordOp d i * coordOp d i) * reflOp d j) 1 := by
            rw [hcomm, mul_assoc, hcomm, ← mul_assoc]
        _ = (coordOp d i ^ 2) 1 := by rw [← sq, mul_apply_eq_comp, reflOp_one]
  rw [reflSum_def, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.smul_apply, hr j]

/-- Counterexample to `sturmBPrintedRight`: for every `d ≥ 1`, positive multiplicity tuple
`hμ : ∀ j, 0 < μ j`, energy parameter `E : ℝ`, and index `i : Fin d`, there exists
`f ∈ LinearMap.range (testFunctionToSmoothMap d)` with
`sturmBPrintedRight μ E i f ≠ sturmB μ E i f`. -/
theorem exists_mem_range_testFunction_sturmBPrintedRight_ne_sturmB {d : ℕ}
    (μ : Fin d → ℝ) (hμ : ∀ j, 0 < μ j) (E : ℝ) (i : Fin d) :
    ∃ f : SmoothMap (regularLocusOpens d) ℂ,
      f ∈ LinearMap.range (testFunctionToSmoothMap d) ∧
        sturmBPrintedRight μ E i f ≠ sturmB μ E i f := by
  have hy : onesVec d ∈ regularLocus d := onesVec_mem_regularLocus d
  have hyo : onesVec d ∈ regularLocusOpens d := onesVec_mem_regularLocusOpens d
  obtain ⟨f, hf, hagree⟩ := exists_cutoff_agreeOnOrbit (coordOp d i 1) hy
  refine ⟨f, hf, fun heq ↦ ?_⟩
  set Ddiff : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    (∑ j : Fin d, (μ j : ℂ) • dunklOp μ j) - reflSum μ
  have hagree_diff : AgreeOnOrbit (onesVec d) ((Ddiff * dunklOp μ i) f)
      ((Ddiff * dunklOp μ i) (coordOp d i 1)) := by
    have hd := hagree.dunklOp μ hy i
    rw [mul_apply_eq_comp, mul_apply_eq_comp]; dsimp only [Ddiff]
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.sum_apply]
    refine (AgreeOnOrbit.sum Finset.univ fun j _ ↦ ?_).sub (hd.reflSum μ)
    rw [LinearMap.smul_apply, LinearMap.smul_apply]; exact (hd.dunklOp μ hy j).smul _
  have hval0 : ((Ddiff * dunklOp μ i) f) ⟨onesVec d, hyo⟩ = 0 := by
    rw [← sturmBPrintedRight_sub_sturmB μ E i, LinearMap.sub_apply, heq, sub_self,
      IsZeroApply.zero_apply]
  have hpoly : (Ddiff * dunklOp μ i) (coordOp d i 1) =
      -((1 + 2 * (μ i : ℂ)) * ∑ j : Fin d, (μ j : ℂ)) • 1 := by
    have hd1 : (∑ j : Fin d, (μ j : ℂ) • dunklOp μ j) 1 = 0 := by
      rw [LinearMap.sum_apply]; simp [dunklOp_one]
    have hr1 : reflSum μ 1 = (∑ j : Fin d, (μ j : ℂ)) • 1 := by
      rw [reflSum_def, LinearMap.sum_apply, Finset.sum_smul]; simp [reflOp_one]
    rw [mul_apply_eq_comp, dunklOp_apply_coordOp_one]; simp only [↓reduceIte, map_smul]
    dsimp only [Ddiff]
    rw [LinearMap.sub_apply, hd1, hr1, zero_sub, smul_neg, smul_smul, ← neg_smul]
  have heval := hagree_diff.eval_at hyo
  rw [hval0, hpoly] at heval
  simp only [IsSMulApply.smul_apply, smul_eq_mul, IsOneApply.one_apply, mul_one] at heval
  have hreal : -((1 + 2 * μ i) * ∑ j : Fin d, μ j) = 0 := by
    have hc : (((-((1 + 2 * μ i) * ∑ j : Fin d, μ j) : ℝ) : ℂ)) = 0 := by
      push_cast; exact heval.symm
    exact Complex.ofReal_eq_zero.mp hc
  have hsum_pos : 0 < ∑ j : Fin d, μ j :=
    lt_of_lt_of_le (hμ i) (Finset.single_le_sum (fun j _ ↦ (hμ j).le) (Finset.mem_univ i))
  have hprod_pos : 0 < (1 + 2 * μ i) * ∑ j : Fin d, μ j := mul_pos (by linarith [hμ i]) hsum_pos
  linarith

/-- Shared-carrier counterexample to the second printed formula in `\label{eq:B}` (Section 4,
line 326): for all `d ≥ 1`, `hμ : ∀ j, 0 < μ j`, `E : ℝ`, and `i : Fin d`,
`sturmBPrintedRight μ E i ≠ sturmB μ E i` and they disagree on a compactly supported smooth test
function in `LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem counterexample_sturmB_printed_right {d : ℕ}
    (μ : Fin d → ℝ) (hμ : ∀ j, 0 < μ j) (E : ℝ) (i : Fin d) :
    sturmBPrintedRight μ E i ≠ sturmB μ E i ∧
      ∃ f : SmoothMap (regularLocusOpens d) ℂ,
        f ∈ LinearMap.range (testFunctionToSmoothMap d) ∧
          sturmBPrintedRight μ E i f ≠ sturmB μ E i f := by
  obtain ⟨f, hf, hne⟩ := exists_mem_range_testFunction_sturmBPrintedRight_ne_sturmB μ hμ E i
  exact ⟨fun heq ↦ hne (congrArg (fun L ↦ L f) heq), f, hf, hne⟩

/-- Counterexample to `sturmBPrintedLeft`: for every `d ≥ 1`, positive multiplicity tuple
`hμ : ∀ j, 0 < μ j`, energy parameter `E : ℝ`, and index `i : Fin d`, there exists
`g ∈ LinearMap.range (testFunctionToSmoothMap d)` with
`sturmBPrintedLeft μ E i g ≠ sturmB μ E i g`. -/
theorem exists_mem_range_testFunction_sturmBPrintedLeft_ne_sturmB {d : ℕ}
    (μ : Fin d → ℝ) (hμ : ∀ j, 0 < μ j) (E : ℝ) (i : Fin d) :
    ∃ g : SmoothMap (regularLocusOpens d) ℂ,
      g ∈ LinearMap.range (testFunctionToSmoothMap d) ∧
        sturmBPrintedLeft μ E i g ≠ sturmB μ E i g := by
  let c : ℝ := 2 + 2 * μ i
  have hc_pos : 0 < c := by dsimp only [c]; linarith [hμ i]
  let y : EuclideanSpace ℝ (Fin d) := c • onesVec d
  have hy : y ∈ regularLocus d := mem_regularLocus_iff.mpr fun k ↦ by
    simp [y, onesVec_apply, hc_pos.ne']
  have hyo : y ∈ regularLocusOpens d := mem_regularLocusOpens_iff_mem_regularLocus.mpr hy
  obtain ⟨g, hg, hagree⟩ := exists_cutoff_agreeOnOrbit ((coordOp d i ^ 2) 1) hy
  refine ⟨g, hg, fun heq ↦ ?_⟩
  set Ddiff : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    (∑ j : Fin d, (μ j : ℂ) • dunklOp μ j) - reflSum μ
  have hagree_diff : AgreeOnOrbit y ((dunklOp μ i * Ddiff) g)
      ((dunklOp μ i * Ddiff) ((coordOp d i ^ 2) 1)) := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    refine AgreeOnOrbit.dunklOp μ hy i ?_
    dsimp only [Ddiff]
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.sum_apply]
    refine (AgreeOnOrbit.sum Finset.univ fun j _ ↦ ?_).sub (hagree.reflSum μ)
    rw [LinearMap.smul_apply, LinearMap.smul_apply]; exact (hagree.dunklOp μ hy j).smul _
  have hval0 : ((dunklOp μ i * Ddiff) g) ⟨y, hyo⟩ = 0 := by
    rw [← sturmBPrintedLeft_sub_sturmB μ E i, LinearMap.sub_apply, heq, sub_self,
      IsZeroApply.zero_apply]
  have hDsum_sq : (∑ j : Fin d, (μ j : ℂ) • dunklOp μ j) ((coordOp d i ^ 2) 1) =
      (2 * (μ i : ℂ)) • coordOp d i 1 := by
    have hterm : ∀ j : Fin d, (μ j : ℂ) • dunklOp μ j ((coordOp d i ^ 2) 1) =
        if j = i then (2 * (μ i : ℂ)) • coordOp d i 1 else 0 := fun j ↦ by
      rw [dunklOp_apply_coordOp_sq_one]
      split_ifs with hji
      · subst hji; rw [smul_smul, mul_comm]
      · rw [smul_zero]
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpoly : (dunklOp μ i * Ddiff) ((coordOp d i ^ 2) 1) =
      (2 * (μ i : ℂ) * (1 + 2 * (μ i : ℂ))) • 1 -
        (2 * ∑ j : Fin d, (μ j : ℂ)) • coordOp d i 1 := by
    rw [mul_apply_eq_comp]; dsimp only [Ddiff]
    rw [LinearMap.sub_apply, hDsum_sq, reflSum_apply_coordOp_sq_one, map_sub, map_smul, map_smul,
      dunklOp_apply_coordOp_one, dunklOp_apply_coordOp_sq_one]
    simp only [↓reduceIte, smul_smul, mul_comm (∑ j : Fin d, (μ j : ℂ)) 2]
  have hyi : y i = c := by simp [y, onesVec_apply]
  have heval := hagree_diff.eval_at hyo
  rw [hval0, hpoly] at heval
  simp only [IsSubApply.sub_apply, IsSMulApply.smul_apply, smul_eq_mul, coordOp_apply,
    IsOneApply.one_apply, hyi, mul_one] at heval
  have hreal : 2 * μ i * (1 + 2 * μ i) - (2 * ∑ j : Fin d, μ j) * c = 0 := by
    have hc_eq : (((2 * μ i * (1 + 2 * μ i) - (2 * ∑ j : Fin d, μ j) * c : ℝ) : ℂ)) = 0 := by
      push_cast; exact heval.symm
    exact Complex.ofReal_eq_zero.mp hc_eq
  have hsum_ge : μ i ≤ ∑ j : Fin d, μ j :=
    Finset.single_le_sum (fun j _ ↦ (hμ j).le) (Finset.mem_univ i)
  have hprod_ge : 2 * μ i * c ≤ (2 * ∑ j : Fin d, μ j) * c :=
    mul_le_mul_of_nonneg_right (by linarith) hc_pos.le
  dsimp only [c] at hprod_ge hreal
  nlinarith [hμ i]

/-- Shared-carrier counterexample to the first printed formula in `\label{eq:B}` (Section 4,
line 324): for all `d ≥ 1`, `hμ : ∀ j, 0 < μ j`, `E : ℝ`, and `i : Fin d`,
`sturmBPrintedLeft μ E i ≠ sturmB μ E i` and they disagree on a compactly supported smooth test
function in `LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem counterexample_sturmB_printed_left {d : ℕ}
    (μ : Fin d → ℝ) (hμ : ∀ j, 0 < μ j) (E : ℝ) (i : Fin d) :
    sturmBPrintedLeft μ E i ≠ sturmB μ E i ∧
      ∃ g : SmoothMap (regularLocusOpens d) ℂ,
        g ∈ LinearMap.range (testFunctionToSmoothMap d) ∧
          sturmBPrintedLeft μ E i g ≠ sturmB μ E i g := by
  obtain ⟨g, hg, hne⟩ := exists_mem_range_testFunction_sturmBPrintedLeft_ne_sturmB μ hμ E i
  exact ⟨fun heq ↦ hne (congrArg (fun L ↦ L g) heq), g, hg, hne⟩

end DiscrepancyTwo

/-! ### Part 3: General-Dimension (`d ≥ 2`) and 3D Non-Vacuity Witnesses -/

section GeneralDimNonvacuity

private theorem rampMu_sum_ge_three {d : ℕ} (hd : 2 ≤ d) :
    (3 : ℝ) ≤ ∑ j : Fin d, ((j.1 : ℝ) + 1) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  have hsub : ({i₀, i₁} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  have hpair : ∑ j ∈ ({i₀, i₁} : Finset (Fin d)), ((j.1 : ℝ) + 1) = 3 := by
    rw [Finset.sum_pair hij]; simp [i₀, i₁]; norm_num
  have hle : ∑ j ∈ ({i₀, i₁} : Finset (Fin d)), ((j.1 : ℝ) + 1) ≤
      ∑ j : Fin d, ((j.1 : ℝ) + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  linarith

private theorem ne_zero_pair_of_agreeOnOrbit {d : ℕ} {y : EuclideanSpace ℝ (Fin d)}
    (hyo : y ∈ regularLocusOpens d) {F G : SmoothMap (regularLocusOpens d) ℂ}
    (hag : AgreeOnOrbit y F G) (hG : G ⟨y, hyo⟩ ≠ 0) : G ≠ 0 ∧ F ≠ 0 :=
  ⟨fun h0 ↦ hG (by rw [h0, IsZeroApply.zero_apply]),
   fun h0 ↦ hG (by rw [← hag.eval_at hyo, h0, IsZeroApply.zero_apply])⟩

private theorem nonvacuity_dunklCoulomb_combined {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ (α : ℝ) (μ : Fin d → ℝ) (E : ℝ) (i₀ i₁ : Fin d)
      (P Ψ : SmoothMap (regularLocusOpens d) ℂ),
      0 < α ∧ (∀ j, 0 < μ j) ∧ Function.Injective μ ∧ E < 0 ∧ i₀ ≠ i₁ ∧
        P ≠ 0 ∧ Ψ ∈ LinearMap.range (testFunctionToSmoothMap d) ∧ Ψ ≠ 0 ∧
        0 < (dunklInner μ Ψ Ψ).re ∧
        0 < (sturmDunklInner μ Ψ Ψ).re ∧
        (reflOp d i₀ P ≠ P ∧ reflOp d i₀ Ψ ≠ Ψ) ∧
        (dunklOp μ i₀ P ≠ partialOp d i₀ P ∧ dunklOp μ i₀ Ψ ≠ partialOp d i₀ Ψ) ∧
        (dunklAngular μ i₀ i₁ P ≠ 0 ∧ dunklAngular μ i₀ i₁ Ψ ≠ 0) ∧
        (radialGammaZero μ P ≠ 0 ∧ radialGammaZero μ Ψ ≠ 0) ∧
        (radialGammaLast μ P ≠ 0 ∧ radialGammaLast μ Ψ ≠ 0) ∧
        (radialDilation μ P ≠ 0 ∧ radialDilation μ Ψ ≠ 0) ∧
        (dynA μ i₀ P ≠ 0 ∧ dynA μ i₀ Ψ ≠ 0) ∧
        (dynM μ i₀ P ≠ 0 ∧ dynM μ i₀ Ψ ≠ 0) ∧
        (dynGamma μ i₀ P ≠ 0 ∧ dynGamma μ i₀ Ψ ≠ 0) ∧
        (sturmOperator μ E P ≠ 0 ∧ sturmOperator μ E Ψ ≠ 0) ∧
        (sturmB μ E i₀ P ≠ 0 ∧ sturmB μ E i₀ Ψ ≠ 0) ∧
        (coulombHamiltonian μ α P ≠ 0 ∧ coulombHamiltonian μ α Ψ ≠ 0) ∧
        (lrlVector μ α i₀ P ≠ 0 ∧ lrlVector μ α i₀ Ψ ≠ 0) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  let μ : Fin d → ℝ := fun j ↦ (j.1 : ℝ) + 1
  have hμ_pos : ∀ j, 0 < μ j := fun j ↦ by dsimp only [μ]; positivity
  have hμ_inj : Function.Injective μ := fun a b hab ↦ by
    dsimp only [μ] at hab
    exact Fin.ext (Nat.cast_injective (by linarith : (a.1 : ℝ) = (b.1 : ℝ)))
  have hμ0 : μ i₀ = 1 := by simp [μ, i₀]
  have hS_ge : (3 : ℝ) ≤ ∑ j : Fin d, μ j := rampMu_sum_ge_three hd
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let y : EuclideanSpace ℝ (Fin d) := onesVec d
  have hy : y ∈ regularLocus d := onesVec_mem_regularLocus d
  have hyo : y ∈ regularLocusOpens d := onesVec_mem_regularLocusOpens d
  have hnorm_pos : 0 < ‖y‖ := norm_pos_of_mem_regularLocus hy
  have hnorm_ge : (1 : ℝ) ≤ ‖y‖ := by
    simpa [y, onesVec_apply] using PiLp.norm_apply_le (onesVec d) i₀
  have hinv_le : ‖y‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnorm_ge
  let P : SmoothMap (regularLocusOpens d) ℂ := coordOp d i₀ 1
  obtain ⟨Ψ, hΨ, hagree⟩ := exists_cutoff_agreeOnOrbit P hy
  have hPy : P ⟨y, hyo⟩ = 1 := by simp [P, y, coordOp_apply, onesVec_apply]
  obtain ⟨hP_ne, hΨ_ne⟩ :=
    ne_zero_pair_of_agreeOnOrbit hyo hagree (by rw [hPy]; exact one_ne_zero)
  have hDP : ∀ j : Fin d, dunklOp μ j P = if j = i₀ then (3 : ℂ) • 1 else 0 := fun j ↦ by
    rw [dunklOp_apply_coordOp_one μ j i₀]
    split_ifs with hj0
    · congr 1; rw [hμ0]; norm_num
    · rfl
  have hDP0 : dunklOp μ i₀ P = (3 : ℂ) • 1 := by rw [hDP i₀]; simp
  have hDP1 : dunklOp μ i₁ P = 0 := by rw [hDP i₁]; simp [hij.symm]
  have hLapP : dunklLaplacian μ P = 0 := by
    rw [dunklLaplacian_def, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [sq, mul_apply_eq_comp, hDP j]; split_ifs <;> simp [dunklOp_one]
  have hEulerP : dunklEuler μ P = (3 : ℂ) • P := by
    rw [dunklEuler_def, LinearMap.sum_apply]
    have hterm : ∀ j : Fin d, (coordOp d j * dunklOp μ j) P =
        if j = i₀ then (3 : ℂ) • P else 0 := fun j ↦ by
      rw [mul_apply_eq_comp, hDP j]
      split_ifs with hj0
      · subst hj0; rw [map_smul]
      · simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hEuler1 : dunklEuler μ (1 : SmoothMap (regularLocusOpens d) ℂ) = 0 := by
    rw [dunklEuler_def, LinearMap.sum_apply]; simp [mul_apply_eq_comp, dunklOp_one]
  let S : ℝ := ∑ j : Fin d, μ j
  have hReflSum1 : reflSum μ (1 : SmoothMap (regularLocusOpens d) ℂ) = (S : ℂ) • 1 := by
    have hr : reflSum μ (1 : SmoothMap (regularLocusOpens d) ℂ) =
        (∑ j : Fin d, (μ j : ℂ)) • 1 := by
      rw [reflSum_def, LinearMap.sum_apply, Finset.sum_smul]; simp [reflOp_one]
    rw [hr]; dsimp only [S]; push_cast; rfl
  have hReflSumP_y : (reflSum μ P) ⟨y, hyo⟩ = ((S - 2 : ℝ) : ℂ) := by
    have hES := congrArg (fun L : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) ↦ L 1)
      ((mul_eq_swap_add_commutatorOp (dunklEuler μ + reflSum μ) (coordOp d i₀)).trans
        (by rw [commutatorOp_dunklEuler_add_reflSum_coordOp]))
    simp only [LinearMap.add_apply, mul_apply_eq_comp] at hES
    change dunklEuler μ P + reflSum μ P =
      coordOp d i₀ (dunklEuler μ 1 + reflSum μ 1) + P at hES
    rw [hEulerP, hEuler1, hReflSum1, zero_add, map_smul] at hES
    have hv := congrArg (fun f : SmoothMap (regularLocusOpens d) ℂ ↦ f ⟨y, hyo⟩) hES
    simp only [IsAddApply.add_apply, IsSMulApply.smul_apply, coordOp_apply, y, onesVec_apply,
      IsOneApply.one_apply, Complex.ofReal_one, hPy, smul_eq_mul, mul_one] at hv
    push_cast; linear_combination hv
  have hRefl_pair : reflOp d i₀ P ≠ P ∧ reflOp d i₀ Ψ ≠ Ψ := by
    have hrc := congrArg (fun L : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) ↦ L 1)
      (reflOp_mul_coordOp_self d i₀)
    simp only [mul_apply_eq_comp, LinearMap.neg_apply, reflOp_one] at hrc
    change reflOp d i₀ P = -P at hrc
    have hRP_y : (reflOp d i₀ P) ⟨y, hyo⟩ ≠ P ⟨y, hyo⟩ := by
      rw [hrc, IsNegApply.neg_apply, hPy]; norm_num
    refine ⟨fun h0 ↦ hRP_y (congrArg (· ⟨y, hyo⟩) h0), fun h0 ↦ hRP_y ?_⟩
    rw [← (hagree.reflOp i₀).eval_at hyo, h0, hagree.eval_at hyo]
  have hD_pair : dunklOp μ i₀ P ≠ partialOp d i₀ P ∧ dunklOp μ i₀ Ψ ≠ partialOp d i₀ Ψ := by
    have hDP_y : (dunklOp μ i₀ P) ⟨y, hyo⟩ ≠ (partialOp d i₀ P) ⟨y, hyo⟩ := by
      rw [hDP0, partialOp_apply_coordOp_one]; simp
    refine ⟨fun h0 ↦ hDP_y (congrArg (· ⟨y, hyo⟩) h0), fun h0 ↦ hDP_y ?_⟩
    rw [← (hagree.dunklOp μ hy i₀).eval_at hyo, h0, (hagree.partialOp hy i₀).eval_at hyo]
  have hJ_pair : dunklAngular μ i₀ i₁ P ≠ 0 ∧ dunklAngular μ i₀ i₁ Ψ ≠ 0 := by
    refine ne_zero_pair_of_agreeOnOrbit hyo ?_ fun hv ↦ ?_
    · rw [dunklAngular_def]
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp]
      exact (((hagree.dunklOp μ hy i₁).coordOp i₀).sub
        ((hagree.dunklOp μ hy i₀).coordOp i₁)).smul _
    · rw [dunklAngular_def, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
        mul_apply_eq_comp, hDP1, hDP0] at hv
      simp [y, coordOp_apply, onesVec_apply] at hv
  have hG0_pair : radialGammaZero μ P ≠ 0 ∧ radialGammaZero μ Ψ ≠ 0 := by
    refine ne_zero_pair_of_agreeOnOrbit hyo ?_ fun hv ↦ ?_
    · rw [radialGammaZero_def]
      simp only [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.add_apply,
        LinearMap.neg_apply, one_apply_eq_self]
      exact (((hagree.dunklLaplacian μ hy).neg.add hagree).radialOp).smul _
    · rw [radialGammaZero_def, LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.add_apply,
        LinearMap.neg_apply, one_apply_eq_self, hLapP, neg_zero, zero_add,
        IsSMulApply.smul_apply, radialOp_apply, hPy, mul_one, smul_eq_mul] at hv
      rcases mul_eq_zero.mp hv with h2 | hn
      · norm_num at h2
      · exact hnorm_pos.ne' (Complex.ofReal_eq_zero.mp hn)
  have hGL_pair : radialGammaLast μ P ≠ 0 ∧ radialGammaLast μ Ψ ≠ 0 := by
    refine ne_zero_pair_of_agreeOnOrbit hyo ?_ fun hv ↦ ?_
    · rw [radialGammaLast_def]
      simp only [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.sub_apply,
        LinearMap.neg_apply, one_apply_eq_self]
      exact (((hagree.dunklLaplacian μ hy).neg.sub hagree).radialOp).smul _
    · rw [radialGammaLast_def, LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.sub_apply,
        LinearMap.neg_apply, one_apply_eq_self, hLapP, neg_zero, zero_sub, map_neg,
        IsSMulApply.smul_apply, IsNegApply.neg_apply, radialOp_apply, hPy, mul_one,
        smul_eq_mul] at hv
      rcases mul_eq_zero.mp hv with h2 | hn
      · norm_num at h2
      · exact hnorm_pos.ne' (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp hn))
  have hT_pair : radialDilation μ P ≠ 0 ∧ radialDilation μ Ψ ≠ 0 := by
    refine ne_zero_pair_of_agreeOnOrbit hyo ?_ fun hv ↦ ?_
    · rw [radialDilation_def]
      simp only [LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self]
      exact (((hagree.dunklEuler μ hy).add (hagree.smul _)).add (hagree.reflSum μ)).smul _
    · rw [radialDilation_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.smul_apply, one_apply_eq_self, hEulerP, IsSMulApply.smul_apply,
        IsAddApply.add_apply, IsAddApply.add_apply, IsSMulApply.smul_apply,
        IsSMulApply.smul_apply, hPy, hReflSumP_y, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one] at hv
      rcases mul_eq_zero.mp hv with hI | hsum
      · exact Complex.I_ne_zero (neg_eq_zero.mp hI)
      · have hre : 3 + ((d : ℝ) - 1) / 2 + (S - 2) = 0 := by
          have hc : (((3 + ((d : ℝ) - 1) / 2 + (S - 2) : ℝ) : ℂ)) = 0 := by
            push_cast at hsum ⊢; exact hsum
          exact Complex.ofReal_eq_zero.mp hc
        linarith [hS_ge, hd_ge]
  have hA_pair : dynA μ i₀ P ≠ 0 ∧ dynA μ i₀ Ψ ≠ 0 := by
    refine ne_zero_pair_of_agreeOnOrbit hyo ?_ fun hv ↦ ?_
    · rw [dynA_eq_right_dunklOp]
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        mul_apply_eq_comp, one_apply_eq_self]
      have hd0 := hagree.dunklOp μ hy i₀
      exact ((((hagree.dunklLaplacian μ hy).coordOp i₀).smul _).add
        (((hd0.dunklEuler μ hy).add (hd0.smul _)).add (hd0.reflSum μ))).sub
        ((hagree.coordOp i₀).smul _)
    · rw [dynA_eq_right_dunklOp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, hLapP, map_zero, smul_zero,
        zero_add, hDP0, map_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
        one_apply_eq_self, hEuler1, hReflSum1, zero_add] at hv
      simp only [IsSubApply.sub_apply, IsSMulApply.smul_apply, IsAddApply.add_apply,
        IsOneApply.one_apply, coordOp_apply, P, y, onesVec_apply, Complex.ofReal_one,
        smul_eq_mul, mul_one] at hv
      have hre : 3 * (((d : ℝ) - 1) / 2 + S) - 2⁻¹ = 0 := by
        have hc : (((3 * (((d : ℝ) - 1) / 2 + S) - 2⁻¹ : ℝ) : ℂ)) = 0 := by
          push_cast; exact hv
        exact Complex.ofReal_eq_zero.mp hc
      linarith [hS_ge, hd_ge]
  have hM_pair : dynM μ i₀ P ≠ 0 ∧ dynM μ i₀ Ψ ≠ 0 := by
    refine ne_zero_pair_of_agreeOnOrbit hyo ?_ fun hv ↦ ?_
    · rw [dynM_eq_right_dunklOp]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self]
      have hd0 := hagree.dunklOp μ hy i₀
      exact ((((hagree.dunklLaplacian μ hy).coordOp i₀).smul _).add
        (((hd0.dunklEuler μ hy).add (hd0.smul _)).add (hd0.reflSum μ))).add
        ((hagree.coordOp i₀).smul _)
    · rw [dynM_eq_right_dunklOp, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, hLapP, map_zero, smul_zero,
        zero_add, hDP0, map_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
        one_apply_eq_self, hEuler1, hReflSum1, zero_add] at hv
      simp only [IsAddApply.add_apply, IsSMulApply.smul_apply, IsOneApply.one_apply,
        coordOp_apply, P, y, onesVec_apply, Complex.ofReal_one, smul_eq_mul, mul_one] at hv
      have hre : 3 * (((d : ℝ) - 1) / 2 + S) + 2⁻¹ = 0 := by
        have hc : (((3 * (((d : ℝ) - 1) / 2 + S) + 2⁻¹ : ℝ) : ℂ)) = 0 := by
          push_cast; exact hv
        exact Complex.ofReal_eq_zero.mp hc
      linarith [hS_ge, hd_ge]
  have hGam_pair : dynGamma μ i₀ P ≠ 0 ∧ dynGamma μ i₀ Ψ ≠ 0 := by
    refine ne_zero_pair_of_agreeOnOrbit hyo ?_ fun hv ↦ ?_
    · rw [dynGamma_def]; simp only [LinearMap.smul_apply, mul_apply_eq_comp]
      exact ((hagree.dunklOp μ hy i₀).radialOp).smul _
    · rw [dynGamma_def, LinearMap.smul_apply, mul_apply_eq_comp, hDP0, map_smul,
        IsSMulApply.smul_apply, IsSMulApply.smul_apply, radialOp_apply, IsOneApply.one_apply,
        mul_one, smul_eq_mul, smul_eq_mul] at hv
      rcases mul_eq_zero.mp hv with hI | h3n
      · exact Complex.I_ne_zero (neg_eq_zero.mp hI)
      · rcases mul_eq_zero.mp h3n with h3 | hn
        · norm_num at h3
        · exact hnorm_pos.ne' (Complex.ofReal_eq_zero.mp hn)
  have hK_pair : sturmOperator μ (-1) P ≠ 0 ∧ sturmOperator μ (-1) Ψ ≠ 0 := by
    refine ne_zero_pair_of_agreeOnOrbit hyo ?_ fun hv ↦ ?_
    · rw [sturmOperator_def]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp]
      exact (((hagree.dunklLaplacian μ hy).radialOp).smul _).sub ((hagree.radialOp).smul _)
    · rw [sturmOperator_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        mul_apply_eq_comp, hLapP, map_zero, smul_zero, zero_sub, IsNegApply.neg_apply,
        IsSMulApply.smul_apply, radialOp_apply, hPy, mul_one, smul_eq_mul] at hv
      push_cast at hv
      have hn : (‖y‖ : ℂ) = 0 := by linear_combination hv
      exact hnorm_pos.ne' (Complex.ofReal_eq_zero.mp hn)
  have hB_pair : sturmB μ (-1) i₀ P ≠ 0 ∧ sturmB μ (-1) i₀ Ψ ≠ 0 := by
    refine ne_zero_pair_of_agreeOnOrbit hyo ?_ fun hv ↦ ?_
    · rw [sturmB_eq_right_dunklOp]
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply,
        mul_apply_eq_comp, one_apply_eq_self]
      have hd0 := hagree.dunklOp μ hy i₀
      exact (((hagree.dunklLaplacian μ hy).coordOp i₀).neg.add
        (((hd0.dunklEuler μ hy).add (hd0.smul _) |>.add (hd0.reflSum μ)).smul _)
        |>.add ((hagree.coordOp i₀).smul _)).smul _
    · rw [sturmB_eq_right_dunklOp, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.smul_apply, mul_apply_eq_comp,
        mul_apply_eq_comp, hLapP, map_zero, neg_zero, zero_add, hDP0, map_smul,
        LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
        hEuler1, hReflSum1, zero_add] at hv
      simp only [IsSMulApply.smul_apply, IsAddApply.add_apply, IsOneApply.one_apply,
        coordOp_apply, P, y, onesVec_apply, smul_eq_mul, mul_one] at hv
      have hre : 2⁻¹ * (2 * (3 * (((d : ℝ) - 1) / 2 + S)) + 2 * (-1)) = 0 := by
        have hc : (((2⁻¹ * (2 * (3 * (((d : ℝ) - 1) / 2 + S)) + 2 * (-1)) : ℝ) : ℂ)) = 0 := by
          push_cast at hv ⊢; linear_combination hv
        exact Complex.ofReal_eq_zero.mp hc
      linarith [hS_ge, hd_ge]
  have hH_pair : coulombHamiltonian μ 1 P ≠ 0 ∧ coulombHamiltonian μ 1 Ψ ≠ 0 := by
    refine ne_zero_pair_of_agreeOnOrbit hyo ?_ fun hv ↦ ?_
    · rw [coulombHamiltonian_def, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply]
      exact ((hagree.dunklLaplacian μ hy).smul _).sub (hagree.radialInvOp.smul _)
    · rw [coulombHamiltonian_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        hLapP, smul_zero, zero_sub, IsNegApply.neg_apply, IsSMulApply.smul_apply,
        radialInvOp_apply, hPy, Complex.ofReal_one, one_smul, mul_one, neg_eq_zero,
        inv_eq_zero] at hv
      exact hnorm_pos.ne' (Complex.ofReal_eq_zero.mp hv)
  have hLRL_pair : lrlVector μ 1 i₀ P ≠ 0 ∧ lrlVector μ 1 i₀ Ψ ≠ 0 := by
    refine ne_zero_pair_of_agreeOnOrbit hyo ?_ fun hv ↦ ?_
    · rw [lrlVector_eq_right_dunklOp]
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self]
      have hd0 := hagree.dunklOp μ hy i₀
      exact (((hagree.dunklLaplacian μ hy).coordOp i₀).neg.add
        ((hd0.dunklEuler μ hy).add (hd0.smul _) |>.add (hd0.reflSum μ))).sub
        ((hagree.radialInvOp.coordOp i₀).smul _)
    · rw [lrlVector_eq_right_dunklOp, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        mul_apply_eq_comp, hLapP, map_zero, neg_zero, zero_add, hDP0, map_smul,
        LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
        hEuler1, hReflSum1, zero_add] at hv
      simp only [IsSubApply.sub_apply, IsSMulApply.smul_apply, IsAddApply.add_apply,
        IsOneApply.one_apply, coordOp_apply, radialInvOp_apply, hPy, y, onesVec_apply,
        Complex.ofReal_one, smul_eq_mul, mul_one, one_mul] at hv
      have hre : 3 * (((d : ℝ) - 1) / 2 + S) - ‖onesVec d‖⁻¹ = 0 := by
        have hc : (((3 * (((d : ℝ) - 1) / 2 + S) - ‖onesVec d‖⁻¹ : ℝ) : ℂ)) = 0 := by
          push_cast; exact hv
        exact Complex.ofReal_eq_zero.mp hc
      linarith [hS_ge, hd_ge, hinv_le]
  exact ⟨1, μ, -1, i₀, i₁, P, Ψ, zero_lt_one, hμ_pos, hμ_inj, by norm_num, hij, hP_ne, hΨ,
    hΨ_ne, dunklInner_self_re_pos_of_ne_zero μ hΨ hΨ_ne,
    sturmDunklInner_self_re_pos_of_ne_zero μ hΨ hΨ_ne,
    hRefl_pair, hD_pair, hJ_pair, hG0_pair, hGL_pair, hT_pair, hA_pair, hM_pair, hGam_pair,
    hK_pair, hB_pair, hH_pair, hLRL_pair⟩

/-- General-dimension (`d ≥ 2`) polynomial non-vacuity witness: for every `d ≥ 2`, concrete
pairwise distinct positive Dunkl couplings `μ_j = j + 1 > 0`, `α > 0`, `E < 0`, distinct indices
`i₀ ≠ i₁ : Fin d`, and linear coordinate polynomial `P(x) = x_{i₀}` on `regularLocusOpens d`, the
reflection `R_{i₀}`, deformed Dunkl derivative `D_{i₀} P ≠ ∂_{i₀} P`, Dunkl angular momentum
`J_{i₀, i₁}`, radial `𝔰𝔬(2, 1)` generators `Γ_0`, `Γ_{d+1}`, `T_μ`, dynamical vector generators
`A_{i₀}`, `M_{i₀}`, `Γ_{i₀}`, Sturm operator `K` and vector `B_{i₀}`, and Schrödinger Hamiltonian
`H` and deformed LRL vector `Ã_{i₀}` all act non-trivially on `P`. -/
theorem nonvacuity_dunklCoulomb_polynomial {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ (α : ℝ) (μ : Fin d → ℝ) (E : ℝ) (i₀ i₁ : Fin d)
      (P : SmoothMap (regularLocusOpens d) ℂ),
      0 < α ∧ (∀ j, 0 < μ j) ∧ Function.Injective μ ∧ E < 0 ∧ i₀ ≠ i₁ ∧ P ≠ 0 ∧
        reflOp d i₀ P ≠ P ∧
        dunklOp μ i₀ P ≠ partialOp d i₀ P ∧
        dunklAngular μ i₀ i₁ P ≠ 0 ∧
        radialGammaZero μ P ≠ 0 ∧
        radialGammaLast μ P ≠ 0 ∧
        radialDilation μ P ≠ 0 ∧
        dynA μ i₀ P ≠ 0 ∧
        dynM μ i₀ P ≠ 0 ∧
        dynGamma μ i₀ P ≠ 0 ∧
        sturmOperator μ E P ≠ 0 ∧
        sturmB μ E i₀ P ≠ 0 ∧
        coulombHamiltonian μ α P ≠ 0 ∧
        lrlVector μ α i₀ P ≠ 0 := by
  obtain ⟨α, μ, E, i₀, i₁, P, _, hα, hμ, hinj, hE, hij, hP, _, _, _, _, hR, hD, hJ, hG0, hGL,
    hT, hA, hM, hGam, hK, hB, hH, hLRL⟩ := nonvacuity_dunklCoulomb_combined hd
  exact ⟨α, μ, E, i₀, i₁, P, hα, hμ, hinj, hE, hij, hP, hR.1, hD.1, hJ.1, hG0.1, hGL.1, hT.1,
    hA.1, hM.1, hGam.1, hK.1, hB.1, hH.1, hLRL.1⟩

/-- General-dimension (`d ≥ 2`) smooth compactly supported test-function non-vacuity witness:
for every `d ≥ 2`, there exist `α > 0`, pairwise distinct positive Dunkl couplings `μ : Fin d → ℝ`
(`∀ j, 0 < μ j`), `E < 0`, distinct indices `i₀ ≠ i₁ : Fin d`, and a compactly supported smooth
test function `Ψ ∈ LinearMap.range (testFunctionToSmoothMap d)` on which `dunklInner μ`,
`sturmDunklInner μ`, `reflOp d i₀ Ψ ≠ Ψ`, `dunklOp μ i₀ Ψ ≠ partialOp d i₀ Ψ`,
`dunklAngular μ i₀ i₁`, `radialGammaZero μ`, `radialGammaLast μ`, `radialDilation μ`, `dynA μ i₀`,
`dynM μ i₀`, `dynGamma μ i₀`, `sturmOperator μ E`, `sturmB μ E i₀`, `coulombHamiltonian μ α`, and
`lrlVector μ α i₀` are all simultaneously non-zero / non-trivial. -/
theorem nonvacuity_dunklCoulomb_testFunction {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ (α : ℝ) (μ : Fin d → ℝ) (E : ℝ) (i₀ i₁ : Fin d)
      (Ψ : SmoothMap (regularLocusOpens d) ℂ),
      0 < α ∧ (∀ j, 0 < μ j) ∧ Function.Injective μ ∧ E < 0 ∧ i₀ ≠ i₁ ∧
        Ψ ∈ LinearMap.range (testFunctionToSmoothMap d) ∧ Ψ ≠ 0 ∧
        0 < (dunklInner μ Ψ Ψ).re ∧
        0 < (sturmDunklInner μ Ψ Ψ).re ∧
        reflOp d i₀ Ψ ≠ Ψ ∧
        dunklOp μ i₀ Ψ ≠ partialOp d i₀ Ψ ∧
        dunklAngular μ i₀ i₁ Ψ ≠ 0 ∧
        radialGammaZero μ Ψ ≠ 0 ∧
        radialGammaLast μ Ψ ≠ 0 ∧
        radialDilation μ Ψ ≠ 0 ∧
        dynA μ i₀ Ψ ≠ 0 ∧
        dynM μ i₀ Ψ ≠ 0 ∧
        dynGamma μ i₀ Ψ ≠ 0 ∧
        sturmOperator μ E Ψ ≠ 0 ∧
        sturmB μ E i₀ Ψ ≠ 0 ∧
        coulombHamiltonian μ α Ψ ≠ 0 ∧
        lrlVector μ α i₀ Ψ ≠ 0 := by
  obtain ⟨α, μ, E, i₀, i₁, _, Ψ, hα, hμ, hinj, hE, hij, _, hΨ, hΨ_ne, hdI, hsI, hR, hD, hJ,
    hG0, hGL, hT, hA, hM, hGam, hK, hB, hH, hLRL⟩ := nonvacuity_dunklCoulomb_combined hd
  exact ⟨α, μ, E, i₀, i₁, Ψ, hα, hμ, hinj, hE, hij, hΨ, hΨ_ne, hdI, hsI, hR.2, hD.2, hJ.2,
    hG0.2, hGL.2, hT.2, hA.2, hM.2, hGam.2, hK.2, hB.2, hH.2, hLRL.2⟩

/-- Joint intended-domain non-vacuity witness in three dimensions (`d = 3`): there exist `α > 0`,
pairwise distinct positive Dunkl multiplicities `μ : Fin 3 → ℝ` (`∀ i, 0 < μ i`), `E < 0`, and
`Ψ ∈ LinearMap.range (testFunctionToSmoothMap 3)` on which `dunklInner μ`, `sturmDunklInner μ`,
`dunklAngular μ 0 1`, `sturmB μ E 0`, `lrlVector μ α 0`, and `coulombHamiltonian μ α` are
simultaneously nonzero. -/
theorem exists_three_dim_dunklCoulomb_nonvacuity :
    ∃ (α : ℝ) (μ : Fin 3 → ℝ) (E : ℝ) (Ψ : SmoothMap (regularLocusOpens 3) ℂ),
      0 < α ∧ (∀ i, 0 < μ i) ∧ Function.Injective μ ∧ E < 0 ∧
        Ψ ∈ LinearMap.range (testFunctionToSmoothMap 3) ∧ Ψ ≠ 0 ∧
        0 < (dunklInner μ Ψ Ψ).re ∧
        0 < (sturmDunklInner μ Ψ Ψ).re ∧
        dunklAngular μ 0 1 Ψ ≠ 0 ∧
        sturmB μ E 0 Ψ ≠ 0 ∧
        lrlVector μ α 0 Ψ ≠ 0 ∧
        coulombHamiltonian μ α Ψ ≠ 0 := by
  let μ : Fin 3 → ℝ := fun i ↦ (i.1 : ℝ) + 1
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ by dsimp only [μ]; positivity
  have hμ_inj : Function.Injective μ := fun i j hij ↦ by
    dsimp only [μ] at hij
    exact Fin.ext (Nat.cast_injective (by linarith : (i.1 : ℝ) = (j.1 : ℝ)))
  let y : EuclideanSpace ℝ (Fin 3) := onesVec 3
  have hy : y ∈ regularLocus 3 := onesVec_mem_regularLocus 3
  have hyo : y ∈ regularLocusOpens 3 := onesVec_mem_regularLocusOpens 3
  let P : SmoothMap (regularLocusOpens 3) ℂ := coordOp 3 0 1
  obtain ⟨Ψ, hΨ, hagree⟩ := exists_cutoff_agreeOnOrbit P hy
  have hΨ_y : Ψ ⟨y, hyo⟩ = 1 := by
    rw [hagree.eval_at hyo]; simp [P, y, coordOp_apply, onesVec_apply]
  have hΨ_ne : Ψ ≠ 0 := fun h0 ↦ by
    rw [h0, IsZeroApply.zero_apply] at hΨ_y; exact zero_ne_one hΨ_y
  have hDP : ∀ j : Fin 3, dunklOp μ j P = if j = 0 then (3 : ℂ) • 1 else 0 := fun j ↦ by
    rw [dunklOp_apply_coordOp_one μ j 0]
    split_ifs with hj0
    · congr 1; simp [μ]; norm_num
    · rfl
  have hLapP : dunklLaplacian μ P = 0 := by
    rw [dunklLaplacian_def, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [sq, mul_apply_eq_comp, hDP j]; split_ifs <;> simp [dunklOp_one]
  have hEuler1 : dunklEuler μ (1 : SmoothMap (regularLocusOpens 3) ℂ) = 0 := by
    rw [dunklEuler_def, LinearMap.sum_apply]; simp [mul_apply_eq_comp, dunklOp_one]
  have hReflSum1 : reflSum μ (1 : SmoothMap (regularLocusOpens 3) ℂ) = (6 : ℂ) • 1 := by
    rw [reflSum_def, LinearMap.sum_apply, Fin.sum_univ_three]
    simp only [LinearMap.smul_apply, reflOp_one, μ, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [← add_smul, ← add_smul]; congr 1; norm_num
  have hJ_ne : dunklAngular μ 0 1 Ψ ≠ 0 := fun h0 ↦ by
    have hag : AgreeOnOrbit y (dunklAngular μ 0 1 Ψ) (dunklAngular μ 0 1 P) := by
      rw [dunklAngular_def]
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp]
      exact (((hagree.dunklOp μ hy 1).coordOp 0).sub ((hagree.dunklOp μ hy 0).coordOp 1)).smul _
    have hv := hag.eval_at hyo
    rw [h0, IsZeroApply.zero_apply, dunklAngular_def, LinearMap.smul_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, hDP 1, hDP 0] at hv
    simp [y, coordOp_apply, onesVec_apply] at hv
  have hB_ne : sturmB μ (-1) 0 Ψ ≠ 0 := fun h0 ↦ by
    have hag : AgreeOnOrbit y (sturmB μ (-1) 0 Ψ) (sturmB μ (-1) 0 P) := by
      rw [sturmB_eq_right_dunklOp]
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, mul_apply_eq_comp,
        one_apply_eq_self]
      have hd0 := hagree.dunklOp μ hy 0
      exact (((hagree.dunklLaplacian μ hy).coordOp 0).neg.add
        (((hd0.dunklEuler μ hy).add (hd0.smul _) |>.add (hd0.reflSum μ)).smul _)
        |>.add ((hagree.coordOp 0).smul _)).smul _
    have hv := hag.eval_at hyo
    rw [h0, IsZeroApply.zero_apply, sturmB_eq_right_dunklOp] at hv
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, mul_apply_eq_comp,
      one_apply_eq_self, hLapP, hDP 0, ↓reduceIte, map_zero, neg_zero, zero_add, map_smul,
      hEuler1, hReflSum1, IsAddApply.add_apply, IsSMulApply.smul_apply, coordOp_apply, P, y,
      onesVec_apply, IsOneApply.one_apply] at hv
    norm_num at hv
  have hLRL_ne : lrlVector μ 1 0 Ψ ≠ 0 := fun h0 ↦ by
    have hag : AgreeOnOrbit y (lrlVector μ 1 0 Ψ) (lrlVector μ 1 0 P) := by
      rw [lrlVector_eq_right_dunklOp]
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self]
      have hd0 := hagree.dunklOp μ hy 0
      exact (((hagree.dunklLaplacian μ hy).coordOp 0).neg.add
        ((hd0.dunklEuler μ hy).add (hd0.smul _) |>.add (hd0.reflSum μ))).sub
        ((hagree.radialInvOp.coordOp 0).smul _)
    have hv := hag.eval_at hyo
    rw [h0, IsZeroApply.zero_apply, lrlVector_eq_right_dunklOp] at hv
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self, hLapP, hDP 0, ↓reduceIte,
      map_zero, neg_zero, zero_add, map_smul, hEuler1, hReflSum1, IsSubApply.sub_apply,
      IsAddApply.add_apply, IsSMulApply.smul_apply, coordOp_apply, radialInvOp_apply, P, y,
      onesVec_apply, IsOneApply.one_apply, Complex.ofReal_one] at hv
    have hnorm_ge : (1 : ℝ) ≤ ‖onesVec 3‖ := by
      simpa [onesVec_apply] using PiLp.norm_apply_le (onesVec 3) 0
    have hinv_le : ‖onesVec 3‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnorm_ge
    have hre : (21 : ℝ) - ‖onesVec 3‖⁻¹ = 0 := by
      have hc : (((21 - ‖onesVec 3‖⁻¹ : ℝ) : ℂ)) = 0 := by push_cast; linear_combination -hv
      exact Complex.ofReal_eq_zero.mp hc
    linarith
  have hH_ne : coulombHamiltonian μ 1 Ψ ≠ 0 := fun h0 ↦ by
    have hag : AgreeOnOrbit y (coulombHamiltonian μ 1 Ψ) (coulombHamiltonian μ 1 P) := by
      rw [coulombHamiltonian_def, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply]
      exact ((hagree.dunklLaplacian μ hy).smul _).sub (hagree.radialInvOp.smul _)
    have hv := hag.eval_at hyo
    rw [h0, IsZeroApply.zero_apply, coulombHamiltonian_def, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, hLapP, smul_zero, zero_sub,
      IsNegApply.neg_apply, IsSMulApply.smul_apply, radialInvOp_apply] at hv
    simp only [P, y, coordOp_apply, onesVec_apply, IsOneApply.one_apply,
      Complex.ofReal_one, mul_one] at hv
    have hn : ‖onesVec 3‖ = 0 := by simpa using hv.symm
    exact norm_ne_zero_of_mem_regularLocus hy hn
  exact ⟨1, μ, -1, Ψ, zero_lt_one, hμ_pos, hμ_inj, by norm_num, hΨ, hΨ_ne,
    dunklInner_self_re_pos_of_ne_zero μ hΨ hΨ_ne,
    sturmDunklInner_self_re_pos_of_ne_zero μ hΨ hΨ_ne,
    hJ_ne, hB_ne, hLRL_ne, hH_ne⟩

end GeneralDimNonvacuity

end Papers.arxiv_2410_07862
