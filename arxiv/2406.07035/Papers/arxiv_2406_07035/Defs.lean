module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Ducatez, "Random centers of
   localization for random operators", arXiv:2406.07035, https://arxiv.org/abs/2406.07035, DOI:
   https://doi.org/10.1214/24-ecp649. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MeasurableEigenvector
public import PaperLib.Analysis.Matrix.RankOneResolvent
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.ProjIcc

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Random Operators, Deleted-Site Potentials, and Random-Center Laws

Canonical state spaces, single-site coordinate-splitting maps, random-center laws (`mu1Det`,
`mu1`, `mu2Det`, `mu2`), Radon–Nikodym weights (`rnWeight`, `supDensityNorm`), spectral laws
(`dosMeasure`, `eigenpairLaw`), and localization carriers (`locSet`, `resolventTailSup`) for
`arXiv:2406.07035v1` under standard Lean axioms.
-/

public section

open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2406_07035

open MeasureTheory ProbabilityTheory Matrix

/-! ### 1. Random Operator and Single-Site Coordinate Splitting -/

section RandomOperator
variable {Λ : Type*} [DecidableEq Λ]

/-- The random matrix `T + Matrix.diagonal v` for background `T` and diagonal potential `v`. -/
def randomMatrix (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) : Matrix Λ Λ ℝ := T + Matrix.diagonal v
theorem randomMatrix_def (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) :
    randomMatrix T v = T + Matrix.diagonal v := by rfl
@[simp, grind =] theorem randomMatrix_apply (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x y : Λ) :
    randomMatrix T v x y = T x y + if x = y then v x else 0 := by
  simp [randomMatrix_def, Matrix.diagonal_apply]
theorem isSymm_randomMatrix {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) (v : Λ → ℝ) :
    (randomMatrix T v).IsSymm := hT.add (Matrix.isSymm_diagonal v)
@[fun_prop] theorem continuous_randomMatrix (T : Matrix Λ Λ ℝ) : Continuous (randomMatrix T) := by
  rw [funext (randomMatrix_def T)]; refine continuous_const.add (continuous_matrix fun i j ↦ ?_)
  by_cases h : i = j
  · subst h; simpa [Matrix.diagonal_apply] using continuous_apply i
  · simpa [Matrix.diagonal_apply, h] using continuous_const
@[fun_prop] theorem measurable_randomMatrix (T : Matrix Λ Λ ℝ) : Measurable (randomMatrix T) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  rw [funext fun v ↦ randomMatrix_apply T v i j]
  by_cases h : i = j
  · subst h; simp only [↓reduceIte]
    exact (continuous_const.add continuous_id).measurable.comp (measurable_pi_apply i)
  · simp [h, measurable_const]

/-- The matrix `T + Matrix.diagonal (Function.update v x 0)` with potential zeroed at site `x`. -/
def zeroedMatrix (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x : Λ) : Matrix Λ Λ ℝ :=
  T + Matrix.diagonal (Function.update v x 0)
theorem zeroedMatrix_def (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x : Λ) :
    zeroedMatrix T v x = T + Matrix.diagonal (Function.update v x 0) := by rfl
@[simp, grind =] theorem zeroedMatrix_apply (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x y z : Λ) :
    zeroedMatrix T v x y z = T y z + if y = z then Function.update v x 0 y else 0 := by
  simp [zeroedMatrix_def, Matrix.diagonal_apply]
theorem zeroedMatrix_eq_randomMatrix_update (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x : Λ) :
    zeroedMatrix T v x = randomMatrix T (Function.update v x 0) := by rfl
theorem isSymm_zeroedMatrix {T : Matrix Λ Λ ℝ} (hT : T.IsSymm) (v : Λ → ℝ) (x : Λ) :
    (zeroedMatrix T v x).IsSymm := by rw [zeroedMatrix_def]; exact hT.add (Matrix.isSymm_diagonal _)
theorem randomMatrix_eq_zeroedMatrix_add_single (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x : Λ) :
    randomMatrix T v = zeroedMatrix T v x + Matrix.single x x (v x) := by
  simpa only [randomMatrix_def, zeroedMatrix_def, Function.update_eq_self] using
    Matrix.add_diagonal_update T v x (v x)
theorem randomMatrix_update_eq_zeroedMatrix_add_single (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x : Λ)
    (t : ℝ) :
    randomMatrix T (Function.update v x t) = zeroedMatrix T v x + Matrix.single x x t := by
  simpa only [randomMatrix_def, zeroedMatrix_def] using Matrix.add_diagonal_update T v x t
@[simp, grind =] theorem zeroedMatrix_update_self (T : Matrix Λ Λ ℝ) (v : Λ → ℝ) (x : Λ) (t : ℝ) :
    zeroedMatrix T (Function.update v x t) x = zeroedMatrix T v x := by simp [zeroedMatrix_def]
@[fun_prop] theorem measurable_zeroedMatrix (T : Matrix Λ Λ ℝ) (x : Λ) :
    Measurable (fun v : Λ → ℝ ↦ zeroedMatrix T v x) := by
  rw [funext fun v ↦ zeroedMatrix_eq_randomMatrix_update T v x]
  refine (measurable_randomMatrix T).comp (measurable_pi_iff.mpr fun y ↦ ?_)
  by_cases h : y = x
  · subst h; simp [measurable_const]
  · simpa [h] using measurable_pi_apply y
end RandomOperator

/-- Space `{y : Λ // y ≠ x} → ℝ` of diagonal potential values outside site `x`. -/
abbrev DeletedPotential (Λ : Type*) (x : Λ) : Type _ := {y : Λ // y ≠ x} → ℝ

section Extend
variable {Λ : Type*} [DecidableEq Λ]

/-- Reconstruct a full potential `Λ → ℝ` from `w : DeletedPotential Λ x` and `t : ℝ` at `x`. -/
def extendPotential {x : Λ} (w : DeletedPotential Λ x) (t : ℝ) : Λ → ℝ :=
  fun y ↦ if h : y = x then t else w ⟨y, h⟩
theorem extendPotential_def {x : Λ} (w : DeletedPotential Λ x) (t : ℝ) :
    extendPotential w t = fun y ↦ if h : y = x then t else w ⟨y, h⟩ := by rfl
theorem extendPotential_apply {x : Λ} (w : DeletedPotential Λ x) (t : ℝ) (y : Λ) :
    extendPotential w t y = if h : y = x then t else w ⟨y, h⟩ := by rfl

@[simp, grind =] theorem extendPotential_self {x : Λ} (w : DeletedPotential Λ x) (t : ℝ) :
    extendPotential w t x = t := by simp [extendPotential_def]
@[simp, grind =] theorem extendPotential_ne {x : Λ} (w : DeletedPotential Λ x) (t : ℝ) {y : Λ}
    (hy : y ≠ x) : extendPotential w t y = w ⟨y, hy⟩ := by simp [extendPotential_def, hy]
@[simp, grind =] theorem extendPotential_coe {x : Λ} (w : DeletedPotential Λ x) (t : ℝ)
    (y : {y : Λ // y ≠ x}) : extendPotential w t y.1 = w y := extendPotential_ne w t y.2
@[simp, grind =] theorem update_extendPotential_self {x : Λ} (w : DeletedPotential Λ x) (t s : ℝ) :
    Function.update (extendPotential w t) x s = extendPotential w s := by
  ext y; by_cases hy : y = x <;> simp [hy]
@[simp] theorem extendPotential_restrict (v : Λ → ℝ) (x : Λ) :
    extendPotential (x := x) (fun y ↦ v y.1) (v x) = v := by
  ext y; by_cases hy : y = x <;> simp [hy]
theorem extendPotential_restrict_update (v : Λ → ℝ) (x : Λ) (t : ℝ) :
    extendPotential (x := x) (fun y ↦ v y.1) t = Function.update v x t := by
  rw [← update_extendPotential_self (fun y ↦ v y.1) (v x) t, extendPotential_restrict]

@[simp, grind =] theorem zeroedMatrix_extendPotential_eq (T : Matrix Λ Λ ℝ) {x : Λ}
    (w : DeletedPotential Λ x) (t : ℝ) :
    zeroedMatrix T (extendPotential w t) x = zeroedMatrix T (extendPotential w 0) x := by
  rw [zeroedMatrix_def, update_extendPotential_self, zeroedMatrix_def, update_extendPotential_self]
theorem randomMatrix_extendPotential_eq_zeroedMatrix_add_single (T : Matrix Λ Λ ℝ) {x : Λ}
    (w : DeletedPotential Λ x) (t : ℝ) :
    randomMatrix T (extendPotential w t) =
      zeroedMatrix T (extendPotential w 0) x + Matrix.single x x t := by
  rw [← update_extendPotential_self w 0 t, randomMatrix_update_eq_zeroedMatrix_add_single]

@[fun_prop] theorem continuous_extendPotential (x : Λ) :
    Continuous (fun p : DeletedPotential Λ x × ℝ ↦ extendPotential p.1 p.2) := by
  refine continuous_pi fun y ↦ ?_
  by_cases hy : y = x
  · subst hy; simpa only [extendPotential_self] using continuous_snd
  · let y' : {z : Λ // z ≠ x} := ⟨y, hy⟩
    rw [funext fun p : DeletedPotential Λ x × ℝ ↦ extendPotential_ne p.1 p.2 hy]
    exact (continuous_apply y').comp continuous_fst

@[fun_prop] theorem measurable_extendPotential (x : Λ) :
    Measurable (fun p : DeletedPotential Λ x × ℝ ↦ extendPotential p.1 p.2) := by
  refine measurable_pi_iff.mpr fun y ↦ ?_
  by_cases hy : y = x
  · subst hy; simpa only [extendPotential_self] using measurable_snd
  · let y' : {z : Λ // z ≠ x} := ⟨y, hy⟩
    rw [funext fun p : DeletedPotential Λ x × ℝ ↦ extendPotential_ne p.1 p.2 hy]
    exact (measurable_pi_apply y').comp measurable_fst

/-- Measurable equivalence `(DeletedPotential Λ x × ℝ) ≃ᵐ (Λ → ℝ)` given by `extendPotential`. -/
def measurableEquivExtendPotential (x : Λ) : DeletedPotential Λ x × ℝ ≃ᵐ (Λ → ℝ) where
  toEquiv := Equiv.mk (fun p ↦ extendPotential p.1 p.2) (fun v ↦ (fun y ↦ v y.1, v x))
    (fun p ↦ Prod.ext (funext fun y ↦ extendPotential_coe p.1 p.2 y) (extendPotential_self p.1 p.2))
    (fun v ↦ extendPotential_restrict v x)
  measurable_toFun := measurable_extendPotential x
  measurable_invFun :=
    (measurable_pi_iff.mpr fun y ↦ measurable_pi_apply y.1).prodMk (measurable_pi_apply x)

@[simp, grind =] theorem measurableEquivExtendPotential_apply (x : Λ)
    (p : DeletedPotential Λ x × ℝ) : measurableEquivExtendPotential x p = extendPotential p.1 p.2 :=
  by rfl
@[simp, grind =] theorem measurableEquivExtendPotential_symm_apply (x : Λ) (v : Λ → ℝ) :
    (measurableEquivExtendPotential x).symm v = (fun y ↦ v y.1, v x) := by rfl
end Extend

section ProductLaw
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Product measure `⨂_{y ≠ x} ρ_y` on `DeletedPotential Λ x`. -/
noncomputable def deletedLaw (ρ : Λ → Measure ℝ) (x : Λ) : Measure (DeletedPotential Λ x) :=
  Measure.pi (fun y : {y : Λ // y ≠ x} ↦ ρ y.1)
theorem deletedLaw_def (ρ : Λ → Measure ℝ) (x : Λ) :
    deletedLaw ρ x = Measure.pi (fun y : {y : Λ // y ≠ x} ↦ ρ y.1) := by rfl
instance instSigmaFiniteDeletedLaw (ρ : Λ → Measure ℝ) [∀ y, SigmaFinite (ρ y)] (x : Λ) :
    SigmaFinite (deletedLaw ρ x) := by rw [deletedLaw_def]; infer_instance
instance instIsProbabilityMeasureDeletedLaw (ρ : Λ → Measure ℝ)
    [∀ y, IsProbabilityMeasure (ρ y)] (x : Λ) :
    IsProbabilityMeasure (deletedLaw ρ x) := by rw [deletedLaw_def]; infer_instance

theorem measurePreserving_extendPotential (ρ : Λ → Measure ℝ) [∀ y, SigmaFinite (ρ y)] (x : Λ) :
    MeasurePreserving (fun p : DeletedPotential Λ x × ℝ ↦ extendPotential p.1 p.2)
      ((deletedLaw ρ x).prod (ρ x)) (Measure.pi ρ) := by
  have hsymm : MeasurePreserving (measurableEquivExtendPotential x).symm
      (Measure.pi ρ) ((deletedLaw ρ x).prod (ρ x)) := by
    rw [funext (measurableEquivExtendPotential_symm_apply x), deletedLaw_def]
    exact Measure.measurePreserving_swap.comp (TauCeti.measurePreserving_piSplitAt ρ x)
  have hfwd := hsymm.symm (measurableEquivExtendPotential x).symm
  simpa only [MeasurableEquiv.symm_symm,
    show ⇑(measurableEquivExtendPotential x) = fun p ↦ extendPotential p.1 p.2 from
      funext (measurableEquivExtendPotential_apply x)] using hfwd

theorem lintegral_pi_eq_lintegral_deletedLaw (ρ : Λ → Measure ℝ) [∀ y, SigmaFinite (ρ y)]
    (x : Λ) {f : (Λ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f v ∂Measure.pi ρ = ∫⁻ w, ∫⁻ t, f (extendPotential w t) ∂ρ x ∂deletedLaw ρ x :=
  ((measurePreserving_extendPotential ρ x).lintegral_comp_emb
    (measurableEquivExtendPotential x).measurableEmbedding f).symm.trans
    (lintegral_prod _ (hf.comp (measurable_extendPotential x)).aemeasurable)

theorem integral_pi_eq_integral_deletedLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Λ → Measure ℝ) [∀ y, SigmaFinite (ρ y)] (x : Λ)
    {f : (Λ → ℝ) → E} (hf : Integrable f (Measure.pi ρ)) :
    ∫ v, f v ∂Measure.pi ρ = ∫ w, ∫ t, f (extendPotential w t) ∂ρ x ∂deletedLaw ρ x := by
  have hmp := measurePreserving_extendPotential ρ x
  have hint :=
    (hmp.integrable_comp_emb (measurableEquivExtendPotential x).measurableEmbedding).mpr hf
  exact (hmp.integral_comp (measurableEquivExtendPotential x).measurableEmbedding f).symm.trans
    (integral_prod _ hint)

theorem ae_pi_iff_ae_deletedLaw (ρ : Λ → Measure ℝ) [∀ y, SigmaFinite (ρ y)] (x : Λ)
    {P : (Λ → ℝ) → Prop} (hP : MeasurableSet {v : Λ → ℝ | P v}) :
    (∀ᵐ v ∂Measure.pi ρ, P v) ↔ ∀ᵐ w ∂deletedLaw ρ x, ∀ᵐ t ∂ρ x, P (extendPotential w t) := by
  have hmp := measurePreserving_extendPotential ρ x
  have hs : MeasurableSet {p : DeletedPotential Λ x × ℝ | P (extendPotential p.1 p.2)} :=
    hP.preimage (measurable_extendPotential x)
  rw [ae_iff]; change (Measure.pi ρ) {v : Λ → ℝ | P v}ᶜ = 0 ↔ _
  rw [← hmp.measure_preimage hP.compl.nullMeasurableSet]
  change ((deletedLaw ρ x).prod (ρ x)) {p | ¬ P (extendPotential p.1 p.2)} = 0 ↔ _
  rw [← ae_iff]; exact Measure.ae_prod_iff_ae_ae hs

@[simp, grind =] theorem spectrum_randomMatrix_subset_Icc_iff {T : Matrix Λ Λ ℝ} (hT : T.IsSymm)
    (v : Λ → ℝ) :
    spectrum ℝ (randomMatrix T v) ⊆ Set.Icc (0 : ℝ) 1 ↔
      ∀ i : Fin (Fintype.card Λ),
        Matrix.symmEigenvalueInc (randomMatrix T v) i ∈ Set.Icc (0 : ℝ) 1 := by
  let hA := isSymm_randomMatrix hT v
  let hH : (randomMatrix T v).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let e : Fin (Fintype.card Λ) ≃ Λ := (Fin.revPerm : Equiv.Perm _).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Λ)))
  have hfeq : ∀ i, hH.eigenvalues (e i) =
      Matrix.symmEigenvalueInc (randomMatrix T v) i := fun i ↦ by
    rw [hA.symmEigenvalueInc_eq, Matrix.IsHermitian.eigenvaluesInc_def]
    simp [e, Matrix.IsHermitian.eigenvalues]
  have hrange : spectrum ℝ (randomMatrix T v) =
      Set.range (Matrix.symmEigenvalueInc (randomMatrix T v)) := by
    rw [Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues hH]; ext z; simp only [Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, by rw [← hfeq, e.apply_symm_apply, hj]⟩,
      fun ⟨i, hi⟩ ↦ ⟨e i, by rwa [hfeq]⟩⟩
  rw [hrange, Set.range_subset_iff]
end ProductLaw

/-! ### 2. Ambient State Space and the Two Random Eigenvector Constructions -/

private lemma lintegral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫⁻ a, f a ∂ν i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, lintegral_add_measure, ih, Finset.sum_insert hj]

theorem lintegral_finset_sum_measurable {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [lintegral_add_left (hf j (Finset.mem_insert_self j s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- The Euclidean unit sphere `Metric.sphere (0 : EuclideanSpace ℝ Λ) 1` in `ℝ^Λ`. -/
abbrev UnitSphere (Λ : Type*) [Fintype Λ] : Type _ := Metric.sphere (0 : EuclideanSpace ℝ Λ) 1
/-- Ambient state space `(Λ → ℝ) × Set.Icc (0 : ℝ) 1 × UnitSphere Λ × Λ` for `(V, λ, φ, x*)`. -/
abbrev Omega (Λ : Type*) [Fintype Λ] : Type _ :=
  (Λ → ℝ) × Set.Icc (0 : ℝ) 1 × UnitSphere Λ × Λ

/-- Clamping map `ℝ → Set.Icc (0 : ℝ) 1` via `Set.projIcc`. -/
noncomputable def clampUnit (z : ℝ) : Set.Icc (0 : ℝ) 1 := Set.projIcc (0 : ℝ) 1 zero_le_one z
theorem clampUnit_def (z : ℝ) : clampUnit z = Set.projIcc (0 : ℝ) 1 zero_le_one z := by rfl
@[grind =] theorem clampUnit_of_mem {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    clampUnit z = ⟨z, hz⟩ := by rw [clampUnit_def]; exact Set.projIcc_of_mem zero_le_one hz
@[simp, grind =] theorem clampUnit_coe_of_mem {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (clampUnit z : ℝ) = z := congrArg Subtype.val (clampUnit_of_mem hz)
@[simp, grind =] theorem clampUnit_val (lam : Set.Icc (0 : ℝ) 1) : clampUnit (lam : ℝ) = lam := by
  rw [clampUnit_def]; exact Set.projIcc_val zero_le_one lam
@[fun_prop] theorem continuous_clampUnit : Continuous clampUnit := by
  rw [funext clampUnit_def]; exact continuous_projIcc
@[fun_prop] theorem measurable_clampUnit : Measurable clampUnit := continuous_clampUnit.measurable

private noncomputable abbrev phaseFlip {Λ : Type*} [Fintype Λ] (ω : Omega Λ) : Omega Λ :=
  (ω.1, ω.2.1, -ω.2.2.1, ω.2.2.2)
private lemma measurable_phaseFlip {Λ : Type*} [Fintype Λ] [MeasurableSpace Λ] :
    Measurable (phaseFlip (Λ := Λ)) :=
  measurable_fst.prodMk <| (measurable_fst.comp measurable_snd).prodMk <|
    (continuous_neg.measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
private lemma lintegral_phaseSymm_eq_of_even {Λ : Type*} [Fintype Λ] [MeasurableSpace Λ]
    (ν : Measure (Omega Λ)) {f : Omega Λ → ℝ≥0∞} (hf : Measurable f)
    (heven : ∀ v lam φ xStar, f (v, lam, -φ, xStar) = f (v, lam, φ, xStar)) :
    ∫⁻ ω, f ω ∂((2 : ℝ≥0∞)⁻¹ • (ν + ν.map phaseFlip)) = ∫⁻ ω, f ω ∂ν := by
  rw [lintegral_smul_measure, lintegral_add_measure, lintegral_map hf measurable_phaseFlip,
    show (fun ω ↦ f (phaseFlip ω)) = f from funext fun ⟨v, lam, φ, xStar⟩ ↦ heven v lam φ xStar,
    ← two_mul, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    one_mul]

section Mu1
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]

private noncomputable abbrev mu1Branch (T : Matrix Λ Λ ℝ) (i : Fin (Fintype.card Λ))
    (xStar : Λ) (v : Λ → ℝ) : Omega Λ :=
  (v, clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i),
    Matrix.symmUnitEigenvector (randomMatrix T v) i, xStar)
private lemma measurable_mu1Branch [MeasurableSpace Λ] (T : Matrix Λ Λ ℝ)
    (i : Fin (Fintype.card Λ)) (xStar : Λ) : Measurable (mu1Branch T i xStar) :=
  measurable_id.prodMk <| (measurable_clampUnit.comp
    ((Matrix.measurable_symmEigenvalueInc i).comp (measurable_randomMatrix T))).prodMk <|
      (((Matrix.measurable_symmUnitEigenvector i).comp (measurable_randomMatrix T)).prodMk
        measurable_const)
private lemma measurable_mu1Weight (T : Matrix Λ Λ ℝ) (i : Fin (Fintype.card Λ)) (xStar : Λ) :
    Measurable (fun v : Λ → ℝ ↦ ENNReal.ofReal
      (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)) :=
  ENNReal.measurable_ofReal.comp <| (continuous_pow 2).measurable.comp <|
    (((PiLp.continuous_apply 2 _ xStar).comp continuous_subtype_val).measurable.comp
      ((Matrix.measurable_symmUnitEigenvector i).comp (measurable_randomMatrix T)))

variable [MeasurableSpace Λ]

/-- Deterministic-sign random-center law selecting the positive `symmUnitEigenvector` branch. -/
noncomputable def mu1Det (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) : Measure (Omega Λ) :=
  (Fintype.card Λ : ℝ≥0∞)⁻¹ • ∑ i : Fin (Fintype.card Λ), ∑ xStar : Λ,
    ((Measure.pi ρ).withDensity fun v ↦ ENNReal.ofReal
      (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)).map
      (fun v ↦ (v, clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i),
        Matrix.symmUnitEigenvector (randomMatrix T v) i, xStar))
theorem mu1Det_def (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) :
    mu1Det T ρ = (Fintype.card Λ : ℝ≥0∞)⁻¹ • ∑ i : Fin (Fintype.card Λ), ∑ xStar : Λ,
      ((Measure.pi ρ).withDensity fun v ↦ ENNReal.ofReal
        (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)).map
        (fun v ↦ (v, clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i),
          Matrix.symmUnitEigenvector (randomMatrix T v) i, xStar)) := by rfl

/-- Phase-symmetrized random-center law `μ₁` averaging uniformly over `±symmUnitEigenvector`. -/
noncomputable def mu1 (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) : Measure (Omega Λ) :=
  (2 : ℝ≥0∞)⁻¹ • (mu1Det T ρ + (mu1Det T ρ).map (fun ω ↦ (ω.1, ω.2.1, -ω.2.2.1, ω.2.2.2)))
theorem mu1_def (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) :
    mu1 T ρ =
      (2 : ℝ≥0∞)⁻¹ • (mu1Det T ρ + (mu1Det T ρ).map (fun ω ↦ (ω.1, ω.2.1, -ω.2.2.1, ω.2.2.2))) := by
  rfl

theorem lintegral_mu1Det (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂mu1Det T ρ = (Fintype.card Λ : ℝ≥0∞)⁻¹ *
      ∫⁻ v, ∑ i : Fin (Fintype.card Λ), ∑ xStar : Λ,
        f (v, clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i),
          Matrix.symmUnitEigenvector (randomMatrix T v) i, xStar) * ENNReal.ofReal
            (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)
        ∂Measure.pi ρ := by
  rw [mu1Det_def, lintegral_smul_measure, smul_eq_mul, lintegral_finset_sum_measure']
  have hm : ∀ i xStar, Measurable (fun v : Λ → ℝ ↦ f (mu1Branch T i xStar v) * ENNReal.ofReal
      (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)) :=
    fun i xStar ↦ (hf.comp (measurable_mu1Branch T i xStar)).mul (measurable_mu1Weight T i xStar)
  refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) ?_
  rw [lintegral_finset_sum_measurable _ _ fun i _ ↦
    Finset.measurable_sum _ fun xStar _ ↦ hm i xStar]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_finset_sum_measure', lintegral_finset_sum_measurable _ _ fun xStar _ ↦ hm i xStar]
  refine Finset.sum_congr rfl fun xStar _ ↦ ?_
  have hfb : Measurable (fun v : Λ → ℝ ↦ f (mu1Branch T i xStar v)) :=
    hf.comp (measurable_mu1Branch T i xStar)
  rw [lintegral_map hf (measurable_mu1Branch T i xStar),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_mu1Weight T i xStar) hfb]
  exact lintegral_congr fun v ↦ mul_comm _ _

theorem lintegral_mu1 (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂mu1 T ρ = (Fintype.card Λ : ℝ≥0∞)⁻¹ *
      ∫⁻ v, ∑ i : Fin (Fintype.card Λ), ∑ xStar : Λ, (2 : ℝ≥0∞)⁻¹ *
        (f (v, clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i),
            Matrix.symmUnitEigenvector (randomMatrix T v) i, xStar) +
          f (v, clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i),
            -Matrix.symmUnitEigenvector (randomMatrix T v) i, xStar)) * ENNReal.ofReal
          (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)
        ∂Measure.pi ρ := by
  rw [mu1_def, lintegral_smul_measure, smul_eq_mul, lintegral_add_measure,
    lintegral_map hf measurable_phaseFlip, lintegral_mu1Det T ρ hf]
  have hflip := lintegral_mu1Det T ρ (hf.comp measurable_phaseFlip)
  simp only [Function.comp_apply] at hflip
  rw [hflip, ← mul_add, ← mul_assoc, mul_comm (2 : ℝ≥0∞)⁻¹, mul_assoc]
  refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) ?_
  have hm1 : Measurable (fun v : Λ → ℝ ↦ ∑ i : Fin (Fintype.card Λ), ∑ xStar : Λ,
      f (mu1Branch T i xStar v) * ENNReal.ofReal
        (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)) :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun xStar _ ↦
      (hf.comp (measurable_mu1Branch T i xStar)).mul (measurable_mu1Weight T i xStar)
  rw [← lintegral_add_left hm1, ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_congr fun v ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun xStar _ ↦ by simp only [add_mul, mul_assoc]

theorem lintegral_mu1_eq_lintegral_mu1Det_of_even (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f)
    (heven : ∀ v lam φ xStar, f (v, lam, -φ, xStar) = f (v, lam, φ, xStar)) :
    ∫⁻ ω, f ω ∂mu1 T ρ = ∫⁻ ω, f ω ∂mu1Det T ρ := by
  rw [mu1_def]; exact lintegral_phaseSymm_eq_of_even (mu1Det T ρ) hf heven

instance instIsProbabilityMeasureMu1Det (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    [∀ x, IsProbabilityMeasure (ρ x)] : IsProbabilityMeasure (mu1Det T ρ) := by
  rw [isProbabilityMeasure_iff, ← lintegral_one, lintegral_mu1Det T ρ measurable_const]
  have hsum : ∀ v : Λ → ℝ, (∑ i : Fin (Fintype.card Λ), ∑ xStar : Λ, (1 : ℝ≥0∞) * ENNReal.ofReal
      (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)) =
      (Fintype.card Λ : ℝ≥0∞) := fun v ↦ by
    have hi : ∀ i : Fin (Fintype.card Λ), (∑ xStar : Λ, ENNReal.ofReal
        (((Matrix.symmUnitEigenvector (randomMatrix T v) i : EuclideanSpace ℝ Λ) xStar) ^ 2)) =
        1 := fun i ↦ by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
        Matrix.sum_sq_symmUnitEigenvector, ENNReal.ofReal_one]
    simp [hi]
  simp only [hsum, lintegral_const, measure_univ, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

instance instIsProbabilityMeasureMu1 (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    [∀ x, IsProbabilityMeasure (ρ x)] : IsProbabilityMeasure (mu1 T ρ) := by
  rw [isProbabilityMeasure_iff, ← lintegral_one,
    lintegral_mu1_eq_lintegral_mu1Det_of_even T ρ measurable_const (fun _ _ _ _ ↦ rfl),
    lintegral_one, measure_univ]

end Mu1

section Mu2

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [MeasurableSpace Λ]

private noncomputable abbrev mu2Branch (T : Matrix Λ Λ ℝ) (xStar : Λ)
    (p : DeletedPotential Λ xStar × Set.Icc (0 : ℝ) 1) : Omega Λ :=
  let B := zeroedMatrix T (extendPotential p.1 0) xStar
  (extendPotential p.1 (Matrix.secularCoupling B xStar (p.2 : ℝ)),
    p.2, Matrix.resolventUnitVec B xStar (p.2 : ℝ), xStar)

private lemma measurable_mu2Branch (T : Matrix Λ Λ ℝ) (xStar : Λ) :
    Measurable (mu2Branch T xStar) := by
  have hB : Measurable (fun p : DeletedPotential Λ xStar × Set.Icc (0 : ℝ) 1 ↦
      zeroedMatrix T (extendPotential p.1 0) xStar) :=
    (measurable_zeroedMatrix T xStar).comp
      ((measurable_extendPotential xStar).comp (measurable_fst.prodMk measurable_const))
  have hz : Measurable (fun p : DeletedPotential Λ xStar × Set.Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  exact ((measurable_extendPotential xStar).comp
    (measurable_fst.prodMk ((Matrix.measurable_secularCoupling xStar).comp (hB.prodMk hz)))).prodMk
    (measurable_snd.prodMk
      (((Matrix.measurable_resolventUnitVec xStar).comp (hB.prodMk hz)).prodMk measurable_const))

/-- Deterministic-sign resolvent construction law selecting `+Matrix.resolventUnitVec`. -/
noncomputable def mu2Det (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) : Measure (Omega Λ) :=
  (Fintype.card Λ : ℝ≥0∞)⁻¹ • ∑ xStar : Λ,
    ((deletedLaw ρ xStar).prod (volume : Measure unitInterval)).map
      (fun p : DeletedPotential Λ xStar × Set.Icc (0 : ℝ) 1 ↦
        let B := zeroedMatrix T (extendPotential p.1 0) xStar
        (extendPotential p.1 (Matrix.secularCoupling B xStar (p.2 : ℝ)),
          p.2, Matrix.resolventUnitVec B xStar (p.2 : ℝ), xStar))
theorem mu2Det_def (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) :
    mu2Det T ρ = (Fintype.card Λ : ℝ≥0∞)⁻¹ • ∑ xStar : Λ,
      ((deletedLaw ρ xStar).prod (volume : Measure unitInterval)).map
        (fun p : DeletedPotential Λ xStar × Set.Icc (0 : ℝ) 1 ↦
          let B := zeroedMatrix T (extendPotential p.1 0) xStar
          (extendPotential p.1 (Matrix.secularCoupling B xStar (p.2 : ℝ)),
            p.2, Matrix.resolventUnitVec B xStar (p.2 : ℝ), xStar)) := by rfl

/-- Phase-symmetrized resolvent construction law `μ₂` averaging over `±Matrix.resolventUnitVec`. -/
noncomputable def mu2 (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) : Measure (Omega Λ) :=
  (2 : ℝ≥0∞)⁻¹ • (mu2Det T ρ + (mu2Det T ρ).map (fun ω ↦ (ω.1, ω.2.1, -ω.2.2.1, ω.2.2.2)))
theorem mu2_def (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) :
    mu2 T ρ =
      (2 : ℝ≥0∞)⁻¹ • (mu2Det T ρ + (mu2Det T ρ).map (fun ω ↦ (ω.1, ω.2.1, -ω.2.2.1, ω.2.2.2))) := by
  rfl

theorem lintegral_mu2Det (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂mu2Det T ρ = (Fintype.card Λ : ℝ≥0∞)⁻¹ * ∑ xStar : Λ, ∫⁻ w, ∫⁻ lam,
      f (extendPotential w
          (Matrix.secularCoupling (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ)),
        lam,
        Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ),
        xStar) ∂(volume : Measure unitInterval) ∂deletedLaw ρ xStar := by
  rw [mu2Det_def, lintegral_smul_measure, smul_eq_mul, lintegral_finset_sum_measure']
  refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun xStar _ ↦ ?_)
  have hfb : Measurable (fun p : DeletedPotential Λ xStar × Set.Icc (0 : ℝ) 1 ↦
      f (mu2Branch T xStar p)) := hf.comp (measurable_mu2Branch T xStar)
  rw [lintegral_map hf (measurable_mu2Branch T xStar), lintegral_prod _ hfb.aemeasurable]

theorem lintegral_mu2 (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂mu2 T ρ = (Fintype.card Λ : ℝ≥0∞)⁻¹ * ∑ xStar : Λ, ∫⁻ w, ∫⁻ lam, (2 : ℝ≥0∞)⁻¹ *
      (f (extendPotential w
          (Matrix.secularCoupling (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ)),
        lam,
        Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ),
        xStar) +
      f (extendPotential w
          (Matrix.secularCoupling (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ)),
        lam,
        -Matrix.resolventUnitVec (zeroedMatrix T (extendPotential w 0) xStar) xStar (lam : ℝ),
        xStar)) ∂(volume : Measure unitInterval) ∂deletedLaw ρ xStar := by
  rw [mu2_def, lintegral_smul_measure, smul_eq_mul, lintegral_add_measure,
    lintegral_map hf measurable_phaseFlip, lintegral_mu2Det T ρ hf]
  have hflip := lintegral_mu2Det T ρ (hf.comp measurable_phaseFlip)
  simp only [Function.comp_apply] at hflip
  rw [hflip, ← mul_add, ← mul_assoc, mul_comm (2 : ℝ≥0∞)⁻¹, mul_assoc,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun xStar _ ↦ ?_)
  have hm₁ : Measurable (fun p : DeletedPotential Λ xStar × Set.Icc (0 : ℝ) 1 ↦
      f (mu2Branch T xStar p)) := hf.comp (measurable_mu2Branch T xStar)
  rw [← lintegral_add_left hm₁.lintegral_prod_right', ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_congr fun w ↦ ?_
  have hw₁ : Measurable (fun lam : Set.Icc (0 : ℝ) 1 ↦ f (mu2Branch T xStar (w, lam))) :=
    hm₁.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left hw₁, ← lintegral_const_mul' _ _ (by norm_num)]

theorem lintegral_mu2_eq_lintegral_mu2Det_of_even (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    {f : Omega Λ → ℝ≥0∞} (hf : Measurable f)
    (heven : ∀ v lam φ xStar, f (v, lam, -φ, xStar) = f (v, lam, φ, xStar)) :
    ∫⁻ ω, f ω ∂mu2 T ρ = ∫⁻ ω, f ω ∂mu2Det T ρ := by
  rw [mu2_def]; exact lintegral_phaseSymm_eq_of_even (mu2Det T ρ) hf heven

instance instIsProbabilityMeasureMu2Det [Nonempty Λ] (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    [∀ x, IsProbabilityMeasure (ρ x)] : IsProbabilityMeasure (mu2Det T ρ) := by
  rw [isProbabilityMeasure_iff, ← lintegral_one, lintegral_mu2Det T ρ measurable_const]
  simp only [lintegral_const, measure_univ, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

instance instIsProbabilityMeasureMu2 [Nonempty Λ] (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    [∀ x, IsProbabilityMeasure (ρ x)] : IsProbabilityMeasure (mu2 T ρ) := by
  rw [isProbabilityMeasure_iff, ← lintegral_one,
    lintegral_mu2_eq_lintegral_mu2Det_of_even T ρ measurable_const (fun _ _ _ _ ↦ rfl),
    lintegral_one, measure_univ]

end Mu2

/-! ### 3. Radon–Nikodym Weight, Supremum Norm, Spectral Laws, and Localization -/

/-- Single-site Radon–Nikodym weight `(dρ_{x*} / dv_{x*})(v_{x*})` on `Omega Λ`. -/
noncomputable def rnWeight {Λ : Type*} [Fintype Λ] (ρ : Λ → Measure ℝ) (ω : Omega Λ) : ℝ≥0∞ :=
  (ρ ω.2.2.2).rnDeriv volume (ω.1 ω.2.2.2)
theorem rnWeight_def {Λ : Type*} [Fintype Λ] (ρ : Λ → Measure ℝ) (ω : Omega Λ) :
    rnWeight ρ ω = (ρ ω.2.2.2).rnDeriv volume (ω.1 ω.2.2.2) := by rfl
@[simp, grind =] theorem rnWeight_mk {Λ : Type*} [Fintype Λ] (ρ : Λ → Measure ℝ) (v : Λ → ℝ)
    (lam : Set.Icc (0 : ℝ) 1) (φ : UnitSphere Λ) (xStar : Λ) :
    rnWeight ρ (v, lam, φ, xStar) = (ρ xStar).rnDeriv volume (v xStar) := by rfl

@[fun_prop] theorem measurable_rnWeight {Λ : Type*} [Fintype Λ] [MeasurableSpace Λ]
    [DiscreteMeasurableSpace Λ] (ρ : Λ → Measure ℝ) : Measurable (rnWeight ρ) := by
  rw [funext (rnWeight_def ρ)]
  have heval : Measurable (fun p : (Λ → ℝ) × Λ ↦ (ρ p.2).rnDeriv volume (p.1 p.2)) :=
    measurable_from_prod_countable_left fun x ↦
      ((ρ x).measurable_rnDeriv volume).comp (measurable_pi_apply x)
  exact heval.comp
    (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd)))

/-- Uniform essential supremum `⨆ x : Λ, ‖dρ_x / dv_x‖_{L^∞}` of single-site densities. -/
noncomputable def supDensityNorm {Λ : Type*} (ρ : Λ → Measure ℝ) : ℝ≥0∞ :=
  ⨆ x : Λ, eLpNorm ((ρ x).rnDeriv volume) ⊤ volume
theorem supDensityNorm_def {Λ : Type*} (ρ : Λ → Measure ℝ) :
    supDensityNorm ρ = ⨆ x : Λ, eLpNorm ((ρ x).rnDeriv volume) ⊤ volume := by rfl
theorem eLpNorm_rnDeriv_le_supDensityNorm {Λ : Type*} (ρ : Λ → Measure ℝ) (x : Λ) :
    eLpNorm ((ρ x).rnDeriv volume) ⊤ volume ≤ supDensityNorm ρ := by
  rw [supDensityNorm_def]; exact le_iSup (fun y : Λ ↦ eLpNorm ((ρ y).rnDeriv volume) ⊤ volume) x
theorem rnDeriv_ae_le_supDensityNorm {Λ : Type*} (ρ : Λ → Measure ℝ) (x : Λ) :
    ∀ᵐ t ∂volume, (ρ x).rnDeriv volume t ≤ supDensityNorm ρ := by
  have htop : eLpNormEssSup ((ρ x).rnDeriv volume) volume =
      eLpNorm ((ρ x).rnDeriv volume) ⊤ volume :=
    (eLpNorm_exponent_top ((ρ x).measurable_rnDeriv volume).aestronglyMeasurable).symm
  filter_upwards [eNorm_ae_le_eLpNormEssSup ((ρ x).rnDeriv volume) volume] with t ht
  rw [eNorm_eq_self, htop] at ht; exact ht.trans (eLpNorm_rnDeriv_le_supDensityNorm ρ x)

section SpectralMeasures
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] [MeasurableSpace Λ]

/-- Density of states measure `ν` on `Set.Icc (0 : ℝ) 1`, the eigenvalue marginal of `mu1 T ρ`. -/
noncomputable def dosMeasure (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) :
    Measure (Set.Icc (0 : ℝ) 1) := (mu1 T ρ).map (fun ω ↦ ω.2.1)
theorem dosMeasure_def (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) :
    dosMeasure T ρ = (mu1 T ρ).map (fun ω ↦ ω.2.1) := by rfl
theorem dosMeasure_eq_map_mu1Det (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) :
    dosMeasure T ρ = (mu1Det T ρ).map (fun ω ↦ ω.2.1) := by
  have hm : Measurable (fun ω : Omega Λ ↦ ω.2.1) := measurable_fst.comp measurable_snd
  rw [dosMeasure_def, mu1_def, Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm,
    Measure.map_map hm measurable_phaseFlip]
  have hcomp : ((fun ω : Omega Λ ↦ ω.2.1) ∘ phaseFlip) = fun ω ↦ ω.2.1 := rfl
  rw [hcomp, ← two_smul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
    one_smul]

theorem lintegral_dosMeasure (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    {g : Set.Icc (0 : ℝ) 1 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ lam, g lam ∂dosMeasure T ρ = (Fintype.card Λ : ℝ≥0∞)⁻¹ *
      ∫⁻ v, ∑ i : Fin (Fintype.card Λ),
        g (clampUnit (Matrix.symmEigenvalueInc (randomMatrix T v) i)) ∂Measure.pi ρ := by
  have hm : Measurable (fun ω : Omega Λ ↦ ω.2.1) := measurable_fst.comp measurable_snd
  rw [dosMeasure_eq_map_mu1Det, lintegral_map hg hm]
  have hmu := lintegral_mu1Det T ρ (hg.comp hm); simp only [Function.comp_apply] at hmu; rw [hmu]
  refine congrArg ((Fintype.card Λ : ℝ≥0∞)⁻¹ * ·) (lintegral_congr fun v ↦ ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [← Finset.mul_sum]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Matrix.sum_sq_symmUnitEigenvector, ENNReal.ofReal_one, mul_one]

instance instIsProbabilityMeasureDosMeasure (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    [∀ x, IsProbabilityMeasure (ρ x)] : IsProbabilityMeasure (dosMeasure T ρ) := by
  rw [dosMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.comp measurable_snd).aemeasurable).mpr inferInstance

/-- Joint law of `(λ, φ_λ)` on `Set.Icc (0 : ℝ) 1 × UnitSphere Λ` under `mu1 T ρ`. -/
noncomputable def eigenpairLaw (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) :
    Measure (Set.Icc (0 : ℝ) 1 × UnitSphere Λ) := (mu1 T ρ).map (fun ω ↦ (ω.2.1, ω.2.2.1))
theorem eigenpairLaw_def (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) :
    eigenpairLaw T ρ = (mu1 T ρ).map (fun ω ↦ (ω.2.1, ω.2.2.1)) := by rfl
@[simp, grind =] theorem eigenpairLaw_fst (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ) :
    (eigenpairLaw T ρ).fst = dosMeasure T ρ := by
  have hm : Measurable (fun ω : Omega Λ ↦ (ω.2.1, ω.2.2.1)) :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  rw [Measure.fst, eigenpairLaw_def, Measure.map_map measurable_fst hm, dosMeasure_def]; rfl
theorem lintegral_eigenpairLaw_eq_lintegral_mu1 (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    {g : Set.Icc (0 : ℝ) 1 × UnitSphere Λ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂eigenpairLaw T ρ = ∫⁻ ω, g (ω.2.1, ω.2.2.1) ∂mu1 T ρ := by
  rw [eigenpairLaw_def]
  exact lintegral_map hg ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.comp (measurable_snd.comp measurable_snd)))
instance instIsProbabilityMeasureEigenpairLaw (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    [∀ x, IsProbabilityMeasure (ρ x)] : IsProbabilityMeasure (eigenpairLaw T ρ) := by
  rw [eigenpairLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).aemeasurable).mpr inferInstance
end SpectralMeasures

section Localization
variable {Λ : Type*} [Fintype Λ]

/-- Eigenvector localization set `{φ ∈ UnitSphere Λ | ∃ x, ∀ y, |φ y| ≤ η x y}`. -/
def locSet (η : Λ → Λ → ℝ) : Set (UnitSphere Λ) :=
  {φ : UnitSphere Λ | ∃ x : Λ, ∀ y : Λ, |(φ : EuclideanSpace ℝ Λ) y| ≤ η x y}
theorem locSet_def (η : Λ → Λ → ℝ) :
    locSet η = {φ : UnitSphere Λ | ∃ x : Λ, ∀ y : Λ, |(φ : EuclideanSpace ℝ Λ) y| ≤ η x y} := by
  rfl
@[simp, grind =] theorem mem_locSet_iff {η : Λ → Λ → ℝ} {φ : UnitSphere Λ} :
    φ ∈ locSet η ↔ ∃ x : Λ, ∀ y : Λ, |(φ : EuclideanSpace ℝ Λ) y| ≤ η x y := by rfl
@[grind =] theorem neg_mem_locSet_iff {η : Λ → Λ → ℝ} {φ : UnitSphere Λ} :
    -φ ∈ locSet η ↔ φ ∈ locSet η := by
  simp only [mem_locSet_iff, coe_neg_sphere, PiLp.neg_apply, abs_neg]
theorem isClosed_locSet (η : Λ → Λ → ℝ) : IsClosed (locSet η) := by
  have heq : locSet η =
      ⋃ x : Λ, ⋂ y : Λ, {φ : UnitSphere Λ | |(φ : EuclideanSpace ℝ Λ) y| ≤ η x y} := by
    ext φ; simp [mem_locSet_iff]
  rw [heq]; exact isClosed_iUnion_of_finite fun x ↦ isClosed_iInter fun y ↦
    isClosed_le (continuous_abs.comp ((PiLp.continuous_apply 2 _ y).comp continuous_subtype_val))
      continuous_const
theorem measurableSet_locSet (η : Λ → Λ → ℝ) : MeasurableSet (locSet η) :=
  (isClosed_locSet η).measurableSet

/-- Worst-case deleted-site resolvent tail probability `α^η` at spectral parameter `lam`. -/
noncomputable def resolventTailSup [DecidableEq Λ] (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    (η : Λ → Λ → ℝ) (lam : ℝ) : ℝ≥0∞ :=
  ⨆ x : Λ, deletedLaw ρ x {w : DeletedPotential Λ x | ∃ y : Λ,
    |(zeroedMatrix T (extendPotential w 0) x - lam • 1)⁻¹ x y| >
      η x y * ‖Matrix.resolventColVec (zeroedMatrix T (extendPotential w 0) x) x lam‖}
theorem resolventTailSup_def [DecidableEq Λ] (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    (η : Λ → Λ → ℝ) (lam : ℝ) :
    resolventTailSup T ρ η lam = ⨆ x : Λ, deletedLaw ρ x {w : DeletedPotential Λ x | ∃ y : Λ,
      |(zeroedMatrix T (extendPotential w 0) x - lam • 1)⁻¹ x y| >
        η x y * ‖Matrix.resolventColVec (zeroedMatrix T (extendPotential w 0) x) x lam‖} := by rfl
theorem deletedLaw_le_resolventTailSup [DecidableEq Λ] (T : Matrix Λ Λ ℝ) (ρ : Λ → Measure ℝ)
    (η : Λ → Λ → ℝ) (lam : ℝ) (x : Λ) :
    deletedLaw ρ x {w : DeletedPotential Λ x | ∃ y : Λ,
      |(zeroedMatrix T (extendPotential w 0) x - lam • 1)⁻¹ x y| >
        η x y * ‖Matrix.resolventColVec (zeroedMatrix T (extendPotential w 0) x) x lam‖} ≤
      resolventTailSup T ρ η lam := by
  rw [resolventTailSup_def]; exact le_iSup (fun z : Λ ↦ deletedLaw ρ z
    {w : DeletedPotential Λ z | ∃ y : Λ,
      |(zeroedMatrix T (extendPotential w 0) z - lam • 1)⁻¹ z y| >
        η z y * ‖Matrix.resolventColVec (zeroedMatrix T (extendPotential w 0) z) z lam‖}) x

theorem measurableSet_resolventTailEvent [DecidableEq Λ] (T : Matrix Λ Λ ℝ) (η : Λ → Λ → ℝ)
    (lam : ℝ) (x : Λ) :
    MeasurableSet {w : DeletedPotential Λ x | ∃ y : Λ,
      |(zeroedMatrix T (extendPotential w 0) x - lam • 1)⁻¹ x y| >
        η x y * ‖Matrix.resolventColVec (zeroedMatrix T (extendPotential w 0) x) x lam‖} := by
  have hB : Measurable (fun w : DeletedPotential Λ x ↦
      (zeroedMatrix T (extendPotential w 0) x, lam)) :=
    ((measurable_zeroedMatrix T x).comp
      ((measurable_extendPotential x).comp (measurable_id.prodMk measurable_const))).prodMk
      measurable_const
  convert MeasurableSet.iUnion fun y : Λ ↦ measurableSet_lt
    ((measurable_const (a := η x y)).mul
      (continuous_norm.measurable.comp ((Matrix.measurable_resolventColVec x).comp hB)))
    (continuous_abs.measurable.comp
      ((Matrix.measurable_apply (i := x) (j := y)).comp
        (Matrix.measurable_inv_sub_smul_one.comp hB))) using 1
  ext w; simp [gt_iff_lt]
end Localization

end Papers.arxiv_2406_07035
