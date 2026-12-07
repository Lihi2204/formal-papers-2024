module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Alvise Sommariva,
   Marco Vianello, "Unisolvence of random Kansa collocation by Thin-Plate Splines for the
   Poisson equation", arXiv:2403.06646 (v2), https://arxiv.org/abs/2403.06646v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.Logarithmic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2403_06646.BaseCases
public import Papers.arxiv_2403_06646.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Inductive Nonsingularity for Random TPS-Kansa Collocation

This module proves under standard Lean axioms the inductive step ($N \ge 3 \to N + 1$) and
complete strong induction ($N = n + m \ge 2$) showing that the singular configuration set of
unsymmetric Thin-Plate Spline (TPS) Kansa collocation matrices for the 2D Poisson equation with
Dirichlet boundary conditions on planar domains with real-analytic boundary (`arXiv:2403.06646v2`)
has zero reference Lebesgue measure:

1. **Interior node inductive branch (`volume_singularConfigSet_succ_left`)**: adding an interior
   node preserves zero reference measure of `singularConfigSet D ν` when $n' \ge 1$.
2. **Boundary node inductive branch (`volume_singularConfigSet_succ_right`)**: adding a boundary
   node preserves zero reference measure of `singularConfigSet D ν` when $m' \ge 1$.
3. **Complete strong induction (`volume_singularConfigSet_eq_zero`)**: combining the $N = 2$ and
   $N = 3$ base cases from `Papers/arxiv_2403_06646/BaseCases.lean` with both inductive branches
   yields `domainConfigMeasure D n m (singularConfigSet D ν n m) = 0` for all $n + m \ge 2$.

## Main declarations

* `Papers.arxiv_2403_06646.volume_singularConfigSet_succ_left`
* `Papers.arxiv_2403_06646.volume_singularConfigSet_succ_right`
* `Papers.arxiv_2403_06646.volume_singularConfigSet_eq_zero`

## Source correspondence

`main.tex` (`arXiv:2403.06646v2`, Section 2, Theorem 1 induction).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Laplacian Matrix

namespace Papers.arxiv_2403_06646

/-! ### 1. Planar Geometry, Measure, and Index-Permutation Helpers -/

private noncomputable def unitVec0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

private lemma norm_unitVec0 : ‖unitVec0‖ = 1 := by
  simp [unitVec0]

private lemma restrict_Ω_measure_eq_zero (D : AnalyticBoundaryDomain)
    {P : EuclideanSpace ℝ (Fin 2) → Prop}
    (hvol : MeasureTheory.volume {x ∈ D.Ω | P x} = 0) :
    (MeasureTheory.volume.restrict D.Ω) {x | P x} = 0 := by
  rw [MeasureTheory.Measure.restrict_apply' D.isOpen_Ω.measurableSet, Set.inter_comm]
  exact hvol

private lemma restrict_Ioo_measure_eq_zero (D : AnalyticBoundaryDomain)
    {P : ℝ → Prop}
    (hvol : MeasureTheory.volume {t ∈ Set.Ioo D.a D.b | P t} = 0) :
    (MeasureTheory.volume.restrict (Set.Ioo D.a D.b)) {t | P t} = 0 := by
  rw [MeasureTheory.Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm]
  exact hvol

private lemma prod_null_of_ae_snd_slice_null
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β}
    [MeasureTheory.SigmaFinite μ] [MeasureTheory.SigmaFinite ν]
    {E : Set (α × β)} (hE : MeasurableSet E)
    (hslice : ∀ᵐ y ∂ν, μ {x | (x, y) ∈ E} = 0) :
    (μ.prod ν) E = 0 := by
  have hswap : (μ.prod ν) E = (ν.prod μ) (Prod.swap ⁻¹' E) := by
    rw [← MeasureTheory.Measure.prod_swap,
      MeasureTheory.Measure.map_apply measurable_swap hE]
  rw [hswap]
  exact MeasureTheory.Measure.prod_null_of_ae_slice_null
    (hE.preimage measurable_swap) hslice

private lemma pi_eval_compl_restrict_eq_zero {α : Type*} [MeasureSpace α]
    {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ]
    {U : Set α} (hU : MeasurableSet U) (hμ : μ ≪ MeasureTheory.volume.restrict U)
    (k : ℕ) (i : Fin k) :
    (MeasureTheory.Measure.pi fun _ : Fin k ↦ μ)
      ((fun x : Fin k → α ↦ x i) ⁻¹' Uᶜ) = 0 := by
  refine MeasureTheory.Measure.pi_eval_preimage_null (fun _ : Fin k ↦ μ) (i := i) (hμ ?_)
  rw [MeasureTheory.Measure.restrict_apply' hU, Set.compl_inter_self, measure_empty]

private lemma ae_mem_pi_restrict {α : Type*} [MeasureSpace α]
    [MeasureTheory.SigmaFinite (MeasureTheory.volume : MeasureTheory.Measure α)]
    (U : Set α) (hU : MeasurableSet U) (k : ℕ) :
    ∀ᵐ x : Fin k → α ∂(MeasureTheory.Measure.pi fun _ : Fin k ↦ MeasureTheory.volume.restrict U),
      ∀ i, x i ∈ U := by
  rw [ae_iff]
  have hsub : {x : Fin k → α | ¬ ∀ i, x i ∈ U} ⊆ ⋃ i : Fin k, (fun x : Fin k → α ↦ x i) ⁻¹' Uᶜ := by
    intro x hx; push Not at hx; rcases hx with ⟨i, hi⟩; exact Set.mem_iUnion.mpr ⟨i, hi⟩
  exact measure_mono_null hsub (measure_iUnion_null fun i ↦
    pi_eval_compl_restrict_eq_zero hU MeasureTheory.Measure.AbsolutelyContinuous.rfl k i)

private lemma insertNth_last_same {n : ℕ} {α : Type*} (x : α) (f : Fin n → α) :
    Fin.insertNth (α := fun _ ↦ α) (Fin.last n) x f (Fin.last n) = x := by
  simp

@[simp]
private lemma insertNth_last_castSucc {n : ℕ} {α : Type*} (x : α) (f : Fin n → α) (i : Fin n) :
    Fin.insertNth (α := fun _ ↦ α) (Fin.last n) x f i.castSucc = f i := by
  rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]

private def equivAddTwo (k : ℕ) : Fin (k + 2) ≃ Fin 2 ⊕ Fin k where
  toFun := Fin.cases (Sum.inl 0) (Fin.cases (Sum.inl 1) Sum.inr)
  invFun := Sum.elim (Fin.cases 0 fun _ ↦ 1) (Fin.succ ∘ Fin.succ)
  left_inv := Fin.cases rfl (Fin.cases rfl fun _ ↦ rfl)
  right_inv x := by
    rcases x with a | j
    · rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;> rfl
    · rfl

@[simp]
private lemma equivAddTwo_one (k : ℕ) : equivAddTwo k 1 = Sum.inl 1 := by
  have h1 : (1 : Fin (k + 2)) = Fin.succ 0 := Fin.ext (by simp)
  simp only [equivAddTwo, Equiv.coe_fn_mk]; rw [h1, Fin.cases_succ, Fin.cases_zero]

private def equivSumOptionOption (α : Type*) : Fin 2 ⊕ α ≃ Option (Option α) where
  toFun := Sum.elim (Fin.cases none fun _ ↦ some none) (some ∘ some)
  invFun
    | none => Sum.inl 0
    | some none => Sum.inl 1
    | some (some a) => Sum.inr a
  left_inv := by
    rintro (a | a)
    · rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;> rfl
    · rfl
  right_inv := by rintro (_ | _ | a) <;> rfl

@[simp]
private lemma equivSumOptionOption_inl_one (α : Type*) :
    equivSumOptionOption α (Sum.inl 1) = some none := by
  have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
  simp only [equivSumOptionOption, Equiv.coe_fn_mk, Sum.elim_inl]; rw [h1, Fin.cases_succ]

private def equivFinAddTwoAt (m₀ : ℕ) (ℓ : Fin (m₀ + 1)) : Fin 2 ⊕ Fin m₀ ≃ Fin (m₀ + 2) :=
  (equivSumOptionOption (Fin m₀)).trans
    { toFun := fun x ↦ x.elim (Fin.last (m₀ + 1)) (Fin.castSucc ∘ (finSuccEquiv' ℓ).symm)
      invFun := fun k ↦ (finSuccEquiv' (Fin.last (m₀ + 1)) k).map (finSuccEquiv' ℓ)
      left_inv := by
        rintro (_ | _ | j)
        · simp
        · simp [finSuccEquiv'_last_apply_castSucc]
        · simp [finSuccEquiv'_last_apply_castSucc]
      right_inv := fun k ↦ by
        dsimp only
        rcases h : finSuccEquiv' (Fin.last (m₀ + 1)) k with _ | k'
        · exact finSuccEquiv'_eq_none.mp h
        · dsimp only [Option.map_some, Option.elim_some, Function.comp_apply]
          rw [(finSuccEquiv' ℓ).symm_apply_apply]
          have hk := finSuccEquiv'_eq_some.mp h
          rw [Fin.succAbove_last] at hk
          exact hk.symm }

private def permLeft (n₀ m : ℕ) : Fin ((n₀ + m) + 2) ≃ Fin (n₀ + 2) ⊕ Fin m :=
  (equivAddTwo (n₀ + m)).trans
    ((Equiv.sumCongr (Equiv.refl (Fin 2)) finSumFinEquiv.symm).trans
      ((Equiv.sumAssoc (Fin 2) (Fin n₀) (Fin m)).symm.trans
        (Equiv.sumCongr (equivFinAddTwoAt n₀ (Fin.last n₀)) (Equiv.refl (Fin m)))))

@[simp]
private lemma permLeft_zero (n₀ m : ℕ) : permLeft n₀ m 0 = Sum.inl (Fin.last (n₀ + 1)) := by
  simp [permLeft, equivAddTwo, equivFinAddTwoAt, equivSumOptionOption]

@[simp]
private lemma permLeft_one (n₀ m : ℕ) : permLeft n₀ m 1 = Sum.inl (Fin.last n₀).castSucc := by
  simp [permLeft, equivFinAddTwoAt]

@[simp]
private lemma permLeft_castAdd (n₀ m : ℕ) (j : Fin n₀) :
    permLeft n₀ m (Fin.castAdd m j).succ.succ = Sum.inl j.castSucc.castSucc := by
  simp [permLeft, equivAddTwo, equivFinAddTwoAt, equivSumOptionOption]

@[simp]
private lemma permLeft_natAdd (n₀ m : ℕ) (h : Fin m) :
    permLeft n₀ m (Fin.natAdd n₀ h).succ.succ = Sum.inr h := by
  simp [permLeft, equivAddTwo, equivFinAddTwoAt, equivSumOptionOption]

private def permRight (n m₀ : ℕ) (ℓ : Fin (m₀ + 1)) :
    Fin ((n + m₀) + 2) ≃ Fin n ⊕ Fin (m₀ + 2) :=
  (equivAddTwo (n + m₀)).trans
    ((Equiv.sumCongr (Equiv.refl (Fin 2)) finSumFinEquiv.symm).trans
      ((Equiv.sumAssoc (Fin 2) (Fin n) (Fin m₀)).symm.trans
        ((Equiv.sumCongr (Equiv.sumComm (Fin 2) (Fin n)) (Equiv.refl (Fin m₀))).trans
          ((Equiv.sumAssoc (Fin n) (Fin 2) (Fin m₀)).trans
            (Equiv.sumCongr (Equiv.refl (Fin n)) (equivFinAddTwoAt m₀ ℓ))))))

@[simp]
private lemma permRight_zero (n m₀ : ℕ) (ℓ : Fin (m₀ + 1)) :
    permRight n m₀ ℓ 0 = Sum.inr (Fin.last (m₀ + 1)) := by
  simp [permRight, equivAddTwo, equivFinAddTwoAt, equivSumOptionOption]

@[simp]
private lemma permRight_one (n m₀ : ℕ) (ℓ : Fin (m₀ + 1)) :
    permRight n m₀ ℓ 1 = Sum.inr ℓ.castSucc := by
  simp [permRight, equivFinAddTwoAt]

@[simp]
private lemma permRight_castAdd (n m₀ : ℕ) (ℓ : Fin (m₀ + 1)) (i : Fin n) :
    permRight n m₀ ℓ (Fin.castAdd m₀ i).succ.succ = Sum.inl i := by
  simp [permRight, equivAddTwo, equivFinAddTwoAt, equivSumOptionOption]

@[simp]
private lemma permRight_natAdd (n m₀ : ℕ) (ℓ : Fin (m₀ + 1)) (j : Fin m₀) :
    permRight n m₀ ℓ (Fin.natAdd n j).succ.succ = Sum.inr (ℓ.succAbove j).castSucc := by
  simp [permRight, equivAddTwo, equivFinAddTwoAt, equivSumOptionOption]

private lemma eq_borderedMatrix_of_corners {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
    (w : ℝ) (h00 : A 0 0 = 0) (h11 : A 1 1 = 0) (h01 : A 0 1 = w) (h10 : A 1 0 = w) :
    A = borderedMatrix (borderedMatrix A 0) w := by
  ext r c
  simp only [borderedMatrix_apply]
  split_ifs with hdiag hoff
  · rcases hdiag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  · rcases hoff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  · rfl

private lemma submatrixTail_permLeft (ν n₀ m : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) (P_prev : Fin (n₀ + 1) → EuclideanSpace ℝ (Fin 2))
    (Q : Fin m → EuclideanSpace ℝ (Fin 2)) :
    (submatrixTail ((kansaMatrix ν ((Fin.last (n₀ + 1)).insertNth p P_prev) Q).submatrix
        (permLeft n₀ m) (permLeft n₀ m))).det =
      (kansaMatrix ν (fun j : Fin n₀ ↦ P_prev j.castSucc) Q).det := by
  have hsub : submatrixTail ((kansaMatrix ν ((Fin.last (n₀ + 1)).insertNth p P_prev) Q).submatrix
        (permLeft n₀ m) (permLeft n₀ m)) =
      (kansaMatrix ν (fun j : Fin n₀ ↦ P_prev j.castSucc) Q).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext u v
    obtain ⟨ju | hu, rfl⟩ := finSumFinEquiv.surjective u <;>
      obtain ⟨jv | hv, rfl⟩ := finSumFinEquiv.surjective v <;>
      simp [kansaMatrix_inl_inl, kansaMatrix_inl_inr, kansaMatrix_inr_inl, kansaMatrix_inr_inr]
  rw [hsub, Matrix.det_submatrix_equiv_self]

private lemma submatrixTail_permRight (ν n m₀ : ℕ) (ℓ : Fin (m₀ + 1))
    (P : Fin n → EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (Q_prev : Fin (m₀ + 1) → EuclideanSpace ℝ (Fin 2)) :
    (submatrixTail ((kansaMatrix ν P ((Fin.last (m₀ + 1)).insertNth q Q_prev)).submatrix
        (permRight n m₀ ℓ) (permRight n m₀ ℓ))).det =
      (kansaMatrix ν P (fun j : Fin m₀ ↦ Q_prev (ℓ.succAbove j))).det := by
  have hsub : submatrixTail ((kansaMatrix ν P ((Fin.last (m₀ + 1)).insertNth q Q_prev)).submatrix
        (permRight n m₀ ℓ) (permRight n m₀ ℓ)) =
      (kansaMatrix ν P (fun j : Fin m₀ ↦ Q_prev (ℓ.succAbove j))).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext u v
    obtain ⟨iu | ju, rfl⟩ := finSumFinEquiv.surjective u <;>
      obtain ⟨iv | jv, rfl⟩ := finSumFinEquiv.surjective v <;>
      simp [kansaMatrix_inl_inl, kansaMatrix_inl_inr, kansaMatrix_inr_inl, kansaMatrix_inr_inr]
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-! ### 2. Bordered Determinant Non-Cancellation and Interval-Endpoint Helpers -/

private lemma analyticAt_borderedMatrix_const
    {k : ℕ} {M₀ : ℝ → Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ}
    (hM₀ : ∀ r c, AnalyticAt ℝ (fun h ↦ M₀ h r c) 0) (cval : ℝ) :
    AnalyticAt ℝ (fun h ↦ (borderedMatrix (M₀ h) cval).det) 0 := by
  refine analyticAt_det_of_entries fun r c ↦ ?_
  by_cases h00 : (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 1)
  · have hcongr : (fun h ↦ borderedMatrix (M₀ h) cval r c) = fun _ ↦ 0 := by
      ext h; simp [borderedMatrix_apply, h00]
    rw [hcongr]; exact analyticAt_const
  · by_cases h01 : (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 0)
    · have hcongr : (fun h ↦ borderedMatrix (M₀ h) cval r c) = fun _ ↦ cval := by
        ext h; simp [borderedMatrix_apply, h00, h01]
      rw [hcongr]; exact analyticAt_const
    · have hcongr : (fun h ↦ borderedMatrix (M₀ h) cval r c) = fun h ↦ M₀ h r c := by
        ext h; simp [borderedMatrix_apply, h00, h01]
      rw [hcongr]; exact hM₀ r c

private lemma not_eventually_det_bordered_eq_zero
    {k m₀ : ℕ} {M₀ : ℝ → Matrix (Fin (m₀ + 2)) (Fin (m₀ + 2)) ℝ}
    (hM₀ : ∀ r c, AnalyticAt ℝ (fun h ↦ M₀ h r c) 0)
    {d₀ : ℝ} (hd₀ : d₀ ≠ 0) (htail : ∀ h, (submatrixTail (M₀ h)).det = d₀)
    {A B : ℝ → ℝ} (hA : AnalyticAt ℝ A 0) (hB : AnalyticAt ℝ B 0) (hA0 : A 0 ≠ 0)
    {w : ℝ → ℝ} (hw : ∀ h ≠ 0, w h = h ^ (2 * k) * (A h * Real.log |h| + B h)) :
    (¬ ∃ ε > 0, ∀ h ∈ Set.Ioo (0 : ℝ) ε, (borderedMatrix (M₀ h) (w h)).det = 0) ∧
    (¬ ∃ ε > 0, ∀ h ∈ Set.Ioo (-ε) 0, (borderedMatrix (M₀ h) (w h)).det = 0) := by
  let α₁ : ℝ → ℝ := fun h ↦ ((borderedMatrix (M₀ h) 1).det - (borderedMatrix (M₀ h) (-1)).det) / 2
  let α₀ : ℝ → ℝ := fun h ↦ (borderedMatrix (M₀ h) 0).det
  have hα₁ : AnalyticAt ℝ α₁ 0 :=
    ((analyticAt_borderedMatrix_const hM₀ 1).sub
      (analyticAt_borderedMatrix_const hM₀ (-1))).div_const (c := 2)
  have hα₀ : AnalyticAt ℝ α₀ 0 := analyticAt_borderedMatrix_const hM₀ 0
  let C : ℝ → ℝ := fun h ↦ α₁ h / d₀
  let D : ℝ → ℝ := fun h ↦ α₀ h / d₀
  have hC : AnalyticAt ℝ C 0 := hα₁.div_const (c := d₀)
  have hD : AnalyticAt ℝ D 0 := hα₀.div_const (c := d₀)
  have hquad_of_det : ∀ h ≠ 0, (borderedMatrix (M₀ h) (w h)).det = 0 →
      (h ^ (2 * k) * (A h * Real.log |h| + B h)) ^ 2 =
        C h * (h ^ (2 * k) * (A h * Real.log |h| + B h)) + D h := by
    intro h hh hdet
    have hq : -d₀ * (w h) ^ 2 + α₁ h * (w h) + α₀ h = 0 := by
      have hdet' := hdet
      rw [det_bordered_eq_quadratic, htail h] at hdet'
      dsimp only [α₁, α₀]
      linear_combination hdet'
    rw [← hw h hh]
    dsimp only [C, D]
    field_simp [hd₀]
    linear_combination -hq
  have hnc := AnalyticAt.not_eventually_quadratic_log_abs (k := k) hA hB hC hD hA0
  refine ⟨fun ⟨ε, hε, hvan⟩ ↦ hnc.1 ⟨ε, hε, fun h hh ↦ hquad_of_det h hh.1.ne' (hvan h hh)⟩,
    fun ⟨ε, hε, hvan⟩ ↦ hnc.2 ⟨ε, hε, fun h hh ↦ hquad_of_det h hh.2.ne (hvan h hh)⟩⟩

private lemma tpsKernel_curve_shift_eq {ν : ℕ} (hν : 1 ≤ ν)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ h : ℝ) :
    let η : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ dslope γ t₀ (t₀ + u)
    tpsKernel ν (γ (t₀ + h)) (γ t₀) =
      h ^ (2 * ν) * ((‖η h‖ ^ 2) ^ ν * Real.log |h| +
        (1 / 2 : ℝ) * (‖η h‖ ^ 2) ^ ν * Real.log (‖η h‖ ^ 2)) := by
  intro η
  have hdiff : γ (t₀ + h) - γ t₀ = h • η h := by
    simpa [η, add_sub_cancel_left] using (sub_smul_dslope γ t₀ (t₀ + h)).symm
  rw [tpsKernel_apply, hdiff, norm_smul, Real.norm_eq_abs]
  rcases eq_or_ne h 0 with rfl | hh
  · have h2ν : 2 * ν ≠ 0 := by omega
    simp [h2ν]
  · rcases eq_or_ne ‖η h‖ 0 with hη | hη
    · have h2ν : 2 * ν ≠ 0 := by omega
      have hν0 : ν ≠ 0 := by omega
      simp [hη, h2ν, hν0]
    · have habs_pos : 0 < |h| := abs_pos.mpr hh
      have hpow_h : |h| ^ (2 * ν) = h ^ (2 * ν) := by rw [pow_mul, sq_abs, ← pow_mul]
      have hpow_η : ‖η h‖ ^ (2 * ν) = (‖η h‖ ^ 2) ^ ν := by rw [← pow_mul, mul_comm 2 ν]
      have hlog_sq : Real.log (‖η h‖ ^ 2) = 2 * Real.log ‖η h‖ := by
        rw [sq, Real.log_mul hη hη]; ring
      rw [mul_pow, hpow_h, hpow_η, Real.log_mul habs_pos.ne' hη, hlog_sq]
      ring

private lemma exists_Ioo_endpoint_in_mem
    {E : Type*} {a b : ℝ} {γ : ℝ → E} {T : Set E}
    (hSt_fin : {s ∈ Set.Ioo a b | γ s ∈ T}.Finite)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo a b \ {s ∈ Set.Ioo a b | γ s ∈ T})
    (ht_mem : ∃ t₀ ∈ Set.Ioo a b, γ t₀ ∈ T) :
    let W := Set.Ioo a b \ {s ∈ Set.Ioo a b | γ s ∈ T}
    ∃ t_star ∈ Set.Ioo a b, ∃ ε > 0, γ t_star ∈ T ∧
      ((∀ h ∈ Set.Ioo (0 : ℝ) ε, t_star + h ∈ connectedComponentIn W s₀) ∨
        (∀ h ∈ Set.Ioo (-ε) 0, t_star + h ∈ connectedComponentIn W s₀)) := by
  intro W
  let C : Set ℝ := connectedComponentIn W s₀
  have hW_open : IsOpen W := isOpen_Ioo.sdiff hSt_fin.isClosed
  have hC_open : IsOpen C := hW_open.connectedComponentIn
  have hC_sub : C ⊆ W := connectedComponentIn_subset W s₀
  have hs₀_C : s₀ ∈ C := mem_connectedComponentIn hs₀
  have hC_ne : C.Nonempty := ⟨s₀, hs₀_C⟩
  have hC_bddBelow : BddBelow C := ⟨a, fun x hx ↦ (hC_sub hx).1.1.le⟩
  have hC_bddAbove : BddAbove C := ⟨b, fun x hx ↦ (hC_sub hx).1.2.le⟩
  let u : ℝ := sInf C
  let v : ℝ := sSup C
  have hau : a ≤ u := le_csInf hC_ne fun x hx ↦ (hC_sub hx).1.1.le
  have hvb : v ≤ b := csSup_le hC_ne fun x hx ↦ (hC_sub hx).1.2.le
  have hus₀ : u < s₀ := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC_open s₀ hs₀_C
    linarith [csInf_le hC_bddBelow (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ))]
  have hs₀v : s₀ < v := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC_open s₀ hs₀_C
    linarith [le_csSup hC_bddAbove (hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ))]
  have hIoo_C : Set.Ioo u v ⊆ C := fun z hz ↦ by
    obtain ⟨x, hxC, hxz⟩ := exists_lt_of_csInf_lt hC_ne hz.1
    obtain ⟨y, hyC, hzy⟩ := exists_lt_of_lt_csSup hC_ne hz.2
    exact isPreconnected_connectedComponentIn.ordConnected.out hxC hyC ⟨hxz.le, hzy.le⟩
  have hu_nW : u ∉ W := fun huW ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open u huW
    obtain ⟨x, hxC, hxu⟩ := exists_lt_of_csInf_lt hC_ne (lt_add_of_pos_right u (half_pos hδ))
    have hx_ball : x ∈ Metric.ball u δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hC_bddBelow hxC))]
      linarith
    have hmem : u - δ / 2 ∈ C := ((connectedComponentIn_eq hxC) ▸
      (convex_ball u δ).isPreconnected.subset_connectedComponentIn hx_ball hball) (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    linarith [csInf_le hC_bddBelow hmem]
  have hv_nW : v ∉ W := fun hvW ↦ by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open v hvW
    obtain ⟨y, hyC, hvy⟩ := exists_lt_of_lt_csSup hC_ne (sub_lt_self v (half_pos hδ))
    have hy_ball : y ∈ Metric.ball v δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (le_csSup hC_bddAbove hyC))]
      linarith
    have hmem : v + δ / 2 ∈ C := ((connectedComponentIn_eq hyC) ▸
      (convex_ball v δ).isPreconnected.subset_connectedComponentIn hy_ball hball) (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    linarith [le_csSup hC_bddAbove hmem]
  have huv : 0 < v - u := sub_pos.mpr (lt_trans hus₀ hs₀v)
  by_cases hu_Ioo : u ∈ Set.Ioo a b
  · exact ⟨u, hu_Ioo, v - u, huv, by_contra fun hneT ↦ hu_nW ⟨hu_Ioo, fun hmem ↦ hneT hmem.2⟩,
      Or.inl fun h hh ↦ hIoo_C ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩
  · have hu_eq : u = a := ((eq_or_lt_of_le hau).resolve_right
      fun hau' ↦ hu_Ioo ⟨hau', lt_trans hus₀ (hC_sub hs₀_C).1.2⟩).symm
    by_cases hv_Ioo : v ∈ Set.Ioo a b
    · exact ⟨v, hv_Ioo, v - u, huv, by_contra fun hneT ↦ hv_nW ⟨hv_Ioo, fun hmem ↦ hneT hmem.2⟩,
        Or.inr fun h hh ↦ hIoo_C ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩
    · have hv_eq : v = b := (eq_or_lt_of_le hvb).resolve_right
        fun hvb' ↦ hv_Ioo ⟨lt_trans (hC_sub hs₀_C).1.1 hs₀v, hvb'⟩
      obtain ⟨t₀, ht₀_Ioo, ht₀_T⟩ := ht_mem
      exact ((hC_sub (hIoo_C ⟨hu_eq ▸ ht₀_Ioo.1, hv_eq ▸ ht₀_Ioo.2⟩)).2 ⟨ht₀_Ioo, ht₀_T⟩).elim

/-! ### 3. Inductive Step ($N \ge 3 \to N + 1$) and Complete Induction ($N \ge 2$) -/

private lemma exists_interior_det_ne_zero_of_prev
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) {n₀ m : ℕ}
    {P_prev : Fin (n₀ + 1) → EuclideanSpace ℝ (Fin 2)} {t : Fin m → ℝ}
    (hP_Ω : ∀ i, P_prev i ∈ D.Ω)
    (ht_Ioo : ∀ h, t h ∈ Set.Ioo D.a D.b)
    (hP_distinct : ∀ j : Fin n₀, P_prev j.castSucc ≠ P_prev (Fin.last n₀))
    (hprev_det : (kansaMatrix ν (fun j : Fin n₀ ↦ P_prev j.castSucc)
      (fun h ↦ D.γ (t h))).det ≠ 0) :
    ∃ p ∈ D.Ω \ Set.range P_prev,
      (kansaMatrix ν ((Fin.last (n₀ + 1)).insertNth p P_prev)
        (fun h ↦ D.γ (t h))).det ≠ 0 := by
  by_contra hall
  push Not at hall
  let Q : Fin m → EuclideanSpace ℝ (Fin 2) := fun h ↦ D.γ (t h)
  let P_last : EuclideanSpace ℝ (Fin 2) := P_prev (Fin.last n₀)
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun h ↦ P_last + h • unitVec0
  have hx_an : AnalyticAt ℝ x 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  let M : ℝ → Matrix (Fin ((n₀ + m) + 2)) (Fin ((n₀ + m) + 2)) ℝ := fun h ↦
    (kansaMatrix ν ((Fin.last (n₀ + 1)).insertNth (x h) P_prev) Q).submatrix
      (permLeft n₀ m) (permLeft n₀ m)
  let M₀ : ℝ → Matrix (Fin ((n₀ + m) + 2)) (Fin ((n₀ + m) + 2)) ℝ := fun h ↦
    borderedMatrix (M h) 0
  have hQ_ne : ∀ k : Fin m, P_last ≠ Q k := fun k ↦
    D.ne_of_mem_Ω_of_mem_Icc (hP_Ω (Fin.last n₀)) (Set.Ioo_subset_Icc_self (ht_Ioo k))
  have hM₀_an : ∀ r c, AnalyticAt ℝ (fun h ↦ M₀ h r c) 0 := by
    intro r c
    refine Fin.cases ?_ (Fin.cases ?_ fun a ↦ ?_) r <;>
      refine Fin.cases ?_ (Fin.cases ?_ fun b ↦ ?_) c
    · simpa [M₀] using analyticAt_const
    · simpa [M₀] using analyticAt_const
    · obtain ⟨j | k, rfl⟩ := finSumFinEquiv.surjective b
      · simp only [M₀, borderedMatrix_succ_succ_right, M, Matrix.submatrix_apply, permLeft_zero,
          finSumFinEquiv_apply_left, permLeft_castAdd, kansaMatrix_inl_inl, insertNth_last_same,
          insertNth_last_castSucc]
        exact ((analyticOnNhd_tpsLaplacianKernel hν (P_prev j.castSucc)) P_last
          (hP_distinct j).symm).comp_of_eq hx_an (by simp [x])
      · simp only [M₀, borderedMatrix_succ_succ_right, M, Matrix.submatrix_apply, permLeft_zero,
          finSumFinEquiv_apply_right, permLeft_natAdd, kansaMatrix_inl_inr, insertNth_last_same]
        exact ((analyticOnNhd_tpsLaplacianKernel hν (Q k)) P_last
          (hQ_ne k)).comp_of_eq hx_an (by simp [x])
    · simpa [M₀] using analyticAt_const
    · simpa [M₀] using analyticAt_const
    · obtain ⟨j | k, rfl⟩ := finSumFinEquiv.surjective b <;>
        simp [M₀, M, kansaMatrix_inl_inl, kansaMatrix_inl_inr, analyticAt_const]
    · obtain ⟨j | k, rfl⟩ := finSumFinEquiv.surjective a
      · simp only [M₀, borderedMatrix_succ_succ_left, M, Matrix.submatrix_apply, permLeft_zero,
          finSumFinEquiv_apply_left, permLeft_castAdd, kansaMatrix_inl_inl, insertNth_last_same,
          insertNth_last_castSucc]
        simp_rw [tpsLaplacianKernel_symm ν (P_prev j.castSucc)]
        exact ((analyticOnNhd_tpsLaplacianKernel hν (P_prev j.castSucc)) P_last
          (hP_distinct j).symm).comp_of_eq hx_an (by simp [x])
      · simp only [M₀, borderedMatrix_succ_succ_left, M, Matrix.submatrix_apply, permLeft_zero,
          finSumFinEquiv_apply_right, permLeft_natAdd, kansaMatrix_inr_inl, insertNth_last_same]
        simp_rw [tpsKernel_symm ν (Q k)]
        exact ((analyticOnNhd_tpsKernel hν (Q k)) P_last
          (hQ_ne k)).comp_of_eq hx_an (by simp [x])
    · obtain ⟨j | k, rfl⟩ := finSumFinEquiv.surjective a <;>
        simp [M₀, M, kansaMatrix_inl_inl, kansaMatrix_inr_inl, analyticAt_const]
    · obtain ⟨ja | ka, rfl⟩ := finSumFinEquiv.surjective a <;>
        obtain ⟨jb | kb, rfl⟩ := finSumFinEquiv.surjective b <;>
        simp [M₀, M, kansaMatrix_inl_inl, kansaMatrix_inl_inr, kansaMatrix_inr_inl,
          kansaMatrix_inr_inr, analyticAt_const]
  let d₀ : ℝ := (kansaMatrix ν (fun j : Fin n₀ ↦ P_prev j.castSucc) Q).det
  have htail : ∀ h, (submatrixTail (M₀ h)).det = d₀ := fun h ↦ by
    have hsub : submatrixTail (M₀ h) = submatrixTail (M h) := by ext u v; simp [M₀]
    rw [hsub]; exact submatrixTail_permLeft ν n₀ m (x h) P_prev Q
  have hM_eq : ∀ h, M h = borderedMatrix (M₀ h) (tpsLaplacianKernel ν (x h) P_last) := fun h ↦
    eq_borderedMatrix_of_corners (M h) (tpsLaplacianKernel ν (x h) P_last)
      (by simp [M, tpsLaplacianKernel_self]) (by simp [M, tpsLaplacianKernel_self])
      (by simp [M, P_last]) (by simp [M, P_last, tpsLaplacianKernel_symm])
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := Set.range P_prev \ {P_last}
  have hS₀_fin : S₀.Finite := (Set.finite_range P_prev).subset Set.sdiff_subset
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (D.isOpen_Ω.sdiff hS₀_fin.isClosed) P_last
    ⟨hP_Ω (Fin.last n₀), fun hmem ↦ hmem.2 (Set.mem_singleton P_last)⟩
  have hvan : ∀ h ∈ Set.Ioo (0 : ℝ) ε,
      (borderedMatrix (M₀ h) (tpsLaplacianKernel ν (x h) P_last)).det = 0 := by
    intro h hh
    have hx_ball : x h ∈ Metric.ball P_last ε := by
      rw [Metric.mem_ball, dist_eq_norm,
        show x h - P_last = h • unitVec0 from add_sub_cancel_left P_last _,
        norm_smul, Real.norm_eq_abs, abs_of_pos hh.1, norm_unitVec0, mul_one]
      exact hh.2
    have hx_in : x h ∈ D.Ω \ S₀ := hball hx_ball
    have hx_not_range : x h ∉ Set.range P_prev := fun hmem ↦ by
      by_cases heq : x h = P_last
      · have hsm : h • unitVec0 = 0 := add_left_cancel (heq.trans (add_zero P_last).symm)
        rcases smul_eq_zero.mp hsm with rfl | hv
        · exact lt_irrefl 0 hh.1
        · have hn := norm_unitVec0; simp [hv] at hn
      · exact hx_in.2 ⟨hmem, heq⟩
    have hdet0 := hall (x h) ⟨hx_in.1, hx_not_range⟩
    rw [← Matrix.det_submatrix_equiv_self (permLeft n₀ m)] at hdet0
    change (M h).det = 0 at hdet0
    rwa [← hM_eq h]
  have hA0 : (4 * (ν : ℝ) ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
  have hnc := not_eventually_det_bordered_eq_zero (k := ν - 1) hM₀_an hprev_det htail
    (A := fun _ ↦ 4 * (ν : ℝ) ^ 2) (B := fun _ ↦ 4 * (ν : ℝ))
    analyticAt_const analyticAt_const hA0
    (w := fun h ↦ tpsLaplacianKernel ν (x h) P_last) (fun h hh ↦ by
      have hnorm : ‖x h - P_last‖ = |h| := by
        rw [show x h - P_last = h • unitVec0 from add_sub_cancel_left P_last _,
          norm_smul, Real.norm_eq_abs, norm_unitVec0, mul_one]
      have hne_pt : x h ≠ P_last := by
        rw [← sub_ne_zero, ← norm_ne_zero_iff, hnorm]
        exact abs_ne_zero.mpr hh
      rw [tpsLaplacianKernel_of_ne ν hne_pt, hnorm,
        show |h| ^ (2 * (ν - 1)) = h ^ (2 * (ν - 1)) by rw [pow_mul, sq_abs, ← pow_mul]]
      ring)
  exact hnc.1 ⟨ε, hε, hvan⟩

private lemma analyticOnNhd_insertNth_left
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) {n₀ m : ℕ}
    (P_prev : Fin (n₀ + 1) → EuclideanSpace ℝ (Fin 2)) (t : Fin m → ℝ)
    (ht_Ioo : ∀ h, t h ∈ Set.Ioo D.a D.b) :
    AnalyticOnNhd ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        (kansaMatrix ν ((Fin.last (n₀ + 1)).insertNth p P_prev)
          (fun h ↦ D.γ (t h))).det)
      (D.Ω \ Set.range P_prev) := by
  intro p₀ hp₀
  refine analyticAt_det_of_entries fun u v ↦ ?_
  have hp₀_P : ∀ i : Fin (n₀ + 1), p₀ ≠ P_prev i := fun i heq ↦ hp₀.2 ⟨i, heq.symm⟩
  have hp₀_Q : ∀ h : Fin m, p₀ ≠ D.γ (t h) := fun h ↦
    D.ne_of_mem_Ω_of_mem_Icc hp₀.1 (Set.Ioo_subset_Icc_self (ht_Ioo h))
  rcases u with i | h <;> rcases v with j | k
  · simp only [kansaMatrix_inl_inl]
    rcases eq_or_ne i (Fin.last (n₀ + 1)) with rfl | hi <;>
      rcases eq_or_ne j (Fin.last (n₀ + 1)) with rfl | hj
    · simp only [insertNth_last_same, tpsLaplacianKernel_self]; exact analyticAt_const
    · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simp only [insertNth_last_same, insertNth_last_castSucc]
      exact (analyticOnNhd_tpsLaplacianKernel hν (P_prev j')) p₀ (hp₀_P j')
    · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      simp only [insertNth_last_same, insertNth_last_castSucc]
      simp_rw [tpsLaplacianKernel_symm ν (P_prev i')]
      exact (analyticOnNhd_tpsLaplacianKernel hν (P_prev i')) p₀ (hp₀_P i')
    · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simp only [insertNth_last_castSucc]; exact analyticAt_const
  · simp only [kansaMatrix_inl_inr]
    rcases eq_or_ne i (Fin.last (n₀ + 1)) with rfl | hi
    · simp only [insertNth_last_same]
      exact (analyticOnNhd_tpsLaplacianKernel hν (D.γ (t k))) p₀ (hp₀_Q k)
    · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      simp only [insertNth_last_castSucc]; exact analyticAt_const
  · simp only [kansaMatrix_inr_inl]
    rcases eq_or_ne j (Fin.last (n₀ + 1)) with rfl | hj
    · simp only [insertNth_last_same]
      simp_rw [tpsKernel_symm ν (D.γ (t h))]
      exact (analyticOnNhd_tpsKernel hν (D.γ (t h))) p₀ (hp₀_Q h)
    · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simp only [insertNth_last_castSucc]; exact analyticAt_const
  · simp only [kansaMatrix_inr_inr]; exact analyticAt_const

/-- Inductive step (interior node branch): if the $(n' - 1, m)$ singular configuration set has
zero reference measure, then the $(n' + 1, m)$ singular configuration set also has zero reference
measure whenever $n' \ge 1$. -/
theorem volume_singularConfigSet_succ_left
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) {n' m : ℕ} (hn' : 1 ≤ n')
    (hIH : domainConfigMeasure D (n' - 1) m (singularConfigSet D ν (n' - 1) m) = 0) :
    domainConfigMeasure D (n' + 1) m (singularConfigSet D ν (n' + 1) m) = 0 := by
  obtain ⟨n₀, rfl⟩ := Nat.exists_eq_add_of_le' hn'
  rw [Nat.add_sub_cancel, domainConfigMeasure_def] at hIH
  let μΩ := MeasureTheory.volume.restrict D.Ω
  let μI := MeasureTheory.volume.restrict (Set.Ioo D.a D.b)
  let πP : ∀ k : ℕ, MeasureTheory.Measure (Fin k → EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ MeasureTheory.Measure.pi fun _ : Fin k ↦ μΩ
  let πt := MeasureTheory.Measure.pi fun _ : Fin m ↦ μI
  have hIH_swap : (πt.prod (πP n₀))
      (Prod.swap ⁻¹' singularConfigSet D ν n₀ m) = 0 := by
    rw [← MeasureTheory.Measure.prod_swap,
      MeasureTheory.Measure.map_apply measurable_swap
        ((measurableSet_singularConfigSet D ν n₀ m).preimage measurable_swap)]
    simpa [Set.preimage_preimage] using hIH
  have hae_t_IH : ∀ᵐ t ∂πt, πP n₀ {P₀ | (P₀, t) ∈ singularConfigSet D ν n₀ m} = 0 := by
    have hmp := (MeasureTheory.Measure.measure_prod_null
      ((measurableSet_singularConfigSet D ν n₀ m).preimage measurable_swap)).mp hIH_swap
    filter_upwards [hmp] with t ht; exact ht
  rw [domainConfigMeasure_def]
  refine prod_null_of_ae_snd_slice_null (measurableSet_singularConfigSet D ν (n₀ + 2) m) ?_
  filter_upwards [ae_mem_pi_restrict (Set.Ioo D.a D.b) measurableSet_Ioo m, hae_t_IH] with
    t ht_Ioo ht_IH
  let e₁ := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n₀ + 2) ↦ EuclideanSpace ℝ (Fin 2)) (Fin.last (n₀ + 1))
  have hmp₁ := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (n₀ + 2) ↦ μΩ) (Fin.last (n₀ + 1))
  let E₁ : Set (EuclideanSpace ℝ (Fin 2) × (Fin (n₀ + 1) → EuclideanSpace ℝ (Fin 2))) :=
    e₁.symm ⁻¹' {P | (P, t) ∈ singularConfigSet D ν (n₀ + 2) m}
  have heq₁ : {P : Fin (n₀ + 2) → EuclideanSpace ℝ (Fin 2) |
      (P, t) ∈ singularConfigSet D ν (n₀ + 2) m} = e₁ ⁻¹' E₁ := by
    ext P; simp [E₁]
  rw [heq₁]
  refine hmp₁.preimage_null (s := E₁) ?_
  have hE₁_meas : MeasurableSet E₁ :=
    ((measurableSet_singularConfigSet D ν (n₀ + 2) m).preimage
      measurable_prodMk_right).preimage e₁.symm.measurable
  refine prod_null_of_ae_snd_slice_null hE₁_meas ?_
  let e₂ := MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n₀ + 1) ↦ EuclideanSpace ℝ (Fin 2)) (Fin.last n₀)
  have hmp₂ := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (n₀ + 1) ↦ μΩ) (Fin.last n₀)
  have hae_prev_IH : ∀ᵐ P_prev ∂πP (n₀ + 1),
      ((fun j : Fin n₀ ↦ P_prev j.castSucc), t) ∉ singularConfigSet D ν n₀ m := by
    rw [ae_iff]
    have hpre : {P_prev : Fin (n₀ + 1) → EuclideanSpace ℝ (Fin 2) |
        ¬ ((fun j : Fin n₀ ↦ P_prev j.castSucc), t) ∉ singularConfigSet D ν n₀ m} =
        e₂ ⁻¹' (Set.univ ×ˢ {P₀ | (P₀, t) ∈ singularConfigSet D ν n₀ m}) := by
      ext P_prev; simp [e₂]; rfl
    rw [hpre]
    refine hmp₂.preimage_null ?_
    rw [MeasureTheory.Measure.prod_prod, ht_IH, mul_zero]
  have hae_distinct : ∀ᵐ P_prev ∂πP (n₀ + 1),
      ∀ j : Fin n₀, P_prev j.castSucc ≠ P_prev (Fin.last n₀) := by
    rw [ae_iff]
    have hsub : {P_prev : Fin (n₀ + 1) → EuclideanSpace ℝ (Fin 2) |
        ¬ ∀ j : Fin n₀, P_prev j.castSucc ≠ P_prev (Fin.last n₀)} ⊆
        ⋃ j : Fin n₀, e₂ ⁻¹'
          {q : EuclideanSpace ℝ (Fin 2) × (Fin n₀ → EuclideanSpace ℝ (Fin 2)) |
            q.1 = q.2 j} := by
      intro P_prev hnot; push Not at hnot; rcases hnot with ⟨j, hj⟩
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      change P_prev (Fin.last n₀) = P_prev ((Fin.last n₀).succAbove j)
      rw [Fin.succAbove_last, hj]
    refine measure_mono_null hsub (measure_iUnion_null fun j ↦ hmp₂.preimage_null ?_)
    have hdiag_meas : MeasurableSet
        {q : EuclideanSpace ℝ (Fin 2) × (Fin n₀ → EuclideanSpace ℝ (Fin 2)) | q.1 = q.2 j} :=
      isClosed_diagonal.measurableSet.preimage
        (measurable_fst.prodMk
          ((measurable_pi_apply (X := fun _ : Fin n₀ ↦ EuclideanSpace ℝ (Fin 2)) j).comp
            measurable_snd))
    refine prod_null_of_ae_snd_slice_null hdiag_meas (ae_of_all _ fun P₀ ↦ ?_)
    have hsing : {x : EuclideanSpace ℝ (Fin 2) | (x, P₀) ∈
        {q : EuclideanSpace ℝ (Fin 2) × (Fin n₀ → EuclideanSpace ℝ (Fin 2)) | q.1 = q.2 j}} =
        {P₀ j} := by
      ext x; simp
    rw [hsing]
    exact nonpos_iff_eq_zero.mp
      ((MeasureTheory.Measure.restrict_apply_le _ _).trans (measure_singleton (P₀ j)).le)
  filter_upwards [ae_mem_pi_restrict D.Ω D.isOpen_Ω.measurableSet (n₀ + 1),
    hae_prev_IH, hae_distinct] with P_prev hP_Ω hP_IH hP_dist
  have hprev_det : (kansaMatrix ν (fun j : Fin n₀ ↦ P_prev j.castSucc)
      (fun h ↦ D.γ (t h))).det ≠ 0 :=
    fun hdet ↦ hP_IH ⟨fun j ↦ hP_Ω j.castSucc, ht_Ioo, hdet⟩
  have hzero : μΩ {p : EuclideanSpace ℝ (Fin 2) |
      (kansaMatrix ν ((Fin.last (n₀ + 1)).insertNth p P_prev)
        (fun h ↦ D.γ (t h))).det = 0} = 0 :=
    restrict_Ω_measure_eq_zero D
      ((analyticOnNhd_insertNth_left D hν P_prev t ht_Ioo).measure_setOf_eq_zero_sdiff_finite
        (by simp : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
        D.isOpen_Ω D.isConnected_Ω (Set.finite_range P_prev)
        (exists_interior_det_ne_zero_of_prev D hν hP_Ω ht_Ioo hP_dist hprev_det))
  refine measure_mono_null (fun p hp ↦ ?_) hzero
  change (∀ i, (e₁.symm (p, P_prev)) i ∈ D.Ω) ∧ (∀ h, t h ∈ Set.Ioo D.a D.b) ∧
    (kansaMatrix ν (e₁.symm (p, P_prev)) (fun h ↦ D.γ (t h))).det = 0 at hp
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply] at hp
  exact hp.2.2

private lemma exists_mem_component_det_ne_zero_of_prev
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) {n m₀ : ℕ}
    {P : Fin n → EuclideanSpace ℝ (Fin 2)} {t_prev : Fin (m₀ + 1) → ℝ}
    (hP_Ω : ∀ i, P i ∈ D.Ω)
    (ht_Ioo : ∀ h, t_prev h ∈ Set.Ioo D.a D.b)
    (hγ_inj : Function.Injective (fun h : Fin (m₀ + 1) ↦ D.γ (t_prev h)))
    (hprev_det : ∀ ℓ : Fin (m₀ + 1),
      (kansaMatrix ν P (fun j : Fin m₀ ↦ D.γ (t_prev (ℓ.succAbove j)))).det ≠ 0) :
    let Q_prev : Fin (m₀ + 1) → EuclideanSpace ℝ (Fin 2) := fun h ↦ D.γ (t_prev h)
    let T : Set (EuclideanSpace ℝ (Fin 2)) := Set.range P ∪ Set.range Q_prev
    ∀ s₀ ∈ Set.Ioo D.a D.b \ {s ∈ Set.Ioo D.a D.b | D.γ s ∈ T},
      ∃ s₁ ∈ connectedComponentIn (Set.Ioo D.a D.b \ {s ∈ Set.Ioo D.a D.b | D.γ s ∈ T}) s₀,
        (kansaMatrix ν P ((Fin.last (m₀ + 1)).insertNth (D.γ s₁) Q_prev)).det ≠ 0 := by
  intro Q_prev T s₀ hs₀
  let St : Set ℝ := {s ∈ Set.Ioo D.a D.b | D.γ s ∈ T}
  have hT_fin : T.Finite := (Set.finite_range P).union (Set.finite_range Q_prev)
  have hSt_sub : St ⊆ ⋃ Q ∈ T, {s ∈ Set.Icc D.a D.b | D.γ s = Q} := fun s ⟨hs, hsT⟩ ↦
    Set.mem_biUnion hsT ⟨Set.Ioo_subset_Icc_self hs, rfl⟩
  have hSt_fin : St.Finite :=
    (hT_fin.biUnion fun Q _ ↦
      D.analyticOnNhd_γ.finite_preimage_of_deriv_ne_zero D.a_lt_b D.regular_γ Q).subset hSt_sub
  obtain ⟨t_star, ht_star, ε, hε, hγ_mem, hC_nbhd⟩ :=
    exists_Ioo_endpoint_in_mem hSt_fin hs₀ ⟨t_prev 0, ht_Ioo 0, Or.inr ⟨0, rfl⟩⟩
  by_contra hall
  push Not at hall
  have hnot_P : D.γ t_star ∉ Set.range P := fun ⟨i, hi⟩ ↦
    D.ne_of_mem_Ω_of_mem_Icc (hP_Ω i) (Set.Ioo_subset_Icc_self ht_star) hi
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Fin (m₀ + 1), Q_prev ℓ = D.γ t_star := by
    rcases hγ_mem with hP_mem | ⟨ℓ, hℓ⟩
    · exact (hnot_P hP_mem).elim
    · exact ⟨ℓ, hℓ⟩
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun h ↦ D.γ (t_star + h)
  have hy_an : AnalyticAt ℝ y 0 :=
    (D.analyticOnNhd_γ t_star (Set.Ioo_subset_Icc_self ht_star)).comp_of_eq
      (analyticAt_const.add analyticAt_id) (by simp)
  let N : ℝ → Matrix (Fin ((n + m₀) + 2)) (Fin ((n + m₀) + 2)) ℝ := fun h ↦
    (kansaMatrix ν P ((Fin.last (m₀ + 1)).insertNth (y h) Q_prev)).submatrix
      (permRight n m₀ ℓ) (permRight n m₀ ℓ)
  let N₀ : ℝ → Matrix (Fin ((n + m₀) + 2)) (Fin ((n + m₀) + 2)) ℝ := fun h ↦
    borderedMatrix (N h) 0
  have hP_ne : ∀ i : Fin n, D.γ t_star ≠ P i := fun i heq ↦
    D.ne_of_mem_Ω_of_mem_Icc (hP_Ω i) (Set.Ioo_subset_Icc_self ht_star) heq.symm
  have hQ_ne : ∀ j : Fin m₀, D.γ t_star ≠ Q_prev (ℓ.succAbove j) := fun j heq ↦
    (ℓ.succAbove_ne j).symm (hγ_inj (hℓ.trans heq))
  have hN₀_an : ∀ r c, AnalyticAt ℝ (fun h ↦ N₀ h r c) 0 := by
    intro r c
    refine Fin.cases ?_ (Fin.cases ?_ fun a ↦ ?_) r <;>
      refine Fin.cases ?_ (Fin.cases ?_ fun b ↦ ?_) c
    · simpa [N₀] using analyticAt_const
    · simpa [N₀] using analyticAt_const
    · obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective b
      · simp only [N₀, borderedMatrix_succ_succ_right, N, Matrix.submatrix_apply, permRight_zero,
          finSumFinEquiv_apply_left, permRight_castAdd, kansaMatrix_inr_inl, insertNth_last_same]
        exact ((analyticOnNhd_tpsKernel hν (P i)) (D.γ t_star)
          (hP_ne i)).comp_of_eq hy_an (by simp [y])
      · simp only [N₀, borderedMatrix_succ_succ_right, N, Matrix.submatrix_apply, permRight_zero,
          finSumFinEquiv_apply_right, permRight_natAdd, kansaMatrix_inr_inr, insertNth_last_same,
          insertNth_last_castSucc]
        exact ((analyticOnNhd_tpsKernel hν (Q_prev (ℓ.succAbove j))) (D.γ t_star)
          (hQ_ne j)).comp_of_eq hy_an (by simp [y])
    · simpa [N₀] using analyticAt_const
    · simpa [N₀] using analyticAt_const
    · obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective b <;>
        simp [N₀, N, kansaMatrix_inr_inl, kansaMatrix_inr_inr, analyticAt_const]
    · obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective a
      · simp only [N₀, borderedMatrix_succ_succ_left, N, Matrix.submatrix_apply, permRight_zero,
          finSumFinEquiv_apply_left, permRight_castAdd, kansaMatrix_inl_inr, insertNth_last_same]
        simp_rw [tpsLaplacianKernel_symm ν (P i)]
        exact ((analyticOnNhd_tpsLaplacianKernel hν (P i)) (D.γ t_star)
          (hP_ne i)).comp_of_eq hy_an (by simp [y])
      · simp only [N₀, borderedMatrix_succ_succ_left, N, Matrix.submatrix_apply, permRight_zero,
          finSumFinEquiv_apply_right, permRight_natAdd, kansaMatrix_inr_inr, insertNth_last_same,
          insertNth_last_castSucc]
        simp_rw [tpsKernel_symm ν (Q_prev (ℓ.succAbove j))]
        exact ((analyticOnNhd_tpsKernel hν (Q_prev (ℓ.succAbove j))) (D.γ t_star)
          (hQ_ne j)).comp_of_eq hy_an (by simp [y])
    · obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective a <;>
        simp [N₀, N, kansaMatrix_inl_inr, kansaMatrix_inr_inr, analyticAt_const]
    · obtain ⟨ia | ja, rfl⟩ := finSumFinEquiv.surjective a <;>
        obtain ⟨ib | jb, rfl⟩ := finSumFinEquiv.surjective b <;>
        simp [N₀, N, kansaMatrix_inl_inl, kansaMatrix_inl_inr, kansaMatrix_inr_inl,
          kansaMatrix_inr_inr, analyticAt_const]
  have htail : ∀ h, (submatrixTail (N₀ h)).det =
      (kansaMatrix ν P (fun j : Fin m₀ ↦ Q_prev (ℓ.succAbove j))).det := fun h ↦ by
    have hsub : submatrixTail (N₀ h) = submatrixTail (N h) := by ext u v; simp [N₀]
    rw [hsub]; exact submatrixTail_permRight ν n m₀ ℓ P (y h) Q_prev
  have hN_eq : ∀ h, N h = borderedMatrix (N₀ h) (tpsKernel ν (y h) (D.γ t_star)) := fun h ↦
    eq_borderedMatrix_of_corners (N h) (tpsKernel ν (y h) (D.γ t_star))
      (by simp [N]) (by simp [N]) (by simp [N, hℓ]) (by simp [N, hℓ, norm_sub_rev])
  let η : ℝ → EuclideanSpace ℝ (Fin 2) := fun h ↦ dslope D.γ t_star (t_star + h)
  have hη_an : AnalyticAt ℝ η 0 :=
    ((D.analyticOnNhd_γ t_star (Set.Ioo_subset_Icc_self ht_star)).dslope t_star).comp_of_eq
      (analyticAt_const.add analyticAt_id) (by simp)
  have hnsq_an : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) (η 0) := by
    simpa using (analyticOnNhd_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 2))) (η 0) (Set.mem_univ _)
  have hs_an : AnalyticAt ℝ (fun h ↦ ‖η h‖ ^ 2) 0 := hnsq_an.comp hη_an
  have hη0_ne : η 0 ≠ 0 := by
    simpa [η, dslope_same] using D.regular_γ t_star (Set.Ioo_subset_Icc_self ht_star)
  have hs0_pos : 0 < ‖η 0‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hη0_ne)
  let A : ℝ → ℝ := fun h ↦ (‖η h‖ ^ 2) ^ ν
  let B : ℝ → ℝ := fun h ↦ (1 / 2 : ℝ) * (‖η h‖ ^ 2) ^ ν * Real.log (‖η h‖ ^ 2)
  have hA_an : AnalyticAt ℝ A 0 := hs_an.pow ν
  have hB_an : AnalyticAt ℝ B 0 := (analyticAt_const.mul hA_an).mul (hs_an.log hs0_pos)
  have hA0 : A 0 ≠ 0 := (pow_pos hs0_pos ν).ne'
  have hnc := not_eventually_det_bordered_eq_zero (k := ν) hN₀_an (hprev_det ℓ) htail
    hA_an hB_an hA0 (w := fun h ↦ tpsKernel ν (y h) (D.γ t_star))
    (fun h _ ↦ tpsKernel_curve_shift_eq hν D.γ t_star h)
  have hdet_eq : ∀ h, (borderedMatrix (N₀ h) (tpsKernel ν (y h) (D.γ t_star))).det =
      (kansaMatrix ν P ((Fin.last (m₀ + 1)).insertNth (D.γ (t_star + h)) Q_prev)).det := fun h ↦ by
    rw [← hN_eq h]; exact Matrix.det_submatrix_equiv_self (permRight n m₀ ℓ) _
  rcases hC_nbhd with hC_pos | hC_neg
  · exact hnc.1 ⟨ε, hε, fun h hh ↦ by rw [hdet_eq h]; exact hall (t_star + h) (hC_pos h hh)⟩
  · exact hnc.2 ⟨ε, hε, fun h hh ↦ by rw [hdet_eq h]; exact hall (t_star + h) (hC_neg h hh)⟩

private lemma analyticOnNhd_insertNth_right
    {ν : ℕ} (hν : 1 ≤ ν) {n m₀ : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (Q_prev : Fin (m₀ + 1) → EuclideanSpace ℝ (Fin 2)) :
    AnalyticOnNhd ℝ
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
        (kansaMatrix ν P ((Fin.last (m₀ + 1)).insertNth q Q_prev)).det)
      (Set.univ \ (Set.range P ∪ Set.range Q_prev)) := by
  intro q₀ hq₀
  refine analyticAt_det_of_entries fun u v ↦ ?_
  have hq₀_P : ∀ i : Fin n, q₀ ≠ P i := fun i heq ↦ hq₀.2 (Or.inl ⟨i, heq.symm⟩)
  have hq₀_Q : ∀ h : Fin (m₀ + 1), q₀ ≠ Q_prev h := fun h heq ↦ hq₀.2 (Or.inr ⟨h, heq.symm⟩)
  rcases u with i | h <;> rcases v with j | k
  · simp only [kansaMatrix_inl_inl]; exact analyticAt_const
  · simp only [kansaMatrix_inl_inr]
    rcases eq_or_ne k (Fin.last (m₀ + 1)) with rfl | hk
    · simp only [insertNth_last_same]
      simp_rw [tpsLaplacianKernel_symm ν (P i)]
      exact (analyticOnNhd_tpsLaplacianKernel hν (P i)) q₀ (hq₀_P i)
    · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      simp only [insertNth_last_castSucc]; exact analyticAt_const
  · simp only [kansaMatrix_inr_inl]
    rcases eq_or_ne h (Fin.last (m₀ + 1)) with rfl | hh
    · simp only [insertNth_last_same]
      exact (analyticOnNhd_tpsKernel hν (P j)) q₀ (hq₀_P j)
    · obtain ⟨h', rfl⟩ := Fin.exists_castSucc_eq.mpr hh
      simp only [insertNth_last_castSucc]; exact analyticAt_const
  · simp only [kansaMatrix_inr_inr]
    rcases eq_or_ne h (Fin.last (m₀ + 1)) with rfl | hh <;>
      rcases eq_or_ne k (Fin.last (m₀ + 1)) with rfl | hk
    · simp only [insertNth_last_same, tpsKernel_self hν]; exact analyticAt_const
    · obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      simp only [insertNth_last_same, insertNth_last_castSucc]
      exact (analyticOnNhd_tpsKernel hν (Q_prev k')) q₀ (hq₀_Q k')
    · obtain ⟨h', rfl⟩ := Fin.exists_castSucc_eq.mpr hh
      simp only [insertNth_last_same, insertNth_last_castSucc]
      simp_rw [tpsKernel_symm ν (Q_prev h')]
      exact (analyticOnNhd_tpsKernel hν (Q_prev h')) q₀ (hq₀_Q h')
    · obtain ⟨h', rfl⟩ := Fin.exists_castSucc_eq.mpr hh
      obtain ⟨k', rfl⟩ := Fin.exists_castSucc_eq.mpr hk
      simp only [insertNth_last_castSucc]; exact analyticAt_const

private lemma ae_injective_gamma_comp (D : AnalyticBoundaryDomain) (k : ℕ) :
    ∀ᵐ t : Fin k → ℝ ∂(MeasureTheory.Measure.pi fun _ : Fin k ↦
      MeasureTheory.volume.restrict (Set.Ioo D.a D.b)),
      Function.Injective (fun h : Fin k ↦ D.γ (t h)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact ae_of_all _ fun _ ↦ Function.injective_of_subsingleton _
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hk)
  let μI : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo D.a D.b)
  let πI : MeasureTheory.Measure (Fin (k₀ + 1) → ℝ) := MeasureTheory.Measure.pi fun _ ↦ μI
  have hpair : ∀ h₁ h₂ : Fin (k₀ + 1), h₁ ≠ h₂ →
      πI {t : Fin (k₀ + 1) → ℝ | (∀ h, t h ∈ Set.Ioo D.a D.b) ∧
        D.γ (t h₁) = D.γ (t h₂)} = 0 := by
    intro h₁ h₂ hne
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne.symm
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k₀ + 1) ↦ ℝ) h₁
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k₀ + 1) ↦ μI) h₁
    let E : Set (ℝ × (Fin k₀ → ℝ)) :=
      {q | q.1 ∈ Set.Ioo D.a D.b ∧ (∀ i, q.2 i ∈ Set.Ioo D.a D.b) ∧ D.γ q.1 = D.γ (q.2 j)}
    have heq : {t : Fin (k₀ + 1) → ℝ | (∀ h, t h ∈ Set.Ioo D.a D.b) ∧
        D.γ (t h₁) = D.γ (t (h₁.succAbove j))} = e ⁻¹' E := by
      ext t
      simp only [Set.mem_ofPred_eq, E]
      exact ⟨fun ⟨ht, hγ⟩ ↦ ⟨ht h₁, fun i ↦ ht (h₁.succAbove i), hγ⟩,
        fun ⟨ht1, ht2, hγ⟩ ↦ ⟨h₁.forall_iff_succAbove.mpr ⟨ht1, ht2⟩, hγ⟩⟩
    rw [heq]
    refine hmp.preimage_null (s := E) ?_
    let γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := Set.piecewise (Set.Icc D.a D.b) D.γ 0
    have hγ₀_meas : Measurable γ₀ :=
      D.analyticOnNhd_γ.continuousOn.measurable_piecewise continuousOn_const measurableSet_Icc
    have hE_eq : E = {q : ℝ × (Fin k₀ → ℝ) | q.1 ∈ Set.Ioo D.a D.b ∧
        (∀ i, q.2 i ∈ Set.Ioo D.a D.b) ∧ γ₀ q.1 = γ₀ (q.2 j)} := by
      ext ⟨s, u⟩
      simp only [E, Set.mem_ofPred_eq]
      refine and_congr_right fun hs ↦ and_congr_right fun hu ↦ ?_
      dsimp only [γ₀]
      rw [Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self hs),
        Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self (hu j))]
    have hE_meas : MeasurableSet E := by
      rw [hE_eq]
      have h1 : MeasurableSet {q : ℝ × (Fin k₀ → ℝ) | q.1 ∈ Set.Ioo D.a D.b} :=
        (measurableSet_Ioo (a := D.a) (b := D.b)).preimage measurable_fst
      have h2 : MeasurableSet {q : ℝ × (Fin k₀ → ℝ) | ∀ i, q.2 i ∈ Set.Ioo D.a D.b} := by
        rw [show {q : ℝ × (Fin k₀ → ℝ) | ∀ i, q.2 i ∈ Set.Ioo D.a D.b} =
            ⋂ i : Fin k₀, {q : ℝ × (Fin k₀ → ℝ) | q.2 i ∈ Set.Ioo D.a D.b} by ext; simp]
        exact MeasurableSet.iInter fun i ↦ (measurableSet_Ioo (a := D.a) (b := D.b)).preimage
          ((measurable_pi_apply (X := fun _ : Fin k₀ ↦ ℝ) i).comp measurable_snd)
      have h3 : MeasurableSet {q : ℝ × (Fin k₀ → ℝ) | γ₀ q.1 = γ₀ (q.2 j)} :=
        isClosed_diagonal.measurableSet.preimage
          ((hγ₀_meas.comp measurable_fst).prodMk
            (hγ₀_meas.comp ((measurable_pi_apply (X := fun _ : Fin k₀ ↦ ℝ) j).comp measurable_snd)))
      exact h1.inter (h2.inter h3)
    refine prod_null_of_ae_snd_slice_null hE_meas ?_
    refine ae_of_all _ fun u ↦ restrict_Ioo_measure_eq_zero D (P := fun s ↦ (s, u) ∈ E) ?_
    have hsub : {s ∈ Set.Ioo D.a D.b | (s, u) ∈ E} ⊆
        {s ∈ Set.Icc D.a D.b | D.γ s = D.γ (u j)} :=
      fun s ⟨hs, _, _, hγ⟩ ↦ ⟨Set.Ioo_subset_Icc_self hs, hγ⟩
    exact measure_mono_null hsub
      ((D.analyticOnNhd_γ.finite_preimage_of_deriv_ne_zero
        D.a_lt_b D.regular_γ (D.γ (u j))).countable.measure_zero MeasureTheory.volume)
  rw [ae_iff]
  have hsub : {t : Fin (k₀ + 1) → ℝ | ¬ Function.Injective (fun h ↦ D.γ (t h))} ⊆
      {t | ¬ ∀ h, t h ∈ Set.Ioo D.a D.b} ∪
        ⋃ p : {p : Fin (k₀ + 1) × Fin (k₀ + 1) // p.1 ≠ p.2},
          {t | (∀ h, t h ∈ Set.Ioo D.a D.b) ∧ D.γ (t p.1.1) = D.γ (t p.1.2)} := by
    intro t ht
    by_cases hmem : ∀ h, t h ∈ Set.Ioo D.a D.b
    · right
      change ¬ ∀ a b, D.γ (t a) = D.γ (t b) → a = b at ht
      push Not at ht
      rcases ht with ⟨h₁, h₂, hγ, hne⟩
      exact Set.mem_iUnion.mpr ⟨⟨(h₁, h₂), hne⟩, hmem, hγ⟩
    · exact Or.inl hmem
  refine measure_mono_null hsub (measure_union_null ?_ (measure_iUnion_null fun p ↦ hpair _ _ p.2))
  simpa only [ae_iff] using ae_mem_pi_restrict (Set.Ioo D.a D.b) measurableSet_Ioo (k₀ + 1)

/-- Inductive step (boundary node branch): if the $(n, m' - 1)$ singular configuration set has
zero reference measure, then the $(n, m' + 1)$ singular configuration set also has zero reference
measure whenever $m' \ge 1$. -/
theorem volume_singularConfigSet_succ_right
    (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν) {n m' : ℕ} (hm' : 1 ≤ m')
    (hIH : domainConfigMeasure D n (m' - 1) (singularConfigSet D ν n (m' - 1)) = 0) :
    domainConfigMeasure D n (m' + 1) (singularConfigSet D ν n (m' + 1)) = 0 := by
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' hm'
  rw [Nat.add_sub_cancel, domainConfigMeasure_def] at hIH
  let μΩ := MeasureTheory.volume.restrict D.Ω
  let μI := MeasureTheory.volume.restrict (Set.Ioo D.a D.b)
  let πP := MeasureTheory.Measure.pi fun _ : Fin n ↦ μΩ
  let πt : ∀ k : ℕ, MeasureTheory.Measure (Fin k → ℝ) :=
    fun k ↦ MeasureTheory.Measure.pi fun _ : Fin k ↦ μI
  have hae_P_IH : ∀ᵐ P ∂πP, πt m₀ {t₀ | (P, t₀) ∈ singularConfigSet D ν n m₀} = 0 := by
    have hmp := (MeasureTheory.Measure.measure_prod_null
      (measurableSet_singularConfigSet D ν n m₀)).mp hIH
    filter_upwards [hmp] with P hP; exact hP
  rw [domainConfigMeasure_def]
  refine MeasureTheory.Measure.prod_null_of_ae_slice_null
    (measurableSet_singularConfigSet D ν n (m₀ + 2)) ?_
  filter_upwards [ae_mem_pi_restrict D.Ω D.isOpen_Ω.measurableSet n, hae_P_IH] with
    P hP_Ω hP_IH
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m₀ + 2) ↦ ℝ) (Fin.last (m₀ + 1))
  have hmp₁ := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (m₀ + 2) ↦ μI) (Fin.last (m₀ + 1))
  let E₁ : Set (ℝ × (Fin (m₀ + 1) → ℝ)) :=
    e₁.symm ⁻¹' {t | (P, t) ∈ singularConfigSet D ν n (m₀ + 2)}
  have heq₁ : {t : Fin (m₀ + 2) → ℝ | (P, t) ∈ singularConfigSet D ν n (m₀ + 2)} =
      e₁ ⁻¹' E₁ := by
    ext t; simp [E₁]
  rw [heq₁]
  refine hmp₁.preimage_null (s := E₁) ?_
  have hE₁_meas : MeasurableSet E₁ :=
    ((measurableSet_singularConfigSet D ν n (m₀ + 2)).preimage
      measurable_prodMk_left).preimage e₁.symm.measurable
  refine prod_null_of_ae_snd_slice_null hE₁_meas ?_
  have hae_prev_IH : ∀ᵐ t_prev ∂πt (m₀ + 1),
      ∀ ℓ : Fin (m₀ + 1),
        (P, fun j : Fin m₀ ↦ t_prev (ℓ.succAbove j)) ∉ singularConfigSet D ν n m₀ := by
    rw [ae_iff]
    have hsub : {t_prev : Fin (m₀ + 1) → ℝ |
        ¬ ∀ ℓ : Fin (m₀ + 1),
          (P, fun j : Fin m₀ ↦ t_prev (ℓ.succAbove j)) ∉ singularConfigSet D ν n m₀} ⊆
        ⋃ ℓ : Fin (m₀ + 1),
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m₀ + 1) ↦ ℝ) ℓ) ⁻¹'
            (Set.univ ×ˢ {t₀ | (P, t₀) ∈ singularConfigSet D ν n m₀}) := by
      intro t_prev hnot; push Not at hnot; rcases hnot with ⟨ℓ, hℓ⟩
      refine Set.mem_iUnion.mpr ⟨ℓ, ?_⟩
      simp only [Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_apply, Set.mem_prod,
        Set.mem_univ, true_and, Set.mem_ofPred_eq]
      exact hℓ
    refine measure_mono_null hsub (measure_iUnion_null fun ℓ ↦ ?_)
    refine (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m₀ + 1) ↦ μI) ℓ).preimage_null ?_
    rw [MeasureTheory.Measure.prod_prod, hP_IH, mul_zero]
  filter_upwards [ae_mem_pi_restrict (Set.Ioo D.a D.b) measurableSet_Ioo (m₀ + 1),
    ae_injective_gamma_comp D (m₀ + 1), hae_prev_IH] with
    t_prev ht_Ioo hγ_inj ht_IH
  have hprev_det : ∀ ℓ : Fin (m₀ + 1),
      (kansaMatrix ν P (fun j : Fin m₀ ↦ D.γ (t_prev (ℓ.succAbove j)))).det ≠ 0 :=
    fun ℓ hdet ↦ ht_IH ℓ ⟨hP_Ω, fun j ↦ ht_Ioo (ℓ.succAbove j), hdet⟩
  let Q_prev : Fin (m₀ + 1) → EuclideanSpace ℝ (Fin 2) := fun h ↦ D.γ (t_prev h)
  let T : Set (EuclideanSpace ℝ (Fin 2)) := Set.range P ∪ Set.range Q_prev
  have hT_fin : T.Finite := (Set.finite_range P).union (Set.finite_range Q_prev)
  have hzero : μI {s : ℝ |
      (kansaMatrix ν P ((Fin.last (m₀ + 1)).insertNth (D.γ s) Q_prev)).det = 0} = 0 :=
    restrict_Ioo_measure_eq_zero D
      (AnalyticOnNhd.volume_Ioo_preimage_eq_zero_of_component_ne_zero
        D.a_lt_b D.analyticOnNhd_γ D.regular_γ hT_fin
        (analyticOnNhd_insertNth_right hν P Q_prev)
        (exists_mem_component_det_ne_zero_of_prev D hν hP_Ω ht_Ioo hγ_inj hprev_det))
  refine measure_mono_null (fun s hs ↦ ?_) hzero
  change (∀ i, P i ∈ D.Ω) ∧ (∀ h, (e₁.symm (s, t_prev)) h ∈ Set.Ioo D.a D.b) ∧
    (kansaMatrix ν P (fun h ↦ D.γ ((e₁.symm (s, t_prev)) h))).det = 0 at hs
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply] at hs
  have hins : (fun h ↦ D.γ (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last (m₀ + 1)) s t_prev h)) =
      (Fin.last (m₀ + 1)).insertNth (D.γ s) Q_prev := by
    ext h
    rcases eq_or_ne h (Fin.last (m₀ + 1)) with rfl | hh
    · simp
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hh
      simp [Q_prev]
  have hdet := hs.2.2
  change (kansaMatrix ν P
    (fun h ↦ D.γ (Fin.insertNth (α := fun _ ↦ ℝ) (Fin.last (m₀ + 1)) s t_prev h))).det = 0 at hdet
  rwa [hins] at hdet

/-- **Complete induction on $N = n + m \ge 2$**: for any domain `D` with real-analytic boundary,
any TPS order $\nu \ge 1$, and any node counts $n, m \in \mathbb{N}$ with $n + m \ge 2$, the
singular configuration set `singularConfigSet D ν n m` has zero reference measure
`domainConfigMeasure D n m`. -/
theorem volume_singularConfigSet_eq_zero (D : AnalyticBoundaryDomain) {ν : ℕ} (hν : 1 ≤ ν)
    {n m : ℕ} (hN : 2 ≤ n + m) :
    domainConfigMeasure D n m (singularConfigSet D ν n m) = 0 := by
  have hstrong : ∀ N n m : ℕ, n + m = N → 2 ≤ N →
      domainConfigMeasure D n m (singularConfigSet D ν n m) = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N IH =>
      intro n m hsum hN2
      rcases eq_or_ne N 2 with rfl | hne2
      · rcases (by omega : (n = 0 ∧ m = 2) ∨ (n = 1 ∧ m = 1) ∨ (n = 2 ∧ m = 0)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact volume_singularConfigSet_zero_two D hν
        · exact volume_singularConfigSet_one_one D hν
        · exact volume_singularConfigSet_two_zero D hν
      · rcases eq_or_ne N 3 with rfl | hne3
        · rcases (by omega :
            (n = 0 ∧ m = 3) ∨ (n = 1 ∧ m = 2) ∨ (n = 2 ∧ m = 1) ∨ (n = 3 ∧ m = 0)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact volume_singularConfigSet_zero_three D hν
          · exact volume_singularConfigSet_one_two D hν
          · exact volume_singularConfigSet_two_one D hν
          · exact volume_singularConfigSet_three_zero D hν
        · rcases le_or_gt 2 n with hn2 | hn2
          · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
            exact volume_singularConfigSet_succ_left D hν (by omega)
              (IH (N - 2) (by omega) (n' - 1) m (by omega) (by omega))
          · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            exact volume_singularConfigSet_succ_right D hν (by omega)
              (IH (N - 2) (by omega) n (m' - 1) (by omega) (by omega))
  exact hstrong (n + m) n m rfl hN

end Papers.arxiv_2403_06646
