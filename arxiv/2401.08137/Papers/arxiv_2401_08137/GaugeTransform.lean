module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.CyclicVectorFields

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Basic

/-!
# Diagonal Sign-Gauge Transformation (Section 5.1)

This module formalizes the Section 5.1 diagonal sign-gauge transformation (`main.tex` L1370–1431)
converting an arbitrary cyclic feedback vector field `IsCyclicFeedbackField Ω T δ f` with
arbitrary `δ ∈ {1, -1}ⁿ` into a canonical reduced cyclic feedback field
`IsSimpleCyclicFeedbackField (gaugeLinearEquiv δ hδ '' Ω) T (feedbackProduct δ)
(gaugeTransformField δ f)`.

## Main declarations

- `Papers.arxiv_2401_08137.feedbackProduct`, `Papers.arxiv_2401_08137.gaugeWeight`,
  `Papers.arxiv_2401_08137.gaugeLinearEquiv`, `Papers.arxiv_2401_08137.gaugeTransformField`.
- `Papers.arxiv_2401_08137.partialDeriv_gaugeTransformField`: exact spatial partial derivative
  transformation rule.
- `Papers.arxiv_2401_08137.isSimpleCyclicFeedbackField_gaugeTransformField`: Section 5.1 gauge
  reduction theorem.
- `Papers.arxiv_2401_08137.hasDerivAt_gaugeTransform_iff`: exact ODE trajectory correspondence
  under `gaugeLinearEquiv`.

## Source correspondence

Corresponds to `main.tex` (Section 5.1 and Equation (5.2), L1370–1431).
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Matrix Set Topology

section GaugeTransform

/-- Overall feedback loop sign product `Δ = ∏ i, δ i`. -/
def feedbackProduct {n : ℕ} (δ : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, δ i

/-- Defining equality for `feedbackProduct`. -/
theorem feedbackProduct_def {n : ℕ} (δ : Fin n → ℝ) :
    feedbackProduct δ = ∏ i : Fin n, δ i := (rfl)

/-- Cumulative sign gauge weight `μ_i = ∏_{j ≤ i} δ_j`. -/
def gaugeWeight {n : ℕ} (δ : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val), δ j

/-- Defining equality for `gaugeWeight`. -/
theorem gaugeWeight_def {n : ℕ} (δ : Fin n → ℝ) (i : Fin n) :
    gaugeWeight δ i = ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val), δ j := (rfl)

private lemma prod_pm_one {α : Type*} (s : Finset α) {δ : α → ℝ}
    (hδ : ∀ a, δ a = 1 ∨ δ a = -1) :
    (∏ a ∈ s, δ a) = 1 ∨ (∏ a ∈ s, δ a) = -1 := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases hδ a with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]

/-- If every `δ i ∈ {1, -1}`, then `feedbackProduct δ ∈ {1, -1}`. -/
theorem feedbackProduct_eq_one_or_neg_one {n : ℕ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) :
    feedbackProduct δ = 1 ∨ feedbackProduct δ = -1 :=
  prod_pm_one Finset.univ hδ

/-- If every `δ i ∈ {1, -1}`, then `gaugeWeight δ i ∈ {1, -1}`. -/
theorem gaugeWeight_eq_one_or_neg_one {n : ℕ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (i : Fin n) :
    gaugeWeight δ i = 1 ∨ gaugeWeight δ i = -1 :=
  prod_pm_one _ hδ

/-- Every gauge weight squares to `1`. -/
theorem gaugeWeight_sq {n : ℕ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (i : Fin n) :
    gaugeWeight δ i ^ 2 = 1 := by
  rcases gaugeWeight_eq_one_or_neg_one hδ i with h | h <;> simp [h]

/-- Every gauge weight satisfies `μ_i * μ_i = 1`. -/
theorem gaugeWeight_mul_self {n : ℕ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (i : Fin n) :
    gaugeWeight δ i * gaugeWeight δ i = 1 := by
  simpa [pow_two] using gaugeWeight_sq hδ i

/-- Every gauge weight is nonzero. -/
theorem gaugeWeight_ne_zero {n : ℕ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (i : Fin n) :
    gaugeWeight δ i ≠ 0 := by
  rcases gaugeWeight_eq_one_or_neg_one hδ i with h | h <;> norm_num [h]

/-- At index `0`, `gaugeWeight δ 0 = δ 0`. -/
@[simp, grind =]
theorem gaugeWeight_zero {n : ℕ} [NeZero n] (δ : Fin n → ℝ) :
    gaugeWeight δ (0 : Fin n) = δ (0 : Fin n) := by
  rw [gaugeWeight_def]
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val ≤ (0 : Fin n).val) = {(0 : Fin n)} := by
    rw [Finset.ext_iff]
    intro j
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
    constructor
    · rintro ⟨_, hj⟩; omega
    · intro hj; exact ⟨Finset.mem_univ j, by omega⟩
  rw [hfilt, Finset.prod_singleton]

/-- At the last index `finLast`, `gaugeWeight δ finLast = feedbackProduct δ`. -/
theorem gaugeWeight_last {n : ℕ} [NeZero n] (δ : Fin n → ℝ) :
    gaugeWeight δ (finLast (n := n)) = feedbackProduct δ := by
  rw [gaugeWeight_def, feedbackProduct_def]
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val ≤ (finLast (n := n)).val) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, finLast_val, iff_true]
    omega
  rw [hfilt]

/-- For `i.val ≠ 0`, `μ_i = δ_i * μ_{cyclicPrev i}`. -/
theorem gaugeWeight_eq_mul_prev {n : ℕ} [NeZero n] (δ : Fin n → ℝ)
    {i : Fin n} (hi : i.val ≠ 0) :
    gaugeWeight δ i = δ i * gaugeWeight δ (ODE.cyclicPrev i) := by
  rw [gaugeWeight_def, gaugeWeight_def]
  have hprev_val : (ODE.cyclicPrev i).val = i.val - 1 := by
    rw [ODE.cyclicPrev_val]
    have hlt : i.val < n := i.isLt
    have hsub : i.val + n - 1 = (i.val - 1) + n := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val ≤ i.val) =
      insert i (Finset.univ.filter (fun j : Fin n ↦ j.val ≤ (ODE.cyclicPrev i).val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hprev_val,
      Fin.ext_iff]
    omega
  have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n ↦ j.val ≤ (ODE.cyclicPrev i).val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hprev_val]
    omega
  rw [hfilt, Finset.prod_insert hnotmem]

/-- For `i.val ≠ 0`, `μ_i * μ_{cyclicPrev i} = δ_i`. -/
theorem gaugeWeight_mul_prev {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (hδ : ∀ j : Fin n, δ j = 1 ∨ δ j = -1) {i : Fin n} (hi : i.val ≠ 0) :
    gaugeWeight δ i * gaugeWeight δ (ODE.cyclicPrev i) = δ i := by
  rw [gaugeWeight_eq_mul_prev δ hi, mul_assoc, gaugeWeight_mul_self hδ, mul_one]

/-- Wrap-around gauge weight identity: `μ_0 * μ_{n-1} = δ_0 * Δ`. -/
theorem gaugeWeight_zero_mul_last {n : ℕ} [NeZero n] (δ : Fin n → ℝ) :
    gaugeWeight δ (0 : Fin n) * gaugeWeight δ (finLast (n := n)) =
      δ (0 : Fin n) * feedbackProduct δ := by
  rw [gaugeWeight_zero, gaugeWeight_last]

/-- Unified cyclic-predecessor gauge identity: for every `i : Fin n`,
`μ_i * μ_{cyclicPrev i} = simpleSign (feedbackProduct δ) i * δ i`. -/
theorem gaugeWeight_mul_prev_eq_simpleSign {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (hδ : ∀ j : Fin n, δ j = 1 ∨ δ j = -1) (i : Fin n) :
    gaugeWeight δ i * gaugeWeight δ (ODE.cyclicPrev i) =
      simpleSign (feedbackProduct δ) i * δ i := by
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    rw [cyclicPrev_zero, gaugeWeight_zero_mul_last, simpleSign_zero, mul_comm]
  · rw [gaugeWeight_mul_prev hδ hi, simpleSign_of_ne_zero _ hi, one_mul]

/-- Unified cyclic-successor gauge identity: for every `i : Fin n`,
`μ_i * μ_{cyclicNext i} = simpleSign (feedbackProduct δ) (cyclicNext i) * δ (cyclicNext i)`. -/
theorem gaugeWeight_mul_next_eq_simpleSign {n : ℕ} [NeZero n] {δ : Fin n → ℝ}
    (hδ : ∀ j : Fin n, δ j = 1 ∨ δ j = -1) (i : Fin n) :
    gaugeWeight δ i * gaugeWeight δ (ODE.cyclicNext i) =
      simpleSign (feedbackProduct δ) (ODE.cyclicNext i) * δ (ODE.cyclicNext i) := by
  have h := gaugeWeight_mul_prev_eq_simpleSign hδ (ODE.cyclicNext i)
  rwa [ODE.cyclicPrev_cyclicNext, mul_comm] at h

/-- Diagonal sign-flip linear equivalence `y_i = μ_i x_i` on `Fin n → ℝ`, packaged as a
self-inverse continuous linear equivalence. -/
noncomputable def gaugeLinearEquiv {n : ℕ} (δ : Fin n → ℝ)
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i ↦ gaugeWeight δ i * x i
      invFun := fun y i ↦ gaugeWeight δ i * y i
      map_add' := fun x y ↦ by ext i; simp [Pi.add_apply, mul_add]
      map_smul' := fun c x ↦ by ext i; simp [mul_left_comm]
      left_inv := fun x ↦ by
        ext i
        simp [← mul_assoc, gaugeWeight_mul_self hδ]
      right_inv := fun y ↦ by
        ext i
        simp [← mul_assoc, gaugeWeight_mul_self hδ] }

@[simp, grind =]
theorem gaugeLinearEquiv_apply {n : ℕ} (δ : Fin n → ℝ)
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (x : Fin n → ℝ) (i : Fin n) :
    gaugeLinearEquiv δ hδ x i = gaugeWeight δ i * x i := (rfl)

@[grind =]
theorem gaugeLinearEquiv_symm_apply {n : ℕ} (δ : Fin n → ℝ)
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (y : Fin n → ℝ) (i : Fin n) :
    (gaugeLinearEquiv δ hδ).symm y i = gaugeWeight δ i * y i := (rfl)

@[simp]
theorem gaugeLinearEquiv_symm {n : ℕ} (δ : Fin n → ℝ)
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) :
    (gaugeLinearEquiv δ hδ).symm = gaugeLinearEquiv δ hδ := by
  ext y i
  rfl

@[simp]
theorem gaugeLinearEquiv_self_apply {n : ℕ} (δ : Fin n → ℝ)
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (x : Fin n → ℝ) :
    gaugeLinearEquiv δ hδ (gaugeLinearEquiv δ hδ x) = x := by
  ext i
  simp [← mul_assoc, gaugeWeight_mul_self hδ]

/-- The gauge-transformed vector field `g_i(t, y) = μ_i * f_i(t, (μ_j y_j)_j)`. -/
def gaugeTransformField {n : ℕ} (δ : Fin n → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  gaugeWeight δ i * f t (fun j ↦ gaugeWeight δ j * y j) i

/-- Defining equality for `gaugeTransformField`. -/
theorem gaugeTransformField_def {n : ℕ} (δ : Fin n → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    gaugeTransformField δ f t y i =
      gaugeWeight δ i * f t (fun j ↦ gaugeWeight δ j * y j) i := (rfl)

/-- Chain rule for spatial partial derivatives of `gaugeTransformField`. -/
theorem partialDeriv_gaugeTransformField {n : ℕ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {t : ℝ} {y : Fin n → ℝ}
    (hf : DifferentiableAt ℝ (f t) (gaugeLinearEquiv δ hδ y)) (i j : Fin n) :
    partialDeriv (gaugeTransformField δ f) t y i j =
      gaugeWeight δ i * gaugeWeight δ j *
        partialDeriv f t (gaugeLinearEquiv δ hδ y) i j := by
  let G := gaugeLinearEquiv δ hδ
  let p := ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i
  have hf_i : HasFDerivAt (fun x : Fin n → ℝ ↦ f t x i)
      (fderiv ℝ (fun x : Fin n → ℝ ↦ f t x i) (G y)) (G y) :=
    (p.hasFDerivAt.comp (G y) hf.hasFDerivAt).differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (fun z : Fin n → ℝ ↦ f t (G z) i)
      ((fderiv ℝ (fun x : Fin n → ℝ ↦ f t x i) (G y)).comp G.toContinuousLinearMap) y :=
    hf_i.comp y G.hasFDerivAt
  have hscale : HasFDerivAt (fun z : Fin n → ℝ ↦ gaugeTransformField δ f t z i)
      (gaugeWeight δ i •
        ((fderiv ℝ (fun x : Fin n → ℝ ↦ f t x i) (G y)).comp G.toContinuousLinearMap)) y :=
    hcomp.const_mul (gaugeWeight δ i)
  rw [partialDeriv_eq_of_hasFDerivAt_coord hscale j]
  have hGsingle : G (Pi.single j (1 : ℝ)) = gaugeWeight δ j • Pi.single j (1 : ℝ) := by
    ext k
    by_cases hk : k = j
    · subst hk; simp [G]
    · simp [G, Pi.single_eq_of_ne hk]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, smul_eq_mul, hGsingle, map_smul, partialDeriv_def]
  ring

/-- **Section 5.1 Gauge Reduction Theorem**: the diagonal sign-gauge transformation converts every
cyclic feedback field `IsCyclicFeedbackField Ω T δ f` into a canonical reduced cyclic feedback
field `IsSimpleCyclicFeedbackField (gaugeLinearEquiv δ hδ '' Ω) T (feedbackProduct δ)
(gaugeTransformField δ f)`. -/
theorem isSimpleCyclicFeedbackField_gaugeTransformField {n : ℕ} [NeZero n]
    {Ω : Set (Fin n → ℝ)} {T : ℝ} {δ : Fin n → ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsCyclicFeedbackField Ω T δ f)
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) :
    IsSimpleCyclicFeedbackField (gaugeLinearEquiv δ hδ '' Ω) T (feedbackProduct δ)
      (gaugeTransformField δ f) := by
  rcases isCyclicFeedbackField_iff.mp hf with
    ⟨hT, hΩ_open, hΩ_conv, hΩ_ne, _, hf_c1, hf_per, hf_zero, hf_prev, hf_next⟩
  let G := gaugeLinearEquiv δ hδ
  have hΔ : feedbackProduct δ = 1 ∨ feedbackProduct δ = -1 :=
    feedbackProduct_eq_one_or_neg_one hδ
  refine isSimpleCyclicFeedbackField_iff.mpr
    ⟨hΔ, isCyclicFeedbackField_iff.mpr ⟨hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact G.toHomeomorph.isOpenMap Ω hΩ_open
  · exact hΩ_conv.linear_image G.toLinearMap
  · exact hΩ_ne.image G
  · intro i
    rw [simpleSign_def]
    split_ifs
    · exact hΔ
    · exact Or.inl rfl
  · have hG_c1 : ContDiff ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦ (p.1, G p.2)) :=
      contDiff_fst.prodMk (G.contDiff.comp contDiff_snd)
    have hmaps : MapsTo (fun p : ℝ × (Fin n → ℝ) ↦ (p.1, G p.2))
        (Set.univ ×ˢ (G '' Ω)) (Set.univ ×ˢ Ω) := by
      rintro ⟨t, y⟩ ⟨_, ⟨x, hx, rfl⟩⟩
      refine ⟨Set.mem_univ t, ?_⟩
      simpa [G] using hx
    have hcomp : ContDiffOn ℝ 1
        (fun p : ℝ × (Fin n → ℝ) ↦ G (Function.uncurry f (p.1, G p.2)))
        (Set.univ ×ˢ (G '' Ω)) :=
      G.contDiff.comp_contDiffOn (hf_c1.comp hG_c1.contDiffOn hmaps)
    have heq : Function.uncurry (gaugeTransformField δ f) =
        fun p : ℝ × (Fin n → ℝ) ↦ G (Function.uncurry f (p.1, G p.2)) := by
      funext ⟨t, y⟩
      ext i
      rfl
    rwa [heq]
  · rintro t _ ⟨x, hx, rfl⟩
    ext i
    have hGx : (fun j ↦ gaugeWeight δ j * G x j) = x := by
      ext j
      exact congrFun (gaugeLinearEquiv_self_apply δ hδ x) j
    rw [gaugeTransformField_def, gaugeTransformField_def, hGx, hf_per t x hx]
  · intro t y hy i j hij hprev hnext
    rcases hy with ⟨x, hx, rfl⟩
    have hGx : G (G x) = x := gaugeLinearEquiv_self_apply δ hδ x
    have hdiff : DifferentiableAt ℝ (f t) (G (G x)) := by
      rw [hGx]
      exact differentiableAt_of_contDiffOn_uncurry hΩ_open hf_c1 t hx
    rw [partialDeriv_gaugeTransformField hδ hdiff i j, hGx,
      hf_zero t x hx i j hij hprev hnext, mul_zero]
  · intro t y hy i
    rcases hy with ⟨x, hx, rfl⟩
    have hGx : G (G x) = x := gaugeLinearEquiv_self_apply δ hδ x
    have hdiff : DifferentiableAt ℝ (f t) (G (G x)) := by
      rw [hGx]
      exact differentiableAt_of_contDiffOn_uncurry hΩ_open hf_c1 t hx
    rw [partialDeriv_gaugeTransformField hδ hdiff i (ODE.cyclicPrev i), hGx,
      gaugeWeight_mul_prev_eq_simpleSign hδ i]
    have hsq : simpleSign (feedbackProduct δ) i * simpleSign (feedbackProduct δ) i = 1 := by
      rw [simpleSign_def]
      split_ifs
      · rcases hΔ with h1 | h1 <;> simp [h1]
      · norm_num
    have hrew : simpleSign (feedbackProduct δ) i *
        (simpleSign (feedbackProduct δ) i * δ i * partialDeriv f t x i (ODE.cyclicPrev i)) =
        δ i * partialDeriv f t x i (ODE.cyclicPrev i) := by
      calc
        simpleSign (feedbackProduct δ) i *
            (simpleSign (feedbackProduct δ) i * δ i * partialDeriv f t x i (ODE.cyclicPrev i))
            = (simpleSign (feedbackProduct δ) i * simpleSign (feedbackProduct δ) i) *
                (δ i * partialDeriv f t x i (ODE.cyclicPrev i)) := by ring
        _ = δ i * partialDeriv f t x i (ODE.cyclicPrev i) := by rw [hsq, one_mul]
    rw [hrew]
    exact hf_prev t x hx i
  · intro t y hy i
    rcases hy with ⟨x, hx, rfl⟩
    have hGx : G (G x) = x := gaugeLinearEquiv_self_apply δ hδ x
    have hdiff : DifferentiableAt ℝ (f t) (G (G x)) := by
      rw [hGx]
      exact differentiableAt_of_contDiffOn_uncurry hΩ_open hf_c1 t hx
    rw [partialDeriv_gaugeTransformField hδ hdiff i (ODE.cyclicNext i), hGx,
      gaugeWeight_mul_next_eq_simpleSign hδ i]
    have hsq : simpleSign (feedbackProduct δ) (ODE.cyclicNext i) *
        simpleSign (feedbackProduct δ) (ODE.cyclicNext i) = 1 := by
      rw [simpleSign_def]
      split_ifs
      · rcases hΔ with h1 | h1 <;> simp [h1]
      · norm_num
    have hrew : simpleSign (feedbackProduct δ) (ODE.cyclicNext i) *
        (simpleSign (feedbackProduct δ) (ODE.cyclicNext i) * δ (ODE.cyclicNext i) *
          partialDeriv f t x i (ODE.cyclicNext i)) =
        δ (ODE.cyclicNext i) * partialDeriv f t x i (ODE.cyclicNext i) := by
      calc
        simpleSign (feedbackProduct δ) (ODE.cyclicNext i) *
            (simpleSign (feedbackProduct δ) (ODE.cyclicNext i) * δ (ODE.cyclicNext i) *
              partialDeriv f t x i (ODE.cyclicNext i))
            = (simpleSign (feedbackProduct δ) (ODE.cyclicNext i) *
                simpleSign (feedbackProduct δ) (ODE.cyclicNext i)) *
                (δ (ODE.cyclicNext i) * partialDeriv f t x i (ODE.cyclicNext i)) := by ring
        _ = δ (ODE.cyclicNext i) * partialDeriv f t x i (ODE.cyclicNext i) := by rw [hsq, one_mul]
    rw [hrew]
    exact hf_next t x hx i

/-- Exact ODE solution correspondence under `gaugeLinearEquiv`: `x` solves `x'(t) = f t (x t)`
at `t` if and only if `y s = gaugeLinearEquiv δ hδ (x s)` solves
`y'(t) = gaugeTransformField δ f t (y t)` at `t`. -/
theorem hasDerivAt_gaugeTransform_iff {n : ℕ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {x : ℝ → Fin n → ℝ} {t : ℝ} :
    HasDerivAt x (f t (x t)) t ↔
      HasDerivAt (fun s ↦ gaugeLinearEquiv δ hδ (x s))
        (gaugeTransformField δ f t (gaugeLinearEquiv δ hδ (x t))) t := by
  let G := gaugeLinearEquiv δ hδ
  have hGeq : gaugeTransformField δ f t (G (x t)) = G (f t (x t)) := by
    ext i
    have hself : (fun j ↦ gaugeWeight δ j * G (x t) j) = x t := by
      ext j
      simp [G, ← mul_assoc, gaugeWeight_mul_self hδ]
    change gaugeWeight δ i * f t (fun j ↦ gaugeWeight δ j * G (x t) j) i =
      gaugeWeight δ i * f t (x t) i
    rw [hself]
  rw [hGeq]
  constructor
  · intro hx
    exact G.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hx
  · intro hy
    have hcomp : HasDerivAt (fun s ↦ G (G (x s))) (G (G (f t (x t)))) t :=
      G.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hy
    have hfun : (fun s ↦ G (G (x s))) = x := by
      funext s
      exact gaugeLinearEquiv_self_apply δ hδ (x s)
    have hval : G (G (f t (x t))) = f t (x t) := gaugeLinearEquiv_self_apply δ hδ (f t (x t))
    rwa [hfun, hval] at hcomp

end GaugeTransform

end Papers.arxiv_2401_08137
