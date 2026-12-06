module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, "Existence and
   approximation of fixed points of enriched contractions in quasi-Banach spaces",
   arXiv:2404.05754 (v1), https://arxiv.org/abs/2404.05754. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05754.Preliminaries

/-!
# Enriched Contractions and Krasnoselskij Iteration in Quasi-Banach Spaces

Formalization of Section 3 (`Enriched contractions in quasi-Banach spaces`) of Vasile Berinde,
*"Existence and approximation of fixed points of enriched contractions in quasi-Banach spaces"*,
`arXiv:2404.05754v1`.

## Main declarations

* `Papers.arxiv_2404_05754.IsEnrichedContractionWith`,
  `Papers.arxiv_2404_05754.IsEnrichedContraction`: `(b, θ)`-enriched contractions on real
  quasi-normed spaces (Definition 3, Equation (5), `main.tex:284-290`).
* `Papers.arxiv_2404_05754.IsEnrichedContractionWith.norm_sub_le`,
  `Papers.arxiv_2404_05754.IsEnrichedContractionWith.quasiTendsto_comp`,
  `Papers.arxiv_2404_05754.IsEnrichedContractionWith.continuous`: Lipschitz bound and continuity
  of every `(b, θ)`-enriched contraction (`main.tex:296`, `main.tex:532`).
* `Papers.arxiv_2404_05754.averagedMap`, `Papers.arxiv_2404_05754.fixedPoints_averagedMap_eq`,
  `Papers.arxiv_2404_05754.IsEnrichedContractionWith.isQuasiContractingWith_averagedMap`:
  averaged operator `T_λ x = (1 - λ) • x + λ • T x`, fixed-point invariance `Fix(T_λ) = Fix(T)`,
  and contraction equivalence for `λ = (b + 1)⁻¹` (Equation (6), `main.tex:300-307`).
* `Papers.arxiv_2404_05754.krasnoselskijIter`,
  `Papers.arxiv_2404_05754.IsEnrichedContractionWith.existsUnique_isFixedPt`,
  `Papers.arxiv_2404_05754.IsEnrichedContractionWith.fixedPoint`,
  `Papers.arxiv_2404_05754.IsEnrichedContractionWith.quasiTendsto_krasnoselskijIter`,
  `Papers.arxiv_2404_05754.enriched_contraction_principle`: existence and uniqueness of the fixed
  point and convergence of the Krasnoselskij iterative scheme in quasi-Banach spaces
  (Theorem 2, Equation (7), `main.tex:309-375`).
* `Papers.arxiv_2404_05754.IsEnrichedContractionWith.norm_krasnoselskijIter_sub_fixedPoint_le`,
  `Papers.arxiv_2404_05754.banach_enriched_contraction_principle`: direct-regime error
  estimate (Remark 3.2, `main.tex:411-413`) and Banach-space specialization
  (Corollary 3, Equations (12)–(13), `main.tex:415-434`).

## Source correspondence

* Definition 3, Equation (5) (`main.tex:284-290`): `IsEnrichedContractionWith`,
  `IsEnrichedContraction`.
* Remark 3.1(2) (`main.tex:296`) and Section 5 item 3 (`main.tex:532`):
  `IsEnrichedContractionWith.norm_sub_le`, `quasiTendsto_comp`, `continuous`.
* Equation (6) (`main.tex:300-307`): `averagedMap`, `fixedPoints_averagedMap_eq`.
* Theorem 2, Equation (7) (`main.tex:309-327`, proof `main.tex:329-375`):
  `existsUnique_isFixedPt`, `fixedPoint`, `fixedPoints_eq_singleton`,
  `quasiTendsto_krasnoselskijIter`, `enriched_contraction_principle`.
* Remark 3.2 (`main.tex:411-413`): `norm_krasnoselskijIter_sub_fixedPoint_le`.
* Corollary 3, Equations (12)–(13) (`main.tex:415-434`): `banach_enriched_contraction_principle`.
-/

public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2404_05754

/-! ### `(b, θ)`-Enriched Contractions (Definition 3, Equation (5), `main.tex:284-290`) -/

section EnrichedDef

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X]

/-- Predicate asserting that `T : X → X` is a `(b, θ)`-enriched contraction on `(X, ‖·‖)`:
`0 ≤ b`, `0 ≤ θ < b + 1`, and `‖b • (x - y) + T x - T y‖ ≤ θ * ‖x - y‖` for all `x, y : X`
(Definition 3, Equation (5), `main.tex:284-290`). -/
@[expose] def IsEnrichedContractionWith (b θ : ℝ) (T : X → X) : Prop :=
  0 ≤ b ∧ 0 ≤ θ ∧ θ < b + 1 ∧ ∀ x y : X, ‖b • (x - y) + T x - T y‖ ≤ θ * ‖x - y‖

theorem isEnrichedContractionWith_def (b θ : ℝ) (T : X → X) :
    IsEnrichedContractionWith b θ T =
      (0 ≤ b ∧ 0 ≤ θ ∧ θ < b + 1 ∧ ∀ x y : X, ‖b • (x - y) + T x - T y‖ ≤ θ * ‖x - y‖) := rfl

@[simp, grind =]
theorem isEnrichedContractionWith_iff (b θ : ℝ) (T : X → X) :
    IsEnrichedContractionWith b θ T ↔
      0 ≤ b ∧ 0 ≤ θ ∧ θ < b + 1 ∧ ∀ x y : X, ‖b • (x - y) + T x - T y‖ ≤ θ * ‖x - y‖ := Iff.rfl

/-- Predicate asserting that `T : X → X` is an enriched contraction for some parameters
`b ≥ 0` and `θ ∈ [0, b + 1)`. -/
@[expose] def IsEnrichedContraction (T : X → X) : Prop :=
  ∃ b θ : ℝ, IsEnrichedContractionWith b θ T

theorem isEnrichedContraction_def (T : X → X) :
    IsEnrichedContraction T = ∃ b θ : ℝ, IsEnrichedContractionWith b θ T := rfl

@[simp, grind =]
theorem isEnrichedContraction_iff (T : X → X) :
    IsEnrichedContraction T ↔ ∃ b θ : ℝ, IsEnrichedContractionWith b θ T := Iff.rfl

variable {b θ : ℝ} {T : X → X}

theorem IsEnrichedContractionWith.nonneg_b (hT : IsEnrichedContractionWith b θ T) : 0 ≤ b := hT.1
theorem IsEnrichedContractionWith.nonneg_theta (hT : IsEnrichedContractionWith b θ T) : 0 ≤ θ :=
  hT.2.1
theorem IsEnrichedContractionWith.theta_lt (hT : IsEnrichedContractionWith b θ T) : θ < b + 1 :=
  hT.2.2.1
theorem IsEnrichedContractionWith.bound (hT : IsEnrichedContractionWith b θ T) (x y : X) :
    ‖b • (x - y) + T x - T y‖ ≤ θ * ‖x - y‖ := hT.2.2.2 x y

theorem IsEnrichedContractionWith.isEnrichedContraction (hT : IsEnrichedContractionWith b θ T) :
    IsEnrichedContraction T := ⟨b, θ, hT⟩

/-- Every `c`-quasi-contraction is a `(0, c)`-enriched contraction (`main.tex:293-295`). -/
theorem IsEnrichedContractionWith.of_isQuasiContractingWith {c : ℝ}
    (hT : NormedSpace.IsQuasiContractingWith c T) : IsEnrichedContractionWith 0 c T := by
  refine ⟨le_rfl, hT.nonneg, by linarith [hT.lt_one], fun x y ↦ ?_⟩
  simpa only [zero_smul, zero_add] using hT.norm_sub_le x y

/-- Lipschitz bound in quasi-norm for any `(b, θ)`-enriched contraction (`main.tex:296`, `532`):
`‖T x - T y‖ ≤ C * (θ + b) * ‖x - y‖`. -/
theorem IsEnrichedContractionWith.norm_sub_le {C : ℝ} (hT : IsEnrichedContractionWith b θ T)
    (hX : NormedSpace.IsQuasiNorm ℝ X C) (x y : X) :
    ‖T x - T y‖ ≤ C * (θ + b) * ‖x - y‖ := by
  have hid : T x - T y = (b • (x - y) + T x - T y) + (-(b • (x - y))) := by abel
  calc ‖T x - T y‖ = ‖(b • (x - y) + T x - T y) + (-(b • (x - y)))‖ := by rw [hid]
    _ ≤ C * (‖b • (x - y) + T x - T y‖ + ‖-(b • (x - y))‖) := hX.norm_add_le _ _
    _ = C * (‖b • (x - y) + T x - T y‖ + b * ‖x - y‖) := by
        rw [hX.norm_neg, hX.norm_smul, Real.norm_eq_abs, abs_of_nonneg hT.nonneg_b]
    _ ≤ C * (θ * ‖x - y‖ + b * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (hT.bound x y) _) hX.pos.le
    _ = C * (θ + b) * ‖x - y‖ := by ring

/-- Sequential quasi-continuity of any `(b, θ)`-enriched contraction (`main.tex:296`, `532`). -/
theorem IsEnrichedContractionWith.quasiTendsto_comp {C : ℝ} (hT : IsEnrichedContractionWith b θ T)
    (hX : NormedSpace.IsQuasiNorm ℝ X C) {u : ℕ → X} {l : X} (hu : NormedSpace.QuasiTendsto u l) :
    NormedSpace.QuasiTendsto (fun n ↦ T (u n)) (T l) := by
  refine NormedSpace.QuasiTendsto.of_le_tendsto_zero hX.norm_nonneg
    (fun n ↦ hT.norm_sub_le hX (u n) l) ?_
  simpa only [mul_zero] using tendsto_const_nhds.mul hu

/-- Topological continuity of any `(b, θ)`-enriched contraction on a quasi-normed space
(`main.tex:296`, `532`). -/
theorem IsEnrichedContractionWith.continuous [UniformSpace X] [Bornology X] {C : ℝ}
    (hT : IsEnrichedContractionWith b θ T) (hX : NormedSpace.IsQuasiNormedSpace ℝ X C) :
    Continuous T := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, (hX.nhds_hasBasis (T x₀)).tendsto_right_iff]
  intro ε hε
  have hK : 0 < C * (θ + b) + 1 := by
    have : 0 ≤ C * (θ + b) :=
      mul_nonneg hX.isQuasiNorm.pos.le (add_nonneg hT.nonneg_theta hT.nonneg_b)
    linarith
  filter_upwards [(hX.nhds_hasBasis x₀).mem_of_mem (div_pos hε hK)] with x hx
  have hle : ‖T x - T x₀‖ ≤ (C * (θ + b) + 1) * ‖x - x₀‖ := by
    calc ‖T x - T x₀‖ ≤ C * (θ + b) * ‖x - x₀‖ := hT.norm_sub_le hX.isQuasiNorm x x₀
      _ ≤ (C * (θ + b) + 1) * ‖x - x₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (hX.norm_nonneg _)
  calc ‖T x - T x₀‖ ≤ (C * (θ + b) + 1) * ‖x - x₀‖ := hle
    _ < (C * (θ + b) + 1) * (ε / (C * (θ + b) + 1)) := mul_lt_mul_of_pos_left hx hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

end EnrichedDef

/-! ### Averaged Operator `T_λ` and Krasnoselskij Iteration -/

section AveragedAndKrasnoselskij

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The averaged operator `T_λ x = (1 - λ) • x + λ • T x` (Equation (6),
`main.tex:300-303`). -/
@[expose] def averagedMap (lam : ℝ) (T : X → X) (x : X) : X :=
  (1 - lam) • x + lam • T x

theorem averagedMap_def (lam : ℝ) (T : X → X) :
    averagedMap lam T = fun x ↦ (1 - lam) • x + lam • T x := rfl

@[simp, grind =]
theorem averagedMap_apply (lam : ℝ) (T : X → X) (x : X) :
    averagedMap lam T x = (1 - lam) • x + lam • T x := rfl

@[simp, grind =]
theorem averagedMap_one (T : X → X) : averagedMap 1 T = T := by
  ext x; simp [averagedMap]

@[simp, grind =]
theorem averagedMap_zero (T : X → X) : averagedMap 0 T = id := by
  ext x; simp [averagedMap]

/-- For `λ ≠ 0`, `x` is a fixed point of `T_λ` if and only if `x` is a fixed point of `T`
(`main.tex:304`). -/
@[simp]
theorem isFixedPt_averagedMap_iff {lam : ℝ} (hlam : lam ≠ 0) (T : X → X) (x : X) :
    Function.IsFixedPt (averagedMap lam T) x ↔ Function.IsFixedPt T x := by
  simp only [Function.IsFixedPt, averagedMap_apply]
  constructor
  · intro h
    have h1 : lam • T x = lam • x := by
      have hsub : ((1 - lam) • x + lam • T x) - (1 - lam) • x = x - (1 - lam) • x :=
        congrArg (· - (1 - lam) • x) h
      rw [add_sub_cancel_left, sub_smul, one_smul, sub_sub_cancel] at hsub
      exact hsub
    exact smul_right_injective X hlam h1
  · intro h
    rw [h, ← add_smul, sub_add_cancel, one_smul]

/-- Fixed-point set invariance `Fix(T_λ) = Fix(T)` for `λ ≠ 0` (`main.tex:304`). -/
theorem fixedPoints_averagedMap_eq {lam : ℝ} (hlam : lam ≠ 0) (T : X → X) :
    Function.fixedPoints (averagedMap lam T) = Function.fixedPoints T := by
  ext x; exact isFixedPt_averagedMap_iff hlam T x

/-- The Krasnoselskij iterative sequence `x_{n+1} = (1 - λ) • x_n + λ • T x_n` starting from `x₀`,
represented as `(averagedMap lam T)^[n] x₀` (Equation (7), `main.tex:316-318`). -/
@[expose] def krasnoselskijIter (lam : ℝ) (T : X → X) (x₀ : X) (n : ℕ) : X :=
  (averagedMap lam T)^[n] x₀

theorem krasnoselskijIter_def (lam : ℝ) (T : X → X) (x₀ : X) :
    krasnoselskijIter lam T x₀ = fun n ↦ (averagedMap lam T)^[n] x₀ := rfl

@[simp, grind =]
theorem krasnoselskijIter_zero (lam : ℝ) (T : X → X) (x₀ : X) :
    krasnoselskijIter lam T x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem krasnoselskijIter_succ (lam : ℝ) (T : X → X) (x₀ : X) (n : ℕ) :
    krasnoselskijIter lam T x₀ (n + 1) =
      (1 - lam) • krasnoselskijIter lam T x₀ n + lam • T (krasnoselskijIter lam T x₀ n) := by
  rw [krasnoselskijIter, Function.iterate_succ_apply', averagedMap_apply]
  rfl

end AveragedAndKrasnoselskij

/-! ### Enriched Contraction Principle in Quasi-Banach Spaces -/

section EnrichedPrinciple

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X]

/-- Parameter bridge (`main.tex:332-343` and `371`): for any `(b, θ)`-enriched contraction `T`,
setting `λ = 1 / (b + 1) ∈ (0, 1]` and `c = θ / (b + 1) ∈ [0, 1)` makes the averaged mapping
`T_λ` a `c`-quasi-contraction (`NormedSpace.IsQuasiContractingWith c (averagedMap λ T)`). -/
theorem IsEnrichedContractionWith.isQuasiContractingWith_averagedMap {C b θ : ℝ} {T : X → X}
    (hT : IsEnrichedContractionWith b θ T) (hX : NormedSpace.IsQuasiNorm ℝ X C) :
    NormedSpace.IsQuasiContractingWith (θ / (b + 1)) (averagedMap (1 / (b + 1)) T) := by
  have hb1 : 0 < b + 1 := by linarith [hT.nonneg_b]
  refine ⟨div_nonneg hT.nonneg_theta hb1.le, (div_lt_one hb1).mpr hT.theta_lt, fun x y ↦ ?_⟩
  have h1sub : 1 - 1 / (b + 1) = b * (1 / (b + 1)) := by field_simp [hb1.ne']; ring
  have hdiff : averagedMap (1 / (b + 1)) T x - averagedMap (1 / (b + 1)) T y =
      (1 / (b + 1)) • (b • (x - y) + T x - T y) := by
    simp only [averagedMap_apply, h1sub, mul_smul]
    module
  rw [hdiff, hX.norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hb1)]
  calc (1 / (b + 1)) * ‖b • (x - y) + T x - T y‖
      ≤ (1 / (b + 1)) * (θ * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hT.bound x y) (one_div_pos.mpr hb1).le
    _ = θ / (b + 1) * ‖x - y‖ := by ring

/-- Step-ratio contraction along Krasnoselskij iterates (Equation (10), `main.tex:348-351`):
for `λ = 1 / (b + 1)` and `c = θ / (b + 1)`,
`‖x_{n+2} - x_{n+1}‖ ≤ c * ‖x_{n+1} - x_n‖`. -/
theorem IsEnrichedContractionWith.krasnoselskijIter_step_le {C b θ : ℝ} {T : X → X}
    (hT : IsEnrichedContractionWith b θ T) (hX : NormedSpace.IsQuasiNorm ℝ X C)
    (x₀ : X) (n : ℕ) :
    ‖krasnoselskijIter (1 / (b + 1)) T x₀ (n + 2) -
        krasnoselskijIter (1 / (b + 1)) T x₀ (n + 1)‖ ≤
      (θ / (b + 1)) *
        ‖krasnoselskijIter (1 / (b + 1)) T x₀ (n + 1) -
          krasnoselskijIter (1 / (b + 1)) T x₀ n‖ := by
  have havg := hT.isQuasiContractingWith_averagedMap hX
  simpa only [krasnoselskijIter, Function.iterate_succ_apply'] using
    havg.norm_sub_le ((averagedMap (1 / (b + 1)) T)^[n + 1] x₀)
      ((averagedMap (1 / (b + 1)) T)^[n] x₀)

/-- **Theorem 2 part (i)** (`main.tex:309-312`): every `(b, θ)`-enriched contraction
`T : X → X` on a quasi-Banach space has a unique fixed point in `X`. -/
theorem IsEnrichedContractionWith.existsUnique_isFixedPt {C b θ : ℝ} {T : X → X}
    (hT : IsEnrichedContractionWith b θ T) (hX : NormedSpace.IsQuasiNorm ℝ X C)
    (hcomp : NormedSpace.IsQuasiComplete X) :
    ∃! p : X, Function.IsFixedPt T p := by
  have hb1 : 0 < b + 1 := by linarith [hT.nonneg_b]
  have hlam : (1 / (b + 1) : ℝ) ≠ 0 := (one_div_pos.mpr hb1).ne'
  obtain ⟨p, hp, huniq⟩ :=
    (hT.isQuasiContractingWith_averagedMap hX).existsUnique_isFixedPt hX hcomp
  exact ⟨p, (isFixedPt_averagedMap_iff hlam T p).mp hp,
    fun q hq ↦ huniq q ((isFixedPt_averagedMap_iff hlam T q).mpr hq)⟩

/-- The unique fixed point of a `(b, θ)`-enriched contraction `T : X → X` on a quasi-Banach
space. -/
@[expose] noncomputable def IsEnrichedContractionWith.fixedPoint {C b θ : ℝ} {T : X → X}
    (hT : IsEnrichedContractionWith b θ T) (hX : NormedSpace.IsQuasiNorm ℝ X C)
    (hcomp : NormedSpace.IsQuasiComplete X) : X :=
  Classical.choose (hT.existsUnique_isFixedPt hX hcomp)

theorem IsEnrichedContractionWith.fixedPoint_def {C b θ : ℝ} {T : X → X}
    (hT : IsEnrichedContractionWith b θ T) (hX : NormedSpace.IsQuasiNorm ℝ X C)
    (hcomp : NormedSpace.IsQuasiComplete X) :
    hT.fixedPoint hX hcomp = Classical.choose (hT.existsUnique_isFixedPt hX hcomp) := rfl

theorem IsEnrichedContractionWith.isFixedPt_fixedPoint {C b θ : ℝ} {T : X → X}
    (hT : IsEnrichedContractionWith b θ T) (hX : NormedSpace.IsQuasiNorm ℝ X C)
    (hcomp : NormedSpace.IsQuasiComplete X) :
    Function.IsFixedPt T (hT.fixedPoint hX hcomp) :=
  (Classical.choose_spec (hT.existsUnique_isFixedPt hX hcomp)).1

theorem IsEnrichedContractionWith.map_fixedPoint {C b θ : ℝ} {T : X → X}
    (hT : IsEnrichedContractionWith b θ T) (hX : NormedSpace.IsQuasiNorm ℝ X C)
    (hcomp : NormedSpace.IsQuasiComplete X) :
    T (hT.fixedPoint hX hcomp) = hT.fixedPoint hX hcomp :=
  (hT.isFixedPt_fixedPoint hX hcomp).eq

theorem IsEnrichedContractionWith.eq_fixedPoint_of_isFixedPt {C b θ : ℝ} {T : X → X}
    (hT : IsEnrichedContractionWith b θ T) (hX : NormedSpace.IsQuasiNorm ℝ X C)
    (hcomp : NormedSpace.IsQuasiComplete X) {q : X} (hq : Function.IsFixedPt T q) :
    q = hT.fixedPoint hX hcomp :=
  (Classical.choose_spec (hT.existsUnique_isFixedPt hX hcomp)).2 q hq

theorem IsEnrichedContractionWith.fixedPoints_eq_singleton {C b θ : ℝ} {T : X → X}
    (hT : IsEnrichedContractionWith b θ T) (hX : NormedSpace.IsQuasiNorm ℝ X C)
    (hcomp : NormedSpace.IsQuasiComplete X) :
    Function.fixedPoints T = {hT.fixedPoint hX hcomp} := by
  ext x; simp only [Function.mem_fixedPoints, Set.mem_singleton_iff]
  exact ⟨fun hx ↦ hT.eq_fixedPoint_of_isFixedPt hX hcomp hx,
    fun hx ↦ hx ▸ hT.isFixedPt_fixedPoint hX hcomp⟩

/-- **Theorem 2 part (ii)** (Equation (7), `main.tex:314-319`, proof `main.tex:344-374`):
for `λ = 1 / (b + 1) ∈ (0, 1]`, the Krasnoselskij iteration `x_{n+1} = (1 - λ) • x_n + λ • T x_n`
quasi-converges to `hT.fixedPoint hX hcomp` for every initial point `x₀ : X`. -/
theorem IsEnrichedContractionWith.quasiTendsto_krasnoselskijIter {C b θ : ℝ} {T : X → X}
    (hT : IsEnrichedContractionWith b θ T) (hX : NormedSpace.IsQuasiNorm ℝ X C)
    (hcomp : NormedSpace.IsQuasiComplete X) (x₀ : X) :
    NormedSpace.QuasiTendsto (krasnoselskijIter (1 / (b + 1)) T x₀) (hT.fixedPoint hX hcomp) := by
  have hb1 : 0 < b + 1 := by linarith [hT.nonneg_b]
  have hlam : (1 / (b + 1) : ℝ) ≠ 0 := (one_div_pos.mpr hb1).ne'
  have havg := hT.isQuasiContractingWith_averagedMap hX
  have hqc : NormedSpace.IsQuasiCauchy (krasnoselskijIter (1 / (b + 1)) T x₀) :=
    isQuasiCauchy_of_step_ratio_le hX havg.nonneg havg.lt_one (hT.krasnoselskijIter_step_le hX x₀)
  obtain ⟨q, hq⟩ := hcomp _ hqc
  have hq_comp : NormedSpace.QuasiTendsto
      (fun n ↦ averagedMap (1 / (b + 1)) T (krasnoselskijIter (1 / (b + 1)) T x₀ n))
      (averagedMap (1 / (b + 1)) T q) :=
    havg.quasiTendsto_comp hX.norm_nonneg hq
  have hq_shift : NormedSpace.QuasiTendsto
      (fun n ↦ averagedMap (1 / (b + 1)) T (krasnoselskijIter (1 / (b + 1)) T x₀ n)) q := by
    simpa only [krasnoselskijIter, Function.iterate_succ_apply'] using hq.comp_add 1
  have hfp_avg : Function.IsFixedPt (averagedMap (1 / (b + 1)) T) q :=
    hX.eq_of_quasiTendsto hq_comp hq_shift
  have hfp : Function.IsFixedPt T q := (isFixedPt_averagedMap_iff hlam T q).mp hfp_avg
  rwa [hT.eq_fixedPoint_of_isFixedPt hX hcomp hfp] at hq

/-- **Theorem 2** (Equation (7), `main.tex:309-327`): existence and uniqueness of the fixed
point `p` (`Fix(T) = {p}`) and existence of `λ ∈ (0, 1]` such that the Krasnoselskij iteration
quasi-converges to `p` for every `x₀ : X`. -/
theorem enriched_contraction_principle {C b θ : ℝ} {T : X → X}
    (hT : IsEnrichedContractionWith b θ T) (hX : NormedSpace.IsQuasiNorm ℝ X C)
    (hcomp : NormedSpace.IsQuasiComplete X) :
    ∃ p : X, Function.fixedPoints T = {p} ∧
      ∃ lam ∈ Set.Ioc (0 : ℝ) 1,
        ∀ x₀ : X, NormedSpace.QuasiTendsto (krasnoselskijIter lam T x₀) p := by
  have hb1 : 0 < b + 1 := by linarith [hT.nonneg_b]
  refine ⟨hT.fixedPoint hX hcomp, hT.fixedPoints_eq_singleton hX hcomp, 1 / (b + 1),
    ⟨one_div_pos.mpr hb1, (div_le_one hb1).mpr (by linarith [hT.nonneg_b])⟩,
    hT.quasiTendsto_krasnoselskijIter hX hcomp⟩

/-- Direct-regime (`C * (θ / (b + 1)) < 1`) error estimate in quasi-Banach spaces
(Remark 3.2, `main.tex:411-413`): for `λ = 1 / (b + 1)`, `c = θ / (b + 1)`, `1 ≤ n`, and
`i : ℕ`, `‖x_{n+i-1} - p‖ ≤ C * c ^ i / (1 - C * c) * ‖x_n - x_{n-1}‖`. -/
theorem IsEnrichedContractionWith.norm_krasnoselskijIter_sub_fixedPoint_le
    {C b θ : ℝ} {T : X → X} (hT : IsEnrichedContractionWith b θ T)
    (hX : NormedSpace.IsQuasiNorm ℝ X C) (hcomp : NormedSpace.IsQuasiComplete X)
    (hCc : C * (θ / (b + 1)) < 1) (x₀ : X) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    ‖krasnoselskijIter (1 / (b + 1)) T x₀ (n + i - 1) - hT.fixedPoint hX hcomp‖ ≤
      C * (θ / (b + 1)) ^ i / (1 - C * (θ / (b + 1))) *
        ‖krasnoselskijIter (1 / (b + 1)) T x₀ n -
          krasnoselskijIter (1 / (b + 1)) T x₀ (n - 1)‖ := by
  have hb1 : 0 < b + 1 := by linarith [hT.nonneg_b]
  have hlam : (1 / (b + 1) : ℝ) ≠ 0 := (one_div_pos.mpr hb1).ne'
  have havg := hT.isQuasiContractingWith_averagedMap hX
  have hfp_eq : havg.fixedPoint hX hcomp = hT.fixedPoint hX hcomp :=
    hT.eq_fixedPoint_of_isFixedPt hX hcomp
      ((isFixedPt_averagedMap_iff hlam T _).mp (havg.isFixedPt_fixedPoint hX hcomp))
  rw [← hfp_eq]
  exact havg.norm_iterate_add_sub_one_sub_fixedPoint_le hX hcomp hCc x₀ hn i

end EnrichedPrinciple

/-! ### Banach Space Specialization (Corollary 3, Equations (12)–(13), Berinde & Păcurar 2020) -/

section BanachCorollary

/-- **Corollary 3** (Equations (12)–(13), `main.tex:415-434`; Berinde & Păcurar 2020,
Theorem 2.4): if `(X, ‖·‖)` is a real Banach space and `T : X → X` is a `(b, θ)`-enriched
contraction, then `(i)` `Fix(T) = {p}`, `(ii)` there exists `λ ∈ (0, 1]` such that the
Krasnoselskij iteration converges to `p` for every `x₀ : X`, and `(iii)` for `c = θ / (b + 1)`,
`1 ≤ n`, and `i : ℕ`, `‖x_{n+i-1} - p‖ ≤ c ^ i / (1 - c) * ‖x_n - x_{n-1}‖`. -/
theorem banach_enriched_contraction_principle {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {b θ : ℝ} {T : X → X}
    (hT : IsEnrichedContractionWith b θ T) :
    ∃ p : X, Function.fixedPoints T = {p} ∧
      ∃ lam ∈ Set.Ioc (0 : ℝ) 1,
        (∀ x₀ : X, Filter.Tendsto (krasnoselskijIter lam T x₀) Filter.atTop (𝓝 p)) ∧
        (∀ (x₀ : X) {n : ℕ}, 1 ≤ n → ∀ i : ℕ,
          ‖krasnoselskijIter lam T x₀ (n + i - 1) - p‖ ≤
            (θ / (b + 1)) ^ i / (1 - θ / (b + 1)) *
              ‖krasnoselskijIter lam T x₀ n - krasnoselskijIter lam T x₀ (n - 1)‖) := by
  have hX : NormedSpace.IsQuasiNorm ℝ X 1 := NormedSpace.IsQuasiNorm.ofNormedSpace ℝ X
  have hcomp : NormedSpace.IsQuasiComplete X :=
    (NormedSpace.isQuasiComplete_iff_completeSpace X).mp inferInstance
  have hb1 : 0 < b + 1 := by linarith [hT.nonneg_b]
  have hCc : 1 * (θ / (b + 1)) < 1 := by
    rw [one_mul]; exact (div_lt_one hb1).mpr hT.theta_lt
  refine ⟨hT.fixedPoint hX hcomp, hT.fixedPoints_eq_singleton hX hcomp, 1 / (b + 1),
    ⟨one_div_pos.mpr hb1, (div_le_one hb1).mpr (by linarith [hT.nonneg_b])⟩,
    fun x₀ ↦ NormedSpace.quasiTendsto_iff_tendsto_normed.mp
      (hT.quasiTendsto_krasnoselskijIter hX hcomp x₀),
    fun x₀ {n} hn i ↦ ?_⟩
  simpa only [one_mul] using
    hT.norm_krasnoselskijIter_sub_fixedPoint_le hX hcomp hCc x₀ hn i

end BanachCorollary

end Papers.arxiv_2404_05754
