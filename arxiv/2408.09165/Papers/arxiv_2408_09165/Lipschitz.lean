module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Wang, Jizheng Huang, Yu Liu,
   "Boundedness of fractional integrals and fractional derivatives on Laguerre Lipschitz
   spaces", arXiv:2408.09165, https://arxiv.org/abs/2408.09165. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_09165/README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2408_09165.ForwardDiff
public import Papers.arxiv_2408_09165.PoissonSemigroup

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Laguerre Lipschitz Spaces

Formalizes the Laguerre Lipschitz spaces `Lip_β(μ_α)`, their seminorms `A_β(f)` and norms
`‖f‖_{Lip_β(μ_α)}`, localization to `(0, t₀)`, order independence and comparability,
monotonicity in `β`, and repaired semigroup difference estimates under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_09165.laguerreLipOrder`: `n = ⌊β⌋₊ + 1`.
* `Papers.arxiv_2408_09165.HasLaguerreDerivBound`: pointwise/essential-supremum bound
  `‖∂_t^k P_t^α f‖_∞ ≤ A t^{-k + β}` on `(0, ∞)^d`.
* `Papers.arxiv_2408_09165.IsLaguerreLipschitz`,
  `Papers.arxiv_2408_09165.laguerreLipschitzConst`,
  `Papers.arxiv_2408_09165.laguerreLipschitzNorm`,
  `Papers.arxiv_2408_09165.laguerreLipschitzSubspace`.
* `Papers.arxiv_2408_09165.hasLaguerreDerivBound_of_nhdsGT`: Remark 3.2.
* `Papers.arxiv_2408_09165.exists_const_hasLaguerreDerivBound_le`,
  `Papers.arxiv_2408_09165.exists_hasLaguerreDerivBound_iff`: Proposition 3.1.
* `Papers.arxiv_2408_09165.isLaguerreLipschitz_mono`,
  `Papers.arxiv_2408_09165.exists_laguerreLipschitzNorm_le_of_lt`: Proposition 3.2.
* `Papers.arxiv_2408_09165.eLpNorm_top_poissonLaguerreSemigroup_sub_le`: repaired
  Proposition 3.3.
* `Papers.arxiv_2408_09165.eLpNorm_top_forwardDiff_poissonLaguerreSemigroup_le`,
  `Papers.arxiv_2408_09165.eLpNorm_top_forwardDiff_poissonLaguerreSemigroup_lip_le`
  (repaired `\label{eq29}`).

## Source correspondence

* Section 3 (`main.tex:520-651`): `\label{def3.1}`, `\label{eq18.1}`.
* Section 4 (`main.tex:1028-1059`): `\label{eq28}`, `\label{eq29}`.
  Note that `α` is generalized from `(-1/2, ∞)^d` to `(-1, ∞)^d` throughout `pro3.1` and
  `pro3.2` since the kernel bounds in `PoissonSemigroup` hold for all `α_i > -1`.

## Formalization Notes

* Literal `\label{eq18.1}` (`‖P_t^α f - f‖_∞ ≤ A_β(f) t^β`, `main.tex:641-643`) is missing the
  factor `1 / β` from integrating `s^{-1 + β}` on `(0, t)`. The literal missing-`1 / β` form is
  refuted in `LipschitzErrata.lean` and repaired here as `(A_β(f) / β) t^β`.
* Literal `\label{eq29}` (`‖(P_t^α - I)^n f‖_∞ ≤ A_β(f) t^β`, `main.tex:1035-1037`) is missing
  the factor `n / β` from integrating `n s^{β - 1}` on `(0, t)`. The literal missing-`n / β` form
  is refuted in `LipschitzErrata.lean` and repaired here as `(n / β) A_β(f) t^β`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2408_09165

/-! ### 1. Laguerre Lipschitz Order, Derivative Bounds, and Space `Lip_β(μ_α)` -/

/-- The canonical derivative order `n = ⌊β⌋₊ + 1` in Definition 3.1,
the smallest positive integer strictly greater than `β` (for `0 ≤ β`). -/
def laguerreLipOrder (β : ℝ) : ℕ :=
  Nat.floor β + 1

/-- Definitional unfolding of `laguerreLipOrder`. -/
theorem laguerreLipOrder_def (β : ℝ) : laguerreLipOrder β = Nat.floor β + 1 := by rfl

/-- `laguerreLipOrder β` is always strictly positive. -/
@[simp]
theorem laguerreLipOrder_pos (β : ℝ) : 0 < laguerreLipOrder β := by
  rw [laguerreLipOrder_def]; exact Nat.succ_pos _

/-- `1 ≤ laguerreLipOrder β` for every `β : ℝ`. -/
theorem one_le_laguerreLipOrder (β : ℝ) : 1 ≤ laguerreLipOrder β := laguerreLipOrder_pos β

/-- `β < (laguerreLipOrder β : ℝ)` for every `β : ℝ`. -/
theorem lt_laguerreLipOrder (β : ℝ) : β < (laguerreLipOrder β : ℝ) := by
  rw [laguerreLipOrder_def, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one β

/-- Minimality of `laguerreLipOrder β`: for `0 ≤ β`, any integer `n > β` satisfies
`laguerreLipOrder β ≤ n`. -/
theorem laguerreLipOrder_minimal {β : ℝ} {n : ℕ} (hβ : 0 ≤ β) (hn : β < (n : ℝ)) :
    laguerreLipOrder β ≤ n := by
  rw [laguerreLipOrder_def]; exact Nat.succ_le_of_lt ((Nat.floor_lt hβ).mpr hn)

/-- For `β < 1`, `laguerreLipOrder β = 1`. -/
theorem laguerreLipOrder_eq_one {β : ℝ} (hβ : β < 1) : laguerreLipOrder β = 1 := by
  rw [laguerreLipOrder_def, Nat.floor_eq_zero.mpr hβ]

/-- For `1 ≤ β`, `2 ≤ laguerreLipOrder β`. -/
theorem two_le_laguerreLipOrder {β : ℝ} (hβ : 1 ≤ β) : 2 ≤ laguerreLipOrder β := by
  rw [laguerreLipOrder_def]
  exact Nat.succ_le_succ ((Nat.le_floor_iff (by linarith)).mpr (by norm_cast))

/-- Monotonicity of `laguerreLipOrder` in `β`. -/
theorem laguerreLipOrder_mono {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) :
    laguerreLipOrder β₁ ≤ laguerreLipOrder β₂ := by
  rw [laguerreLipOrder_def, laguerreLipOrder_def]; exact Nat.succ_le_succ (Nat.floor_mono h)

/-- The `k`-th order time-derivative growth condition (`\label{eq15}`, `main.tex:525`):
`0 ≤ A` and `|∂_t^k P_t^α f x| ≤ A t^{-k + β}` for all `t > 0` and `x ∈ (0, ∞)^d`. -/
def HasLaguerreDerivBound {d : ℕ} (α : Fin d → ℝ) (β : ℝ) (k : ℕ)
    (f : (Fin d → ℝ) → ℝ) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ {t : ℝ}, 0 < t → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
    |iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f x) t| ≤ A * t ^ (-(k : ℝ) + β)

/-- Definitional unfolding of `HasLaguerreDerivBound`. -/
theorem hasLaguerreDerivBound_def {d : ℕ} (α : Fin d → ℝ) (β : ℝ) (k : ℕ)
    (f : (Fin d → ℝ) → ℝ) (A : ℝ) :
    HasLaguerreDerivBound α β k f A ↔
      0 ≤ A ∧ ∀ {t : ℝ}, 0 < t → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
        |iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f x) t| ≤
          A * t ^ (-(k : ℝ) + β) := by
  rfl

/-- Any constant witnessing `HasLaguerreDerivBound` is nonnegative. -/
theorem hasLaguerreDerivBound_nonneg {d : ℕ} {α : Fin d → ℝ} {β : ℝ} {k : ℕ}
    {f : (Fin d → ℝ) → ℝ} {A : ℝ} (h : HasLaguerreDerivBound α β k f A) : 0 ≤ A :=
  h.1

/-- Monotonicity of `HasLaguerreDerivBound` in the constant `A`. -/
theorem hasLaguerreDerivBound_mono_const {d : ℕ} {α : Fin d → ℝ} {β : ℝ} {k : ℕ}
    {f : (Fin d → ℝ) → ℝ} {A B : ℝ} (hA : HasLaguerreDerivBound α β k f A) (hAB : A ≤ B) :
    HasLaguerreDerivBound α β k f B := by
  refine ⟨hA.1.trans hAB, fun {t} ht {x} hx ↦ ?_⟩
  exact (hA.2 ht hx).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_pos_of_pos ht _).le)

private lemma poissonLaguerreSemigroup_zero_fun {d : ℕ} (α : Fin d → ℝ) (t : ℝ)
    (x : Fin d → ℝ) : poissonLaguerreSemigroup α t (fun _ ↦ 0) x = 0 := by
  have h := poissonLaguerreSemigroup_const_mul α t 0 (fun _ ↦ 1) x
  simpa using h

/-- The zero function satisfies `HasLaguerreDerivBound α β k 0 0`. -/
theorem hasLaguerreDerivBound_zero {d : ℕ} (α : Fin d → ℝ) (β : ℝ) (k : ℕ) :
    HasLaguerreDerivBound α β k (fun _ ↦ 0) 0 := by
  refine ⟨le_rfl, fun {t} _ {x} _ ↦ ?_⟩
  simp [poissonLaguerreSemigroup_zero_fun]

/-- For `1 ≤ k`, every constant function satisfies `HasLaguerreDerivBound α β k (fun _ ↦ c) 0`. -/
theorem hasLaguerreDerivBound_const {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (β : ℝ) {k : ℕ} (hk : 1 ≤ k) (c : ℝ) :
    HasLaguerreDerivBound α β k (fun _ ↦ c) 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  refine ⟨le_rfl, fun {t} ht {x} hx ↦ ?_⟩
  have heq : (fun u ↦ poissonLaguerreSemigroup α u (fun _ ↦ c) x) =ᶠ[𝓝 t] fun _ ↦ c := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
    have h1 : (fun _ : Fin d → ℝ ↦ c) = fun y ↦ c * (fun _ ↦ (1 : ℝ)) y := by
      ext _; ring
    rw [h1, poissonLaguerreSemigroup_const_mul, poissonLaguerreSemigroup_one hα hu.le hx, mul_one]
  rw [heq.iteratedDeriv_eq, iteratedDeriv_succ']
  simp

/-- Scalar scaling for `HasLaguerreDerivBound`. -/
theorem hasLaguerreDerivBound_const_mul {d : ℕ} {α : Fin d → ℝ} {β : ℝ} {k : ℕ}
    {f : (Fin d → ℝ) → ℝ} {A : ℝ} (hA : HasLaguerreDerivBound α β k f A) (c : ℝ) :
    HasLaguerreDerivBound α β k (fun x ↦ c * f x) (|c| * A) := by
  refine ⟨mul_nonneg (abs_nonneg c) hA.1, fun {t} ht {x} hx ↦ ?_⟩
  have heq : (fun u ↦ poissonLaguerreSemigroup α u (fun y ↦ c * f y) x) =
      fun u ↦ c * poissonLaguerreSemigroup α u f x :=
    funext fun u ↦ poissonLaguerreSemigroup_const_mul α u c f x
  rw [heq, iteratedDeriv_const_mul_field, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA.2 ht hx) (abs_nonneg c)

/-- Negation for `HasLaguerreDerivBound`. -/
theorem hasLaguerreDerivBound_neg {d : ℕ} {α : Fin d → ℝ} {β : ℝ} {k : ℕ}
    {f : (Fin d → ℝ) → ℝ} {A : ℝ} (hA : HasLaguerreDerivBound α β k f A) :
    HasLaguerreDerivBound α β k (fun x ↦ -f x) A := by
  simpa using hasLaguerreDerivBound_const_mul hA (-1)

/-- Additivity for `HasLaguerreDerivBound` on `L^∞(μ_α)`. -/
theorem hasLaguerreDerivBound_add {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {β : ℝ} {k : ℕ} {f g : (Fin d → ℝ) → ℝ} {A B : ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) (hg : MemLp g ⊤ (laguerreMeasureMulti α))
    (hA : HasLaguerreDerivBound α β k f A) (hB : HasLaguerreDerivBound α β k g B) :
    HasLaguerreDerivBound α β k (fun x ↦ f x + g x) (A + B) := by
  refine ⟨add_nonneg hA.1 hB.1, fun {t} ht {x} hx ↦ ?_⟩
  have hfun : (fun u ↦ poissonLaguerreSemigroup α u (fun y ↦ f y + g y) x) =
      fun u ↦ poissonLaguerreSemigroup α u f x + poissonLaguerreSemigroup α u g x :=
    funext fun u ↦ poissonLaguerreSemigroup_add_fun hα u hf hg hx
  have hcf : ContDiffAt ℝ k (fun u ↦ poissonLaguerreSemigroup α u f x) t :=
    ((contDiffOn_poissonLaguerreSemigroup_left hα hf hx).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt (isOpen_Ioi.mem_nhds ht)
  have hcg : ContDiffAt ℝ k (fun u ↦ poissonLaguerreSemigroup α u g x) t :=
    ((contDiffOn_poissonLaguerreSemigroup_left hα hg hx).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt (isOpen_Ioi.mem_nhds ht)
  rw [hfun, iteratedDeriv_fun_add hcf hcg, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hA.2 ht hx) (hB.2 ht hx))

/-- Subtraction for `HasLaguerreDerivBound` on `L^∞(μ_α)`. -/
theorem hasLaguerreDerivBound_sub {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {β : ℝ} {k : ℕ} {f g : (Fin d → ℝ) → ℝ} {A B : ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) (hg : MemLp g ⊤ (laguerreMeasureMulti α))
    (hA : HasLaguerreDerivBound α β k f A) (hB : HasLaguerreDerivBound α β k g B) :
    HasLaguerreDerivBound α β k (fun x ↦ f x - g x) (A + B) := by
  have hsub : (fun x ↦ f x - g x) = fun x ↦ f x + (-g) x := funext fun _ ↦ sub_eq_add_neg _ _
  rw [hsub]
  exact hasLaguerreDerivBound_add hα hf hg.neg hA (hasLaguerreDerivBound_neg hB)

private lemma poissonLaguerreSemigroup_congr_ae {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {t : ℝ} (ht : 0 < t) {f g : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) (hg : MemLp g ⊤ (laguerreMeasureMulti α))
    (hfg : f =ᵐ[laguerreMeasureMulti α] g) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    poissonLaguerreSemigroup α t f x = poissonLaguerreSemigroup α t g x := by
  rw [poissonLaguerreSemigroup_eq_setIntegral_kernel hα ht hf hx,
    poissonLaguerreSemigroup_eq_setIntegral_kernel hα ht hg hx]
  refine integral_congr_ae ?_
  filter_upwards [(ae_laguerreMeasureMulti_iff_ae_posOrthant hα).mp hfg] with y hy
  rw [hy]

/-- `HasLaguerreDerivBound` depends only on the `μ_α`-a.e. equivalence class of `f`. -/
theorem hasLaguerreDerivBound_congr_ae {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (β : ℝ) (k : ℕ) {f g : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) (hg : MemLp g ⊤ (laguerreMeasureMulti α))
    (hfg : f =ᵐ[laguerreMeasureMulti α] g) (A : ℝ) :
    HasLaguerreDerivBound α β k f A ↔ HasLaguerreDerivBound α β k g A := by
  have hEq : ∀ {t : ℝ}, 0 < t → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
      iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f x) t =
        iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u g x) t := by
    intro t ht x hx
    have hev : (fun u ↦ poissonLaguerreSemigroup α u f x) =ᶠ[𝓝 t]
        fun u ↦ poissonLaguerreSemigroup α u g x :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun u (hu : 0 < u) ↦
        poissonLaguerreSemigroup_congr_ae hα hu hf hg hfg hx
    exact hev.iteratedDeriv_eq k
  constructor
  · rintro ⟨hA, hbd⟩
    refine ⟨hA, fun {t} ht {x} hx ↦ ?_⟩
    rw [← hEq ht hx]
    exact hbd ht hx
  · rintro ⟨hA, hbd⟩
    refine ⟨hA, fun {t} ht {x} hx ↦ ?_⟩
    rw [hEq ht hx]
    exact hbd ht hx

/-- Equivalence between `HasLaguerreDerivBound α β k f A` and the `L^∞(μ_α)` essential-supremum
bound `eLpNorm (∂_t^k P_t^α f) ⊤ μ_α ≤ ENNReal.ofReal (A t^{-k + β})`, valid because
`x ↦ ∂_t^k P_t^α f x` is continuous on the open positive orthant `(0, ∞)^d`. -/
theorem hasLaguerreDerivBound_iff_eLpNorm_le {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (β : ℝ) (k : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α))
    (A : ℝ) :
    HasLaguerreDerivBound α β k f A ↔
      0 ≤ A ∧ ∀ {t : ℝ}, 0 < t →
        eLpNorm (fun x ↦ iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f x) t) ⊤
          (laguerreMeasureMulti α) ≤ ENNReal.ofReal (A * t ^ (-(k : ℝ) + β)) := by
  constructor
  · rintro ⟨hA, hbd⟩
    refine ⟨hA, fun {t} ht ↦ ?_⟩
    have hm : AEStronglyMeasurable
        (fun x ↦ iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f x) t)
        (laguerreMeasureMulti α) :=
      ((continuousOn_iteratedDeriv_poissonLaguerreSemigroup hα k ht hf).aestronglyMeasurable
        (measurableSet_posOrthant d)).mono_ac (laguerreMeasureMulti_absolutelyContinuous hα)
    have hle := eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞)) hm
      ((ae_mem_posOrthant_laguerreMeasureMulti α).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hbd ht hx)
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using hle
  · rintro ⟨hA, hbd⟩
    refine ⟨hA, fun {t} ht {x} hx ↦ ?_⟩
    let g : (Fin d → ℝ) → ℝ :=
      fun y ↦ iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f y) t
    let M : ℝ := A * t ^ (-(k : ℝ) + β)
    have hM : 0 ≤ M := mul_nonneg hA (Real.rpow_pos_of_pos ht _).le
    by_contra hlt
    push Not at hlt
    let U : Set (Fin d → ℝ) := posOrthant d ∩ (fun y ↦ |g y|) ⁻¹' Set.Ioi M
    have hU_open : IsOpen U :=
      (continuousOn_iteratedDeriv_poissonLaguerreSemigroup hα k ht hf).abs.isOpen_inter_preimage
        (isOpen_posOrthant d) isOpen_Ioi
    have hxU : x ∈ U := ⟨hx, hlt⟩
    have hvol_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hxU⟩
    have hμ_pos : 0 < laguerreMeasureMulti α U := by
      by_contra hzero
      have hμ0 : laguerreMeasureMulti α U = 0 := le_antisymm (not_lt.mp hzero) bot_le
      have hvol0 := (volume_posOrthant_absolutelyContinuous hα) hμ0
      rw [Measure.restrict_apply hU_open.measurableSet,
        Set.inter_eq_left.mpr Set.inter_subset_left] at hvol0
      exact hvol_pos.ne' hvol0
    have hae : ∀ᵐ y ∂laguerreMeasureMulti α, |g y| ≤ M := by
      have hm : AEStronglyMeasurable g (laguerreMeasureMulti α) :=
        ((continuousOn_iteratedDeriv_poissonLaguerreSemigroup hα k ht hf).aestronglyMeasurable
          (measurableSet_posOrthant d)).mono_ac (laguerreMeasureMulti_absolutelyContinuous hα)
      have hle : eLpNormEssSup g (laguerreMeasureMulti α) ≤ ENNReal.ofReal M := by
        rw [← eLpNorm_exponent_top hm]
        exact hbd ht
      filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := laguerreMeasureMulti α)] with y hy
      have hy' : ‖g y‖ₑ ≤ ENNReal.ofReal M := hy.trans hle
      rw [Real.eNorm_eq_ofReal_abs] at hy'
      exact (ENNReal.ofReal_le_ofReal_iff hM).mp hy'
    have hnull : laguerreMeasureMulti α U = 0 :=
      measure_mono_null (fun _ hy ↦ not_le.mpr hy.2) (ae_iff.mp hae)
    exact hμ_pos.ne' hnull

/-- Membership in the Laguerre Lipschitz space `Lip_β(μ_α)` (`\label{def3.1}`, `main.tex:522`):
`f ∈ L^∞(μ_α)` and `∃ A, HasLaguerreDerivBound α β (laguerreLipOrder β) f A`. -/
def IsLaguerreLipschitz {d : ℕ} (α : Fin d → ℝ) (β : ℝ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  MemLp f ⊤ (laguerreMeasureMulti α) ∧
    ∃ A : ℝ, HasLaguerreDerivBound α β (laguerreLipOrder β) f A

/-- Definitional unfolding of `IsLaguerreLipschitz`. -/
theorem isLaguerreLipschitz_def {d : ℕ} (α : Fin d → ℝ) (β : ℝ) (f : (Fin d → ℝ) → ℝ) :
    IsLaguerreLipschitz α β f ↔
      MemLp f ⊤ (laguerreMeasureMulti α) ∧
        ∃ A : ℝ, HasLaguerreDerivBound α β (laguerreLipOrder β) f A := by
  rfl

/-- Extract `MemLp f ⊤ (laguerreMeasureMulti α)` from `IsLaguerreLipschitz α β f`. -/
theorem IsLaguerreLipschitz.memLp {d : ℕ} {α : Fin d → ℝ} {β : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsLaguerreLipschitz α β f) : MemLp f ⊤ (laguerreMeasureMulti α) :=
  hf.1

/-- Extract the existence of a derivative bound from `IsLaguerreLipschitz α β f`. -/
theorem IsLaguerreLipschitz.exists_bound {d : ℕ} {α : Fin d → ℝ} {β : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf : IsLaguerreLipschitz α β f) :
    ∃ A : ℝ, HasLaguerreDerivBound α β (laguerreLipOrder β) f A :=
  hf.2

/-- The optimal Laguerre Lipschitz constant `A_β(f)` (`\label{def3.1}`, `main.tex:532`),
defined as the infimum of all `A ≥ 0` satisfying
`HasLaguerreDerivBound α β (laguerreLipOrder β) f A`. -/
def laguerreLipschitzConst {d : ℕ} (α : Fin d → ℝ) (β : ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  sInf {A : ℝ | HasLaguerreDerivBound α β (laguerreLipOrder β) f A}

/-- Definitional unfolding of `laguerreLipschitzConst`. -/
theorem laguerreLipschitzConst_def {d : ℕ} (α : Fin d → ℝ) (β : ℝ) (f : (Fin d → ℝ) → ℝ) :
    laguerreLipschitzConst α β f =
      sInf {A : ℝ | HasLaguerreDerivBound α β (laguerreLipOrder β) f A} := by rfl

/-- Nonnegativity of `laguerreLipschitzConst`. -/
theorem laguerreLipschitzConst_nonneg {d : ℕ} (α : Fin d → ℝ) (β : ℝ)
    (f : (Fin d → ℝ) → ℝ) : 0 ≤ laguerreLipschitzConst α β f := by
  rw [laguerreLipschitzConst_def]; exact Real.sInf_nonneg fun _ hA ↦ hA.1

/-- Upper bound `laguerreLipschitzConst α β f ≤ A` for any admissible constant `A`. -/
theorem laguerreLipschitzConst_le {d : ℕ} {α : Fin d → ℝ} {β : ℝ} {f : (Fin d → ℝ) → ℝ}
    {A : ℝ} (hA : HasLaguerreDerivBound α β (laguerreLipOrder β) f A) :
    laguerreLipschitzConst α β f ≤ A := by
  rw [laguerreLipschitzConst_def]; exact csInf_le ⟨0, fun _ hB ↦ hB.1⟩ hA

/-- The infimum `A_β(f)` itself satisfies `HasLaguerreDerivBound` whenever
`∃ A, HasLaguerreDerivBound α β (laguerreLipOrder β) f A` (in particular for
`IsLaguerreLipschitz α β f`). -/
theorem hasLaguerreDerivBound_laguerreLipschitzConst_of_exists {d : ℕ} {α : Fin d → ℝ}
    {β : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hex : ∃ A : ℝ, HasLaguerreDerivBound α β (laguerreLipOrder β) f A) :
    HasLaguerreDerivBound α β (laguerreLipOrder β) f (laguerreLipschitzConst α β f) := by
  refine ⟨laguerreLipschitzConst_nonneg α β f, fun {t} ht {x} hx ↦ ?_⟩
  set n := laguerreLipOrder β
  have hpow : 0 < t ^ (-(n : ℝ) + β) := Real.rpow_pos_of_pos ht _
  refine (div_le_iff₀ hpow).mp ?_
  rw [laguerreLipschitzConst_def]
  exact le_csInf hex fun _ hA ↦ (div_le_iff₀ hpow).mpr (hA.2 ht hx)

/-- The infimum `A_β(f)` satisfies `HasLaguerreDerivBound` for every `f ∈ Lip_β(μ_α)`. -/
theorem hasLaguerreDerivBound_laguerreLipschitzConst {d : ℕ} {α : Fin d → ℝ} {β : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf : IsLaguerreLipschitz α β f) :
    HasLaguerreDerivBound α β (laguerreLipOrder β) f (laguerreLipschitzConst α β f) :=
  hasLaguerreDerivBound_laguerreLipschitzConst_of_exists hf.exists_bound

/-- `A_β(0) = 0`. -/
@[simp]
theorem laguerreLipschitzConst_zero {d : ℕ} (α : Fin d → ℝ) (β : ℝ) :
    laguerreLipschitzConst α β (fun _ ↦ 0) = 0 :=
  le_antisymm (laguerreLipschitzConst_le (hasLaguerreDerivBound_zero α β (laguerreLipOrder β)))
    (laguerreLipschitzConst_nonneg α β _)

/-- `A_β(c) = 0` for every constant function `fun _ ↦ c`. -/
@[simp]
theorem laguerreLipschitzConst_const_eq_zero {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (β c : ℝ) : laguerreLipschitzConst α β (fun _ ↦ c) = 0 :=
  le_antisymm
    (laguerreLipschitzConst_le (hasLaguerreDerivBound_const hα β (one_le_laguerreLipOrder β) c))
    (laguerreLipschitzConst_nonneg α β _)

/-- Scalar homogeneity `A_β(c * f) = |c| * A_β(f)`. -/
@[simp]
theorem laguerreLipschitzConst_const_mul {d : ℕ} (α : Fin d → ℝ) (β c : ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    laguerreLipschitzConst α β (fun x ↦ c * f x) = |c| * laguerreLipschitzConst α β f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    have heq : (fun x ↦ c⁻¹ * (c * f x)) = f := funext fun x ↦ by field_simp [hc]
    by_cases hex : ∃ A : ℝ, HasLaguerreDerivBound α β (laguerreLipOrder β) f A
    · refine le_antisymm
        (laguerreLipschitzConst_le (hasLaguerreDerivBound_const_mul
          (hasLaguerreDerivBound_laguerreLipschitzConst_of_exists hex) c)) ?_
      have hex_mul : ∃ B : ℝ,
          HasLaguerreDerivBound α β (laguerreLipOrder β) (fun x ↦ c * f x) B :=
        let ⟨A, hA⟩ := hex; ⟨|c| * A, hasLaguerreDerivBound_const_mul hA c⟩
      have hbd_inv := hasLaguerreDerivBound_const_mul
        (hasLaguerreDerivBound_laguerreLipschitzConst_of_exists hex_mul) c⁻¹
      rw [heq, abs_inv] at hbd_inv
      exact (le_div_iff₀' hcpos).mp
        (by simpa [div_eq_inv_mul] using laguerreLipschitzConst_le hbd_inv)
    · have hex_mul : ¬ ∃ B : ℝ,
          HasLaguerreDerivBound α β (laguerreLipOrder β) (fun x ↦ c * f x) B := by
        rintro ⟨B, hB⟩
        exact hex ⟨|c⁻¹| * B, by simpa [heq] using hasLaguerreDerivBound_const_mul hB c⁻¹⟩
      have hS1 : {A : ℝ | HasLaguerreDerivBound α β (laguerreLipOrder β) f A} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun A hA ↦ hex ⟨A, hA⟩
      have hS2 : {B : ℝ | HasLaguerreDerivBound α β (laguerreLipOrder β)
          (fun x ↦ c * f x) B} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun B hB ↦ hex_mul ⟨B, hB⟩
      simp [laguerreLipschitzConst_def, hS1, hS2]

/-- Negation invariance `A_β(-f) = A_β(f)`. -/
@[simp]
theorem laguerreLipschitzConst_neg {d : ℕ} (α : Fin d → ℝ) (β : ℝ) (f : (Fin d → ℝ) → ℝ) :
    laguerreLipschitzConst α β (fun x ↦ -f x) = laguerreLipschitzConst α β f := by
  simpa using laguerreLipschitzConst_const_mul α β (-1) f

/-- Subadditivity `A_β(f + g) ≤ A_β(f) + A_β(g)` for `IsLaguerreLipschitz` functions. -/
theorem laguerreLipschitzConst_add_le {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) {β : ℝ}
    {f g : (Fin d → ℝ) → ℝ} (hf : IsLaguerreLipschitz α β f) (hg : IsLaguerreLipschitz α β g) :
    laguerreLipschitzConst α β (fun x ↦ f x + g x) ≤
      laguerreLipschitzConst α β f + laguerreLipschitzConst α β g :=
  laguerreLipschitzConst_le (hasLaguerreDerivBound_add hα hf.memLp hg.memLp
    (hasLaguerreDerivBound_laguerreLipschitzConst hf)
    (hasLaguerreDerivBound_laguerreLipschitzConst hg))

/-- `laguerreLipschitzConst` respects `μ_α`-a.e. equality on `L^∞(μ_α)`. -/
theorem laguerreLipschitzConst_congr_ae {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (β : ℝ) {f g : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) (hg : MemLp g ⊤ (laguerreMeasureMulti α))
    (hfg : f =ᵐ[laguerreMeasureMulti α] g) :
    laguerreLipschitzConst α β f = laguerreLipschitzConst α β g := by
  rw [laguerreLipschitzConst_def, laguerreLipschitzConst_def]
  congr 1; ext A; exact hasLaguerreDerivBound_congr_ae hα β (laguerreLipOrder β) hf hg hfg A

/-- The Laguerre Lipschitz norm `‖f‖_{Lip_β(μ_α)} = ‖f‖_∞ + A_β(f)`
(`\label{def3.1}`, `main.tex:530`). -/
def laguerreLipschitzNorm {d : ℕ} (α : Fin d → ℝ) (β : ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal + laguerreLipschitzConst α β f

/-- Definitional unfolding of `laguerreLipschitzNorm`. -/
theorem laguerreLipschitzNorm_def {d : ℕ} (α : Fin d → ℝ) (β : ℝ) (f : (Fin d → ℝ) → ℝ) :
    laguerreLipschitzNorm α β f =
      (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal + laguerreLipschitzConst α β f := by rfl

/-- Nonnegativity of `laguerreLipschitzNorm`. -/
theorem laguerreLipschitzNorm_nonneg {d : ℕ} (α : Fin d → ℝ) (β : ℝ) (f : (Fin d → ℝ) → ℝ) :
    0 ≤ laguerreLipschitzNorm α β f := by
  rw [laguerreLipschitzNorm_def]
  exact add_nonneg ENNReal.toReal_nonneg (laguerreLipschitzConst_nonneg α β f)

/-- Bound `(eLpNorm f ⊤ μ_α).toReal ≤ laguerreLipschitzNorm α β f`. -/
theorem eLpNorm_toReal_le_laguerreLipschitzNorm {d : ℕ} (α : Fin d → ℝ) (β : ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal ≤ laguerreLipschitzNorm α β f := by
  rw [laguerreLipschitzNorm_def]
  exact le_add_of_nonneg_right (laguerreLipschitzConst_nonneg α β f)

/-- Bound `laguerreLipschitzConst α β f ≤ laguerreLipschitzNorm α β f`. -/
theorem laguerreLipschitzConst_le_laguerreLipschitzNorm {d : ℕ} (α : Fin d → ℝ) (β : ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    laguerreLipschitzConst α β f ≤ laguerreLipschitzNorm α β f := by
  rw [laguerreLipschitzNorm_def]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- `‖0‖_{Lip_β(μ_α)} = 0`. -/
@[simp]
theorem laguerreLipschitzNorm_zero {d : ℕ} (α : Fin d → ℝ) (β : ℝ) :
    laguerreLipschitzNorm α β (fun _ ↦ 0) = 0 := by
  simp [laguerreLipschitzNorm_def]

/-- `‖c‖_{Lip_β(μ_α)} = |c|` for constants `fun _ ↦ c`. -/
@[simp]
theorem laguerreLipschitzNorm_const {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) (β c : ℝ) :
    laguerreLipschitzNorm α β (fun _ ↦ c) = |c| := by
  have _ := isProbabilityMeasure_laguerreMeasureMulti hα
  rw [laguerreLipschitzNorm_def, laguerreLipschitzConst_const_eq_zero hα β c, add_zero,
    eLpNorm_const c (by norm_num : (⊤ : ℝ≥0∞) ≠ 0) (IsProbabilityMeasure.ne_zero _),
    Real.eNorm_eq_ofReal_abs]
  simp [ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Scalar homogeneity `‖c * f‖_{Lip_β(μ_α)} = |c| * ‖f‖_{Lip_β(μ_α)}`. -/
@[simp]
theorem laguerreLipschitzNorm_const_mul {d : ℕ} (α : Fin d → ℝ) (β c : ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    laguerreLipschitzNorm α β (fun x ↦ c * f x) = |c| * laguerreLipschitzNorm α β f := by
  rw [laguerreLipschitzNorm_def, laguerreLipschitzNorm_def, laguerreLipschitzConst_const_mul]
  have hsmul : (fun x ↦ c * f x) = c • f := rfl
  rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c)]
  ring

/-- Negation invariance `‖-f‖_{Lip_β(μ_α)} = ‖f‖_{Lip_β(μ_α)}`. -/
@[simp]
theorem laguerreLipschitzNorm_neg {d : ℕ} (α : Fin d → ℝ) (β : ℝ) (f : (Fin d → ℝ) → ℝ) :
    laguerreLipschitzNorm α β (fun x ↦ -f x) = laguerreLipschitzNorm α β f := by
  simpa using laguerreLipschitzNorm_const_mul α β (-1) f

/-- Triangle inequality for `laguerreLipschitzNorm`. -/
theorem laguerreLipschitzNorm_add_le {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) {β : ℝ}
    {f g : (Fin d → ℝ) → ℝ} (hf : IsLaguerreLipschitz α β f) (hg : IsLaguerreLipschitz α β g) :
    laguerreLipschitzNorm α β (fun x ↦ f x + g x) ≤
      laguerreLipschitzNorm α β f + laguerreLipschitzNorm α β g := by
  rw [laguerreLipschitzNorm_def, laguerreLipschitzNorm_def, laguerreLipschitzNorm_def]
  have hsum : eLpNorm (fun x ↦ f x + g x) ⊤ (laguerreMeasureMulti α) ≤
      eLpNorm f ⊤ (laguerreMeasureMulti α) + eLpNorm g ⊤ (laguerreMeasureMulti α) :=
    eLpNorm_add_le (f := f) (g := g) le_top
  have hsum_real : (eLpNorm (fun x ↦ f x + g x) ⊤ (laguerreMeasureMulti α)).toReal ≤
      (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal +
        (eLpNorm g ⊤ (laguerreMeasureMulti α)).toReal :=
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨hf.memLp.eLpNorm_lt_top.ne, hg.memLp.eLpNorm_lt_top.ne⟩) hsum).trans_eq
      (ENNReal.toReal_add hf.memLp.eLpNorm_lt_top.ne hg.memLp.eLpNorm_lt_top.ne)
  linarith [laguerreLipschitzConst_add_le hα hf hg]

/-- `laguerreLipschitzNorm` respects `μ_α`-a.e. equality on `L^∞(μ_α)`. -/
theorem laguerreLipschitzNorm_congr_ae {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (β : ℝ) {f g : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) (hg : MemLp g ⊤ (laguerreMeasureMulti α))
    (hfg : f =ᵐ[laguerreMeasureMulti α] g) :
    laguerreLipschitzNorm α β f = laguerreLipschitzNorm α β g := by
  rw [laguerreLipschitzNorm_def, laguerreLipschitzNorm_def, eLpNorm_congr_ae hfg,
    laguerreLipschitzConst_congr_ae hα β hf hg hfg]

/-- `0 ∈ Lip_β(μ_α)`. -/
theorem isLaguerreLipschitz_zero {d : ℕ} (α : Fin d → ℝ) (β : ℝ) :
    IsLaguerreLipschitz α β (fun _ ↦ 0) :=
  ⟨MemLp.zero, 0, hasLaguerreDerivBound_zero α β (laguerreLipOrder β)⟩

/-- Constant functions belong to `Lip_β(μ_α)`. -/
theorem isLaguerreLipschitz_const {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) (β c : ℝ) :
    IsLaguerreLipschitz α β (fun _ ↦ c) := by
  have _ := isProbabilityMeasure_laguerreMeasureMulti hα
  exact ⟨memLp_const c, 0, hasLaguerreDerivBound_const hα β (one_le_laguerreLipOrder β) c⟩

/-- Scalar multiplication preserves `Lip_β(μ_α)`. -/
theorem isLaguerreLipschitz_const_mul {d : ℕ} {α : Fin d → ℝ} {β : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf : IsLaguerreLipschitz α β f) (c : ℝ) :
    IsLaguerreLipschitz α β (fun x ↦ c * f x) :=
  let ⟨A, hA⟩ := hf.exists_bound
  ⟨hf.memLp.const_smul c, |c| * A, hasLaguerreDerivBound_const_mul hA c⟩

/-- Scalar multiplication `c • f` preserves `Lip_β(μ_α)`. -/
theorem isLaguerreLipschitz_smul {d : ℕ} {α : Fin d → ℝ} {β : ℝ}
    {f : (Fin d → ℝ) → ℝ} (hf : IsLaguerreLipschitz α β f) (c : ℝ) :
    IsLaguerreLipschitz α β (c • f) :=
  isLaguerreLipschitz_const_mul hf c

/-- Negation preserves `Lip_β(μ_α)`. -/
theorem isLaguerreLipschitz_neg {d : ℕ} {α : Fin d → ℝ} {β : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : IsLaguerreLipschitz α β f) : IsLaguerreLipschitz α β (fun x ↦ -f x) :=
  let ⟨A, hA⟩ := hf.exists_bound
  ⟨hf.memLp.neg, A, hasLaguerreDerivBound_neg hA⟩

/-- Addition preserves `Lip_β(μ_α)`. -/
theorem isLaguerreLipschitz_add {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) {β : ℝ}
    {f g : (Fin d → ℝ) → ℝ} (hf : IsLaguerreLipschitz α β f) (hg : IsLaguerreLipschitz α β g) :
    IsLaguerreLipschitz α β (fun x ↦ f x + g x) :=
  let ⟨A, hA⟩ := hf.exists_bound; let ⟨B, hB⟩ := hg.exists_bound
  ⟨hf.memLp.add hg.memLp, A + B, hasLaguerreDerivBound_add hα hf.memLp hg.memLp hA hB⟩

/-- Subtraction preserves `Lip_β(μ_α)`. -/
theorem isLaguerreLipschitz_sub {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) {β : ℝ}
    {f g : (Fin d → ℝ) → ℝ} (hf : IsLaguerreLipschitz α β f) (hg : IsLaguerreLipschitz α β g) :
    IsLaguerreLipschitz α β (fun x ↦ f x - g x) :=
  let ⟨A, hA⟩ := hf.exists_bound; let ⟨B, hB⟩ := hg.exists_bound
  ⟨hf.memLp.sub hg.memLp, A + B, hasLaguerreDerivBound_sub hα hf.memLp hg.memLp hA hB⟩

/-- `IsLaguerreLipschitz` respects `μ_α`-a.e. equality. -/
theorem isLaguerreLipschitz_congr_ae {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (β : ℝ) {f g : (Fin d → ℝ) → ℝ} (hfg : f =ᵐ[laguerreMeasureMulti α] g) :
    IsLaguerreLipschitz α β f ↔ IsLaguerreLipschitz α β g := by
  constructor
  · intro hf
    obtain ⟨A, hA⟩ := hf.exists_bound
    exact ⟨hf.memLp.ae_eq hfg, A, (hasLaguerreDerivBound_congr_ae hα β (laguerreLipOrder β)
      hf.memLp (hf.memLp.ae_eq hfg) hfg A).mp hA⟩
  · intro hg
    obtain ⟨A, hA⟩ := hg.exists_bound
    exact ⟨hg.memLp.ae_eq hfg.symm, A, (hasLaguerreDerivBound_congr_ae hα β (laguerreLipOrder β)
      (hg.memLp.ae_eq hfg.symm) hg.memLp hfg A).mpr hA⟩

/-- For any `f ∈ L^∞(μ_α)` and `t₀ > 0`, the Poisson–Laguerre regularized function
`P_{t₀}^α f` belongs to `Lip_β(μ_α)` for all `β ≥ 0`. -/
theorem isLaguerreLipschitz_poissonLaguerreSemigroup {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {β : ℝ} (hβ : 0 ≤ β) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    IsLaguerreLipschitz α β (poissonLaguerreSemigroup α t₀ f) := by
  refine ⟨memLp_top_poissonLaguerreSemigroup hα ht₀.le hf, ?_⟩
  set n := laguerreLipOrder β
  obtain ⟨C, hC, hbd⟩ := abs_iteratedDeriv_poissonLaguerreSemigroup_le hα n
  let M := (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
  refine ⟨C / t₀ ^ β * M, mul_nonneg (div_nonneg hC.le (Real.rpow_pos_of_pos ht₀ β).le)
    ENNReal.toReal_nonneg, fun {t} ht {x} hx ↦ ?_⟩
  have heq : (fun u ↦ poissonLaguerreSemigroup α u (poissonLaguerreSemigroup α t₀ f) x) =ᶠ[𝓝 t]
      fun u ↦ poissonLaguerreSemigroup α (u + t₀) f x :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds ht) fun u (hu : 0 < u) ↦
      poissonLaguerreSemigroup_add hα hu.le ht₀.le hf hx
  rw [heq.iteratedDeriv_eq n,
    congrFun (iteratedDeriv_comp_add_const (n := n) (s := t₀)
      (f := fun v ↦ poissonLaguerreSemigroup α v f x)) t]
  have h1 := hbd (add_pos ht ht₀) hf hx
  have hscale : C / (t + t₀) ^ n ≤ (C / t₀ ^ β) * t ^ (-(n : ℝ) + β) := by
    have hinv : ((t + t₀) ^ n)⁻¹ ≤ (t₀ ^ β)⁻¹ * t ^ (-(n : ℝ) + β) := by
      rcases le_or_gt t t₀ with hle | hgt
      · have h1' : t ^ ((n : ℝ) - β) ≤ t₀ ^ ((n : ℝ) - β) :=
          Real.rpow_le_rpow ht.le hle (by linarith [lt_laguerreLipOrder β])
        have hrp : t₀ ^ (-(n : ℝ) + β) ≤ t ^ (-(n : ℝ) + β) := by
          rw [show -(n : ℝ) + β = -((n : ℝ) - β) by ring, Real.rpow_neg ht₀.le,
            Real.rpow_neg ht.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ht _) h1'
        calc ((t + t₀) ^ n)⁻¹ ≤ (t₀ ^ n)⁻¹ :=
              inv_anti₀ (pow_pos ht₀ n) (pow_le_pow_left₀ ht₀.le (by linarith) n)
          _ = (t₀ ^ β)⁻¹ * t₀ ^ (-(n : ℝ) + β) := by
              rw [← Real.rpow_natCast t₀ n, ← Real.rpow_neg ht₀.le, ← Real.rpow_neg ht₀.le,
                ← Real.rpow_add ht₀]; congr 1; ring
          _ ≤ (t₀ ^ β)⁻¹ * t ^ (-(n : ℝ) + β) :=
              mul_le_mul_of_nonneg_left hrp (inv_nonneg.mpr (Real.rpow_pos_of_pos ht₀ β).le)
      · calc ((t + t₀) ^ n)⁻¹ ≤ (t ^ n)⁻¹ :=
              inv_anti₀ (pow_pos ht n) (pow_le_pow_left₀ ht.le (by linarith) n)
          _ = (t ^ β)⁻¹ * t ^ (-(n : ℝ) + β) := by
              rw [← Real.rpow_natCast t n, ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le,
                ← Real.rpow_add ht]; congr 1; ring
          _ ≤ (t₀ ^ β)⁻¹ * t ^ (-(n : ℝ) + β) :=
              mul_le_mul_of_nonneg_right
                (inv_anti₀ (Real.rpow_pos_of_pos ht₀ β) (Real.rpow_le_rpow ht₀.le hgt.le hβ))
                (Real.rpow_pos_of_pos ht _).le
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left hinv hC.le
  calc |iteratedDeriv n (fun v ↦ poissonLaguerreSemigroup α v f x) (t + t₀)|
      ≤ C / (t + t₀) ^ n * M := h1
    _ ≤ ((C / t₀ ^ β) * t ^ (-(n : ℝ) + β)) * M :=
        mul_le_mul_of_nonneg_right hscale ENNReal.toReal_nonneg
    _ = (C / t₀ ^ β * M) * t ^ (-(n : ℝ) + β) := by ring

/-- The Laguerre Lipschitz space `Lip_β(μ_α)` realized as a canonical `ℝ`-linear submodule of
`Lp ℝ ⊤ (laguerreMeasureMulti α)`. -/
def laguerreLipschitzSubspace {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) (β : ℝ) :
    Submodule ℝ (Lp ℝ ⊤ (laguerreMeasureMulti α)) where
  carrier := {u | IsLaguerreLipschitz α β (u : (Fin d → ℝ) → ℝ)}
  zero_mem' := by
    have hz : (0 : Lp ℝ ⊤ (laguerreMeasureMulti α)) =ᵐ[laguerreMeasureMulti α] fun _ ↦ (0 : ℝ) :=
      Lp.coeFn_zero ℝ ⊤ (laguerreMeasureMulti α)
    exact (isLaguerreLipschitz_congr_ae hα β hz).mpr (isLaguerreLipschitz_zero α β)
  add_mem' {u v} hu hv := by
    have hae : ((u + v : Lp ℝ ⊤ (laguerreMeasureMulti α)) : (Fin d → ℝ) → ℝ) =ᵐ[
        laguerreMeasureMulti α] fun x ↦ (u : (Fin d → ℝ) → ℝ) x + (v : (Fin d → ℝ) → ℝ) x :=
      Lp.coeFn_add u v
    exact (isLaguerreLipschitz_congr_ae hα β hae).mpr (isLaguerreLipschitz_add hα hu hv)
  smul_mem' c {u} hu := by
    have hae : ((c • u : Lp ℝ ⊤ (laguerreMeasureMulti α)) : (Fin d → ℝ) → ℝ) =ᵐ[
        laguerreMeasureMulti α] fun x ↦ c * (u : (Fin d → ℝ) → ℝ) x := by
      filter_upwards [Lp.coeFn_smul c u] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
    exact (isLaguerreLipschitz_congr_ae hα β hae).mpr (isLaguerreLipschitz_const_mul hu c)

/-- Membership characterization for `laguerreLipschitzSubspace`. -/
@[simp]
theorem mem_laguerreLipschitzSubspace_iff {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (β : ℝ) (u : Lp ℝ ⊤ (laguerreMeasureMulti α)) :
    u ∈ laguerreLipschitzSubspace hα β ↔ IsLaguerreLipschitz α β (u : (Fin d → ℝ) → ℝ) := by
  rfl

/-- Constant functions inhabit `laguerreLipschitzSubspace`. -/
theorem toLp_const_mem_laguerreLipschitzSubspace {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (β c : ℝ) :
    have _ := isProbabilityMeasure_laguerreMeasureMulti hα
    (memLp_const c).toLp (fun _ ↦ c) ∈ laguerreLipschitzSubspace hα β := by
  have _ := isProbabilityMeasure_laguerreMeasureMulti hα
  rw [mem_laguerreLipschitzSubspace_iff]
  exact (isLaguerreLipschitz_congr_ae hα β (memLp_const c).coeFn_toLp).mpr
    (isLaguerreLipschitz_const hα β c)

/-- `P_{t₀}^α f` inhabits `laguerreLipschitzSubspace` for `t₀ > 0`, `β ≥ 0`, `f ∈ L^∞(μ_α)`. -/
theorem toLp_poissonLaguerreSemigroup_mem_laguerreLipschitzSubspace {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {β : ℝ} (hβ : 0 ≤ β) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    (memLp_top_poissonLaguerreSemigroup hα ht₀.le hf).toLp (poissonLaguerreSemigroup α t₀ f) ∈
      laguerreLipschitzSubspace hα β := by
  rw [mem_laguerreLipschitzSubspace_iff]
  exact (isLaguerreLipschitz_congr_ae hα β
    (memLp_top_poissonLaguerreSemigroup hα ht₀.le hf).coeFn_toLp).mpr
    (isLaguerreLipschitz_poissonLaguerreSemigroup hα hβ ht₀ hf)

/-! ### 2. Remark 3.2: Localizing `HasLaguerreDerivBound` Near `t = 0` -/

/-- **Remark 3.2 (uniform constant version,
`main.tex:534-547`)**: there is a universal `C > 0` depending only on `α, k` such that a bound
`‖∂_t^k P_t^α f‖_∞ ≤ A t^{-k + β}` on `t ∈ (0, t₀)` extends globally to all `t > 0` with
constant `max A (C / t₀ ^ β * ‖f‖_∞)`. -/
theorem exists_const_hasLaguerreDerivBound_of_nhdsGT {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) (k : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ}, MemLp f ⊤ (laguerreMeasureMulti α) →
      ∀ {t₀ A : ℝ}, 0 < t₀ → 0 ≤ A →
        (∀ {t : ℝ}, t ∈ Set.Ioo 0 t₀ → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
          |iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f x) t| ≤
            A * t ^ (-(k : ℝ) + β)) →
        HasLaguerreDerivBound α β k f
          (max A (C / t₀ ^ β * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal)) := by
  obtain ⟨C, hC, hbd⟩ := abs_iteratedDeriv_poissonLaguerreSemigroup_le hα k
  refine ⟨C, hC, fun {f} hf {t₀ A} ht₀ hA hloc ↦ ?_⟩
  let M := (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
  refine ⟨le_max_of_le_left hA, fun {t} ht {x} hx ↦ ?_⟩
  rcases lt_or_ge t t₀ with hlt | hge
  · exact (hloc ⟨ht, hlt⟩ hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos ht _).le)
  · have h1 := hbd ht hf hx
    have hbeta : t₀ ^ β ≤ t ^ β := Real.rpow_le_rpow ht₀.le hge hβ
    have hinv : C / t ^ k ≤ C / t₀ ^ β * t ^ (-(k : ℝ) + β) := by
      have htk : (t ^ k)⁻¹ = (t ^ β)⁻¹ * t ^ (-(k : ℝ) + β) := by
        rw [← Real.rpow_natCast t k, ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le,
          ← Real.rpow_add ht]
        congr 1; ring
      have hpow : (t ^ β)⁻¹ * t ^ (-(k : ℝ) + β) ≤ (t₀ ^ β)⁻¹ * t ^ (-(k : ℝ) + β) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (Real.rpow_pos_of_pos ht₀ β) hbeta)
          (Real.rpow_pos_of_pos ht _).le
      simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_left (htk ▸ hpow) hC.le
    calc |iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f x) t|
        ≤ C / t ^ k * M := h1
      _ ≤ (C / t₀ ^ β * t ^ (-(k : ℝ) + β)) * M :=
          mul_le_mul_of_nonneg_right hinv ENNReal.toReal_nonneg
      _ = (C / t₀ ^ β * M) * t ^ (-(k : ℝ) + β) := by ring
      _ ≤ max A (C / t₀ ^ β * M) * t ^ (-(k : ℝ) + β) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos ht _).le

/-- **Remark 3.2 (`\label{remk3.2}`, `main.tex:534-547`)**: if
`|∂_t^k P_t^α f x| ≤ A t^{-k + β}` for `t ∈ (0, t₀)`, then `HasLaguerreDerivBound α β k f`
holds globally with constant `max A (C / t₀ ^ β * ‖f‖_∞)`. -/
theorem hasLaguerreDerivBound_of_nhdsGT {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (k : ℕ) {β : ℝ} (hβ : 0 ≤ β) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) {t₀ A : ℝ} (ht₀ : 0 < t₀) (hA : 0 ≤ A)
    (hloc : ∀ {t : ℝ}, t ∈ Set.Ioo 0 t₀ → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
      |iteratedDeriv k (fun u ↦ poissonLaguerreSemigroup α u f x) t| ≤ A * t ^ (-(k : ℝ) + β)) :
    ∃ C > 0, HasLaguerreDerivBound α β k f
      (max A (C / t₀ ^ β * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal)) :=
  let ⟨C, hC, h⟩ := exists_const_hasLaguerreDerivBound_of_nhdsGT hα k hβ
  ⟨C, hC, h hf ht₀ hA hloc⟩

/-! ### 3. Proposition 3.1: Order Independence and Constant Comparability -/

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn_Ioi {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0)) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g u) u := by
  have hk : (k : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)
  have hda : DifferentiableAt ℝ (iteratedDerivWithin k g (Set.Ioi 0)) u :=
    (hg.differentiableOn_iteratedDerivWithin hk isOpen_Ioi.uniqueDiffOn u hu).differentiableAt
      (isOpen_Ioi.mem_nhds hu)
  have heq : iteratedDerivWithin k g (Set.Ioi 0) =ᶠ[𝓝 u] iteratedDeriv k g :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu) fun _ hv ↦
      iteratedDerivWithin_of_isOpen isOpen_Ioi hv
  rw [iteratedDeriv_succ]
  exact (hda.congr_of_eventuallyEq heq.symm).hasDerivAt

private lemma intervalIntegral_rpow_sub_one_eq {γ a b : ℝ} (hγ : γ ≠ 0) (ha : 0 < a)
    (hab : a ≤ b) :
    ∫ r in a..b, r ^ (γ - 1) = (b ^ γ - a ^ γ) / γ := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (γ - 1)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_id.rpow_const fun r hr ↦ Or.inl (lt_of_lt_of_le ha hr.1).ne'
  have hderiv : ∀ r ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ ↦ s ^ γ / γ) (r ^ (γ - 1)) r := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le ha hr.1).ne'
    exact ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hr0)).div_const γ).congr_deriv
      (by field_simp [hγ])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, sub_div]

/-- **Proposition 3.1, upward step (`\label{eq13}` ⇒ `\label{eq14}`, `main.tex:574-583`)**:
`HasLaguerreDerivBound α β k f A → HasLaguerreDerivBound α β (k + 1) f (C₁ * A)` via the
semigroup identity at `t₁ = t₂ = t / 2` and Lemma 2.1 (`k = 1`). -/
theorem hasLaguerreDerivBound_succ_of {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    (k : ℕ) (β : ℝ) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ} {A : ℝ},
      MemLp f ⊤ (laguerreMeasureMulti α) →
      HasLaguerreDerivBound α β k f A →
      HasLaguerreDerivBound α β (k + 1) f (C * A) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := abs_iteratedDeriv_poissonLaguerreSemigroup_le hα 1
  refine ⟨C₁ * (2 : ℝ) ^ ((k + 1 : ℝ) - β),
    mul_pos hC₁ (Real.rpow_pos_of_pos two_pos _), fun {f A} hf hA ↦ ?_⟩
  refine ⟨mul_nonneg (mul_nonneg hC₁.le (Real.rpow_pos_of_pos two_pos _).le) hA.1,
    fun {t} ht {x} hx ↦ ?_⟩
  let s : ℝ := t / 2
  have hs : 0 < s := half_pos ht
  let g : (Fin d → ℝ) → ℝ :=
    fun y ↦ iteratedDeriv k (fun v ↦ poissonLaguerreSemigroup α v f y) s
  have hg_meas : AEStronglyMeasurable g (laguerreMeasureMulti α) :=
    ((continuousOn_iteratedDeriv_poissonLaguerreSemigroup hα k hs hf).aestronglyMeasurable
      (measurableSet_posOrthant d)).mono_ac (laguerreMeasureMulti_absolutelyContinuous hα)
  have hM_nonneg : 0 ≤ A * s ^ (-(k : ℝ) + β) :=
    mul_nonneg hA.1 (Real.rpow_pos_of_pos hs _).le
  have hg_eLp : eLpNorm g ⊤ (laguerreMeasureMulti α) ≤
      ENNReal.ofReal (A * s ^ (-(k : ℝ) + β)) := by
    have hle := eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞)) hg_meas
      ((ae_mem_posOrthant_laguerreMeasureMulti α).mono fun y hy ↦ by
        rw [Real.norm_eq_abs]; exact hA.2 hs hy)
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using hle
  have hg_mem : MemLp g ⊤ (laguerreMeasureMulti α) :=
    lt_of_le_of_lt hg_eLp ENNReal.ofReal_lt_top
  have hg_norm : (eLpNorm g ⊤ (laguerreMeasureMulti α)).toReal ≤ A * s ^ (-(k : ℝ) + β) :=
    ENNReal.toReal_le_of_le_ofReal hM_nonneg hg_eLp
  have hsemi : (fun u ↦ poissonLaguerreSemigroup α u g x) =ᶠ[𝓝 s]
      fun u ↦ iteratedDeriv k (fun v ↦ poissonLaguerreSemigroup α v f x) (u + s) :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs) fun u (hu : 0 < u) ↦
      poissonLaguerreSemigroup_iteratedDeriv hα hu.le hs hf hx k
  have hderiv_eq : iteratedDeriv 1 (fun u ↦ poissonLaguerreSemigroup α u g x) s =
      iteratedDeriv (k + 1) (fun v ↦ poissonLaguerreSemigroup α v f x) t := by
    rw [hsemi.iteratedDeriv_eq 1,
      congrFun (iteratedDeriv_comp_add_const (n := 1) (s := s)
        (f := fun v ↦ iteratedDeriv k (fun w ↦ poissonLaguerreSemigroup α w f x) v)) s,
      iteratedDeriv_one, ← iteratedDeriv_succ, show s + s = t by dsimp [s]; ring]
  have hstep := hbd₁ hs hg_mem hx
  rw [pow_one, hderiv_eq] at hstep
  have hs_pow : s ^ (-((k + 1 : ℕ) : ℝ) + β) =
      (2 : ℝ) ^ ((k + 1 : ℝ) - β) * t ^ (-((k + 1 : ℕ) : ℝ) + β) := by
    have hs_eq : s = t * 2⁻¹ := by dsimp [s]; ring
    rw [hs_eq, Real.mul_rpow ht.le (by positivity), Nat.cast_add, Nat.cast_one,
      Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le,
      show -(-(↑k + 1 : ℝ) + β) = (k : ℝ) + 1 - β by ring, mul_comm]
  calc |iteratedDeriv (k + 1) (fun v ↦ poissonLaguerreSemigroup α v f x) t|
      ≤ C₁ / s * (eLpNorm g ⊤ (laguerreMeasureMulti α)).toReal := hstep
    _ ≤ C₁ / s * (A * s ^ (-(k : ℝ) + β)) :=
        mul_le_mul_of_nonneg_left hg_norm (div_nonneg hC₁.le hs.le)
    _ = C₁ * A * (s ^ (-(1 : ℝ)) * s ^ (-(k : ℝ) + β)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one]; ring
    _ = C₁ * A * s ^ (-((k + 1 : ℕ) : ℝ) + β) := by
        rw [← Real.rpow_add hs, Nat.cast_add, Nat.cast_one]; ring_nf
    _ = (C₁ * (2 : ℝ) ^ ((k + 1 : ℝ) - β)) * A * t ^ (-((k + 1 : ℕ) : ℝ) + β) := by
        rw [hs_pow]; ring

/-- **Proposition 3.1, downward step (`\label{eq14}` ⇒ `\label{eq13}`, `main.tex:584-599`)**:
integrating `∂_t^{k+1} P_s^α f` over `[t, ∞)` using `lim_{T → ∞} ∂_t^k P_T^α f = 0` yields
`HasLaguerreDerivBound α β k f (A / (k - β))` for `0 ≤ β < k`. -/
theorem hasLaguerreDerivBound_of_succ {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {k : ℕ} {β : ℝ} (hβ₀ : 0 ≤ β) (hβk : β < (k : ℝ))
    {f : (Fin d → ℝ) → ℝ} {A : ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α))
    (hA : HasLaguerreDerivBound α β (k + 1) f A) :
    HasLaguerreDerivBound α β k f (A / ((k : ℝ) - β)) := by
  have hkpos : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt hβ₀ hβk
    exact_mod_cast this
  have hden : 0 < (k : ℝ) - β := sub_pos.mpr hβk
  refine ⟨div_nonneg hA.1 hden.le, fun {t} ht {x} hx ↦ ?_⟩
  let g : ℝ → ℝ := fun u ↦ iteratedDeriv k (fun v ↦ poissonLaguerreSemigroup α v f x) u
  have hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun v ↦ poissonLaguerreSemigroup α v f x)
      (Set.Ioi 0) :=
    contDiffOn_poissonLaguerreSemigroup_left hα hf hx
  have htail : ∀ T : ℝ, t < T →
      |g t| ≤ |g T| + A / ((k : ℝ) - β) * t ^ (-(k : ℝ) + β) := by
    intro T hT
    have hderiv : ∀ u ∈ Set.uIcc t T,
        HasDerivAt g (iteratedDeriv (k + 1) (fun v ↦ poissonLaguerreSemigroup α v f x) u) u := by
      intro u hu
      rw [Set.uIcc_of_le hT.le] at hu
      exact hasDerivAt_iteratedDeriv_of_contDiffOn_Ioi hg_smooth k (lt_of_lt_of_le ht hu.1)
    have hcont : ContinuousOn
        (fun u ↦ iteratedDeriv (k + 1) (fun v ↦ poissonLaguerreSemigroup α v f x) u)
        (Set.uIcc t T) := by
      have hk1 : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
        WithTop.coe_le_coe.mpr le_top
      exact (hg_smooth.continuousOn_iteratedDerivWithin hk1 isOpen_Ioi.uniqueDiffOn).congr
        (fun u hu ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioi hu).symm) |>.mono fun u hu ↦ by
          rw [Set.uIcc_of_le hT.le] at hu
          exact Set.mem_Ioi.mpr (lt_of_lt_of_le ht hu.1)
    have hftc : g T - g t =
        ∫ u in t..T, iteratedDeriv (k + 1) (fun v ↦ poissonLaguerreSemigroup α v f x) u :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm
    have hmaj_cont : ContinuousOn (fun u : ℝ ↦ A * u ^ (-((k + 1 : ℕ) : ℝ) + β))
        (Set.uIcc t T) := by
      rw [Set.uIcc_of_le hT.le]
      exact continuousOn_const.mul
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (lt_of_lt_of_le ht hu.1).ne')
    have hint_le : |∫ u in t..T,
          iteratedDeriv (k + 1) (fun v ↦ poissonLaguerreSemigroup α v f x) u| ≤
        ∫ u in t..T, A * u ^ (-((k + 1 : ℕ) : ℝ) + β) := by
      have hnorm := intervalIntegral.norm_integral_le_integral_norm
        (f := fun u ↦ iteratedDeriv (k + 1) (fun v ↦ poissonLaguerreSemigroup α v f x) u)
        (μ := volume) hT.le
      rw [Real.norm_eq_abs] at hnorm
      refine hnorm.trans (intervalIntegral.integral_mono_on hT.le hcont.abs.intervalIntegrable
        hmaj_cont.intervalIntegrable fun u hu ↦ ?_)
      exact hA.2 (lt_of_lt_of_le ht hu.1) hx
    have hpow_int : ∫ u in t..T, A * u ^ (-((k + 1 : ℕ) : ℝ) + β) ≤
        A / ((k : ℝ) - β) * t ^ (-(k : ℝ) + β) := by
      rw [intervalIntegral.integral_const_mul]
      have hγ : -(k : ℝ) + β ≠ 0 := by linarith
      have hexp : -((k + 1 : ℕ) : ℝ) + β = (-(k : ℝ) + β) - 1 := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      rw [hexp, intervalIntegral_rpow_sub_one_eq hγ ht hT.le]
      have hTpos : 0 ≤ T ^ (-(k : ℝ) + β) := (Real.rpow_pos_of_pos (lt_trans ht hT) _).le
      have hdiv_neg : ∀ z : ℝ, z / (-(k : ℝ) + β) = -(z / ((k : ℝ) - β)) := fun z ↦ by
        rw [show -(k : ℝ) + β = -((k : ℝ) - β) by ring, div_neg]
      rw [hdiv_neg]
      have heq : A * -((T ^ (-(k : ℝ) + β) - t ^ (-(k : ℝ) + β)) / ((k : ℝ) - β)) =
          A / ((k : ℝ) - β) * (t ^ (-(k : ℝ) + β) - T ^ (-(k : ℝ) + β)) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hTpos) (div_nonneg hA.1 hden.le)
    calc |g t| = |g T - (g T - g t)| := by ring_nf
      _ ≤ |g T| + |g T - g t| := abs_sub _ _
      _ = |g T| + |∫ u in t..T,
            iteratedDeriv (k + 1) (fun v ↦ poissonLaguerreSemigroup α v f x) u| := by rw [hftc]
      _ ≤ |g T| + A / ((k : ℝ) - β) * t ^ (-(k : ℝ) + β) := by linarith
  obtain ⟨C, hC, hbd⟩ := abs_iteratedDeriv_poissonLaguerreSemigroup_le hα k
  have hlim : Tendsto (fun T : ℝ ↦ C / T ^ k * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal)
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun T : ℝ ↦ T ^ k) atTop atTop := tendsto_pow_atTop hkpos.ne'
    simpa using (tendsto_const_nhds.div_atTop hpow).mul_const
      (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
  have hg_tend : Tendsto (fun T : ℝ ↦ |g T|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ abs_nonneg _)
      (eventually_atTop.mpr ⟨1, fun T hT ↦ hbd (by linarith) hf hx⟩)
  have hadd_tend : Tendsto (fun T : ℝ ↦ |g T| + A / ((k : ℝ) - β) * t ^ (-(k : ℝ) + β))
      atTop (𝓝 (A / ((k : ℝ) - β) * t ^ (-(k : ℝ) + β))) := by
    simpa using hg_tend.add_const (A / ((k : ℝ) - β) * t ^ (-(k : ℝ) + β))
  exact ge_of_tendsto hadd_tend (eventually_atTop.mpr ⟨t + 1, fun T hT ↦ htail T (by linarith)⟩)

private lemma exists_const_hasLaguerreDerivBound_add {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) (k m : ℕ) (β : ℝ) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ} {A : ℝ},
      MemLp f ⊤ (laguerreMeasureMulti α) →
      HasLaguerreDerivBound α β k f A →
      HasLaguerreDerivBound α β (k + m) f (C * A) := by
  induction m with
  | zero => exact ⟨1, one_pos, fun _ hA ↦ by simpa using hA⟩
  | succ m ih =>
    obtain ⟨C₁, hC₁, hih⟩ := ih
    obtain ⟨C₂, hC₂, hsucc⟩ := hasLaguerreDerivBound_succ_of hα (k + m) β
    refine ⟨C₂ * C₁, mul_pos hC₂ hC₁, fun hf hA ↦ ?_⟩
    rw [← Nat.add_assoc, mul_assoc]
    exact hsucc hf (hih hf hA)

private lemma exists_const_hasLaguerreDerivBound_sub {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {β : ℝ} (hβ₀ : 0 ≤ β) :
    ∀ m l : ℕ, β < (l : ℝ) →
      ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ} {A : ℝ},
        MemLp f ⊤ (laguerreMeasureMulti α) →
        HasLaguerreDerivBound α β (l + m) f A →
        HasLaguerreDerivBound α β l f (C * A)
  | 0, _, _ => ⟨1, one_pos, fun _ hA ↦ by simpa using hA⟩
  | m + 1, l, hl => by
    obtain ⟨C₁, hC₁, hih⟩ := exists_const_hasLaguerreDerivBound_sub hα hβ₀ m l hl
    have hlm : β < ((l + m : ℕ) : ℝ) := by
      have : (l : ℝ) ≤ ((l + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right l m
      linarith
    have hden : 0 < ((l + m : ℕ) : ℝ) - β := sub_pos.mpr hlm
    refine ⟨C₁ * (((l + m : ℕ) : ℝ) - β)⁻¹, mul_pos hC₁ (inv_pos.mpr hden), fun hf hA ↦ ?_⟩
    rw [← Nat.add_assoc] at hA
    have hdown := hasLaguerreDerivBound_of_succ hα hβ₀ hlm hf hA
    rw [div_eq_inv_mul] at hdown
    simpa only [mul_assoc] using hih hf hdown

/-- **Proposition 3.1 (constant comparability, `main.tex:549-600`)**:
for any `∀ i, -1 < α i`, `0 ≤ β`, and integers `k, l > β`, there exists `C > 0` depending only
on `α, β, k, l` such that every `f ∈ L^∞(μ_α)` satisfying `HasLaguerreDerivBound α β k f A`
satisfies `HasLaguerreDerivBound α β l f (C * A)`. -/
theorem exists_const_hasLaguerreDerivBound_le {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {β : ℝ} (hβ₀ : 0 ≤ β) {k l : ℕ} (hk : β < (k : ℝ)) (hl : β < (l : ℝ)) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ} {A : ℝ},
      MemLp f ⊤ (laguerreMeasureMulti α) →
      HasLaguerreDerivBound α β k f A →
      HasLaguerreDerivBound α β l f (C * A) := by
  rcases le_total k l with hkl | hlk
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
    exact exists_const_hasLaguerreDerivBound_add hα k m β
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlk
    exact exists_const_hasLaguerreDerivBound_sub hα hβ₀ m l hl

/-- **Proposition 3.1 (order independence,
`main.tex:549-600`)**: for `f ∈ L^∞(μ_α)`, `∀ i, -1 < α i`, `0 ≤ β`, and `k, l > β`,
`∃ A, HasLaguerreDerivBound α β k f A` is equivalent to `∃ B, HasLaguerreDerivBound α β l f B`. -/
theorem exists_hasLaguerreDerivBound_iff {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {β : ℝ} (hβ₀ : 0 ≤ β) {k l : ℕ} (hk : β < (k : ℝ)) (hl : β < (l : ℝ))
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    (∃ A : ℝ, HasLaguerreDerivBound α β k f A) ↔
      (∃ B : ℝ, HasLaguerreDerivBound α β l f B) := by
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨C, _, hC⟩ := exists_const_hasLaguerreDerivBound_le hα hβ₀ hk hl
    exact ⟨C * A, hC hf hA⟩
  · rintro ⟨B, hB⟩
    obtain ⟨C, _, hC⟩ := exists_const_hasLaguerreDerivBound_le hα hβ₀ hl hk
    exact ⟨C * B, hC hf hB⟩

/-- Uniform constant comparability between `laguerreLipOrder β` and any order `k > β`:
`HasLaguerreDerivBound α β k f (C * A_β(f))` for all `f ∈ Lip_β(μ_α)`. -/
theorem exists_const_hasLaguerreDerivBound_of_isLaguerreLipschitz {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {β : ℝ} (hβ₀ : 0 ≤ β) {k : ℕ} (hk : β < (k : ℝ)) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ}, IsLaguerreLipschitz α β f →
      HasLaguerreDerivBound α β k f (C * laguerreLipschitzConst α β f) := by
  obtain ⟨C, hC, hpro⟩ :=
    exists_const_hasLaguerreDerivBound_le hα hβ₀ (lt_laguerreLipOrder β) hk
  exact ⟨C, hC, fun hf ↦ hpro hf.memLp (hasLaguerreDerivBound_laguerreLipschitzConst hf)⟩

/-- Any `f ∈ Lip_β(μ_α)` satisfies `HasLaguerreDerivBound α β k f` for every `k > β`. -/
theorem hasLaguerreDerivBound_of_isLaguerreLipschitz {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {β : ℝ} (hβ₀ : 0 ≤ β) {k : ℕ} (hk : β < (k : ℝ))
    {f : (Fin d → ℝ) → ℝ} (hf : IsLaguerreLipschitz α β f) :
    ∃ A : ℝ, HasLaguerreDerivBound α β k f A :=
  let ⟨C, _, hC⟩ := exists_const_hasLaguerreDerivBound_of_isLaguerreLipschitz hα hβ₀ hk
  ⟨C * laguerreLipschitzConst α β f, hC hf⟩

/-- Characterization of `IsLaguerreLipschitz α β f` via any derivative order `k > β`. -/
theorem isLaguerreLipschitz_of_hasLaguerreDerivBound {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {β : ℝ} (hβ₀ : 0 ≤ β) {k : ℕ} (hk : β < (k : ℝ))
    {f : (Fin d → ℝ) → ℝ} {A : ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α))
    (hA : HasLaguerreDerivBound α β k f A) :
    IsLaguerreLipschitz α β f := by
  obtain ⟨C, _, hpro⟩ :=
    exists_const_hasLaguerreDerivBound_le hα hβ₀ hk (lt_laguerreLipOrder β)
  exact ⟨hf, C * A, hpro hf hA⟩

/-! ### 4. Proposition 3.2: Monotonicity of Laguerre Lipschitz Spaces -/

/-- **Proposition 3.2 (norm embedding, `main.tex:609-612`)**:
for `∀ i, -1 < α i` and `0 < β₁ < β₂` (in fact `0 ≤ β₁ ≤ β₂`), there exists `C > 0` depending
only on `α, β₁, β₂` such that every `f ∈ Lip_{β₂}(μ_α)` belongs to `Lip_{β₁}(μ_α)` with
`‖f‖_{Lip_{β₁}(μ_α)} ≤ C ‖f‖_{Lip_{β₂}(μ_α)}`. -/
theorem exists_laguerreLipschitzNorm_le_of_lt {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ < β₂) :
    ∃ C > 0, ∀ {f : (Fin d → ℝ) → ℝ}, IsLaguerreLipschitz α β₂ f →
      IsLaguerreLipschitz α β₁ f ∧
        laguerreLipschitzNorm α β₁ f ≤ C * laguerreLipschitzNorm α β₂ f := by
  let n₁ := laguerreLipOrder β₁
  let n₂ := laguerreLipOrder β₂
  obtain ⟨C_bd, hC_bd, hrem⟩ :=
    exists_const_hasLaguerreDerivBound_of_nhdsGT hα n₂ hβ₁.le
  obtain ⟨C_pro, hC_pro, hpro⟩ :=
    exists_const_hasLaguerreDerivBound_le hα hβ₁.le (lt_trans hβ (lt_laguerreLipOrder β₂))
      (lt_laguerreLipOrder β₁)
  refine ⟨max (1 + C_pro * C_bd) C_pro, lt_max_of_lt_right hC_pro, fun {f} hf ↦ ?_⟩
  let A₂ := laguerreLipschitzConst α β₂ f
  have hA₂ : HasLaguerreDerivBound α β₂ n₂ f A₂ := hasLaguerreDerivBound_laguerreLipschitzConst hf
  have hloc : ∀ {t : ℝ}, t ∈ Set.Ioo 0 1 → ∀ {x : Fin d → ℝ}, x ∈ posOrthant d →
      |iteratedDeriv n₂ (fun u ↦ poissonLaguerreSemigroup α u f x) t| ≤
        A₂ * t ^ (-(n₂ : ℝ) + β₁) := by
    intro t ht x hx
    have hpow : t ^ (-(n₂ : ℝ) + β₂) ≤ t ^ (-(n₂ : ℝ) + β₁) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)
    exact (hA₂.2 ht.1 hx).trans (mul_le_mul_of_nonneg_left hpow hA₂.1)
  have hbd_n₂ := hrem hf.memLp one_pos hA₂.1 hloc
  rw [Real.one_rpow, div_one] at hbd_n₂
  have hbd_n₁ : HasLaguerreDerivBound α β₁ n₁ f
      (C_pro * max A₂ (C_bd * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal)) :=
    hpro hf.memLp hbd_n₂
  have hf₁ : IsLaguerreLipschitz α β₁ f := ⟨hf.memLp, _, hbd_n₁⟩
  refine ⟨hf₁, ?_⟩
  have hA₁_le : laguerreLipschitzConst α β₁ f ≤
      C_pro * (A₂ + C_bd * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal) := by
    refine (laguerreLipschitzConst_le hbd_n₁).trans ?_
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hC_pro.le
    · exact le_add_of_nonneg_right (mul_nonneg hC_bd.le ENNReal.toReal_nonneg)
    · exact le_add_of_nonneg_left hA₂.1
  rw [laguerreLipschitzNorm_def, laguerreLipschitzNorm_def]
  set M := (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  calc M + laguerreLipschitzConst α β₁ f
      ≤ M + C_pro * (A₂ + C_bd * M) := by linarith
    _ = (1 + C_pro * C_bd) * M + C_pro * A₂ := by ring
    _ ≤ max (1 + C_pro * C_bd) C_pro * M + max (1 + C_pro * C_bd) C_pro * A₂ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hA₂.1)
    _ = max (1 + C_pro * C_bd) C_pro * (M + A₂) := by ring

/-- **Proposition 3.2 (inclusion, `main.tex:609-612`)**:
for `∀ i, -1 < α i` and `0 < β₁ ≤ β₂`, `Lip_{β₂}(μ_α) ⊆ Lip_{β₁}(μ_α)`. -/
theorem isLaguerreLipschitz_mono {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂) {f : (Fin d → ℝ) → ℝ}
    (hf : IsLaguerreLipschitz α β₂ f) : IsLaguerreLipschitz α β₁ f := by
  rcases eq_or_lt_of_le hβ with rfl | hlt
  · exact hf
  · exact (exists_laguerreLipschitzNorm_le_of_lt hα hβ₁ hlt).choose_spec.2 hf |>.1

/-! ### 5. Repaired Proposition 3.3 -/

private lemma aestronglyMeasurable_poissonLaguerreSemigroup_of_nonneg {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {t : ℝ} (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    AEStronglyMeasurable (poissonLaguerreSemigroup α t f) (laguerreMeasureMulti α) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [show poissonLaguerreSemigroup α 0 f = f from funext (poissonLaguerreSemigroup_zero α f)]
    exact hf.aestronglyMeasurable
  · exact ((continuousOn_poissonLaguerreSemigroup hα hpos hf).aestronglyMeasurable
      (measurableSet_posOrthant d)).mono_ac (laguerreMeasureMulti_absolutelyContinuous hα)

private lemma abs_sub_le_of_hasDerivAt_rpow_bound {g g' : ℝ → ℝ} {a b C γ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hC : 0 ≤ C) (hγ : 0 < γ)
    (hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt g (g' s) s)
    (hcont : ContinuousOn g' (Set.uIcc a b))
    (hbd : ∀ s ∈ Set.Icc a b, |g' s| ≤ C * s ^ (γ - 1)) :
    |g b - g a| ≤ (C / γ) * b ^ γ := by
  have hftc : g b - g a = ∫ s in a..b, g' s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm
  have hmaj_cont : ContinuousOn (fun s : ℝ ↦ C * s ^ (γ - 1)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.mul
      (continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le ha hs.1).ne')
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (f := g') (μ := volume) hab
  rw [← hftc, Real.norm_eq_abs] at hnorm
  have hmono : ∫ s in a..b, |g' s| ≤ ∫ s in a..b, C * s ^ (γ - 1) :=
    intervalIntegral.integral_mono_on hab hcont.abs.intervalIntegrable
      hmaj_cont.intervalIntegrable fun s hs ↦ hbd s hs
  have hint_eq : ∫ s in a..b, C * s ^ (γ - 1) = (C / γ) * (b ^ γ - a ^ γ) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_rpow_sub_one_eq hγ.ne' ha hab]
    ring
  calc |g b - g a|
      ≤ ∫ s in a..b, |g' s| := by simpa only [Real.norm_eq_abs] using hnorm
    _ ≤ (C / γ) * (b ^ γ - a ^ γ) := hmono.trans_eq hint_eq
    _ ≤ (C / γ) * b ^ γ :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_pos_of_pos ha γ).le)
          (div_nonneg hC hγ.le)

private lemma tendsto_sum_finset {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {g : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_sum_finset {ι E M : Type*} [AddCommMonoid M] [TopologicalSpace E]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {t : Set E} {f : ι → E → M}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Repaired Proposition 3.3 (pointwise a.e. form,
`main.tex:639-651`)**: for `0 < β < 1` and `f ∈ Lip_β(μ_α)`,
`|P_t^α f x - f x| ≤ (A_β(f) / β) t^β` for `μ_α`-a.e. `x` (repairing the missing `1 / β`
factor in literal `\label{eq18.1}`). -/
theorem ae_abs_poissonLaguerreSemigroup_sub_le {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, -1 < α i)
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {f : (Fin d → ℝ) → ℝ}
    (hf : IsLaguerreLipschitz α β f) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂laguerreMeasureMulti α,
      |poissonLaguerreSemigroup α t f x - f x| ≤
        (laguerreLipschitzConst α β f / β) * t ^ β := by
  obtain ⟨ε, hε_pos, hε_tend, hae_lim⟩ :=
    exists_seq_tendsto_ae_poissonLaguerreSemigroup hα hf.memLp
  have hbd := hasLaguerreDerivBound_laguerreLipschitzConst hf
  rw [laguerreLipOrder_eq_one hβ₁] at hbd
  filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α, hae_lim] with x hx hlim
  have hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ poissonLaguerreSemigroup α u f x)
      (Set.Ioi 0) :=
    contDiffOn_poissonLaguerreSemigroup_left hα hf.memLp hx
  have hdiff_tend : Tendsto (fun m ↦ |poissonLaguerreSemigroup α t f x -
      poissonLaguerreSemigroup α (ε m) f x|) atTop
      (𝓝 |poissonLaguerreSemigroup α t f x - f x|) :=
    (tendsto_const_nhds.sub hlim).abs
  have hev_le : ∀ᶠ m in atTop,
      |poissonLaguerreSemigroup α t f x - poissonLaguerreSemigroup α (ε m) f x| ≤
        (laguerreLipschitzConst α β f / β) * t ^ β := by
    filter_upwards [hε_tend.eventually (Iio_mem_nhds ht)] with m hm
    have hcont : ContinuousOn
        (fun s ↦ deriv (fun u ↦ poissonLaguerreSemigroup α u f x) s)
        (Set.uIcc (ε m) t) := by
      have h1 : ((1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
        WithTop.coe_le_coe.mpr le_top
      have hc := (hg_smooth.continuousOn_iteratedDerivWithin h1 isOpen_Ioi.uniqueDiffOn).congr
        fun s hs ↦ by rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hs, iteratedDeriv_one]
      exact hc.mono fun s hs ↦ by
        rw [Set.uIcc_of_le hm.le] at hs
        exact Set.mem_Ioi.mpr (lt_of_lt_of_le (hε_pos m) hs.1)
    have hderiv : ∀ s ∈ Set.uIcc (ε m) t,
        HasDerivAt (fun u ↦ poissonLaguerreSemigroup α u f x)
          (deriv (fun u ↦ poissonLaguerreSemigroup α u f x) s) s := by
      intro s hs
      rw [Set.uIcc_of_le hm.le] at hs
      simpa only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] using
        hasDerivAt_iteratedDeriv_of_contDiffOn_Ioi hg_smooth 0 (lt_of_lt_of_le (hε_pos m) hs.1)
    refine abs_sub_le_of_hasDerivAt_rpow_bound (hε_pos m) hm.le
      (laguerreLipschitzConst_nonneg α β f) hβ₀ hderiv hcont fun s hs ↦ ?_
    rw [← iteratedDeriv_one, show β - 1 = -((1 : ℕ) : ℝ) + β by ring]
    exact hbd.2 (lt_of_lt_of_le (hε_pos m) hs.1) hx
  exact le_of_tendsto hdiff_tend hev_le

/-- **Repaired Proposition 3.3 (`\label{pro3.3}`, `main.tex:639-651`)**:
for `∀ i, -1 < α i`, `0 < β < 1`, `f ∈ Lip_β(μ_α)`, and `t > 0`,
`‖P_t^α f - f‖_{L^∞(μ_α)} ≤ (A_β(f) / β) t^β`. -/
theorem eLpNorm_top_poissonLaguerreSemigroup_sub_le {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) {f : (Fin d → ℝ) → ℝ}
    (hf : IsLaguerreLipschitz α β f) {t : ℝ} (ht : 0 < t) :
    eLpNorm (fun x ↦ poissonLaguerreSemigroup α t f x - f x) ⊤ (laguerreMeasureMulti α) ≤
      ENNReal.ofReal ((laguerreLipschitzConst α β f / β) * t ^ β) := by
  have hm : AEStronglyMeasurable (fun x ↦ poissonLaguerreSemigroup α t f x - f x)
      (laguerreMeasureMulti α) :=
    (aestronglyMeasurable_poissonLaguerreSemigroup_of_nonneg hα ht.le hf.memLp).sub
      hf.memLp.aestronglyMeasurable
  have hle := eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞)) hm
    ((ae_abs_poissonLaguerreSemigroup_sub_le hα hβ₀ hβ₁ hf ht).mono fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hx)
  simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using hle

/-! ### 6. Forward-Difference Bounds (`\label{eq28}` and Repaired `\label{eq29}`) -/

private lemma aestronglyMeasurable_forwardDiff_poissonLaguerreSemigroup {d : ℕ}
    {α : Fin d → ℝ} (hα : ∀ i, -1 < α i) (k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    AEStronglyMeasurable
      (fun x ↦ forwardDiff k (fun u ↦ poissonLaguerreSemigroup α u f x) t 0)
      (laguerreMeasureMulti α) := by
  have heq : (fun x ↦ forwardDiff k (fun u ↦ poissonLaguerreSemigroup α u f x) t 0) =
      fun x ↦ ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ j *
          poissonLaguerreSemigroup α (((k - j : ℕ) : ℝ) * t) f x := by
    ext x; rw [forwardDiff_def]; simp only [zero_add]
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
    (aestronglyMeasurable_poissonLaguerreSemigroup_of_nonneg hα
      (mul_nonneg (Nat.cast_nonneg _) ht) hf).const_mul _

/-- **Forward-difference `L^∞` bound (`\label{eq28}`, `main.tex:1029-1033`)**:
for `∀ i, -1 < α i`, `f ∈ L^∞(μ_α)`, `k : ℕ`, and `t ≥ 0`,
`‖Δ_t^k(P_·^α f, 0)‖_{L^∞(μ_α)} ≤ 2^k ‖f‖_{L^∞(μ_α)}`. -/
theorem eLpNorm_top_forwardDiff_poissonLaguerreSemigroup_le {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    eLpNorm (fun x ↦ forwardDiff k (fun u ↦ poissonLaguerreSemigroup α u f x) t 0) ⊤
        (laguerreMeasureMulti α) ≤
      ENNReal.ofReal ((2 : ℝ) ^ k * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal) := by
  have hae_f : ∀ᵐ x ∂laguerreMeasureMulti α,
      |f x| ≤ (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := laguerreMeasureMulti α)] with x hx
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
    simpa [Real.norm_eq_abs] using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx
  have hae_bd : ∀ᵐ x ∂laguerreMeasureMulti α,
      ‖forwardDiff k (fun u ↦ poissonLaguerreSemigroup α u f x) t 0‖ ≤
        (2 : ℝ) ^ k * (eLpNorm f ⊤ (laguerreMeasureMulti α)).toReal := by
    filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α, hae_f] with x hx hfx
    rw [Real.norm_eq_abs]
    refine abs_forwardDiff_le_two_pow_mul fun j _ ↦ ?_
    rw [zero_add]
    have hs : 0 ≤ (j : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht
    rcases eq_or_lt_of_le hs with hs0 | hs_pos
    · rw [← hs0, poissonLaguerreSemigroup_zero]; exact hfx
    · exact abs_poissonLaguerreSemigroup_le_essSup hα hs_pos hf hx
  have hle := eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞))
    (aestronglyMeasurable_forwardDiff_poissonLaguerreSemigroup hα k ht hf) hae_bd
  simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using hle

private lemma exists_seq_tendsto_ae_forwardDiff_zero {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {n : ℕ} (hn : 1 ≤ n) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f ⊤ (laguerreMeasureMulti α)) :
    ∃ ε : ℕ → ℝ, (∀ m, 0 < ε m) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᵐ x ∂laguerreMeasureMulti α,
        Tendsto (fun m ↦ forwardDiff n (fun u ↦ poissonLaguerreSemigroup α u f x) (ε m) 0)
          atTop (𝓝 0) := by
  let μ := laguerreMeasureMulti α
  have _ := isProbabilityMeasure_laguerreMeasureMulti hα
  let t : ℕ → ℝ := fun m ↦ (1 : ℝ) / ((m : ℝ) + 1)
  have ht_pos (m : ℕ) : 0 < t m := by positivity
  let err : ℕ → (Fin d → ℝ) → ℝ := fun m x ↦
    ∑ j : Fin (n + 1), |poissonLaguerreSemigroup α ((j : ℝ) * t m) f x - f x|
  have hf₂ : MemLp f 2 μ := hf.mono_exponent le_top
  have h_eLp_j : ∀ j : Fin (n + 1),
      Tendsto (fun m ↦ eLpNorm
          (fun x ↦ |poissonLaguerreSemigroup α ((j : ℝ) * t m) f x - f x|) 2 μ)
        atTop (𝓝 0) := by
    intro j
    have hnorm_eq : ∀ m, eLpNorm
        (fun x ↦ |poissonLaguerreSemigroup α ((j : ℝ) * t m) f x - f x|) 2 μ =
        eLpNorm (fun x ↦ poissonLaguerreSemigroup α ((j : ℝ) * t m) f x - f x) 2 μ := by
      intro m
      simp only [← Real.norm_eq_abs]
      exact eLpNorm_norm _ ((aestronglyMeasurable_poissonLaguerreSemigroup_of_nonneg hα
        (mul_nonneg (Nat.cast_nonneg _) (ht_pos m).le) hf).sub hf.aestronglyMeasurable)
    simp_rw [hnorm_eq]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj_pos
    · have h0 : ∀ m, eLpNorm
          (fun x ↦ poissonLaguerreSemigroup α ((j : ℝ) * t m) f x - f x) 2 μ = 0 := fun m ↦ by
        simp [hj0]
      simp_rw [h0]; exact tendsto_const_nhds
    · have hjr : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos
      have hjt : Tendsto (fun m ↦ (j : ℝ) * t m) atTop (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (.of_forall fun m ↦ mul_pos hjr (ht_pos m))
        simpa only [mul_zero] using
          (tendsto_const_nhds (x := (j : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
      exact (tendsto_eLpNorm_two_poissonLaguerreSemigroup_sub hα hf₂).comp hjt
  have herr_eLp : Tendsto (fun m ↦ eLpNorm (err m) 2 μ) atTop (𝓝 0) := by
    have hbound : ∀ m, eLpNorm (err m) 2 μ ≤ ∑ j : Fin (n + 1),
        eLpNorm (fun x ↦ |poissonLaguerreSemigroup α ((j : ℝ) * t m) f x - f x|) 2 μ := by
      intro m
      have herr_eq : err m =
          ∑ j : Fin (n + 1), fun x ↦ |poissonLaguerreSemigroup α ((j : ℝ) * t m) f x - f x| := by
        ext x; simp [err]
      rw [herr_eq]
      exact eLpNorm_sum_le (by norm_num)
    have hsum_tend : Tendsto (fun m ↦ ∑ j : Fin (n + 1),
        eLpNorm (fun x ↦ |poissonLaguerreSemigroup α ((j : ℝ) * t m) f x - f x|) 2 μ)
        atTop (𝓝 0) := by
      simpa using tendsto_sum_finset Finset.univ fun j _ ↦ h_eLp_j j
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
      (fun _ ↦ bot_le) hbound
  have him : TendstoInMeasure μ err atTop (fun _ ↦ (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := (2 : ℝ≥0∞)) (by norm_num) ?_
    have herr_sub : (fun m ↦ eLpNorm (err m - fun _ ↦ (0 : ℝ)) 2 μ) =
        fun m ↦ eLpNorm (err m) 2 μ := by
      ext m; congr 1; ext x; simp
    rwa [herr_sub]
  obtain ⟨ns, hns_mono, hae⟩ := him.exists_seq_tendsto_ae
  refine ⟨fun m ↦ t (ns m), fun m ↦ ht_pos (ns m),
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hns_mono.tendsto_atTop, ?_⟩
  filter_upwards [hae] with x hx_err
  have hlim_j : ∀ j : Fin (n + 1),
      Tendsto (fun m ↦ poissonLaguerreSemigroup α ((j : ℝ) * t (ns m)) f x) atTop (𝓝 (f x)) := by
    intro j
    have h0 : Tendsto (fun m ↦ |poissonLaguerreSemigroup α ((j : ℝ) * t (ns m)) f x - f x|)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx_err (fun _ ↦ abs_nonneg _)
        fun m ↦ Finset.single_le_sum
          (f := fun k : Fin (n + 1) ↦
            |poissonLaguerreSemigroup α ((k : ℝ) * t (ns m)) f x - f x|)
          (fun k _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hsub : Tendsto (fun m ↦ poissonLaguerreSemigroup α ((j : ℝ) * t (ns m)) f x - f x)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]; simpa only [Real.norm_eq_abs] using h0
    simpa using hsub.add_const (f x)
  have hsum0 : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (-1 : ℝ) ^ j * f x) = 0 := by
    have hbin : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (-1 : ℝ) ^ j) =
        (-1 + 1 : ℝ) ^ n := by
      have h := (add_pow (-1 : ℝ) (1 : ℝ) n).symm
      simp only [one_pow, mul_one] at h
      simpa only [mul_comm ((-1 : ℝ) ^ _)] using h
    rw [← Finset.sum_mul, hbin, neg_add_cancel,
      zero_pow (Nat.one_le_iff_ne_zero.mp hn), zero_mul]
  have h_eq : ∀ m, forwardDiff n (fun u ↦ poissonLaguerreSemigroup α u f x) (t (ns m)) 0 =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (-1 : ℝ) ^ j *
        poissonLaguerreSemigroup α (((n - j : ℕ) : ℝ) * t (ns m)) f x := fun m ↦ by
    rw [forwardDiff_def]; simp only [zero_add]
  simp_rw [h_eq]; rw [← hsum0]
  refine tendsto_sum_finset _ fun j _ ↦ ?_
  exact tendsto_const_nhds.mul (hlim_j ⟨n - j, Nat.lt_succ_of_le (Nat.sub_le n j)⟩)

/-- **Repaired forward-difference `L^∞` Lipschitz estimate (pointwise a.e. form,
`main.tex:1034-1037`)**: for `∀ i, -1 < α i`, `β > 1`, `f ∈ Lip_β(μ_α)`, `n = laguerreLipOrder β`,
and `t > 0`, `|Δ_t^n(P_·^α f, 0)| ≤ (n / β) A_β(f) t^β` `μ_α`-almost everywhere (repairing
the missing `n / β` factor in literal `\label{eq29}`). -/
theorem ae_abs_forwardDiff_poissonLaguerreSemigroup_lip_le {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {β : ℝ} (hβ : 1 < β) {f : (Fin d → ℝ) → ℝ}
    (hf : IsLaguerreLipschitz α β f) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂laguerreMeasureMulti α,
      |forwardDiff (laguerreLipOrder β) (fun u ↦ poissonLaguerreSemigroup α u f x) t 0| ≤
        ((laguerreLipOrder β : ℝ) / β) * laguerreLipschitzConst α β f * t ^ β := by
  set n := laguerreLipOrder β
  have hn2 : 2 ≤ n := two_le_laguerreLipOrder hβ.le
  have hn1 : 1 ≤ n := by omega
  have hn_sub : 1 ≤ n - 1 := by omega
  obtain ⟨ε, hε_pos, hε_tend, hae_zero⟩ :=
    exists_seq_tendsto_ae_forwardDiff_zero hα hn1 hf.memLp
  have hbd := hasLaguerreDerivBound_laguerreLipschitzConst hf
  filter_upwards [ae_mem_posOrthant_laguerreMeasureMulti α, hae_zero] with x hx hlim
  let u : ℝ → ℝ := fun r ↦ poissonLaguerreSemigroup α r f x
  have hu_smooth : ContDiffOn ℝ (⊤ : ℕ∞) u (Set.Ioi 0) :=
    contDiffOn_poissonLaguerreSemigroup_left hα hf.memLp hx
  have hu_1 : ContDiffOn ℝ 1 u (Set.Ioi 0) :=
    hu_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hu_deriv : ContDiffOn ℝ (n - 1) (deriv u) (Set.Ioi 0) :=
    (hu_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).deriv_of_isOpen isOpen_Ioi (by norm_cast)
  have hstep_deriv : ∀ r > 0,
      HasDerivAt (fun s ↦ forwardDiff n u s 0) ((n : ℝ) * forwardDiff (n - 1) (deriv u) r r) r :=
    fun r hr ↦ by simpa only [zero_add] using hasDerivAt_forwardDiff_step hn1 le_rfl hr hu_1
  have hstep_bound : ∀ r > 0,
      |(n : ℝ) * forwardDiff (n - 1) (deriv u) r r| ≤
        (n : ℝ) * laguerreLipschitzConst α β f * r ^ (β - 1) := by
    intro r hr
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
    have hδ : β - 1 < ((n - 1 : ℕ) : ℝ) := by linarith [lt_laguerreLipOrder β]
    have hder_bd : ∀ w ∈ Set.Ioi (0 : ℝ),
        |iteratedDeriv (n - 1) (deriv u) w| ≤
          laguerreLipschitzConst α β f * w ^ (-((n - 1 : ℕ) : ℝ) + (β - 1)) := by
      intro w hw
      have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn1
      rw [← iteratedDeriv_succ', hsucc, hcast,
        show -((n : ℝ) - 1) + (β - 1) = -(n : ℝ) + β by ring]
      exact hbd.2 hw hx
    have hfd := abs_forwardDiff_le_of_iteratedDeriv_le hn_sub hδ hr hr hu_deriv hder_bd
    have hrpow : r ^ (n - 1) * r ^ (-((n - 1 : ℕ) : ℝ) + (β - 1)) = r ^ (β - 1) := by
      rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr]
      congr 1; ring
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc (n : ℝ) * |forwardDiff (n - 1) (deriv u) r r|
        ≤ (n : ℝ) * (laguerreLipschitzConst α β f * r ^ (n - 1) *
            r ^ (-((n - 1 : ℕ) : ℝ) + (β - 1))) :=
          mul_le_mul_of_nonneg_left hfd (Nat.cast_nonneg n)
      _ = (n : ℝ) * laguerreLipschitzConst α β f *
            (r ^ (n - 1) * r ^ (-((n - 1 : ℕ) : ℝ) + (β - 1))) := by ring
      _ = (n : ℝ) * laguerreLipschitzConst α β f * r ^ (β - 1) := by rw [hrpow]
  have hdiff_tend : Tendsto (fun m ↦ |forwardDiff n u t 0 - forwardDiff n u (ε m) 0|) atTop
      (𝓝 |forwardDiff n u t 0|) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hlim).abs
  have hev_le : ∀ᶠ m in atTop,
      |forwardDiff n u t 0 - forwardDiff n u (ε m) 0| ≤
        ((n : ℝ) / β) * laguerreLipschitzConst α β f * t ^ β := by
    filter_upwards [hε_tend.eventually (Iio_mem_nhds ht)] with m hm
    have hcont : ContinuousOn (fun r ↦ (n : ℝ) * forwardDiff (n - 1) (deriv u) r r)
        (Set.uIcc (ε m) t) := by
      have hsum : (fun r ↦ (n : ℝ) * forwardDiff (n - 1) (deriv u) r r) = fun r ↦
          (n : ℝ) * ∑ j ∈ Finset.range n,
            ((n - 1).choose j : ℝ) * (-1 : ℝ) ^ j *
              deriv u (r + ((n - 1 - j : ℕ) : ℝ) * r) := by
        ext r
        rw [forwardDiff_def, Nat.sub_add_cancel hn1]
      rw [hsum, Set.uIcc_of_le hm.le]
      refine continuousOn_const.mul (continuousOn_sum_finset _ fun j _ ↦ ?_)
      refine continuousOn_const.mul ?_
      refine hu_deriv.continuousOn.comp
        (continuousOn_id.add (continuousOn_const.mul continuousOn_id))
        fun r hr ↦ Set.mem_Ioi.mpr ?_
      have hr0 : 0 < r := lt_of_lt_of_le (hε_pos m) hr.1
      positivity
    have hderiv : ∀ r ∈ Set.uIcc (ε m) t,
        HasDerivAt (fun s ↦ forwardDiff n u s 0)
          ((n : ℝ) * forwardDiff (n - 1) (deriv u) r r) r := by
      intro r hr
      rw [Set.uIcc_of_le hm.le] at hr
      exact hstep_deriv r (lt_of_lt_of_le (hε_pos m) hr.1)
    have hsub := abs_sub_le_of_hasDerivAt_rpow_bound (hε_pos m) hm.le
      (mul_nonneg (Nat.cast_nonneg n) (laguerreLipschitzConst_nonneg α β f))
      (by linarith : 0 < β) hderiv hcont
      (fun r hr ↦ hstep_bound r (lt_of_lt_of_le (hε_pos m) hr.1))
    simpa only [mul_div_right_comm] using hsub
  exact le_of_tendsto hdiff_tend hev_le

/-- **Repaired forward-difference `L^∞` Lipschitz estimate (`\label{eq29}`,
`main.tex:1034-1037`)**: for `∀ i, -1 < α i`, `β > 1`, `f ∈ Lip_β(μ_α)`,
`n = laguerreLipOrder β`, and `t > 0`, `‖(P_t^α - I)^n f‖_{L^∞(μ_α)} ≤ (n / β) A_β(f) t^β`. -/
theorem eLpNorm_top_forwardDiff_poissonLaguerreSemigroup_lip_le {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ i, -1 < α i) {β : ℝ} (hβ : 1 < β) {f : (Fin d → ℝ) → ℝ}
    (hf : IsLaguerreLipschitz α β f) {t : ℝ} (ht : 0 < t) :
    eLpNorm (fun x ↦ forwardDiff (laguerreLipOrder β)
        (fun u ↦ poissonLaguerreSemigroup α u f x) t 0) ⊤ (laguerreMeasureMulti α) ≤
      ENNReal.ofReal (((laguerreLipOrder β : ℝ) / β) * laguerreLipschitzConst α β f * t ^ β) := by
  have hm := aestronglyMeasurable_forwardDiff_poissonLaguerreSemigroup hα
    (laguerreLipOrder β) ht.le hf.memLp
  have hle := eLpNorm_le_of_ae_bound (p := (⊤ : ℝ≥0∞)) hm
    ((ae_abs_forwardDiff_poissonLaguerreSemigroup_lip_le hα hβ hf ht).mono fun x hx ↦ by
      rw [Real.norm_eq_abs]; exact hx)
  simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using hle

end Papers.arxiv_2408_09165
