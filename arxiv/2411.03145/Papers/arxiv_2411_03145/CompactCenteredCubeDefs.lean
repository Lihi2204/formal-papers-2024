module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v1, https://arxiv.org/abs/2411.03145. Original paper copyright (c)
   2024 Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2411_03145.CompactSmoothRegularity
public import Papers.arxiv_2411_03145.CompactUnitCubeMultiv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Definitions and Shift-Uniqueness Theory on the Centered Hypercube `[-1/2, 1/2]^n`

Provides the definitions, centered Bernstein sums, reflected moment sequences, coordinatewise
iterated derivatives, centered mixed regularity and global distributional derivative predicates,
Radon shift bridges to `[0, 1]^n`, and uniqueness/nonnegativity lemmas (`crAbsContGeneral_unique`,
`crAbsContGeneral_nonneg`) used in the formalization of Theorem 3.7
(`\label{cor:CrAbsContGeneral}`, lines 717–809) of Philipp J. di Dio, *"Absolutely Continuous
Representing
Measures of Moment Sequences with an Emphasis on the Regularity of the Densities"*
(`arXiv:2411.03145v1`), under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped NNReal ContDiff Polynomial

/-! ### 1. Centered Cube, Bernstein Sums, Reflections, and Mixed Partials -/

section Definitions

/-- The closed centered interval `[-1/2, 1/2] ⊆ ℝ`. -/
abbrev CenteredCubePoint : Type := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)

/-- The closed centered `n`-dimensional hypercube `[-1/2, 1/2]^n`. -/
abbrev CenteredCube (n : ℕ) : Type := Fin n → Set.Icc (-(1 / 2 : ℝ)) (1 / 2)

/-- The centered hypercube `[-1/2, 1/2]^n` as a subset of `Fin n → ℝ`. -/
def centeredCubeSet (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc (fun _ : Fin n ↦ -(1 / 2 : ℝ)) (fun _ : Fin n ↦ (1 / 2 : ℝ))

/-- Definitional unfolding of `centeredCubeSet`. -/
theorem centeredCubeSet_def (n : ℕ) : centeredCubeSet n =
    Set.Icc (fun _ : Fin n ↦ -(1 / 2 : ℝ)) (fun _ : Fin n ↦ (1 / 2 : ℝ)) := by rfl

/-- Membership characterization for `centeredCubeSet`. -/
@[simp, grind =] theorem mem_centeredCubeSet_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ centeredCubeSet n ↔ ∀ j : Fin n, x j ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  simp only [centeredCubeSet_def, Set.mem_Icc, Pi.le_def]
  exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩

/-- Centered multivariate Bernstein $L^1$ sum of order `d : Fin n → ℕ` on `[-1/2, 1/2]^n`. -/
def centeredBernsteinL1Sum {n : ℕ} (s : (Fin n → ℕ) → ℝ) (d : Fin n → ℕ) : ℝ :=
  ∑ k ∈ Fintype.piFinset (fun j : Fin n ↦ Finset.range (d j + 1)),
    (∏ j : Fin n, ((d j).choose (k j) : ℝ)) * |mvRieszFunctional s (∏ j : Fin n,
      (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.X j) ^ k j *
        (MvPolynomial.C (1 / 2 : ℝ) - MvPolynomial.X j) ^ (d j - k j))|

/-- Definitional unfolding of `centeredBernsteinL1Sum`. -/
theorem centeredBernsteinL1Sum_def {n : ℕ} (s : (Fin n → ℕ) → ℝ) (d : Fin n → ℕ) :
    centeredBernsteinL1Sum s d = ∑ k ∈ Fintype.piFinset (fun j ↦ Finset.range (d j + 1)),
      (∏ j, ((d j).choose (k j) : ℝ)) * |mvRieszFunctional s (∏ j,
        (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.X j) ^ k j *
          (MvPolynomial.C (1 / 2 : ℝ) - MvPolynomial.X j) ^ (d j - k j))| := by rfl

/-- `centeredBernsteinL1Sum` is always nonnegative. -/
@[simp] theorem centeredBernsteinL1Sum_nonneg {n : ℕ} (s : (Fin n → ℕ) → ℝ) (d : Fin n → ℕ) :
    0 ≤ centeredBernsteinL1Sum s d := by
  exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (abs_nonneg _)

/-- Reflected moment sequence `(-1)^{(1/2) ⟨α, 1 - σ⟩} s_α` associated to `σ : Fin n → Bool`. -/
def signedReflectSeq {n : ℕ} (σ : Fin n → Bool) (s : (Fin n → ℕ) → ℝ) : (Fin n → ℕ) → ℝ :=
  fun α ↦ (-1 : ℝ) ^ (∑ j : Fin n, if σ j then 0 else α j) * s α

/-- Definitional unfolding of `signedReflectSeq`. -/
theorem signedReflectSeq_def {n : ℕ} (σ : Fin n → Bool) (s : (Fin n → ℕ) → ℝ) :
    signedReflectSeq σ s =
      fun α ↦ (-1 : ℝ) ^ (∑ j : Fin n, if σ j then 0 else α j) * s α := by rfl

/-- Pointwise evaluation of `signedReflectSeq`. -/
@[simp, grind =] theorem signedReflectSeq_apply {n : ℕ} (σ : Fin n → Bool)
    (s : (Fin n → ℕ) → ℝ) (α : Fin n → ℕ) :
    signedReflectSeq σ s α = (-1 : ℝ) ^ (∑ j : Fin n, if σ j then 0 else α j) * s α := by rfl

/-- `signedReflectSeq` is involutive for any fixed sign tuple `σ`. -/
@[simp, grind =] theorem signedReflectSeq_signedReflectSeq {n : ℕ} (σ : Fin n → Bool)
    (s : (Fin n → ℕ) → ℝ) : signedReflectSeq σ (signedReflectSeq σ s) = s := by
  ext α; simp only [signedReflectSeq_apply, ← mul_assoc, ← pow_add, ← two_mul]
  rw [pow_mul, neg_one_sq, one_pow, one_mul]

/-- Reflecting along `fun _ ↦ true` is the identity on moment sequences. -/
@[simp, grind =] theorem signedReflectSeq_true {n : ℕ} (s : (Fin n → ℕ) → ℝ) :
    signedReflectSeq (fun _ : Fin n ↦ true) s = s := by ext α; simp

/-- First-order coordinatewise partial derivative along coordinate `j : Fin n`. -/
def coordDeriv {n : ℕ} (j : Fin n) (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ φ (Function.update x j t)) (x j)

/-- Definitional unfolding of `coordDeriv`. -/
theorem coordDeriv_def {n : ℕ} (j : Fin n) (φ : (Fin n → ℝ) → ℝ) :
    coordDeriv j φ = fun x ↦ deriv (fun t : ℝ ↦ φ (Function.update x j t)) (x j) := by rfl

/-- Pointwise evaluation of `coordDeriv`. -/
@[simp, grind =] theorem coordDeriv_apply {n : ℕ} (j : Fin n) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    coordDeriv j φ x = deriv (fun t : ℝ ↦ φ (Function.update x j t)) (x j) := by rfl

/-- Iterated coordinatewise mixed partial derivative `∂_0^{α_0} … ∂_{n-1}^{α_{n-1}} φ`. -/
def iteratedCoordDeriv : {n : ℕ} → (Fin n → ℕ) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | 0, _, φ, x => φ x
  | _ + 1, α, φ, x => iteratedDeriv (α 0)
      (fun t ↦ iteratedCoordDeriv (Fin.tail α) (fun z ↦ φ (Fin.cons t z)) (Fin.tail x)) (x 0)

/-- Base case `n = 0` of `iteratedCoordDeriv`. -/
@[simp, grind =] theorem iteratedCoordDeriv_zero_dim (α : Fin 0 → ℕ) (φ : (Fin 0 → ℝ) → ℝ)
    (x : Fin 0 → ℝ) : iteratedCoordDeriv α φ x = φ x := by rfl

/-- Recursive unfolding of `iteratedCoordDeriv` on `Fin (n + 1)`. -/
theorem iteratedCoordDeriv_succ_dim {n : ℕ} (α : Fin (n + 1) → ℕ) (φ : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) : iteratedCoordDeriv α φ x = iteratedDeriv (α 0)
      (fun t ↦ iteratedCoordDeriv (Fin.tail α) (fun z ↦ φ (Fin.cons t z)) (Fin.tail x))
      (x 0) := by rfl

/-- Zero-order `iteratedCoordDeriv` is the identity operator on functions. -/
@[simp, grind =] theorem iteratedCoordDeriv_zero {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    iteratedCoordDeriv (0 : Fin n → ℕ) φ x = φ x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedCoordDeriv_succ_dim, Pi.zero_apply, iteratedDeriv_zero,
      show Fin.tail (0 : Fin (n + 1) → ℕ) = 0 from rfl, ih]
    exact congrArg φ (Fin.cons_self_tail x)

/-- Smoothness of `Fin.cons` as a map `ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ`. -/
theorem contDiff_finCons (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) p.1 p.2) :=
  contDiff_pi.mpr fun i ↦ Fin.cases (motive := fun i ↦ ContDiff ℝ ∞ fun p : ℝ × (Fin n → ℝ) ↦
    Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) p.1 p.2 i) contDiff_fst
    (fun j ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp contDiff_snd) i

private lemma contDiff_iteratedDeriv_snd {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] :
    ∀ (k : ℕ) {G : Q × ℝ → ℝ}, ContDiff ℝ ∞ G →
      ContDiff ℝ ∞ (fun p : Q × ℝ ↦ iteratedDeriv k (fun t ↦ G (p.1, t)) p.2)
  | 0, _, hG => by simpa only [iteratedDeriv_zero] using hG
  | k + 1, G, hG => by
    have ih := contDiff_iteratedDeriv_snd k hG
    have heq : (fun p : Q × ℝ ↦ iteratedDeriv (k + 1) (fun t ↦ G (p.1, t)) p.2) =
        fun p ↦ fderiv ℝ (fun q : Q × ℝ ↦ iteratedDeriv k (fun s ↦ G (q.1, s)) q.2) p (0, 1) :=
      funext fun ⟨q, t⟩ ↦ by
        rw [iteratedDeriv_succ]
        exact ((ih.differentiable (by simp) (q, t)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t q).prodMk (hasDerivAt_id t))).deriv
    exact heq ▸ (ContinuousLinearMap.apply ℝ ℝ ((0 : Q), (1 : ℝ))).contDiff.comp
      (ih.fderiv_right (by simp))

/-- Smoothness preservation for parameter-dependent iterated coordinatewise derivatives. -/
theorem contDiff_iteratedCoordDeriv_param {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] :
    ∀ {n : ℕ} (α : Fin n → ℕ) {Φ : P → (Fin n → ℝ) → ℝ},
      ContDiff ℝ ∞ (fun q : P × (Fin n → ℝ) ↦ Φ q.1 q.2) →
        ContDiff ℝ ∞ (fun q : P × (Fin n → ℝ) ↦ iteratedCoordDeriv α (Φ q.1) q.2)
  | 0, _, _, hΦ => hΦ
  | m + 1, α, Φ, hΦ =>
    have hH := (contDiff_iteratedCoordDeriv_param (Fin.tail α)
      (Φ := fun pt z ↦ Φ pt.1 (Fin.cons pt.2 z)) (hΦ.comp ((contDiff_fst.comp contDiff_fst).prodMk
        ((contDiff_finCons m).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))))).comp
      (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).prodMk
        (contDiff_snd.comp contDiff_fst))
    (contDiff_iteratedDeriv_snd (α 0) hH).comp ((contDiff_fst.prodMk (contDiff_pi.mpr fun j ↦
      (contDiff_apply ℝ (fun _ ↦ ℝ) j.succ).comp contDiff_snd)).prodMk
      ((contDiff_apply ℝ (fun _ ↦ ℝ) 0).comp contDiff_snd))

/-- Smoothness preservation: `iteratedCoordDeriv α φ` is `C^∞` whenever `φ` is `C^∞`. -/
theorem contDiff_iteratedCoordDeriv {n : ℕ} (α : Fin n → ℕ) {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (iteratedCoordDeriv α φ) :=
  (contDiff_iteratedCoordDeriv_param (P := ℝ) α (Φ := fun _ ↦ φ)
    (hφ.comp contDiff_snd)).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

/-- Scalar homogeneity of `iteratedCoordDeriv`. -/
theorem iteratedCoordDeriv_const_mul {n : ℕ} (c : ℝ) (α : Fin n → ℕ) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    iteratedCoordDeriv α (fun y ↦ c * φ y) x = c * iteratedCoordDeriv α φ x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedCoordDeriv_succ_dim, iteratedCoordDeriv_succ_dim]
    simp_rw [funext fun t ↦ ih (Fin.tail α) (fun z ↦ φ (Fin.cons t z)) (Fin.tail x)]
    exact iteratedDeriv_const_mul_field c _

/-- Separable product rule for `iteratedCoordDeriv`. -/
theorem iteratedCoordDeriv_prod {n : ℕ} (α : Fin n → ℕ) (g : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    iteratedCoordDeriv α (fun y : Fin n → ℝ ↦ ∏ j : Fin n, g j (y j)) x =
      ∏ j : Fin n, iteratedDeriv (α j) (g j) (x j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedCoordDeriv_succ_dim, Fin.prod_univ_succ]
    have hinner (t : ℝ) : iteratedCoordDeriv (Fin.tail α)
        (fun z ↦ ∏ j, g j (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) t z j)) (Fin.tail x) =
        (∏ j : Fin n, iteratedDeriv (α j.succ) (g j.succ) (x j.succ)) * g 0 t := by
      rw [show (fun z ↦ ∏ j, g j (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) t z j)) =
          fun z ↦ g 0 t * ∏ j : Fin n, g j.succ (z j) from funext fun z ↦ Fin.prod_univ_succ _,
        iteratedCoordDeriv_const_mul, ih (Fin.tail α) (fun j ↦ g j.succ), mul_comm]; rfl
    simp_rw [hinner]; rw [iteratedDeriv_const_mul_field, mul_comm]

/-- Classical mixed `C^r` regularity of `f : (Fin n → ℝ) → ℝ`. -/
def HasCenteredMixedRegularity (r : ℕ) {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  (∀ α : Fin n → ℕ, α ≤ (fun _ ↦ r) → Continuous (iteratedCoordDeriv α f)) ∧
    (∀ α : Fin n → ℕ, α ≤ (fun _ ↦ r) → ∀ j : Fin n, α j < r → ∀ x : Fin n → ℝ,
      HasDerivAt (fun t : ℝ ↦ iteratedCoordDeriv α f (Function.update x j t))
        (iteratedCoordDeriv (Function.update α j (α j + 1)) f x) (x j))

/-- Definitional unfolding of `HasCenteredMixedRegularity`. -/
theorem hasCenteredMixedRegularity_def (r : ℕ) {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    HasCenteredMixedRegularity r f =
      ((∀ α : Fin n → ℕ, α ≤ (fun _ ↦ r) → Continuous (iteratedCoordDeriv α f)) ∧
        (∀ α : Fin n → ℕ, α ≤ (fun _ ↦ r) → ∀ j : Fin n, α j < r → ∀ x : Fin n → ℝ,
          HasDerivAt (fun t : ℝ ↦ iteratedCoordDeriv α f (Function.update x j t))
            (iteratedCoordDeriv (Function.update α j (α j + 1)) f x) (x j))) := by rfl

/-- Characterization of `HasCenteredMixedRegularity`. -/
@[simp, grind =] theorem hasCenteredMixedRegularity_iff {r n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    HasCenteredMixedRegularity r f ↔
      (∀ α : Fin n → ℕ, α ≤ (fun _ ↦ r) → Continuous (iteratedCoordDeriv α f)) ∧
        (∀ α : Fin n → ℕ, α ≤ (fun _ ↦ r) → ∀ j : Fin n, α j < r → ∀ x : Fin n → ℝ,
          HasDerivAt (fun t : ℝ ↦ iteratedCoordDeriv α f (Function.update x j t))
            (iteratedCoordDeriv (Function.update α j (α j + 1)) f x) (x j)) := by rfl

/-- Every function satisfying `HasCenteredMixedRegularity r f` is continuous on `ℝ^n`. -/
theorem HasCenteredMixedRegularity.continuous {r n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : HasCenteredMixedRegularity r f) : Continuous f := by
  simpa only [funext (iteratedCoordDeriv_zero f)] using hf.1 0 (fun _ ↦ Nat.zero_le r)

/-- Scalar multiple of a function with `HasCenteredMixedRegularity r`. -/
theorem HasCenteredMixedRegularity.const_mul (c : ℝ) {r n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : HasCenteredMixedRegularity r f) : HasCenteredMixedRegularity r (fun x ↦ c * f x) := by
  refine ⟨fun α hα ↦ ?_, fun α hα j hj x ↦ ?_⟩
  · have hm : Continuous (fun x ↦ c * iteratedCoordDeriv α f x) :=
      continuous_const.mul (hf.1 α hα)
    simpa only [funext (iteratedCoordDeriv_const_mul c α f)] using hm
  · simp_rw [funext fun t ↦ iteratedCoordDeriv_const_mul c α f _, iteratedCoordDeriv_const_mul]
    exact (hf.2 α hα j hj x).const_mul c

/-- The zero function satisfies `HasCenteredMixedRegularity r`. -/
theorem HasCenteredMixedRegularity.zero (r n : ℕ) :
    HasCenteredMixedRegularity r (0 : (Fin n → ℝ) → ℝ) := by
  have hz α x : iteratedCoordDeriv α (0 : (Fin n → ℝ) → ℝ) x = 0 := by
    rw [show (0 : (Fin n → ℝ) → ℝ) = fun _ ↦ (0 : ℝ) * 1 from funext fun _ ↦ (zero_mul 1).symm,
      iteratedCoordDeriv_const_mul, zero_mul]
  exact ⟨fun α _ ↦ by simp_rw [funext (hz α)]; exact continuous_const,
    fun α _ j _ x ↦ by simp_rw [funext fun t ↦ hz α _, hz]; exact hasDerivAt_const _ _⟩

private lemma hasCenteredMixedRegularity_cons {r n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : HasCenteredMixedRegularity r f) (t : ℝ) :
    HasCenteredMixedRegularity r (fun z : Fin n → ℝ ↦ f (Fin.cons t z)) := by
  have heq β z : iteratedCoordDeriv β (fun w ↦ f (Fin.cons t w)) z =
      iteratedCoordDeriv (Fin.cons 0 β) f (Fin.cons t z) := by
    rw [iteratedCoordDeriv_succ_dim]; simp [iteratedDeriv_zero]
  have hle {β : Fin n → ℕ} (hβ : β ≤ fun _ ↦ r) : Fin.cons (0 : ℕ) β ≤ fun _ ↦ r :=
    Fin.cases (Nat.zero_le r) hβ
  refine ⟨fun β hβ ↦ funext (heq β) ▸ (hf.1 _ (hle hβ)).comp
      (continuous_pi fun i ↦ Fin.cases continuous_const continuous_apply i), fun β hβ j hj z ↦ ?_⟩
  have h1 s : Fin.cons (α := fun _ ↦ ℝ) t (Function.update z j s) =
      Function.update (Fin.cons t z) j.succ s :=
    funext (Fin.cases rfl fun k ↦ by by_cases hk : k = j <;> simp [hk])
  have h2 : Fin.cons (α := fun _ : Fin (n + 1) ↦ ℕ) 0 (Function.update β j (β j + 1)) =
      Function.update (Fin.cons 0 β) j.succ (β j + 1) :=
    funext (Fin.cases rfl fun k ↦ by by_cases hk : k = j <;> simp [hk])
  rw [show (fun s ↦ iteratedCoordDeriv β (fun w ↦ f (Fin.cons t w)) (Function.update z j s)) =
      fun s ↦ iteratedCoordDeriv (Fin.cons 0 β) f (Function.update (Fin.cons t z) j.succ s)
      from funext fun s ↦ by rw [heq β, h1], heq _, h2]
  exact hf.2 (Fin.cons 0 β) (hle hβ) j.succ hj (Fin.cons t z)

private lemma iteratedDeriv_of_chain {m : ℕ} {F : ℕ → ℝ → ℝ}
    (hd : ∀ k < m, ∀ t : ℝ, HasDerivAt (F k) (F (k + 1) t) t) :
    ∀ k ≤ m, ∀ t : ℝ, iteratedDeriv k (F 0) t = F k t
  | 0, _, _ => rfl
  | k + 1, hk, t => by
    rw [iteratedDeriv_succ, funext (iteratedDeriv_of_chain hd k (Nat.le_of_succ_le hk))]
    exact (hd k hk t).deriv

private lemma iteratedCoordDeriv_add_of_mixedReg {r : ℕ} :
    ∀ {n : ℕ} {f₁ f₂ : (Fin n → ℝ) → ℝ},
      HasCenteredMixedRegularity r f₁ → HasCenteredMixedRegularity r f₂ →
        ∀ α : Fin n → ℕ, α ≤ (fun _ ↦ r) → ∀ x : Fin n → ℝ,
          iteratedCoordDeriv α (f₁ + f₂) x =
            iteratedCoordDeriv α f₁ x + iteratedCoordDeriv α f₂ x
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, f₁, f₂, hf₁, hf₂, α, hα, x => by
    rw [iteratedCoordDeriv_succ_dim, iteratedCoordDeriv_succ_dim, iteratedCoordDeriv_succ_dim]
    let F (f : (Fin (_ + 1) → ℝ) → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
      iteratedCoordDeriv (Fin.cons k (Fin.tail α)) f (Fin.cons t (Fin.tail x))
    have hF0 (f : (Fin (_ + 1) → ℝ) → ℝ) t : F f 0 t =
        iteratedCoordDeriv (Fin.tail α) (fun z ↦ f (Fin.cons t z)) (Fin.tail x) := by
      dsimp [F]; rw [iteratedCoordDeriv_succ_dim]; simp
    have hd (f : (Fin (_ + 1) → ℝ) → ℝ) (hf : HasCenteredMixedRegularity r f) k (hk : k < α 0) t :
        HasDerivAt (F f k) (F f (k + 1) t) t := by
      have hd0 := hf.2 (Fin.cons k (Fin.tail α)) (Fin.cases (hk.le.trans (hα 0)) fun j ↦ hα j.succ)
        0 (by simpa using hk.trans_le (hα 0)) (Fin.cons t (Fin.tail x))
      rw [show Function.update (Fin.cons k (Fin.tail α)) 0 (Fin.cons k (Fin.tail α) 0 + 1) =
          Fin.cons (k + 1) (Fin.tail α) from funext (Fin.cases rfl fun _ ↦ rfl)] at hd0
      simpa only [F, Fin.cons_zero, show ∀ s, Function.update (Fin.cons (α := fun _ ↦ ℝ) t
        (Fin.tail x)) 0 s = Fin.cons s (Fin.tail x) from fun _ ↦ funext (Fin.cases rfl fun _ ↦ rfl)]
        using hd0
    have hfn : (fun t ↦ iteratedCoordDeriv (Fin.tail α) (fun z ↦ (f₁ + f₂) (Fin.cons t z))
          (Fin.tail x)) = fun t ↦ F f₁ 0 t + F f₂ 0 t := funext fun t ↦ by
      change iteratedCoordDeriv (Fin.tail α) ((fun z ↦ f₁ (Fin.cons t z)) +
        fun z ↦ f₂ (Fin.cons t z)) (Fin.tail x) = F f₁ 0 t + F f₂ 0 t
      rw [iteratedCoordDeriv_add_of_mixedReg (hasCenteredMixedRegularity_cons hf₁ t)
        (hasCenteredMixedRegularity_cons hf₂ t) (Fin.tail α) (fun j ↦ hα j.succ), ← hF0, ← hF0]
    rw [hfn, iteratedDeriv_of_chain (F := fun k t ↦ F f₁ k t + F f₂ k t)
        (fun k hk t ↦ (hd f₁ hf₁ k hk t).add (hd f₂ hf₂ k hk t)) (α 0) le_rfl (x 0),
      ← funext (hF0 f₁), ← funext (hF0 f₂),
      iteratedDeriv_of_chain (hd f₁ hf₁) (α 0) le_rfl (x 0),
      iteratedDeriv_of_chain (hd f₂ hf₂) (α 0) le_rfl (x 0)]

/-- Sum of two functions with `HasCenteredMixedRegularity r`. -/
theorem HasCenteredMixedRegularity.add {r n : ℕ} {f₁ f₂ : (Fin n → ℝ) → ℝ}
    (hf₁ : HasCenteredMixedRegularity r f₁) (hf₂ : HasCenteredMixedRegularity r f₂) :
    HasCenteredMixedRegularity r (f₁ + f₂) := by
  refine ⟨fun α hα ↦ ?_, fun α hα j hj x ↦ ?_⟩
  · simp_rw [funext (iteratedCoordDeriv_add_of_mixedReg hf₁ hf₂ α hα)]
    exact (hf₁.1 α hα).add (hf₂.1 α hα)
  · have hle' : Function.update α j (α j + 1) ≤ fun _ ↦ r :=
      fun i ↦ by by_cases hi : i = j <;> simp [hi, hj, hα i]
    simp_rw [funext (fun t ↦ iteratedCoordDeriv_add_of_mixedReg hf₁ hf₂ α hα _),
      iteratedCoordDeriv_add_of_mixedReg hf₁ hf₂ _ hle']
    exact (hf₁.2 α hα j hj x).add (hf₂.2 α hα j hj x)

/-- Finite sum of functions with `HasCenteredMixedRegularity r`. -/
theorem HasCenteredMixedRegularity.sum {ι : Type*} (I : Finset ι) {r n : ℕ}
    {g : ι → (Fin n → ℝ) → ℝ} (hg : ∀ i ∈ I, HasCenteredMixedRegularity r (g i)) :
    HasCenteredMixedRegularity r (∑ i ∈ I, g i) := by
  classical
  induction I using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using HasCenteredMixedRegularity.zero r n
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (hg a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Global mixed distributional derivative `∂^m f = μ` on `ℝ^n` for a signed Radon measure `μ`
supported on `[-1/2, 1/2]^n`. -/
def HasCenteredGlobalMixedDistDeriv {n : ℕ} (m : Fin n → ℕ) (f : (Fin n → ℝ) → ℝ)
    (μ : RadonSignedMeasure (Fin n → Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) : Prop :=
  LocallyIntegrable f volume ∧
    ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (-1 : ℝ) ^ (∑ j : Fin n, m j) * ∫ x : Fin n → ℝ, f x * iteratedCoordDeriv m φ x =
        ∫ᵛ x : Fin n → Set.Icc (-(1 / 2 : ℝ)) (1 / 2), φ (fun j ↦ (x j : ℝ))
          ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]

/-- Definitional unfolding of `HasCenteredGlobalMixedDistDeriv`. -/
theorem hasCenteredGlobalMixedDistDeriv_def {n : ℕ} (m : Fin n → ℕ) (f : (Fin n → ℝ) → ℝ)
    (μ : RadonSignedMeasure (Fin n → Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) :
    HasCenteredGlobalMixedDistDeriv m f μ = (LocallyIntegrable f volume ∧
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (-1 : ℝ) ^ (∑ j : Fin n, m j) * ∫ x : Fin n → ℝ, f x * iteratedCoordDeriv m φ x =
          ∫ᵛ x : Fin n → Set.Icc (-(1 / 2 : ℝ)) (1 / 2), φ (fun j ↦ (x j : ℝ))
            ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) := by rfl

/-- Characterization of `HasCenteredGlobalMixedDistDeriv`. -/
@[simp, grind =] theorem hasCenteredGlobalMixedDistDeriv_iff {n : ℕ} {m : Fin n → ℕ}
    {f : (Fin n → ℝ) → ℝ} {μ : RadonSignedMeasure (Fin n → Set.Icc (-(1 / 2 : ℝ)) (1 / 2))} :
    HasCenteredGlobalMixedDistDeriv m f μ ↔ LocallyIntegrable f volume ∧
      ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (-1 : ℝ) ^ (∑ j : Fin n, m j) * ∫ x : Fin n → ℝ, f x * iteratedCoordDeriv m φ x =
          ∫ᵛ x : Fin n → Set.Icc (-(1 / 2 : ℝ)) (1 / 2), φ (fun j ↦ (x j : ℝ))
            ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by rfl

end Definitions

/-! ### 2. Affine Shift to `[0, 1]^n`, Uniqueness, and Nonnegativity -/

section ShiftAndUniqueness

/-- Positive Jordan part of a `RadonSignedMeasure`. -/
def centeredPosPart {K : Type*} [MeasurableSpace K] (μ : RadonSignedMeasure K) : Measure K :=
  μ.toSignedMeasure.toJordanDecomposition.posPart

/-- Definitional unfolding of `centeredPosPart`. -/
theorem centeredPosPart_def {K : Type*} [MeasurableSpace K] (μ : RadonSignedMeasure K) :
    centeredPosPart μ = μ.toSignedMeasure.toJordanDecomposition.posPart := by rfl

/-- Finiteness instance for `centeredPosPart`. -/
instance instIsFiniteMeasureCenteredPosPart {K : Type*} [MeasurableSpace K]
    (μ : RadonSignedMeasure K) : IsFiniteMeasure (centeredPosPart μ) := by
  rw [centeredPosPart_def]; infer_instance

/-- Negative Jordan part of a `RadonSignedMeasure`. -/
def centeredNegPart {K : Type*} [MeasurableSpace K] (μ : RadonSignedMeasure K) : Measure K :=
  μ.toSignedMeasure.toJordanDecomposition.negPart

/-- Definitional unfolding of `centeredNegPart`. -/
theorem centeredNegPart_def {K : Type*} [MeasurableSpace K] (μ : RadonSignedMeasure K) :
    centeredNegPart μ = μ.toSignedMeasure.toJordanDecomposition.negPart := by rfl

/-- Finiteness instance for `centeredNegPart`. -/
instance instIsFiniteMeasureCenteredNegPart {K : Type*} [MeasurableSpace K]
    (μ : RadonSignedMeasure K) : IsFiniteMeasure (centeredNegPart μ) := by
  rw [centeredNegPart_def]; infer_instance

/-- Vector-integral Jordan decomposition for continuous functions on compact spaces. -/
theorem integral_radonSignedMeasure_sub {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : RadonSignedMeasure K) {g : K → ℝ}
    (hg : Continuous g) :
    ∫ᵛ y : K, g y ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] =
      (∫ y : K, g y ∂centeredPosPart μ) - ∫ y : K, g y ∂centeredNegPart μ := by
  rw [centeredPosPart_def, centeredNegPart_def]
  exact VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart _
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- Vector integral against a `RadonSignedMeasure` equals its signed Riesz–Markov dual action. -/
theorem vectorIntegral_eq_signedRiesz {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : RadonSignedMeasure K) (g : C(K, ℝ)) :
    ∫ᵛ x : K, g x ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] =
      signedRieszMarkovEquiv.symm μ g := by
  rw [integral_radonSignedMeasure_sub μ g.continuous, centeredPosPart_def, centeredNegPart_def,
    signedRieszMarkovEquiv_symm_apply_apply]

private def shiftUpPoly {n : ℕ} : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval fun j ↦ MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.X j

private def shiftDownPoly {n : ℕ} : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval fun j ↦ MvPolynomial.X j - MvPolynomial.C (1 / 2 : ℝ)

/-- Shift moment sequence from `[-1/2, 1/2]^n` up to `[0, 1]^n` via `(1/2 + x)^α`. -/
def shiftUpSeq {n : ℕ} (s : (Fin n → ℕ) → ℝ) : (Fin n → ℕ) → ℝ :=
  fun α ↦ mvRieszFunctional s (∏ j : Fin n, (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.X j) ^ α j)

private lemma mvRieszFunctional_shiftUpSeq {n : ℕ} (s : (Fin n → ℕ) → ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    mvRieszFunctional (shiftUpSeq s) p = mvRieszFunctional s (shiftUpPoly p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [mvRieszFunctional_monomial, shiftUpPoly, MvPolynomial.aeval_monomial,
      MvPolynomial.algebraMap_eq, ← MvPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul,
      Finsupp.prod, Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by
        rw [Finsupp.notMem_support_iff.mp hj, pow_zero]]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]

private lemma shiftUpPoly_bernstein {n : ℕ} (k l : Fin n → ℕ) :
    shiftUpPoly (∏ j : Fin n, MvPolynomial.X j ^ k j * (1 - MvPolynomial.X j) ^ l j) =
      ∏ j : Fin n, (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.X j) ^ k j *
        (MvPolynomial.C (1 / 2 : ℝ) - MvPolynomial.X j) ^ l j := by
  simp only [map_prod, map_mul, map_pow, map_sub, map_one, shiftUpPoly, MvPolynomial.aeval_X]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [show (1 : MvPolynomial (Fin n) ℝ) - (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.X j) =
        MvPolynomial.C (1 / 2 : ℝ) - MvPolynomial.X j by
      rw [← MvPolynomial.C_1, sub_add_eq_sub_sub, ← map_sub]; norm_num]

/-- Centered Bernstein $L^1$ sum equals the shifted `[0, 1]^n` Bernstein $L^1$ sum. -/
theorem centeredBernsteinL1Sum_eq_mvBernsteinL1Sum_shiftUp {n : ℕ}
    (s : (Fin n → ℕ) → ℝ) (d : Fin n → ℕ) :
    centeredBernsteinL1Sum s d = mvBernsteinL1Sum (shiftUpSeq s) d := by
  rw [centeredBernsteinL1Sum_def, mvBernsteinL1Sum_eq_sum_choose_mul_abs, ← Finset.sum_coe_sort]
  let e : ((j : Fin n) → Fin (d j + 1)) ≃
      {k : Fin n → ℕ // k ∈ Fintype.piFinset (fun j : Fin n ↦ Finset.range (d j + 1))} :=
    ⟨fun k ↦ ⟨fun j ↦ (k j : ℕ), Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (k j).isLt⟩,
      fun k j ↦ ⟨k.1 j, Finset.mem_range.mp (Fintype.mem_piFinset.mp k.2 j)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  symm; refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  rw [mvRieszFunctional_shiftUpSeq, shiftUpPoly_bernstein]; rfl

/-- Evaluation of `mvRieszFunctional (mvMomentDeriv β s)` on a separable polynomial product. -/
theorem mvRieszFunctional_mvMomentDeriv_separable {n : ℕ} (β : Fin n → ℕ)
    {g : (Fin n → ℝ) → ℝ} (hg : ContinuousOn g (centeredCubeSet n)) (P : Fin n → ℝ[X]) :
    mvRieszFunctional (mvMomentDeriv β (fun α ↦
        ∫ x in centeredCubeSet n, (∏ j : Fin n, x j ^ α j) * g x))
        (∏ j : Fin n, Polynomial.aeval (MvPolynomial.X j) (P j)) =
      (-1 : ℝ) ^ (∑ j : Fin n, β j) * ∫ x in centeredCubeSet n,
        (∏ j : Fin n, iteratedDeriv (β j) (fun u ↦ (P j).eval u) (x j)) * g x := by
  classical
  let S := Fintype.piFinset fun j : Fin n ↦ (P j).support
  have hP (j : Fin n) : Polynomial.aeval (MvPolynomial.X j) (P j) =
      ∑ e ∈ (P j).support, ((P j).coeff e : ℝ) •
        (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ e := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow (P j), map_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [map_mul, map_pow, Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
        ← MvPolynomial.smul_eq_C_mul, Polynomial.aeval_X]
  have hL : (∏ j : Fin n, Polynomial.aeval (MvPolynomial.X j) (P j)) =
      ∑ γ ∈ S, ((∏ j, (P j).coeff (γ j) : ℝ)) •
        ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ γ j := by
    simp_rw [hP, Finset.prod_univ_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp_rw [Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
  have hderiv_poly (j : Fin n) (u : ℝ) : iteratedDeriv (β j) (fun v ↦ (P j).eval v) u =
      ∑ e ∈ (P j).support, (P j).coeff e * ((e.descFactorial (β j) : ℝ) * u ^ (e - β j)) := by
    have hfn : (fun v : ℝ ↦ (P j).eval v) = ∑ e ∈ (P j).support, fun v ↦ (P j).coeff e * v ^ e :=
      funext fun v ↦ by rw [Finset.sum_apply, Polynomial.eval_eq_sum, Polynomial.sum_def]
    rw [hfn, iteratedDeriv_sum (fun e _ ↦ (contDiff_const.mul (contDiff_id.pow e)).contDiffAt)]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [iteratedDeriv_const_mul_field ((P j).coeff e), iteratedDeriv_pow]
  have hR (x : Fin n → ℝ) :
      (∏ j : Fin n, iteratedDeriv (β j) (fun u ↦ (P j).eval u) (x j)) * g x =
        ∑ γ ∈ S, ((∏ j, (P j).coeff (γ j)) * ∏ j, ((γ j).descFactorial (β j) : ℝ)) *
          ((∏ j, x j ^ (γ j - β j)) * g x) := by
    simp_rw [hderiv_poly, Finset.prod_univ_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp_rw [Finset.prod_mul_distrib]; ring
  have hint (γ : Fin n → ℕ) : IntegrableOn (fun x ↦
      ((∏ j, (P j).coeff (γ j)) * ∏ j, ((γ j).descFactorial (β j) : ℝ)) *
        ((∏ j, x j ^ (γ j - β j)) * g x)) (centeredCubeSet n) :=
    (continuousOn_const.mul (((contDiff_prod (n := ∞) fun j _ ↦
      (contDiff_apply ℝ (fun _ ↦ ℝ) j).pow _).continuous).continuousOn.mul hg)).integrableOn_Icc
  rw [hL, map_sum, integral_congr_ae (.of_forall hR), integral_finsetSum _ fun γ _ ↦ hint γ,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [map_smul, smul_eq_mul, mvRieszFunctional_prod_X_pow, integral_const_mul]
  by_cases hle : β ≤ γ
  · rw [mvMomentDeriv_of_le hle]
    have hfac (j : Fin n) : ((β j).factorial * (γ j).choose (β j) : ℝ) =
        ((γ j).descFactorial (β j) : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (γ j) (β j)).symm
    simp only [hfac, show ∀ j, (γ - β) j = γ j - β j from fun _ ↦ rfl]; ring
  · rw [mvMomentDeriv_of_not_le hle, mul_zero]
    obtain ⟨j₀, hj₀⟩ := by simpa only [Pi.le_def, not_forall, not_le] using hle
    rw [Finset.prod_eq_zero (f := fun j ↦ ((γ j).descFactorial (β j) : ℝ))
      (Finset.mem_univ j₀) (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj₀, Nat.cast_zero]),
      mul_zero, zero_mul, mul_zero]

/-- Coordinatewise shift homeomorphism `[-1/2, 1/2]^n ≃ₜ [0, 1]^n`. -/
def centeredToUnit {n : ℕ} : CenteredCube n ≃ₜ (Fin n → unitInterval) where
  toFun x j := ⟨(x j : ℝ) + 1 / 2, by linarith [(x j).2.1], by linarith [(x j).2.2]⟩
  invFun y j := ⟨(y j : ℝ) - 1 / 2, by linarith [(y j).2.1], by linarith [(y j).2.2]⟩
  left_inv x := by ext j; simp
  right_inv y := by ext j; simp
  continuous_toFun := continuous_pi fun j ↦ Continuous.subtype_mk
    ((continuous_subtype_val.comp (continuous_apply j)).add continuous_const) _
  continuous_invFun := continuous_pi fun j ↦ Continuous.subtype_mk
    ((continuous_subtype_val.comp (continuous_apply j)).sub continuous_const) _

/-- Definitional forward evaluation of `centeredToUnit`. -/
@[simp, grind =] theorem centeredToUnit_apply {n : ℕ} (x : CenteredCube n) (j : Fin n) :
    ((centeredToUnit x j : unitInterval) : ℝ) = (x j : ℝ) + 1 / 2 := by rfl

/-- Definitional inverse evaluation of `centeredToUnit`. -/
@[simp, grind =] theorem centeredToUnit_symm_apply {n : ℕ} (y : Fin n → unitInterval) (j : Fin n) :
    ((centeredToUnit.symm y j : CenteredCubePoint) : ℝ) = (y j : ℝ) - 1 / 2 := by rfl

/-- Pushforward of a `RadonSignedMeasure` along a homeomorphism between compact metric spaces. -/
def radonMapHomeo {A B : Type*} [MetricSpace A] [CompactSpace A] [MeasurableSpace A]
    [BorelSpace A] [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (e : A ≃ₜ B) (μ : RadonSignedMeasure A) : RadonSignedMeasure B :=
  signedRieszMarkovEquiv ((signedRieszMarkovEquiv.symm μ).comp
    ({ toFun := fun g ↦ g.comp ⟨e, e.continuous⟩
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl
       cont := (ContinuousMap.compRightContinuousMap ℝ ⟨e, e.continuous⟩).continuous } :
      C(B, ℝ) →L[ℝ] C(A, ℝ)))

/-- Vector-integral change-of-variables formula for `radonMapHomeo`. -/
theorem integral_radonMapHomeo {A B : Type*} [MetricSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] [MetricSpace B] [CompactSpace B] [MeasurableSpace B]
    [BorelSpace B] (e : A ≃ₜ B) (μ : RadonSignedMeasure A) (g : C(B, ℝ)) :
    ∫ᵛ y : B, g y ∂[ContinuousLinearMap.mul ℝ ℝ; (radonMapHomeo e μ).toSignedMeasure] =
      ∫ᵛ x : A, g (e x) ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
  rw [vectorIntegral_eq_signedRiesz, radonMapHomeo, LinearIsometryEquiv.symm_apply_apply]
  change (signedRieszMarkovEquiv.symm μ) (g.comp ⟨e, e.continuous⟩) = _
  rw [← vectorIntegral_eq_signedRiesz μ (g.comp ⟨e, e.continuous⟩)]; rfl

/-- Embedding of `ℝ[X₁, ..., Xₙ]` into `C(CenteredCube n, ℝ)`. -/
def centeredPolyCont {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : C(CenteredCube n, ℝ) :=
  (mvPolyToCubeCont (shiftDownPoly p)).comp ⟨centeredToUnit, centeredToUnit.continuous⟩

/-- Pointwise evaluation formula for `centeredPolyCont`. -/
@[simp, grind =] theorem centeredPolyCont_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (y : CenteredCube n) :
    centeredPolyCont p y = MvPolynomial.eval (fun j ↦ (y j : ℝ)) p := by
  simp only [centeredPolyCont, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    mvPolyToCubeCont_apply, ← MvPolynomial.coe_aeval_eq_eval]
  change ((MvPolynomial.aeval fun j ↦ (centeredToUnit y j : ℝ)).comp shiftDownPoly) p =
    (MvPolynomial.aeval fun j ↦ (y j : ℝ)) p
  exact AlgHom.congr_fun
    (MvPolynomial.algHom_ext fun j ↦ by simp [shiftDownPoly, centeredToUnit]) p

/-- Stone–Weierstrass density of polynomial maps `centeredPolyCont` in `C(CenteredCube n, ℝ)`. -/
theorem denseRange_centeredPolyCont (n : ℕ) : DenseRange (centeredPolyCont (n := n)) := by
  let compC : C(Fin n → unitInterval, ℝ) → C(CenteredCube n, ℝ) :=
    fun g ↦ g.comp ⟨centeredToUnit, centeredToUnit.continuous⟩
  have hsurj : Function.Surjective compC := fun h ↦
    ⟨h.comp ⟨centeredToUnit.symm, centeredToUnit.symm.continuous⟩, by ext y; simp [compC]⟩
  have hsub : Function.Surjective (shiftDownPoly (n := n)) := fun q ↦ ⟨shiftUpPoly q, by
    change (shiftDownPoly.comp shiftUpPoly) q = AlgHom.id ℝ _ q
    exact AlgHom.congr_fun
      (MvPolynomial.algHom_ext fun j ↦ by simp [shiftUpPoly, shiftDownPoly]) q⟩
  have hd := hsurj.denseRange.comp (denseRange_mvPolyToCubeCont n)
    (ContinuousMap.compRightContinuousMap ℝ ⟨centeredToUnit, centeredToUnit.continuous⟩).continuous
  rwa [DenseRange, show Set.range (compC ∘ mvPolyToCubeCont) = Set.range centeredPolyCont by
    ext g; constructor
    · rintro ⟨q, rfl⟩; obtain ⟨p, rfl⟩ := hsub q; exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨shiftDownPoly p, rfl⟩] at hd

/-- Evaluation of `mvRieszFunctional τ` when `τ` is represented by a `RadonSignedMeasure`. -/
theorem mvRieszFunctional_eq_integral_radon {n : ℕ} {K : Type*} [MetricSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (u : K → Fin n → ℝ) (hu : Continuous u)
    {τ : (Fin n → ℕ) → ℝ} {μ : RadonSignedMeasure K}
    (hμ : ∀ α : Fin n → ℕ, τ α = ∫ᵛ y : K, (∏ j : Fin n, u y j ^ α j)
      ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) (p : MvPolynomial (Fin n) ℝ) :
    mvRieszFunctional τ p =
      ∫ᵛ y : K, MvPolynomial.eval (u y) p ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
  have hc (α : Fin n → ℕ) : Continuous fun y : K ↦ ∏ j : Fin n, u y j ^ α j :=
    continuous_finsetProd _ fun j _ ↦ ((continuous_apply j).comp hu).pow _
  have hi (ρ : Measure K) [IsFiniteMeasure ρ] (α : Fin n → ℕ) :
      Integrable (fun y : K ↦ ∏ j : Fin n, u y j ^ α j) ρ :=
    (hc α).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hτ : τ = (fun α ↦ ∫ y : K, ∏ j, u y j ^ α j ∂centeredPosPart μ) -
      (fun α ↦ ∫ y : K, ∏ j, u y j ^ α j ∂centeredNegPart μ) :=
    funext fun α ↦ by rw [Pi.sub_apply, hμ α, integral_radonSignedMeasure_sub μ (hc α)]
  have hev : Continuous fun y : K ↦ MvPolynomial.eval (u y) p := by
    simp_rw [MvPolynomial.eval_eq']
    exact continuous_finsetSum _ fun α _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun j _ ↦ ((continuous_apply j).comp hu).pow _)
  rw [hτ, mvRieszFunctional_sub_seq, centeredPosPart_def, centeredNegPart_def]
  rw [mvRieszFunctional_integral_eq (hi _) (fun _ ↦ rfl),
    mvRieszFunctional_integral_eq (hi _) (fun _ ↦ rfl),
    ← centeredPosPart_def, ← centeredNegPart_def, integral_radonSignedMeasure_sub μ hev]

/-- Pullback representation on `CenteredCube n` from `[0, 1]^n` via `centeredToUnit.symm`. -/
theorem radonMapCentered_of_shiftUp {n : ℕ} {τ : (Fin n → ℕ) → ℝ}
    {ν : RadonSignedMeasure (Fin n → unitInterval)}
    (hν : ∀ β : Fin n → ℕ, shiftUpSeq τ β = ∫ᵛ u : Fin n → unitInterval,
      (∏ j : Fin n, (u j : ℝ) ^ β j) ∂[ContinuousLinearMap.mul ℝ ℝ; ν.toSignedMeasure]) :
    ∀ β : Fin n → ℕ, τ β = ∫ᵛ y : CenteredCube n, (∏ j : Fin n, (y j : ℝ) ^ β j)
      ∂[ContinuousLinearMap.mul ℝ ℝ; (radonMapHomeo centeredToUnit.symm ν).toSignedMeasure] := by
  intro β
  let p : MvPolynomial (Fin n) ℝ := ∏ j : Fin n, MvPolynomial.X j ^ β j
  have hup : shiftUpPoly (shiftDownPoly p) = p := by
    change (shiftUpPoly.comp shiftDownPoly) p = AlgHom.id ℝ _ p
    exact AlgHom.congr_fun
      (MvPolynomial.algHom_ext fun j ↦ by simp [shiftUpPoly, shiftDownPoly]) p
  have hτ : τ β = mvRieszFunctional (shiftUpSeq τ) (shiftDownPoly p) := by
    rw [mvRieszFunctional_shiftUpSeq, hup]; exact (mvRieszFunctional_prod_X_pow τ β).symm
  rw [hτ, mvRieszFunctional_eq_integral_radon (fun (u : Fin n → unitInterval) j ↦ (u j : ℝ))
    (continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j)) hν (shiftDownPoly p)]
  let g : C(CenteredCube n, ℝ) := ⟨fun y ↦ ∏ j : Fin n, (y j : ℝ) ^ β j,
    continuous_finsetProd _ fun j _ ↦ (continuous_subtype_val.comp (continuous_apply j)).pow _⟩
  change _ = ∫ᵛ y : CenteredCube n, g y
    ∂[ContinuousLinearMap.mul ℝ ℝ; (radonMapHomeo centeredToUnit.symm ν).toSignedMeasure]
  rw [integral_radonMapHomeo centeredToUnit.symm ν g]
  congr 1; ext u; simp [p, shiftDownPoly, g, centeredToUnit]

private lemma volume_restrict_centeredCubeSet (n : ℕ) :
    (volume.restrict (centeredCubeSet n) : Measure (Fin n → ℝ)) =
      Measure.pi fun _ : Fin n ↦ volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
  rw [show centeredCubeSet n = Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) from
    Set.ext fun x ↦ by simp [Pi.le_def, centeredCubeSet_def]]
  exact Measure.restrict_pi_pi _ _

private lemma unitCube_centered_map_volume (n : ℕ) :
    Measure.map (fun (y : Fin n → unitInterval) (j : Fin n) ↦ (y j : ℝ) - 1 / 2) volume =
      volume.restrict (centeredCubeSet n) := by
  let sh : unitInterval → ℝ := fun u ↦ (u : ℝ) - 1 / 2
  have h1d : Measure.map sh volume = volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    have hpre : (fun t : ℝ ↦ t - 1 / 2) ⁻¹' Set.Icc (-(1 / 2 : ℝ)) (1 / 2) = unitInterval :=
      Set.ext fun t ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmp := (measurePreserving_sub_right (volume : Measure ℝ) (1 / 2 : ℝ)).restrict_preimage_emb
      (Homeomorph.subRight (1 / 2 : ℝ)).measurableEmbedding (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    change MeasurePreserving (fun t : ℝ ↦ t - 1 / 2)
      (volume.restrict ((fun t : ℝ ↦ t - 1 / 2) ⁻¹' Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) _ at hmp
    rw [hpre] at hmp
    rw [show sh = (fun t : ℝ ↦ t - 1 / 2) ∘ Subtype.val from rfl,
      ← Measure.map_map (by fun_prop : Continuous fun t : ℝ ↦ t - 1 / 2).measurable
        measurable_subtype_coe, unitInterval.measurePreserving_coe.map_eq, hmp.map_eq]
  change Measure.map (fun y j ↦ sh (y j)) (Measure.pi fun _ ↦ volume) =
    volume.restrict (centeredCubeSet n)
  rw [Measure.pi_map_pi (f := fun _ ↦ sh) fun _ ↦
    (continuous_subtype_val.sub continuous_const).aemeasurable]
  simp_rw [h1d]; exact (volume_restrict_centeredCubeSet n).symm

private lemma measurableEmbedding_unitCube_centered (n : ℕ) :
    MeasurableEmbedding (fun (y : Fin n → unitInterval) (j : Fin n) ↦ (y j : ℝ) - 1 / 2) :=
  ((continuous_pi fun j ↦ (continuous_subtype_val.comp (continuous_apply j)).sub
    continuous_const).isClosedEmbedding fun _ _ h ↦ funext fun j ↦
      Subtype.ext (sub_left_injective (congr_fun h j))).measurableEmbedding

private lemma centeredCubeSet_subset_closure_interior (n : ℕ) :
    centeredCubeSet n ⊆ closure (interior (centeredCubeSet n)) := by
  rw [show centeredCubeSet n = Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) from
    Set.ext fun x ↦ by simp [Pi.le_def, centeredCubeSet_def],
    interior_pi_set Set.finite_univ, interior_Icc, closure_pi_set,
    closure_Ioo (by norm_num : -(1 / 2 : ℝ) ≠ 1 / 2)]

private lemma continuous_unit_of_centered {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (centeredCubeSet n)) :
    Continuous (fun y : Fin n → unitInterval ↦ f (fun j ↦ (y j : ℝ) - 1 / 2)) :=
  hf.comp_continuous (continuous_pi fun j ↦
    (continuous_subtype_val.comp (continuous_apply j)).sub continuous_const) fun y ↦
      mem_centeredCubeSet_iff.mpr fun j ↦ ⟨by linarith [(y j).2.1], by linarith [(y j).2.2]⟩

private lemma shiftUpSeq_eq_integral_unitCube {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (centeredCubeSet n)) {s : (Fin n → ℕ) → ℝ}
    (hs : ∀ β : Fin n → ℕ, s β = ∫ x in centeredCubeSet n, (∏ j : Fin n, x j ^ β j) * f x)
    (α : Fin n → ℕ) :
    shiftUpSeq s α = ∫ y : Fin n → unitInterval, (∏ j : Fin n, (y j : ℝ) ^ α j) *
      f (fun j ↦ (y j : ℝ) - 1 / 2) := by
  let P : Fin n → ℝ[X] := fun j ↦ (Polynomial.C (1 / 2 : ℝ) + Polynomial.X) ^ α j
  have hmom := mvRieszFunctional_mvMomentDeriv_separable (0 : Fin n → ℕ) hf P
  simp only [mvMomentDeriv_zero, Finset.sum_const_zero, pow_zero, one_mul, Pi.zero_apply,
    iteratedDeriv_zero] at hmom
  simp_rw [show ∀ j, Polynomial.aeval (MvPolynomial.X j) (P j) =
      (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.X j) ^ α j from fun j ↦ by simp [P],
    ← hs, show ∀ y : Fin n → ℝ, (∏ j : Fin n, (P j).eval (y j)) =
      ∏ j, (1 / 2 + y j) ^ α j from fun y ↦ Finset.prod_congr rfl fun j _ ↦ by simp [P]] at hmom
  have himg := (measurableEmbedding_unitCube_centered n).integral_map
    (μ := (volume : Measure (Fin n → unitInterval)))
    (fun x ↦ (∏ j : Fin n, (1 / 2 + x j) ^ α j) * f x)
  rw [shiftUpSeq, hmom, ← unitCube_centered_map_volume n, himg]
  exact integral_congr_ae (.of_forall fun y ↦ by simp [add_sub_cancel])

/-- Uniqueness of continuous density on `[-1/2, 1/2]^n` from its mixed power moments. -/
theorem crAbsContGeneral_unique {n : ℕ} {f₁ f₂ : (Fin n → ℝ) → ℝ}
    (hf₁ : ContinuousOn f₁ (centeredCubeSet n)) (hf₂ : ContinuousOn f₂ (centeredCubeSet n))
    (hmom : ∀ α : Fin n → ℕ,
      (∫ x in centeredCubeSet n, (∏ j : Fin n, x j ^ α j) * f₁ x) =
        ∫ x in centeredCubeSet n, (∏ j : Fin n, x j ^ α j) * f₂ x) :
    Set.EqOn f₁ f₂ (centeredCubeSet n) := by
  have hae := ae_eq_of_forall_integral_monomial_mul_eq
    ((continuous_unit_of_centered hf₁).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_unit_of_centered hf₂).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun α ↦ by rw [← shiftUpSeq_eq_integral_unitCube hf₁ (fun _ ↦ rfl) α,
      ← shiftUpSeq_eq_integral_unitCube hf₂ hmom α])
  have hae' : f₁ =ᵐ[volume.restrict (centeredCubeSet n)] f₂ := by
    rw [← unitCube_centered_map_volume n]
    exact (measurableEmbedding_unitCube_centered n).ae_map_iff.mpr hae
  exact Measure.eqOn_of_ae_eq hae' hf₁ hf₂ (centeredCubeSet_subset_closure_interior n)

/-- Nonnegativity addendum: centered Bernstein nonnegativity of `mvRieszFunctional s` implies
`0 ≤ f x` pointwise everywhere on `[-1/2, 1/2]^n`. -/
theorem crAbsContGeneral_nonneg {n : ℕ} {s : (Fin n → ℕ) → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContinuousOn f (centeredCubeSet n))
    (hs : ∀ α : Fin n → ℕ,
      s α = ∫ x in centeredCubeSet n, (∏ j : Fin n, x j ^ α j) * f x)
    (hpos : ∀ k l : Fin n → ℕ, 0 ≤ mvRieszFunctional s
      (∏ j : Fin n, (MvPolynomial.C (1 / 2 : ℝ) + MvPolynomial.X j) ^ k j *
        (MvPolynomial.C (1 / 2 : ℝ) - MvPolynomial.X j) ^ l j)) :
    ∀ x ∈ centeredCubeSet n, 0 ≤ f x := by
  have hae := ae_nonneg_of_mvRieszFunctional_bernstein_nonneg
    ((continuous_unit_of_centered hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (shiftUpSeq_eq_integral_unitCube hf hs)
    (fun k l ↦ by rw [mvRieszFunctional_shiftUpSeq, shiftUpPoly_bernstein]; exact hpos k l)
  have hae' : ∀ᵐ x : Fin n → ℝ ∂(volume.restrict (centeredCubeSet n)), 0 ≤ f x := by
    rw [← unitCube_centered_map_volume n]
    exact (measurableEmbedding_unitCube_centered n).ae_map_iff.mpr hae
  intro x hx
  have heq : Set.EqOn (fun t ↦ max (f t) 0) f (centeredCubeSet n) :=
    Measure.eqOn_of_ae_eq (hae'.mono fun _ ht ↦ max_eq_left ht)
      (hf.sup continuousOn_const) hf (centeredCubeSet_subset_closure_interior n)
  rw [← heq hx]; exact le_max_right _ _

end ShiftAndUniqueness

end Papers.arxiv_2411_03145
