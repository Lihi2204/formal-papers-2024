module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Iterated Path Integrals, Oriented Areas, and Lead Matrices

Iterated path integrals, oriented areas, linear curve closure, continuous and discrete lead
matrices, skew-symmetric eigenbases, and rank-2 single-harmonic Chain of Offsets lead-matrix
eigenstructure from Chapter 1 of Vivek Kaushik, *Cyclicity Analysis of the Ornstein-Uhlenbeck
Process* (`arXiv:2409.12102v1`).

## Main declarations

* `iteratedPathIntegral`, `orientedArea`, `linearClosure`, `orientedArea_linearClosure`,
  `orientedArea_linearClosure_counterexample`, `gaussian_orientedArea_eq`,
  `gaussian_orientedArea_pos`.
* `signalLeadMatrix`, `discreteLeadMatrix`, `exists_orthonormalBasis_eigenvectors_of_skewSymm`,
  `rank_vecMulVec_sub_vecMulVec_eq_two`, `rankTwoLeadingEigenvector`, `oneHarmonicLeadMatrix`,
  `signalLeadMatrix_oneHarmonic`, `proj_mul_mul_proj_mulVec_eigenvector`.
-/

public section

namespace Papers.arxiv_2409_12102

open MeasureTheory Matrix
open scoped Matrix

/-! ### 1. Iterated Path Integrals, Oriented Area, and Linear Closure -/

private noncomputable def simplexPathIntegral {N : ℕ} (a b : ℝ) :
    List (Fin N) → (ℝ → Fin N → ℝ) → ℝ
  | [], _ => 1
  | j :: rest, x => ∫ t in a..b, simplexPathIntegral a t rest x * deriv (fun s ↦ x s j) t

/-- Normalized `K`-th order iterated path integral `IP_{i₁, …, i_K}(x)` over `[a, b]` with
factor `(K!)⁻¹`, defined recursively over the ordered simplex `a ≤ t₁ ≤ … ≤ t_K ≤ b`. -/
noncomputable def iteratedPathIntegral {N : ℕ} (a b : ℝ) (idx : List (Fin N))
    (x : ℝ → Fin N → ℝ) : ℝ :=
  (idx.length.factorial : ℝ)⁻¹ * simplexPathIntegral a b idx.reverse x

@[simp, grind =]
theorem iteratedPathIntegral_nil {N : ℕ} (a b : ℝ) (x : ℝ → Fin N → ℝ) :
    iteratedPathIntegral a b [] x = 1 := by simp [iteratedPathIntegral, simplexPathIntegral]

/-- First-order iterated path integral `[n]` evaluates to `x b n - x a n` for `C¹` `x · n`. -/
theorem iteratedPathIntegral_singleton {N : ℕ} (a b : ℝ) (n : Fin N) (x : ℝ → Fin N → ℝ)
    (hx : ContDiff ℝ 1 (fun s ↦ x s n)) : iteratedPathIntegral a b [n] x = x b n - x a n := by
  simp only [iteratedPathIntegral, List.length_singleton, Nat.factorial_one, Nat.cast_one,
    inv_one, one_mul, List.reverse_singleton, simplexPathIntegral]
  exact intervalIntegral.integral_deriv_eq_sub
    (fun _ _ ↦ (hx.differentiable one_ne_zero).differentiableAt)
    ((hx.continuous_deriv le_rfl).intervalIntegrable a b)

/-- Second-order iterated path integral `[m, n]` evaluates to
`(1 / 2) * ∫ t in a..b, (x t m - x a m) * deriv (fun s ↦ x s n) t` when `x · m` is `C¹`. -/
theorem iteratedPathIntegral_pair {N : ℕ} (a b : ℝ) (m n : Fin N) (x : ℝ → Fin N → ℝ)
    (hxm : ContDiff ℝ 1 (fun s ↦ x s m)) :
    iteratedPathIntegral a b [m, n] x =
      (1 / 2) * ∫ t in a..b, (x t m - x a m) * deriv (fun s ↦ x s n) t := by
  have hinner : ∀ t : ℝ, (∫ s in a..t, deriv (fun u ↦ x u m) s) = x t m - x a m := fun t ↦
    intervalIntegral.integral_deriv_eq_sub
      (fun _ _ ↦ (hxm.differentiable one_ne_zero).differentiableAt)
      ((hxm.continuous_deriv le_rfl).intervalIntegrable a t)
  simp only [iteratedPathIntegral, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.factorial_two, Nat.cast_ofNat, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, simplexPathIntegral, one_mul, hinner]; ring

private lemma simplexPathIntegral_add_const {N : ℕ} (a b : ℝ) (revIdx : List (Fin N))
    (x : ℝ → Fin N → ℝ) (c : Fin N → ℝ) :
    simplexPathIntegral a b revIdx (fun t i ↦ x t i + c i) = simplexPathIntegral a b revIdx x := by
  induction revIdx generalizing b with
  | nil => rfl
  | cons j rest ih => simp only [simplexPathIntegral]; congr 1 with t; rw [ih t, deriv_add_const]

/-- Parallel translation invariance of iterated path integrals. -/
theorem iteratedPathIntegral_add_const {N : ℕ} (a b : ℝ) (idx : List (Fin N))
    (x : ℝ → Fin N → ℝ) (c : Fin N → ℝ) :
    iteratedPathIntegral a b idx (fun t i ↦ x t i + c i) = iteratedPathIntegral a b idx x := by
  rw [iteratedPathIntegral, iteratedPathIntegral, simplexPathIntegral_add_const]

private lemma continuous_simplexPathIntegral {N : ℕ} (a : ℝ) (revIdx : List (Fin N))
    {x : ℝ → Fin N → ℝ} (hx : ∀ i, ContDiff ℝ 1 (fun s ↦ x s i)) :
    Continuous (fun b ↦ simplexPathIntegral a b revIdx x) := by
  induction revIdx with
  | nil => exact continuous_const
  | cons j rest ih =>
    exact intervalIntegral.continuous_primitive
      (fun u v ↦ (ih.mul ((hx j).continuous_deriv le_rfl)).intervalIntegrable u v) a

private lemma simplexPathIntegral_comp {N : ℕ} (a u : ℝ) (revIdx : List (Fin N))
    {x : ℝ → Fin N → ℝ} (hx : ∀ i, ContDiff ℝ 1 (fun s ↦ x s i))
    {r : ℝ → ℝ} (hr : ContDiff ℝ 1 r) :
    simplexPathIntegral a u revIdx (x ∘ r) = simplexPathIntegral (r a) (r u) revIdx x := by
  induction revIdx generalizing u with
  | nil => rfl
  | cons j rest ih =>
    simp only [simplexPathIntegral]
    let g : ℝ → ℝ := fun y ↦ simplexPathIntegral (r a) y rest x * deriv (fun z ↦ x z j) y
    have hpoint : ∀ t : ℝ,
        simplexPathIntegral a t rest (x ∘ r) * deriv (fun s ↦ (x ∘ r) s j) t =
          (g ∘ r) t * deriv r t := fun t ↦ by
      rw [ih t]
      have hchain := deriv_comp t ((hx j).differentiable one_ne_zero).differentiableAt
        (hr.differentiable one_ne_zero).differentiableAt
      change simplexPathIntegral (r a) (r t) rest x * deriv ((fun z ↦ x z j) ∘ r) t = _
      rw [hchain]; dsimp [g]; ring
    simp_rw [hpoint]
    exact intervalIntegral.integral_comp_mul_deriv
      (fun _ _ ↦ (hr.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      (hr.continuous_deriv le_rfl).continuousOn
      ((continuous_simplexPathIntegral (r a) rest hx).mul ((hx j).continuous_deriv le_rfl))

/-- Any nonempty iterated path integral over a degenerate interval `[a, a]` vanishes. -/
theorem iteratedPathIntegral_same_of_ne_nil {N : ℕ} (a : ℝ) {idx : List (Fin N)}
    (hidx : idx ≠ []) (x : ℝ → Fin N → ℝ) : iteratedPathIntegral a a idx x = 0 := by
  rw [iteratedPathIntegral]
  rcases hrev : idx.reverse with _ | ⟨j, rest⟩
  · exact absurd (List.reverse_eq_nil_iff.mp hrev) hidx
  · simp [simplexPathIntegral]

/-- Change-of-variables formula for iterated path integrals under any `C¹` map `r : ℝ → ℝ`. -/
theorem iteratedPathIntegral_comp_general {N : ℕ} (a b : ℝ) (idx : List (Fin N))
    {x : ℝ → Fin N → ℝ} (hx : ∀ i, ContDiff ℝ 1 (fun s ↦ x s i))
    {r : ℝ → ℝ} (hr : ContDiff ℝ 1 r) :
    iteratedPathIntegral a b idx (x ∘ r) = iteratedPathIntegral (r a) (r b) idx x := by
  rw [iteratedPathIntegral, iteratedPathIntegral, simplexPathIntegral_comp a b idx.reverse hx hr]

/-- Time-reparameterization invariance of iterated path integrals under endpoint-fixing `C¹`
maps. -/
theorem iteratedPathIntegral_comp {N : ℕ} {a b : ℝ} (idx : List (Fin N))
    {x : ℝ → Fin N → ℝ} (hx : ∀ i, ContDiff ℝ 1 (fun s ↦ x s i))
    {r : ℝ → ℝ} (hr : ContDiff ℝ 1 r) (ha : r a = a) (hb : r b = b) :
    iteratedPathIntegral a b idx (x ∘ r) = iteratedPathIntegral a b idx x := by
  rw [iteratedPathIntegral_comp_general a b idx hx hr, ha, hb]

/-- Oriented area `A_{m,n}(x) = (1 / 2) * ∫ t in a..b, (x t m * (x · n)' t - x t n * (x · m)' t)`
swept by components `m` and `n` of `x` over `[a, b]`. -/
noncomputable def orientedArea {N : ℕ} (a b : ℝ) (x : ℝ → Fin N → ℝ) (m n : Fin N) : ℝ :=
  (1 / 2) * ∫ t in a..b, (x t m * deriv (fun s ↦ x s n) t - x t n * deriv (fun s ↦ x s m) t)

/-- Unfolding formula for `orientedArea`. -/
theorem orientedArea_def {N : ℕ} (a b : ℝ) (x : ℝ → Fin N → ℝ) (m n : Fin N) :
    orientedArea a b x m n =
      (1 / 2) * ∫ t in a..b,
        (x t m * deriv (fun s ↦ x s n) t - x t n * deriv (fun s ↦ x s m) t) := by rfl

@[simp, grind =]
theorem orientedArea_self {N : ℕ} (a b : ℝ) (x : ℝ → Fin N → ℝ) (m : Fin N) :
    orientedArea a b x m m = 0 := by simp [orientedArea]

/-- Skew-symmetry `A_{m,n}(x) = -A_{n,m}(x)` of the oriented area. -/
theorem orientedArea_swap {N : ℕ} (a b : ℝ) (x : ℝ → Fin N → ℝ) (m n : Fin N) :
    orientedArea a b x m n = -orientedArea a b x n m := by
  rw [orientedArea, orientedArea, ← mul_neg, ← intervalIntegral.integral_neg]
  congr 2; ext t; ring

/-- For a closed `C¹` curve (`x a = x b`), the antisymmetrized second-order iterated path integral
`IP_{m,n}(x) - IP_{n,m}(x)` equals `orientedArea a b x m n`. -/
theorem iteratedPathIntegral_pair_sub_eq_orientedArea {N : ℕ} (a b : ℝ) (m n : Fin N)
    {x : ℝ → Fin N → ℝ} (hx : ∀ i, ContDiff ℝ 1 (fun s ↦ x s i)) (hclosed : x a = x b) :
    iteratedPathIntegral a b [m, n] x - iteratedPathIntegral a b [n, m] x =
      orientedArea a b x m n := by
  rw [iteratedPathIntegral_pair a b m n x (hx m), iteratedPathIntegral_pair a b n m x (hx n),
    orientedArea]
  have hint : ∀ i j : Fin N,
      IntervalIntegrable (fun t ↦ x t i * deriv (fun s ↦ x s j) t) volume a b := fun i j ↦
    ((hx i).continuous.mul ((hx j).continuous_deriv le_rfl)).intervalIntegrable a b
  have h_eval : ∀ i j : Fin N,
      (∫ t in a..b, (x t i - x a i) * deriv (fun s ↦ x s j) t) =
        ∫ t in a..b, x t i * deriv (fun s ↦ x s j) t := fun i j ↦ by
    have hi2 : IntervalIntegrable (fun t ↦ x a i * deriv (fun s ↦ x s j) t) volume a b :=
      (continuous_const.mul ((hx j).continuous_deriv le_rfl)).intervalIntegrable a b
    rw [show (fun t ↦ (x t i - x a i) * deriv (fun s ↦ x s j) t) =
        fun t ↦ x t i * deriv (fun s ↦ x s j) t - x a i * deriv (fun s ↦ x s j) t by ext t; ring,
      intervalIntegral.integral_sub (hint i j) hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_deriv_eq_sub
        (fun _ _ ↦ ((hx j).differentiable one_ne_zero).differentiableAt)
        (((hx j).continuous_deriv le_rfl).intervalIntegrable a b),
      congrFun hclosed.symm j, sub_self, mul_zero, sub_zero]
  rw [h_eval m n, h_eval n m, ← mul_sub, ← intervalIntegral.integral_sub (hint m n) (hint n m)]

/-- Piecewise linear closure of `x` over `[a, b]`: traverses `x` at double speed on
`[a, (a + b) / 2]` and returns linearly from `x b` to `x a` on `[(a + b) / 2, b]`. -/
noncomputable def linearClosure {N : ℕ} (a b : ℝ) (x : ℝ → Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  if t ≤ (a + b) / 2 then x (2 * t - a)
  else x b + ((2 * t - (a + b)) / (b - a)) • (x a - x b)

/-- Unfolding formula for `linearClosure`. -/
theorem linearClosure_def {N : ℕ} (a b : ℝ) (x : ℝ → Fin N → ℝ) (t : ℝ) :
    linearClosure a b x t =
      if t ≤ (a + b) / 2 then x (2 * t - a)
      else x b + ((2 * t - (a + b)) / (b - a)) • (x a - x b) := by rfl

/-- At the left endpoint `a ≤ b`, `linearClosure a b x a = x a`. -/
theorem linearClosure_left {N : ℕ} {a b : ℝ} (hab : a ≤ b) (x : ℝ → Fin N → ℝ) :
    linearClosure a b x a = x a := by
  have hle : a ≤ (a + b) / 2 := by linarith
  simp only [linearClosure, hle, ↓reduceIte]; congr 1; ring

@[simp, grind =]
theorem linearClosure_midpoint {N : ℕ} (a b : ℝ) (x : ℝ → Fin N → ℝ) :
    linearClosure a b x ((a + b) / 2) = x b := by
  simp only [linearClosure, le_refl, ↓reduceIte]; congr 1; ring

/-- At the right endpoint `a < b`, `linearClosure a b x b = x a`. -/
theorem linearClosure_right {N : ℕ} {a b : ℝ} (hab : a < b) (x : ℝ → Fin N → ℝ) :
    linearClosure a b x b = x a := by
  have hnot : ¬ b ≤ (a + b) / 2 := by linarith
  have hdiv : (2 * b - (a + b)) / (b - a) = 1 := by
    rw [show 2 * b - (a + b) = b - a by ring, div_self (sub_ne_zero.mpr hab.ne')]
  simp only [linearClosure, hnot, ↓reduceIte, hdiv, one_smul, add_sub_cancel]

/-- For `a < b`, `linearClosure a b x` parameterizes a closed curve (`x̃ a = x̃ b`). -/
theorem linearClosure_closed {N : ℕ} {a b : ℝ} (hab : a < b) (x : ℝ → Fin N → ℝ) :
    linearClosure a b x a = linearClosure a b x b := by
  rw [linearClosure_left hab.le, linearClosure_right hab]

/-- The oriented area of `linearClosure a b x` over `[a, b]` equals `orientedArea a b x m n` plus
the closing-segment boundary term `(1 / 2) * (x b m * x a n - x b n * x a m)`. -/
theorem orientedArea_linearClosure {N : ℕ} {a b : ℝ} (hab : a < b) (m n : Fin N)
    {x : ℝ → Fin N → ℝ} (hx : ∀ i, ContDiff ℝ 1 (fun s ↦ x s i)) :
    orientedArea a b (linearClosure a b x) m n =
      orientedArea a b x m n + (1 / 2) * (x b m * x a n - x b n * x a m) := by
  set c : ℝ := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have haff : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * s - a) 2 t := fun t ↦ by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul 2).sub_const a
  let F : ℝ → ℝ := fun t ↦ linearClosure a b x t m * deriv (fun s ↦ linearClosure a b x s n) t -
      linearClosure a b x t n * deriv (fun s ↦ linearClosure a b x s m) t
  let g : ℝ → ℝ := fun u ↦ x u m * deriv (fun s ↦ x s n) u - x u n * deriv (fun s ↦ x s m) u
  let K : ℝ := (2 / (b - a)) * (x b m * x a n - x b n * x a m)
  have hd_lt : ∀ (i : Fin N) (t : ℝ), t < c →
      deriv (fun s ↦ linearClosure a b x s i) t = deriv (fun u ↦ x u i) (2 * t - a) * 2 :=
    fun i t ht ↦ ((((hx i).differentiable one_ne_zero).differentiableAt (x := 2 * t - a)
      |>.hasDerivAt.comp t (haff t)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by
        simp [linearClosure, c, le_of_lt hs])).deriv
  have hd_gt : ∀ (i : Fin N) (t : ℝ), c < t →
      deriv (fun s ↦ linearClosure a b x s i) t = (2 / (b - a)) * (x a i - x b i) := fun i t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (2 * s - (a + b)) / (b - a)) (2 / (b - a)) t := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id t).const_mul 2).sub_const (a + b)).div_const (b - a)
    exact (((h1.mul_const (x a i - x b i)).const_add (x b i)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
        simp [linearClosure, c, not_le.mpr hs])).deriv
  have hae₁ : ∀ᵐ t ∂volume, t ∈ Set.uIoc a c → F t = g (2 * t - a) * 2 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with t htc hmem
    have hlt : t < c := lt_of_le_of_ne ((Set.uIoc_of_le hac.le ▸ hmem).2) htc
    have hle : t ≤ (a + b) / 2 := hlt.le
    dsimp only [F, g]; rw [hd_lt n t hlt, hd_lt m t hlt]; simp only [linearClosure, hle, ↓reduceIte]
    ring
  have hae₂ : ∀ t ∈ Set.uIoc c b, F t = K := fun t hmem ↦ by
    have hgt : c < t := (Set.uIoc_of_le hcb.le ▸ hmem).1
    have hnot : ¬ t ≤ (a + b) / 2 := not_le.mpr hgt
    dsimp only [F, K]; rw [hd_gt n t hgt, hd_gt m t hgt]
    simp only [linearClosure, hnot, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]; ring
  have hg_cont : Continuous g := ((hx m).continuous.mul ((hx n).continuous_deriv le_rfl)).sub
    ((hx n).continuous.mul ((hx m).continuous_deriv le_rfl))
  have hF_int₁ : IntervalIntegrable F volume a c :=
    (((hg_cont.comp (show Continuous fun t : ℝ ↦ 2 * t - a by fun_prop)).mul
      continuous_const).intervalIntegrable a c).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (by filter_upwards [hae₁] with t ht hmem using (ht hmem).symm))
  have hF_int₂ : IntervalIntegrable F volume c b := intervalIntegrable_const.congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall
      fun t h ↦ (hae₂ t h).symm))
  have hint₁ : (∫ t in a..c, F t) = ∫ u in a..b, g u := by
    rw [intervalIntegral.integral_congr_ae hae₁]
    simpa only [Function.comp_apply, show 2 * a - a = a by ring,
      show 2 * c - a = b by dsimp [c]; ring] using
      intervalIntegral.integral_comp_mul_deriv (f := fun s : ℝ ↦ 2 * s - a) (a := a) (b := c)
        (fun t _ ↦ haff t) continuous_const.continuousOn hg_cont
  have hint₂ : (∫ t in c..b, F t) = x b m * x a n - x b n * x a m := by
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hae₂),
      intervalIntegral.integral_const, smul_eq_mul]; dsimp [K, c]; field_simp; ring
  change (1 / 2) * ∫ t in a..b, F t = (1 / 2) * (∫ u in a..b, g u) + _
  rw [← intervalIntegral.integral_add_adjacent_intervals hF_int₁ hF_int₂, hint₁, hint₂]; ring

/-- Counterexample showing linear closure does not preserve the unclosed oriented-area integral:
for `x t = ![1 - t, t]` on `[0, 1]`, `orientedArea 0 1 x 0 1 = 1 / 2`, whereas
`orientedArea 0 1 (linearClosure 0 1 x) 0 1 = 0`. -/
theorem orientedArea_linearClosure_counterexample :
    let x : ℝ → Fin 2 → ℝ := fun t ↦ ![1 - t, t]
    orientedArea 0 1 x 0 1 = 1 / 2 ∧
      orientedArea 0 1 (linearClosure 0 1 x) 0 1 = 0 ∧
      orientedArea 0 1 (linearClosure 0 1 x) 0 1 ≠ orientedArea 0 1 x 0 1 := by
  intro x
  have hx : ∀ i : Fin 2, ContDiff ℝ 1 (fun s ↦ x s i) := fun i ↦ by
    fin_cases i <;> (dsimp [x]; fun_prop)
  have hopen : orientedArea 0 1 x 0 1 = 1 / 2 := by
    rw [orientedArea, show (fun t : ℝ ↦
        x t 0 * deriv (fun s ↦ x s 1) t - x t 1 * deriv (fun s ↦ x s 0) t) = fun _ ↦ (1 : ℝ) by
      ext t; simp [x], intervalIntegral.integral_const]; norm_num
  have hclosed : orientedArea 0 1 (linearClosure 0 1 x) 0 1 = 0 := by
    rw [orientedArea_linearClosure zero_lt_one 0 1 hx, hopen]; dsimp [x]; norm_num
  exact ⟨hopen, hclosed, by rw [hopen, hclosed]; norm_num⟩

/-- Exact full-line oriented area of the Gaussian leader-follower pair `f(t) = exp(-π t ^ 2)` and
`g(t) = exp(-π (t - 1) ^ 2)`. -/
theorem gaussian_orientedArea_eq :
    (1 / 2 : ℝ) * ∫ t : ℝ,
      (Real.exp (-Real.pi * t ^ 2) * deriv (fun s ↦ Real.exp (-Real.pi * (s - 1) ^ 2)) t -
        deriv (fun s ↦ Real.exp (-Real.pi * s ^ 2)) t * Real.exp (-Real.pi * (t - 1) ^ 2)) =
      Real.pi * Real.exp (-Real.pi / 2) / Real.sqrt 2 := by
  have hd : ∀ (c t : ℝ), deriv (fun s ↦ Real.exp (-Real.pi * (s - c) ^ 2)) t =
      Real.exp (-Real.pi * (t - c) ^ 2) * (-2 * Real.pi * (t - c)) := fun c t ↦ by
    have hp := (((hasDerivAt_id' t).sub_const c).pow 2).const_mul (-Real.pi)
    rw [show -Real.pi * (↑(2 : ℕ) * (t - c) ^ (2 - 1) * 1) = -2 * Real.pi * (t - c) by
      push_cast; ring] at hp; exact hp.exp.deriv
  have hpoint : (fun t : ℝ ↦
      Real.exp (-Real.pi * t ^ 2) * deriv (fun s ↦ Real.exp (-Real.pi * (s - 1) ^ 2)) t -
        deriv (fun s ↦ Real.exp (-Real.pi * s ^ 2)) t * Real.exp (-Real.pi * (t - 1) ^ 2)) =
      fun t : ℝ ↦ (2 * Real.pi * Real.exp (-Real.pi / 2)) *
        Real.exp (-(2 * Real.pi) * (t - 1 / 2) ^ 2) := by
    ext t
    have hd0 : deriv (fun s ↦ Real.exp (-Real.pi * s ^ 2)) t =
        Real.exp (-Real.pi * t ^ 2) * (-2 * Real.pi * t) := by simpa using hd 0 t
    rw [hd 1 t, hd0]
    have hexp : Real.exp (-Real.pi * t ^ 2) * Real.exp (-Real.pi * (t - 1) ^ 2) =
        Real.exp (-Real.pi / 2) * Real.exp (-(2 * Real.pi) * (t - 1 / 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linear_combination 2 * Real.pi * hexp
  rw [hpoint, integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(2 * Real.pi) * u ^ 2)) (1 / 2),
    integral_gaussian (2 * Real.pi),
    show Real.pi / (2 * Real.pi) = 1 / 2 by have := Real.pi_ne_zero; field_simp,
    Real.sqrt_div zero_le_one, Real.sqrt_one]; ring

/-- Positivity of the full-line oriented area of the Gaussian leader-follower pair. -/
theorem gaussian_orientedArea_pos :
    0 < (1 / 2 : ℝ) * ∫ t : ℝ,
      (Real.exp (-Real.pi * t ^ 2) * deriv (fun s ↦ Real.exp (-Real.pi * (s - 1) ^ 2)) t -
        deriv (fun s ↦ Real.exp (-Real.pi * s ^ 2)) t * Real.exp (-Real.pi * (t - 1) ^ 2)) := by
  rw [gaussian_orientedArea_eq]; positivity

/-! ### 2. Continuous and Discrete Lead Matrices -/

/-- Continuous lead(-lag) matrix of `x : ℝ → Fin N → ℝ` over `[a, b]` with `(m, n)` entry
`orientedArea a b x m n`. -/
noncomputable def signalLeadMatrix {N : ℕ} (a b : ℝ) (x : ℝ → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n ↦ orientedArea a b x m n

@[simp, grind =]
theorem signalLeadMatrix_apply {N : ℕ} (a b : ℝ) (x : ℝ → Fin N → ℝ) (m n : Fin N) :
    signalLeadMatrix a b x m n = orientedArea a b x m n := by rfl

/-- Every diagonal entry of `signalLeadMatrix a b x` is zero. -/
theorem signalLeadMatrix_diag {N : ℕ} (a b : ℝ) (x : ℝ → Fin N → ℝ) (n : Fin N) :
    signalLeadMatrix a b x n n = 0 := by simp

@[simp, grind =]
theorem transpose_signalLeadMatrix {N : ℕ} (a b : ℝ) (x : ℝ → Fin N → ℝ) :
    (signalLeadMatrix a b x)ᵀ = -signalLeadMatrix a b x := by
  ext m n; exact orientedArea_swap a b x n m

/-- Discrete shoelace lead matrix `(1 / 2) • ∑ k : Fin (K - 1), (x_k x_{k+1}ᵀ - x_{k+1} x_kᵀ)` of a
finite `K`-point time series `pts : Fin K → Fin N → ℝ`. -/
noncomputable def discreteLeadMatrix {K N : ℕ} (pts : Fin K → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 / 2 : ℝ) • ∑ k : Fin (K - 1),
    (vecMulVec (pts ⟨k.1, by omega⟩) (pts ⟨k.1 + 1, by omega⟩) -
      vecMulVec (pts ⟨k.1 + 1, by omega⟩) (pts ⟨k.1, by omega⟩))

/-- Explicit sum formula for `discreteLeadMatrix`. -/
theorem discreteLeadMatrix_def {K N : ℕ} (pts : Fin K → Fin N → ℝ) :
    discreteLeadMatrix pts =
      (1 / 2 : ℝ) • ∑ k : Fin (K - 1),
        (vecMulVec (pts ⟨k.1, by omega⟩) (pts ⟨k.1 + 1, by omega⟩) -
          vecMulVec (pts ⟨k.1 + 1, by omega⟩) (pts ⟨k.1, by omega⟩)) := by rfl

@[simp, grind =]
theorem discreteLeadMatrix_zero {N : ℕ} (pts : Fin 0 → Fin N → ℝ) :
    discreteLeadMatrix pts = 0 := by simp [discreteLeadMatrix]

@[simp, grind =]
theorem discreteLeadMatrix_one {N : ℕ} (pts : Fin 1 → Fin N → ℝ) :
    discreteLeadMatrix pts = 0 := by simp [discreteLeadMatrix]

/-- Stepwise recurrence for `discreteLeadMatrix` upon appending one observation. -/
theorem discreteLeadMatrix_succ_succ {K N : ℕ} (pts : Fin (K + 2) → Fin N → ℝ) :
    discreteLeadMatrix pts =
      discreteLeadMatrix (fun k : Fin (K + 1) ↦ pts k.castSucc) +
        (1 / 2 : ℝ) •
          (vecMulVec (pts ⟨K, by omega⟩) (pts ⟨K + 1, by omega⟩) -
            vecMulVec (pts ⟨K + 1, by omega⟩) (pts ⟨K, by omega⟩)) := by
  let term : Fin (K + 1) → Matrix (Fin N) (Fin N) ℝ := fun k ↦
    vecMulVec (pts ⟨k.1, by omega⟩) (pts ⟨k.1 + 1, by omega⟩) -
      vecMulVec (pts ⟨k.1 + 1, by omega⟩) (pts ⟨k.1, by omega⟩)
  change (1 / 2 : ℝ) • ∑ k : Fin (K + 1), term k =
    (1 / 2 : ℝ) • ∑ k : Fin K, term k.castSucc + (1 / 2 : ℝ) • term (Fin.last K)
  rw [Fin.sum_univ_castSucc, smul_add]

@[simp, grind =]
theorem transpose_discreteLeadMatrix {K N : ℕ} (pts : Fin K → Fin N → ℝ) :
    (discreteLeadMatrix pts)ᵀ = -discreteLeadMatrix pts := by
  simp only [discreteLeadMatrix, transpose_smul, transpose_sum, transpose_sub,
    transpose_vecMulVec, ← smul_neg, ← Finset.sum_neg_distrib, neg_sub]

@[simp, grind =]
theorem discreteLeadMatrix_diag {K N : ℕ} (pts : Fin K → Fin N → ℝ) (n : Fin N) :
    discreteLeadMatrix pts n n = 0 := by
  have h : discreteLeadMatrix pts n n = -discreteLeadMatrix pts n n :=
    congrFun (congrFun (transpose_discreteLeadMatrix pts) n) n
  linarith

/-- Every complex eigenvalue `μ` of a real skew-symmetric matrix `A` (`Aᵀ = -A`) has zero real
part (`μ.re = 0`), so `μ` is either `0` or purely imaginary. -/
theorem re_eq_zero_of_skewSymm_mulVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : Aᵀ = -A)
    {v : Fin N → ℂ} (hv : v ≠ 0) {μ : ℂ} (heig : A.map Complex.ofReal *ᵥ v = μ • v) :
    μ.re = 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  let S : ℂ := ∑ i : Fin N, star (v i) * (A.map Complex.ofReal *ᵥ v) i
  have hS_eig : S = μ * ∑ i : Fin N, (‖v i‖ : ℂ) ^ 2 := by
    simp only [S, heig, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, ← mul_assoc, mul_comm (starRingEnd ℂ (v i)) μ, mul_assoc,
      Complex.conj_mul']
  have hS_skew : star S = -S := by
    simp only [S, mulVec, dotProduct, map_apply, Finset.mul_sum, star_sum, star_mul',
      Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have ht : A j i = -A i j := congrFun (congrFun hA i) j; rw [ht, Complex.ofReal_neg]; ring
  rw [hS_eig, star_mul', star_sum, show (∑ x : Fin N, star ((‖v x‖ : ℂ) ^ 2)) =
    ∑ x : Fin N, (‖v x‖ : ℂ) ^ 2 from Finset.sum_congr rfl fun _ _ ↦ by simp] at hS_skew
  have hsum_ne : (∑ x : Fin N, (‖v x‖ : ℂ) ^ 2) ≠ 0 := by
    rw [show (∑ x : Fin N, (‖v x‖ : ℂ) ^ 2) = ((∑ x : Fin N, ‖v x‖ ^ 2 : ℝ) : ℂ) by
      push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (Finset.sum_pos' (fun i _ ↦ sq_nonneg ‖v i‖)
      ⟨i₀, Finset.mem_univ i₀, pow_pos (norm_pos_iff.mpr hi₀) 2⟩).ne'
  have hre := congrArg Complex.re (mul_right_cancel₀ hsum_ne (by linear_combination hS_skew) :
    star μ = -μ)
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre; linarith

/-- Complex-conjugate pairing of eigenvectors for any real matrix. -/
theorem conj_mulVec_of_real_matrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {v : Fin N → ℂ} {μ : ℂ} (heig : A.map Complex.ofReal *ᵥ v = μ • v) :
    A.map Complex.ofReal *ᵥ star v = star μ • star v := by
  have hst := congrArg star heig; rw [Pi.star_def, star_smul] at hst; ext i
  simpa only [mulVec, dotProduct, map_apply, Pi.star_apply, star_sum, star_mul',
    Complex.star_def, Complex.conj_ofReal, Pi.smul_apply, smul_eq_mul] using congrFun hst i

/-- Every real skew-symmetric matrix `A` (`Aᵀ = -A`) admits an orthonormal basis of
`EuclideanSpace ℂ (Fin N)` consisting of eigenvectors of `A.map Complex.ofReal` with purely
imaginary (or zero) eigenvalues `I * ω i`. -/
theorem exists_orthonormalBasis_eigenvectors_of_skewSymm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : Aᵀ = -A) :
    ∃ (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (ω : Fin N → ℝ),
      ∀ i : Fin N, A.map Complex.ofReal *ᵥ ⇑(b i) = (Complex.I * (ω i : ℂ)) • ⇑(b i) := by
  let H : Matrix (Fin N) (Fin N) ℂ := -Complex.I • A.map Complex.ofReal
  have hH : H.IsHermitian := by
    ext i j; have ht : A j i = -A i j := congrFun (congrFun hA i) j
    change star (-Complex.I * (A j i : ℂ)) = -Complex.I * (A i j : ℂ); rw [ht]; simp
  refine ⟨hH.eigenvectorBasis, hH.eigenvalues, fun i ↦ ?_⟩
  have hAH : A.map Complex.ofReal = Complex.I • H := by
    ext r s; change (A r s : ℂ) = Complex.I * (-Complex.I * (A r s : ℂ)); rw [← mul_assoc]; simp
  rw [hAH, smul_mulVec, hH.mulVec_eigenvectorBasis i]; ext j; simp [Complex.real_smul, mul_assoc]

/-- Existence of an orthonormal eigenbasis in `EuclideanSpace ℂ (Fin N)` for `signalLeadMatrix`. -/
theorem exists_orthonormalBasis_signalLeadMatrix {N : ℕ} (a b : ℝ) (x : ℝ → Fin N → ℝ) :
    ∃ (eb : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (ω : Fin N → ℝ),
      ∀ i : Fin N, (signalLeadMatrix a b x).map Complex.ofReal *ᵥ ⇑(eb i) =
          (Complex.I * (ω i : ℂ)) • ⇑(eb i) :=
  exists_orthonormalBasis_eigenvectors_of_skewSymm (transpose_signalLeadMatrix a b x)

/-- Existence of an orthonormal eigenbasis in `EuclideanSpace ℂ (Fin N)` for
`discreteLeadMatrix`. -/
theorem exists_orthonormalBasis_discreteLeadMatrix {K N : ℕ} (pts : Fin K → Fin N → ℝ) :
    ∃ (eb : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (ω : Fin N → ℝ),
      ∀ i : Fin N, (discreteLeadMatrix pts).map Complex.ofReal *ᵥ ⇑(eb i) =
          (Complex.I * (ω i : ℂ)) • ⇑(eb i) :=
  exists_orthonormalBasis_eigenvectors_of_skewSymm (transpose_discreteLeadMatrix pts)

/-! ### 3. Rank-2 Skew-Symmetric Outer Products and One-Harmonic COOM -/

/-- Any nonzero skew-symmetric outer-product difference `vecMulVec b a - vecMulVec a b` over a
field has rank `2` and linearly independent generators `a`, `b`. -/
theorem rank_vecMulVec_sub_vecMulVec_eq_two {N : ℕ} {𝔽 : Type*} [Field 𝔽]
    {a b : Fin N → 𝔽} (hne : vecMulVec b a - vecMulVec a b ≠ 0) :
    LinearIndependent 𝔽 ![a, b] ∧ (vecMulVec b a - vecMulVec a b).rank = 2 := by
  let M : Matrix (Fin N) (Fin N) 𝔽 := vecMulVec b a - vecMulVec a b
  obtain ⟨m, n, hmn⟩ : ∃ m n : Fin N, M m n ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Matrix.ext hall)
  set Δ : 𝔽 := b m * a n - a m * b n
  have hΔ : Δ ≠ 0 := by simpa [M, Δ, vecMulVec_apply] using hmn
  have hli : LinearIndependent 𝔽 ![a, b] := by
    rw [LinearIndependent.pair_iff]; intro s t hst
    have hm := congrFun hst m; have hn := congrFun hst n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm hn
    exact ⟨(mul_eq_zero.mp (by linear_combination b m * hn - b n * hm :
        s * Δ = 0)).resolve_right hΔ,
      (mul_eq_zero.mp (by linear_combination a n * hm - a m * hn : t * Δ = 0)).resolve_right hΔ⟩
  refine ⟨hli, ?_⟩
  have hmulVec : ∀ v : Fin N → 𝔽, M *ᵥ v = (a ⬝ᵥ v) • b - (b ⬝ᵥ v) • a := fun v ↦ by
    simp [M, sub_mulVec, vecMulVec_mulVec]
  have hrange : LinearMap.range M.mulVecLin = Submodule.span 𝔽 {a, b} := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩; rw [mulVecLin_apply, hmulVec]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    · rw [Submodule.span_le, Set.pair_subset_iff]; classical
      let e_m : Fin N → 𝔽 := Pi.single m 1; let e_n : Fin N → 𝔽 := Pi.single n 1
      have hMe_m : M *ᵥ e_m = a m • b - b m • a := by rw [hmulVec]; simp [e_m]
      have hMe_n : M *ᵥ e_n = a n • b - b n • a := by rw [hmulVec]; simp [e_n]
      have hpre : ∀ (u : Fin N → 𝔽), (∀ i, u m * (a n * b i - b n * a i) -
          u n * (a m * b i - b m * a i) = Δ * u i) → u ∈ LinearMap.range M.mulVecLin := by
        intro u hu; refine ⟨Δ⁻¹ • (u m • e_n - u n • e_m), ?_⟩
        rw [mulVecLin_apply, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_smul, hMe_n, hMe_m,
          show u m • (a n • b - b n • a) - u n • (a m • b - b m • a) = Δ • u by
            ext i; simpa [Pi.sub_apply, Pi.smul_apply] using hu i,
          smul_smul, inv_mul_cancel₀ hΔ, one_smul]
      exact ⟨hpre a fun i ↦ by dsimp [Δ]; ring, hpre b fun i ↦ by dsimp [Δ]; ring⟩
  rw [Matrix.rank, hrange, show Submodule.span 𝔽 {a, b} = Submodule.span 𝔽 (Set.range ![a, b]) by
      congr 1; ext x; simp [or_comm], finrank_span_eq_card hli, Fintype.card_fin]

/-- Explicit complex leading eigenvector `-exp(-θ I) • (‖a‖₂⁻¹ • a) + ‖b‖₂⁻¹ • b` of a rank-2
skew-symmetric outer-product difference built from real vectors `a`, `b` at angle `θ`. -/
noncomputable def rankTwoLeadingEigenvector {N : ℕ} (a b : Fin N → ℝ) (θ : ℝ) : Fin N → ℂ :=
  -Complex.exp (-(θ : ℂ) * Complex.I) • (Complex.ofReal ∘ (‖WithLp.toLp 2 a‖⁻¹ • a)) +
    Complex.ofReal ∘ (‖WithLp.toLp 2 b‖⁻¹ • b)

/-- Unfolding formula for `rankTwoLeadingEigenvector`. -/
theorem rankTwoLeadingEigenvector_def {N : ℕ} (a b : Fin N → ℝ) (θ : ℝ) :
    rankTwoLeadingEigenvector a b θ =
      -Complex.exp (-(θ : ℂ) * Complex.I) • (Complex.ofReal ∘ (‖WithLp.toLp 2 a‖⁻¹ • a)) +
        Complex.ofReal ∘ (‖WithLp.toLp 2 b‖⁻¹ • b) := by rfl

@[simp, grind =]
theorem rankTwoLeadingEigenvector_apply {N : ℕ} (a b : Fin N → ℝ) (θ : ℝ) (n : Fin N) :
    rankTwoLeadingEigenvector a b θ n =
      -Complex.exp (-(θ : ℂ) * Complex.I) * ((‖WithLp.toLp 2 a‖⁻¹ * a n : ℝ) : ℂ) +
        ((‖WithLp.toLp 2 b‖⁻¹ * b n : ℝ) : ℂ) := by simp [rankTwoLeadingEigenvector]

private lemma exp_neg_mul_I (θ : ℝ) :
    Complex.exp (-(θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Real part of the `n`-th component of `rankTwoLeadingEigenvector a b θ`. -/
theorem rankTwoLeadingEigenvector_re {N : ℕ} (a b : Fin N → ℝ) (θ : ℝ) (n : Fin N) :
    (rankTwoLeadingEigenvector a b θ n).re =
      -(a n * Real.cos θ / ‖WithLp.toLp 2 a‖) + b n / ‖WithLp.toLp 2 b‖ := by
  rw [rankTwoLeadingEigenvector_apply, exp_neg_mul_I]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring

/-- Imaginary part of the `n`-th component of `rankTwoLeadingEigenvector a b θ`. -/
theorem rankTwoLeadingEigenvector_im {N : ℕ} (a b : Fin N → ℝ) (θ : ℝ) (n : Fin N) :
    (rankTwoLeadingEigenvector a b θ n).im = a n * Real.sin θ / ‖WithLp.toLp 2 a‖ := by
  rw [rankTwoLeadingEigenvector_apply, exp_neg_mul_I]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring

/-- Whenever `a` and `b` are linearly independent, `rankTwoLeadingEigenvector a b θ` is nonzero. -/
theorem rankTwoLeadingEigenvector_ne_zero {N : ℕ} {a b : Fin N → ℝ}
    (hli : LinearIndependent ℝ ![a, b]) (θ : ℝ) : rankTwoLeadingEigenvector a b θ ≠ 0 := by
  intro h0
  have hnb : ‖WithLp.toLp 2 b‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ (by simpa using hli.ne_zero (1 : Fin 2) : b ≠ 0) (by simpa using h)
  have hcomb : (-Real.cos θ / ‖WithLp.toLp 2 a‖) • a + (1 / ‖WithLp.toLp 2 b‖) • b = 0 := by
    ext n; have hre := congrArg Complex.re (congrFun h0 n)
    rw [rankTwoLeadingEigenvector_re, Pi.zero_apply, Complex.zero_re] at hre
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linarith [show
      (-Real.cos θ / ‖WithLp.toLp 2 a‖) * a n + (1 / ‖WithLp.toLp 2 b‖) * b n =
        -(a n * Real.cos θ / ‖WithLp.toLp 2 a‖) + b n / ‖WithLp.toLp 2 b‖ by ring]
  exact one_div_ne_zero hnb (LinearIndependent.pair_iff.mp hli _ _ hcomb).2

/-- Eigenvector equation `(b aᵀ - a bᵀ) *ᵥ v = (I * (sin θ * ‖a‖₂ * ‖b‖₂)) • v` for
`v = rankTwoLeadingEigenvector a b θ` whenever `cos θ = (a ⬝ᵥ b) / (‖a‖₂ * ‖b‖₂)`. -/
theorem vecMulVec_sub_mulVec_rankTwoLeadingEigenvector {N : ℕ} {a b : Fin N → ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) {θ : ℝ}
    (hcos : Real.cos θ = (a ⬝ᵥ b) / (‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖)) :
    (vecMulVec b a - vecMulVec a b).map Complex.ofReal *ᵥ rankTwoLeadingEigenvector a b θ =
      (Complex.I * ((Real.sin θ * ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ : ℝ) : ℂ)) •
        rankTwoLeadingEigenvector a b θ := by
  set na : ℝ := ‖WithLp.toLp 2 a‖; set nb : ℝ := ‖WithLp.toLp 2 b‖
  have hna : na ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ ha (by simpa using h)
  have hnb : nb ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hb (by simpa using h)
  have hna_c : (na : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hna
  have hnb_c : (nb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnb
  let ac : Fin N → ℂ := Complex.ofReal ∘ a; let bc : Fin N → ℂ := Complex.ofReal ∘ b
  let e : ℂ := Complex.exp (-(θ : ℂ) * Complex.I)
  have hv_eq : rankTwoLeadingEigenvector a b θ = (-e * (na : ℂ)⁻¹) • ac + (nb : ℂ)⁻¹ • bc := by
    ext n; simp [rankTwoLeadingEigenvector_apply, ac, bc, e]; ring
  have hnorm_c : ∀ u : Fin N → ℝ, (Complex.ofReal ∘ u) ⬝ᵥ (Complex.ofReal ∘ u) =
      (‖WithLp.toLp 2 u‖ : ℂ) ^ 2 := fun u ↦ by
    rw [show (Complex.ofReal ∘ u) ⬝ᵥ (Complex.ofReal ∘ u) = ((u ⬝ᵥ u : ℝ) : ℂ) by
      simp [dotProduct], show u ⬝ᵥ u = ‖WithLp.toLp 2 u‖ ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]]; push_cast; rfl
  have hab_c : ac ⬝ᵥ bc = (Real.cos θ : ℂ) * (na : ℂ) * (nb : ℂ) := by
    rw [show ac ⬝ᵥ bc = ((a ⬝ᵥ b : ℝ) : ℂ) by simp [dotProduct, ac, bc],
      show a ⬝ᵥ b = Real.cos θ * (na * nb) by rw [hcos, div_mul_cancel₀ _ (mul_ne_zero hna hnb)]]
    push_cast; ring
  have hpyth : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hav : ac ⬝ᵥ rankTwoLeadingEigenvector a b θ = Complex.I * (Real.sin θ : ℂ) * (na : ℂ) := by
    rw [hv_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hnorm_c a, hab_c]; dsimp only [e, na]; rw [exp_neg_mul_I]; field_simp; ring
  have hbv : bc ⬝ᵥ rankTwoLeadingEigenvector a b θ =
      Complex.I * (Real.sin θ : ℂ) * e * (nb : ℂ) := by
    rw [hv_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm, hab_c, hnorm_c b]
    change (-e * (na : ℂ)⁻¹) * ((Real.cos θ : ℂ) * (na : ℂ) * (nb : ℂ)) +
      (nb : ℂ)⁻¹ * (nb : ℂ) ^ 2 = _
    rw [show (-e * (na : ℂ)⁻¹) * ((Real.cos θ : ℂ) * (na : ℂ) * (nb : ℂ)) +
        (nb : ℂ)⁻¹ * (nb : ℂ) ^ 2 = (nb : ℂ) * (1 - e * (Real.cos θ : ℂ)) by field_simp; ring,
      show 1 - e * (Real.cos θ : ℂ) = Complex.I * (Real.sin θ : ℂ) * e by
        dsimp only [e]; rw [exp_neg_mul_I]
        linear_combination -hpyth + (Real.sin θ : ℂ) ^ 2 * Complex.I_sq]; ring
  rw [show (vecMulVec b a - vecMulVec a b).map Complex.ofReal =
      vecMulVec bc ac - vecMulVec ac bc by ext i j; simp [vecMulVec_apply, ac, bc],
    sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul, hav, hbv]
  ext n; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv_eq, Pi.add_apply]
  push_cast; field_simp; ring

/-- Negated outer-product eigenvector equation
`(a bᵀ - b aᵀ) *ᵥ v = (-I * (sin θ * ‖a‖₂ * ‖b‖₂)) • v` for
`v = rankTwoLeadingEigenvector a b θ`. -/
theorem vecMulVec_sub_swap_mulVec_rankTwoLeadingEigenvector {N : ℕ} {a b : Fin N → ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) {θ : ℝ}
    (hcos : Real.cos θ = (a ⬝ᵥ b) / (‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖)) :
    (vecMulVec a b - vecMulVec b a).map Complex.ofReal *ᵥ rankTwoLeadingEigenvector a b θ =
      (-(Complex.I * ((Real.sin θ * ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ : ℝ) : ℂ))) •
        rankTwoLeadingEigenvector a b θ := by
  rw [show (vecMulVec a b - vecMulVec b a).map Complex.ofReal =
      -(vecMulVec b a - vecMulVec a b).map Complex.ofReal by ext i j; simp [vecMulVec_apply],
    neg_mulVec, vecMulVec_sub_mulVec_rankTwoLeadingEigenvector ha hb hcos, neg_smul]

/-- Angle trigonometric identities for `θ = InnerProductGeometry.angle (toLp 2 a) (toLp 2 b)`:
`cos θ = (a ⬝ᵥ b) / (‖a‖₂ * ‖b‖₂)` and `sin θ = √(1 - cos² θ)`. -/
theorem cos_sin_angle_toLp {N : ℕ} (a b : Fin N → ℝ) :
    let θ := InnerProductGeometry.angle (WithLp.toLp 2 a) (WithLp.toLp 2 b)
    Real.cos θ = (a ⬝ᵥ b) / (‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖) ∧
      Real.sin θ = Real.sqrt (1 - Real.cos θ ^ 2) := by
  intro θ
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
    (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
  exact ⟨by rw [InnerProductGeometry.cos_angle]; simp [PiLp.inner_apply, dotProduct, mul_comm],
    by rw [← Real.sqrt_sq hsin_nn]; congr 1; linarith [Real.sin_sq_add_cos_sq θ]⟩

/-- Strict positivity of `sin (angle (toLp 2 a) (toLp 2 b))` for linearly independent `a`, `b`. -/
theorem sin_angle_toLp_pos {N : ℕ} {a b : Fin N → ℝ} (hli : LinearIndependent ℝ ![a, b]) :
    0 < Real.sin (InnerProductGeometry.angle (WithLp.toLp 2 a) (WithLp.toLp 2 b)) := by
  set θ := InnerProductGeometry.angle (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  have hdep : ∀ r : ℝ, WithLp.toLp 2 b ≠ r • WithLp.toLp 2 a := fun r hr ↦ by
    have hcomb : (-r) • a + (1 : ℝ) • b = 0 := by
      ext n; have := congrFun (congrArg WithLp.ofLp hr) n
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linarith
    exact one_ne_zero (LinearIndependent.pair_iff.mp hli _ _ hcomb).2
  exact Real.sin_pos_of_pos_of_lt_pi
    (lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun h0 ↦ by
      rcases InnerProductGeometry.angle_eq_zero_iff.mp h0.symm with ⟨-, r, -, hr⟩; exact hdep r hr)
    (lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) fun hpi ↦ by
      rcases InnerProductGeometry.angle_eq_pi_iff.mp hpi with ⟨-, r, -, hr⟩; exact hdep r hr)

/-- Single-harmonic Chain of Offsets lead-matrix model with `(m, n)` entry
`2π c_m c_n k mag² sin(2π k (α_m - α_n) / P)`. -/
noncomputable def oneHarmonicLeadMatrix {N : ℕ} (P : ℝ) (k : ℕ) (mag : ℝ) (c α : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun m n ↦ 2 * Real.pi * c m * c n * (k : ℝ) * mag ^ 2 *
    Real.sin (2 * Real.pi * (k : ℝ) * (α m - α n) / P)

@[simp, grind =]
theorem oneHarmonicLeadMatrix_apply {N : ℕ} (P : ℝ) (k : ℕ) (mag : ℝ) (c α : Fin N → ℝ)
    (m n : Fin N) : oneHarmonicLeadMatrix P k mag c α m n = 2 * Real.pi * c m * c n * (k : ℝ) *
      mag ^ 2 * Real.sin (2 * Real.pi * (k : ℝ) * (α m - α n) / P) := by rfl

/-- Cosine feature vector `a_n = √(2π k) |mag| c_n cos(2π k α_n / P)`. -/
noncomputable def oneHarmonicCosVec {N : ℕ} (P : ℝ) (k : ℕ) (mag : ℝ) (c α : Fin N → ℝ) :
    Fin N → ℝ :=
  fun n ↦ Real.sqrt (2 * Real.pi * (k : ℝ)) * |mag| * c n *
    Real.cos (2 * Real.pi * (k : ℝ) * α n / P)

@[simp, grind =]
theorem oneHarmonicCosVec_apply {N : ℕ} (P : ℝ) (k : ℕ) (mag : ℝ) (c α : Fin N → ℝ) (n : Fin N) :
    oneHarmonicCosVec P k mag c α n = Real.sqrt (2 * Real.pi * (k : ℝ)) * |mag| * c n *
      Real.cos (2 * Real.pi * (k : ℝ) * α n / P) := by rfl

/-- Sine feature vector `b_n = √(2π k) |mag| c_n sin(2π k α_n / P)`. -/
noncomputable def oneHarmonicSinVec {N : ℕ} (P : ℝ) (k : ℕ) (mag : ℝ) (c α : Fin N → ℝ) :
    Fin N → ℝ :=
  fun n ↦ Real.sqrt (2 * Real.pi * (k : ℝ)) * |mag| * c n *
    Real.sin (2 * Real.pi * (k : ℝ) * α n / P)

@[simp, grind =]
theorem oneHarmonicSinVec_apply {N : ℕ} (P : ℝ) (k : ℕ) (mag : ℝ) (c α : Fin N → ℝ) (n : Fin N) :
    oneHarmonicSinVec P k mag c α n = Real.sqrt (2 * Real.pi * (k : ℝ)) * |mag| * c n *
      Real.sin (2 * Real.pi * (k : ℝ) * α n / P) := by rfl

/-- Outer-product identity `oneHarmonicLeadMatrix = vecMulVec b a - vecMulVec a b`. -/
theorem oneHarmonicLeadMatrix_eq_vecMulVec_sub {N : ℕ} (P : ℝ) (k : ℕ) (mag : ℝ)
    (c α : Fin N → ℝ) :
    oneHarmonicLeadMatrix P k mag c α =
      vecMulVec (oneHarmonicSinVec P k mag c α) (oneHarmonicCosVec P k mag c α) -
        vecMulVec (oneHarmonicCosVec P k mag c α) (oneHarmonicSinVec P k mag c α) := by
  ext m n
  simp only [oneHarmonicLeadMatrix_apply, Matrix.sub_apply, vecMulVec_apply,
    oneHarmonicSinVec_apply, oneHarmonicCosVec_apply]
  set s : ℝ := Real.sqrt (2 * Real.pi * (k : ℝ))
  set u : ℝ := 2 * Real.pi * (k : ℝ) * α m / P; set v : ℝ := 2 * Real.pi * (k : ℝ) * α n / P
  rw [show 2 * Real.pi * (k : ℝ) * (α m - α n) / P = u - v by dsimp [u, v]; ring, Real.sin_sub,
    show 2 * Real.pi * c m * c n * (k : ℝ) * mag ^ 2 = (s * s) * (|mag| * |mag|) * c m * c n by
      rw [Real.mul_self_sqrt (by positivity), ← sq, sq_abs]; ring]
  ring

/-- Whenever `oneHarmonicLeadMatrix` is nonzero, it has rank `2`. -/
theorem rank_oneHarmonicLeadMatrix_eq_two {N : ℕ} {P : ℝ} {k : ℕ} {mag : ℝ} {c α : Fin N → ℝ}
    (hne : oneHarmonicLeadMatrix P k mag c α ≠ 0) :
    (oneHarmonicLeadMatrix P k mag c α).rank = 2 := by
  rw [oneHarmonicLeadMatrix_eq_vecMulVec_sub] at hne ⊢
  exact (rank_vecMulVec_sub_vecMulVec_eq_two hne).2

/-- Explicit nonzero leading eigenvector and strictly positive imaginary eigenvalue frequency of a
nonzero single-harmonic Chain of Offsets lead matrix `oneHarmonicLeadMatrix P k mag c α`. -/
theorem oneHarmonicLeadMatrix_mulVec_rankTwoLeadingEigenvector {N : ℕ} {P : ℝ} {k : ℕ} {mag : ℝ}
    {c α : Fin N → ℝ} (hne : oneHarmonicLeadMatrix P k mag c α ≠ 0) :
    let a := oneHarmonicCosVec P k mag c α; let b := oneHarmonicSinVec P k mag c α
    let θ := InnerProductGeometry.angle (WithLp.toLp 2 a) (WithLp.toLp 2 b)
    let v := rankTwoLeadingEigenvector a b θ
    v ≠ 0 ∧ 0 < Real.sin θ * ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ ∧
      (oneHarmonicLeadMatrix P k mag c α).map Complex.ofReal *ᵥ v =
        (Complex.I * ((Real.sin θ * ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ : ℝ) : ℂ)) • v := by
  intro a b θ v
  have hli := (rank_vecMulVec_sub_vecMulVec_eq_two
    (by rwa [← oneHarmonicLeadMatrix_eq_vecMulVec_sub] : vecMulVec b a - vecMulVec a b ≠ 0)).1
  have ha : a ≠ 0 := by simpa using hli.ne_zero (0 : Fin 2)
  have hb : b ≠ 0 := by simpa using hli.ne_zero (1 : Fin 2)
  exact ⟨rankTwoLeadingEigenvector_ne_zero hli θ,
    mul_pos (mul_pos (sin_angle_toLp_pos hli) (norm_pos_iff.mpr fun h ↦ ha (by simpa using h)))
      (norm_pos_iff.mpr fun h ↦ hb (by simpa using h)),
    by rw [oneHarmonicLeadMatrix_eq_vecMulVec_sub]
       exact vecMulVec_sub_mulVec_rankTwoLeadingEigenvector ha hb (cos_sin_angle_toLp a b).1⟩

/-- Exact evaluation of `signalLeadMatrix 0 P x` on a real single-harmonic Chain of Offsets signal
`x t n = c n * (2 * mag * cos(2π k (t - α n) / P + θ))` for `P > 0`. -/
theorem signalLeadMatrix_oneHarmonic {N : ℕ} {P : ℝ} (hP : 0 < P) (k : ℕ) (mag θ : ℝ)
    (c α : Fin N → ℝ) :
    signalLeadMatrix 0 P
      (fun t n ↦ c n * (2 * mag * Real.cos (2 * Real.pi * (k : ℝ) * (t - α n) / P + θ))) =
      (-2 : ℝ) • oneHarmonicLeadMatrix P k mag c α := by
  ext m n
  let φ : Fin N → ℝ → ℝ := fun i t ↦ 2 * Real.pi * (k : ℝ) * (t - α i) / P + θ
  let ω : ℝ := 2 * Real.pi * (k : ℝ) / P
  change orientedArea 0 P (fun t i ↦ c i * (2 * mag * Real.cos (φ i t))) m n =
    (-2 : ℝ) * (2 * Real.pi * c m * c n * (k : ℝ) * mag ^ 2 *
      Real.sin (2 * Real.pi * (k : ℝ) * (α m - α n) / P))
  have hderiv : ∀ i t, deriv (fun s ↦ c i * (2 * mag * Real.cos (φ i s))) t =
      -(c i * (2 * mag * ω * Real.sin (φ i t))) := fun i t ↦ by
    have hp := (((hasDerivAt_id' t).sub_const (α i)).const_mul
      (2 * Real.pi * (k : ℝ))).div_const P |>.add_const θ
    rw [show 2 * Real.pi * (k : ℝ) * 1 / P = ω by dsimp [ω]; ring] at hp
    have hf := (hp.cos.const_mul (2 * mag)).const_mul (c i)
    rw [show c i * (2 * mag * (-Real.sin (φ i t) * ω)) =
      -(c i * (2 * mag * ω * Real.sin (φ i t))) by ring] at hf; exact hf.deriv
  have hconst : (fun t ↦ c m * (2 * mag * Real.cos (φ m t)) *
        deriv (fun s ↦ c n * (2 * mag * Real.cos (φ n s))) t -
      c n * (2 * mag * Real.cos (φ n t)) *
        deriv (fun s ↦ c m * (2 * mag * Real.cos (φ m s))) t) =
      fun _ ↦ -4 * c m * c n * mag ^ 2 * ω *
        Real.sin (2 * Real.pi * (k : ℝ) * (α m - α n) / P) := by
    ext t; rw [hderiv n t, hderiv m t,
      ← show φ n t - φ m t = 2 * Real.pi * (k : ℝ) * (α m - α n) / P by dsimp [φ]; ring,
      Real.sin_sub]; ring
  rw [orientedArea, hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  dsimp [ω]; have := hP.ne'; field_simp; ring

/-- Concrete nonzero counterexample to the literal factor in Chapter 1, §1.4.4, eq. (1.24)
(`arXiv:2409.12102v1`): for `N = 2`, period `P = 2π > 0`, harmonic `k = 1`, Fourier amplitude
`mag = 1`, phase `θ = 0`, positive amplitudes `c = ![1, 1]`, and offsets `α = ![0, π / 2]`, the
true lead matrix has `(0, 1)`-entry `4π`, whereas eq. (1.24) gives `-2π`. -/
theorem signalLeadMatrix_oneHarmonic_counterexample :
    let P : ℝ := 2 * Real.pi
    let c : Fin 2 → ℝ := ![1, 1]
    let α : Fin 2 → ℝ := ![0, Real.pi / 2]
    let x : ℝ → Fin 2 → ℝ :=
      fun t n ↦ c n * (2 * (1 : ℝ) * Real.cos (2 * Real.pi * (1 : ℕ) * (t - α n) / P + 0))
    signalLeadMatrix 0 P x 0 1 = 4 * Real.pi ∧
      oneHarmonicLeadMatrix P 1 1 c α 0 1 = -(2 * Real.pi) ∧
      signalLeadMatrix 0 P x ≠ oneHarmonicLeadMatrix P 1 1 c α := by
  intro P c α x
  have hP : 0 < P := Real.two_pi_pos
  have hlit : oneHarmonicLeadMatrix P 1 1 c α 0 1 = -(2 * Real.pi) := by
    simp only [oneHarmonicLeadMatrix_apply, P, c, α, Matrix.cons_val_zero, Matrix.cons_val_one,
      Nat.cast_one, mul_one, one_pow, zero_sub]
    rw [show 2 * Real.pi * -(Real.pi / 2) / (2 * Real.pi) = -(Real.pi / 2) by
      have := Real.pi_ne_zero; field_simp]
    rw [Real.sin_neg, Real.sin_pi_div_two]; ring
  have htrue : signalLeadMatrix 0 P x 0 1 = 4 * Real.pi := by
    have heq := signalLeadMatrix_oneHarmonic hP 1 1 0 c α
    have h01 := congrFun (congrFun heq 0) 1
    simp only [Matrix.smul_apply, smul_eq_mul, hlit] at h01
    change signalLeadMatrix 0 P x 0 1 = _ at h01
    linarith
  refine ⟨htrue, hlit, fun h ↦ ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  rw [htrue, hlit] at h01
  linarith [Real.pi_pos]

/-- Subspace projection eigenvalue preservation: if `A *ᵥ v₁ = μ • v₁` and `P *ᵥ v₁ = v₁`, then
`(P * A * P) *ᵥ v₁ = μ • v₁`. -/
theorem proj_mul_mul_proj_mulVec_eigenvector {n R : Type*} [Fintype n] [CommSemiring R]
    (P A : Matrix n n R) (v₁ : n → R) (μ : R)
    (hA : A *ᵥ v₁ = μ • v₁) (hP : P *ᵥ v₁ = v₁) : (P * A * P) *ᵥ v₁ = μ • v₁ := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hP, hA, mulVec_smul, hP]

end Papers.arxiv_2409_12102
