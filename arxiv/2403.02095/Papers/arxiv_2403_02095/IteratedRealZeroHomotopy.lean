module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klingler, Tim Netzer, "Homotopy
   Methods for Convex Optimization", arXiv:2403.02095, https://arxiv.org/abs/2403.02095, DOI:
   https://doi.org/10.1137/24m1693416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02095.RealZeroHomotopy
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Iterated Real-Zero Polynomial Homotopies Without Target Smoothness

Formalization, under standard Lean axioms, of the iterated Nuij–Renegar smoothing homotopy
without target smoothness (`arXiv:2403.02095`, Sec. 3.1 Remark 16): joint $C^m$ smoothness,
uniform boundedness over `[0, 1]` via Rouché root transfer, global `[0, 1)` ODE trajectory
existence and uniqueness via `[0, T]` reparametrization, `t → 1⁻` cluster optimality and
convergence, and a concrete planar witness to the non-smooth unit square.

## Main declarations

* `rzIteratedHomotopy`, `rzIteratedHomotopy_def`, `coeff_iterate_renegarSmoothDeg`,
  `rzIteratedHomotopy_eq_iterate_renegarSmoothDeg`: iterated smoothing and fixed-degree form.
* `rzSet_rzIteratedHomotopy_zero`, `rzSet_rzIteratedHomotopy_one`,
  `contDiffOn_rzPolyFun_rzIteratedHomotopy`, `isRealZero_rzIteratedHomotopy`,
  `isBounded_rzSet_rzIteratedHomotopy`, `isCompact_rzSet_rzIteratedHomotopy`,
  `isSmoothRealZero_rzIteratedHomotopy_Ico`: endpoint identities, smoothness, and `[0, 1)` slices.
* `rouche_exists_root_ball_seq`, `isBounded_iUnion_rzSet_rzIteratedHomotopy`,
  `clusterPt_rzIteratedHomotopy_one`, `tendsto_rzIteratedHomotopy_one`: Rouché root transfer,
  uniform boundedness, and `t → 1⁻` optimality/convergence.
* `isRegularHomotopy_rzIteratedHomotopy_reparam`, `existsUnique_rzIteratedHomotopy_ode_solution`,
  `unitBall_to_unitSquare_iterated_ode_witness`: `[0, T]` regularity, global `[0, 1)` ODE, witness.

## Source correspondence

`main.tex` (`arXiv:2403.02095`), Sec. 3.1 Remark 16 (L502–L504).
-/

public section

namespace Papers.arxiv_2403_02095

open Filter Function Matrix Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Polynomial Real

/-! ### 1. Iterated Smoothing Homotopy and Fixed-Degree Polynomial Formula -/

/-- Iterated Nuij–Renegar smoothed homotopy applying `MvPolynomial.renegarSmooth (ε t)` `deg p₁`
times to `rzHatHomotopy p₀ p₁ t`, suitable when `p₁` is real-zero without smoothness. -/
noncomputable def rzIteratedHomotopy {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ)
    (ε : ℝ → ℝ) (t : ℝ) : MvPolynomial (Fin n) ℝ :=
  (MvPolynomial.renegarSmooth (ε t))^[p₁.totalDegree] (rzHatHomotopy p₀ p₁ t)

/-- Definitional equation for `rzIteratedHomotopy`. -/
theorem rzIteratedHomotopy_def {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ)
    (ε : ℝ → ℝ) (t : ℝ) :
    rzIteratedHomotopy p₀ p₁ ε t =
      (MvPolynomial.renegarSmooth (ε t))^[p₁.totalDegree] (rzHatHomotopy p₀ p₁ t) := by rfl

/-- Coefficient formula for `m` iterations of degree-`d` Nuij–Renegar smoothing:
`((renegarSmoothDeg d e)^[m] q).coeff α = (1 + e * (d - |α|)) ^ m * q.coeff α`. -/
theorem coeff_iterate_renegarSmoothDeg {ι : Type*} (d : ℕ) (e : ℝ) (m : ℕ)
    (q : MvPolynomial ι ℝ) (α : ι →₀ ℕ) :
    ((MvPolynomial.renegarSmoothDeg d e)^[m] q).coeff α =
      (1 + e * ((d - ∑ i ∈ α.support, α i : ℕ) : ℝ)) ^ m * q.coeff α := by
  induction m with
  | zero => simp
  | succ _ ih =>
    rw [Function.iterate_succ_apply', MvPolynomial.coeff_renegarSmoothDeg, ih, pow_succ']; ring

private lemma iterate_renegarSmooth_eq_deg {ι : Type*} {d : ℕ} {e : ℝ} (he : 0 ≤ e)
    {q : MvPolynomial ι ℝ} (hq : q.totalDegree = d) (m : ℕ) :
    (MvPolynomial.renegarSmooth e)^[m] q = (MvPolynomial.renegarSmoothDeg d e)^[m] q ∧
      ((MvPolynomial.renegarSmoothDeg d e)^[m] q).totalDegree = d := by
  induction m with
  | zero => exact ⟨rfl, hq⟩
  | succ _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1,
      MvPolynomial.renegarSmooth_eq_renegarSmoothDeg ih.2 e]
    exact ⟨rfl, (MvPolynomial.totalDegree_renegarSmoothDeg d he _).trans ih.2⟩

/-- Fixed-degree representation on `[0, 1]`: when `ε 0 = ε 1 = 0` and `0 < ε t` on `(0, 1)`,
`rzIteratedHomotopy p₀ p₁ ε t` equals `p₁.totalDegree` iterations of fixed-degree smoothing
`renegarSmoothDeg (p₀.totalDegree + p₁.totalDegree) (ε t)` on `rzHatHomotopy p₀ p₁ t`. -/
theorem rzIteratedHomotopy_eq_iterate_renegarSmoothDeg {n : ℕ}
    (p₀ p₁ : MvPolynomial (Fin n) ℝ) {ε : ℝ → ℝ}
    (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rzIteratedHomotopy p₀ p₁ ε t =
      (MvPolynomial.renegarSmoothDeg (p₀.totalDegree + p₁.totalDegree) (ε t))^[p₁.totalDegree]
        (rzHatHomotopy p₀ p₁ t) := by
  rw [rzIteratedHomotopy_def]
  have hz₁ : ∀ (e : ℝ) (m : ℕ),
      (MvPolynomial.renegarSmooth e)^[m] (0 : MvPolynomial (Fin n) ℝ) = 0 := fun _ m ↦
    Function.iterate_fixed (by ext α; simp [MvPolynomial.renegarSmooth_def,
      MvPolynomial.coeff_renegarSmoothDeg]) m
  have hz₂ : ∀ (e : ℝ) (d m : ℕ),
      (MvPolynomial.renegarSmoothDeg d e)^[m] (0 : MvPolynomial (Fin n) ℝ) = 0 := fun _ _ m ↦
    Function.iterate_fixed (by ext α; simp [MvPolynomial.coeff_renegarSmoothDeg]) m
  rcases eq_or_ne p₀ 0 with rfl | hp₀
  · rw [show rzHatHomotopy 0 p₁ t = 0 by simp [rzHatHomotopy_def], hz₁, hz₂]
  rcases eq_or_ne p₁ 0 with rfl | hp₁
  · rw [show rzHatHomotopy p₀ 0 t = 0 by simp [rzHatHomotopy_def], hz₁, hz₂]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hε0, Function.iterate_fixed (MvPolynomial.renegarSmooth_zero _),
      Function.iterate_fixed (MvPolynomial.renegarSmoothDeg_zero _ _)]
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · rw [hε1, Function.iterate_fixed (MvPolynomial.renegarSmooth_zero _),
      Function.iterate_fixed (MvPolynomial.renegarSmoothDeg_zero _ _)]
  exact (iterate_renegarSmooth_eq_deg (hε_pos t ⟨ht_pos, ht_lt1⟩).le
    (totalDegree_rzHatHomotopy_eq hp₀ hp₁ ⟨ht_pos, ht_lt1⟩) p₁.totalDegree).1

/-! ### 2. Endpoints, Joint Smoothness, and Slice Properties on `[0, 1]` and `[0, 1)` -/

private lemma aeval_C_mul_X_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.C (0 : ℝ) * MvPolynomial.X i) p =
      MvPolynomial.C (MvPolynomial.eval 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ h1 h2 => simp only [map_add] at h1 h2 ⊢; rw [h1, h2]
  | mul_X => simp

private lemma aeval_C_mul_X_one {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.C (1 : ℝ) * MvPolynomial.X i) p = p := by
  induction p using MvPolynomial.induction_on <;> simp_all

private lemma rzIteratedHomotopy_zero {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ)
    {ε : ℝ → ℝ} (hε0 : ε 0 = 0) :
    rzIteratedHomotopy p₀ p₁ ε 0 = MvPolynomial.C (MvPolynomial.eval 0 p₁) * p₀ := by
  rw [rzIteratedHomotopy_def, hε0, Function.iterate_fixed (MvPolynomial.renegarSmooth_zero _),
    rzHatHomotopy_def, sub_zero, aeval_C_mul_X_one, aeval_C_mul_X_zero, mul_comm]

private lemma rzIteratedHomotopy_one {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ)
    {ε : ℝ → ℝ} (hε1 : ε 1 = 0) :
    rzIteratedHomotopy p₀ p₁ ε 1 = MvPolynomial.C (MvPolynomial.eval 0 p₀) * p₁ := by
  rw [rzIteratedHomotopy_def, hε1, Function.iterate_fixed (MvPolynomial.renegarSmooth_zero _),
    rzHatHomotopy_def, sub_self, aeval_C_mul_X_zero, aeval_C_mul_X_one]

/-- At `t = 0`, `rzSet (rzIteratedHomotopy p₀ p₁ ε 0) = rzSet p₀` when `ε 0 = 0` and
`0 < p₁.constantCoeff`. -/
@[simp]
theorem rzSet_rzIteratedHomotopy_zero {n : ℕ} (p₀ : MvPolynomial (Fin n) ℝ)
    {p₁ : MvPolynomial (Fin n) ℝ} {ε : ℝ → ℝ} (hε0 : ε 0 = 0)
    (hp₁0 : 0 < p₁.constantCoeff) :
    rzSet (rzIteratedHomotopy p₀ p₁ ε 0) = rzSet p₀ := by
  rw [rzIteratedHomotopy_zero p₀ p₁ hε0, rzSet_def,
    MvPolynomial.rigidlyConvexSet_C_mul p₀ (by simpa using hp₁0.ne'), ← rzSet_def]

/-- At `t = 1`, `rzSet (rzIteratedHomotopy p₀ p₁ ε 1) = rzSet p₁` when `ε 1 = 0` and
`0 < p₀.constantCoeff`. -/
@[simp]
theorem rzSet_rzIteratedHomotopy_one {n : ℕ} {p₀ : MvPolynomial (Fin n) ℝ}
    (p₁ : MvPolynomial (Fin n) ℝ) {ε : ℝ → ℝ} (hε1 : ε 1 = 0)
    (hp₀0 : 0 < p₀.constantCoeff) :
    rzSet (rzIteratedHomotopy p₀ p₁ ε 1) = rzSet p₁ := by
  rw [rzIteratedHomotopy_one p₀ p₁ hε1, rzSet_def,
    MvPolynomial.rigidlyConvexSet_C_mul p₁ (by simpa using hp₀0.ne'), ← rzSet_def]

private noncomputable def iterCoeff {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ)
    (ε : ℝ → ℝ) (m₀ m₁ : Fin n →₀ ℕ) (t : ℝ) : ℝ :=
  (1 + ε t * ((p₀.totalDegree + p₁.totalDegree -
      ∑ i ∈ (m₀ + m₁).support, (m₀ + m₁) i : ℕ) : ℝ)) ^ p₁.totalDegree *
    ((1 - t) ^ (∑ i ∈ m₀.support, m₀ i) * t ^ (∑ i ∈ m₁.support, m₁ i) *
      p₀.coeff m₀ * p₁.coeff m₁)

private lemma aeval_C_mul_X_eq_sum {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.C c * MvPolynomial.X i) p =
      ∑ m ∈ p.support, MvPolynomial.monomial m (c ^ (∑ i ∈ m.support, m i) * p.coeff m) := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  simp_rw [mul_pow, Finset.prod_mul_distrib, ← MvPolynomial.C_pow, ← map_prod,
    Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← MvPolynomial.C_mul, mul_comm (p.coeff m)]
  rw [MvPolynomial.monomial_eq, Finsupp.prod]

private lemma rzIteratedHomotopy_eq_double_sum {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ)
    {ε : ℝ → ℝ} (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rzIteratedHomotopy p₀ p₁ ε t =
      ∑ m₀ ∈ p₀.support, ∑ m₁ ∈ p₁.support,
        MvPolynomial.C (iterCoeff p₀ p₁ ε m₀ m₁ t) * MvPolynomial.monomial (m₀ + m₁) 1 := by
  classical
  rw [rzIteratedHomotopy_eq_iterate_renegarSmoothDeg p₀ p₁ hε0 hε1 hε_pos ht]
  have hhat : rzHatHomotopy p₀ p₁ t = ∑ m₀ ∈ p₀.support, ∑ m₁ ∈ p₁.support,
      MvPolynomial.monomial (m₀ + m₁) ((1 - t) ^ (∑ i ∈ m₀.support, m₀ i) *
        t ^ (∑ i ∈ m₁.support, m₁ i) * p₀.coeff m₀ * p₁.coeff m₁) := by
    rw [rzHatHomotopy_def, aeval_C_mul_X_eq_sum (1 - t) p₀, aeval_C_mul_X_eq_sum t p₁,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₀ _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [MvPolynomial.monomial_mul_monomial]; congr 1; ring
  ext m; rw [coeff_iterate_renegarSmoothDeg, hhat, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m₀ _ ↦ Finset.sum_congr rfl fun m₁ _ ↦ ?_
  split_ifs with h <;> [subst h; skip] <;> [rfl; ring]

/-- Joint $C^m$ smoothness of `(t, x) ↦ rzPolyFun (rzIteratedHomotopy p₀ p₁ ε t) x` on
`Set.Icc 0 1 ×ˢ Set.univ` whenever `ε` is $C^m$ on `[0, 1]`, vanishes at `0` and `1`, and is
strictly positive on `(0, 1)`. -/
theorem contDiffOn_rzPolyFun_rzIteratedHomotopy {n : ℕ} {m : WithTop ℕ∞}
    (p₀ p₁ : MvPolynomial (Fin n) ℝ) {ε : ℝ → ℝ}
    (hε : ContDiffOn ℝ m ε (Icc (0 : ℝ) 1)) (hε0 : ε 0 = 0) (hε1 : ε 1 = 0)
    (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t) :
    ContDiffOn ℝ m
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ rzPolyFun (rzIteratedHomotopy p₀ p₁ ε q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  let F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    ∑ m₀ ∈ p₀.support, ∑ m₁ ∈ p₁.support,
      iterCoeff p₀ p₁ ε m₀ m₁ q.1 * rzPolyFun (MvPolynomial.monomial (m₀ + m₁) 1) q.2
  have hF : ContDiffOn ℝ m F (Icc (0 : ℝ) 1 ×ˢ univ) :=
    ContDiffOn.sum fun m₀ _ ↦ ContDiffOn.sum fun m₁ _ ↦
      (((contDiffOn_const.add ((hε.comp contDiff_fst.contDiffOn
          fun _ (h : _ ∈ Icc (0 : ℝ) 1 ×ˢ univ) ↦ h.1).mul contDiffOn_const)).pow _).mul
        ((((contDiff_const.sub contDiff_fst).pow _).mul (contDiff_fst.pow _)).mul
          contDiff_const |>.mul contDiff_const).contDiffOn).mul
        ((contDiff_rzPolyFun _).comp contDiff_snd).contDiffOn
  refine hF.congr fun ⟨t, x⟩ hq ↦ ?_
  rw [rzPolyFun_apply, rzIteratedHomotopy_eq_double_sum p₀ p₁ hε0 hε1 hε_pos hq.1]
  simp only [F, map_sum, map_mul, MvPolynomial.eval_C, rzPolyFun_apply]

/-- Real-zero preservation along `rzIteratedHomotopy` for all `t ∈ [0, 1]`. -/
theorem isRealZero_rzIteratedHomotopy {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsRealZero) (hp₁ : p₁.IsRealZero) {ε : ℝ → ℝ}
    (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (rzIteratedHomotopy p₀ p₁ ε t).IsRealZero := by
  rw [rzIteratedHomotopy_def]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hε0, Function.iterate_fixed (MvPolynomial.renegarSmooth_zero _)]
    exact isRealZero_rzHatHomotopy hp₀ hp₁ 0
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · rw [hε1, Function.iterate_fixed (MvPolynomial.renegarSmooth_zero _)]
    exact isRealZero_rzHatHomotopy hp₀ hp₁ 1
  have hstep : ∀ k : ℕ, ((MvPolynomial.renegarSmooth (ε t))^[k]
      (rzHatHomotopy p₀ p₁ t)).IsRealZero := fun k ↦ by
    induction k with
    | zero => exact isRealZero_rzHatHomotopy hp₀ hp₁ t
    | succ _ ih =>
      rw [Function.iterate_succ_apply']
      exact MvPolynomial.isRealZero_renegarSmooth ih (hε_pos t ⟨ht_pos, ht_lt1⟩)
  exact hstep p₁.totalDegree

/-- Pointwise boundedness of `rzSet (rzIteratedHomotopy p₀ p₁ ε t)` for every `t ∈ [0, 1]`. -/
theorem isBounded_rzSet_rzIteratedHomotopy {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsRealZero) (hp₁ : p₁.IsRealZero)
    (hb₀ : Bornology.IsBounded (rzSet p₀)) (hb₁ : Bornology.IsBounded (rzSet p₁))
    {ε : ℝ → ℝ} (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Bornology.IsBounded (rzSet (rzIteratedHomotopy p₀ p₁ ε t)) := by
  rw [rzIteratedHomotopy_def]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hε0, Function.iterate_fixed (MvPolynomial.renegarSmooth_zero _)]
    exact isBounded_rzSet_rzHatHomotopy hb₀ hb₁ 0
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
  · rw [hε1, Function.iterate_fixed (MvPolynomial.renegarSmooth_zero _)]
    exact isBounded_rzSet_rzHatHomotopy hb₀ hb₁ 1
  exact isBounded_rzSet_iterate_rzHatHomotopy hp₀ hp₁ hb₀ hb₁
    (hε_pos t ⟨ht_pos, ht_lt1⟩) p₁.totalDegree

/-- Compactness of `rzSet (rzIteratedHomotopy p₀ p₁ ε t)` for every `t ∈ [0, 1]`. -/
theorem isCompact_rzSet_rzIteratedHomotopy {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsRealZero) (hp₁ : p₁.IsRealZero)
    (hb₀ : Bornology.IsBounded (rzSet p₀)) (hb₁ : Bornology.IsBounded (rzSet p₁))
    {ε : ℝ → ℝ} (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsCompact (rzSet (rzIteratedHomotopy p₀ p₁ ε t)) :=
  isCompact_rzSet (isRealZero_rzIteratedHomotopy hp₀ hp₁ hε0 hε1 hε_pos ht)
    (isBounded_rzSet_rzIteratedHomotopy hp₀ hp₁ hb₀ hb₁ hε0 hε1 hε_pos ht)

/-- Smooth real-zero property on `[0, 1)`: if `p₀` is smooth real-zero and `p₁` is real-zero
(not necessarily smooth), then `rzIteratedHomotopy p₀ p₁ ε t` is smooth real-zero for all
`t ∈ [0, 1)`. -/
theorem isSmoothRealZero_rzIteratedHomotopy_Ico {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsSmoothRealZero) (hp₁ : p₁.IsRealZero)
    {ε : ℝ → ℝ} (hε0 : ε 0 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (rzIteratedHomotopy p₀ p₁ ε t).IsSmoothRealZero := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [rzIteratedHomotopy_zero p₀ p₁ hε0]; exact hp₀.C_mul hp₁.eval_zero_pos
  exact isSmoothRealZero_iterate_rzHatHomotopy hp₀ hp₁ ⟨ht_pos, ht.2⟩
    (hε_pos t ⟨ht_pos, ht.2⟩)

/-! ### 3. Rouché Root Transfer, Global Boundedness, and Limit Optimality at `t = 1⁻` -/

/-- Rouché root transfer for sequences of complex polynomials of bounded degree: if `P m` and
`P₀` have degree at most `D`, `P₀ ≠ 0`, `P₀.eval w₀ = 0`, and `(P m).coeff k → P₀.coeff k` for
all `k ≤ D`, then for all sufficiently large `m`, `P m` has a root in `Metric.ball w₀ r`. -/
theorem rouche_exists_root_ball_seq {D : ℕ} {P : ℕ → Polynomial ℂ} {P₀ : Polynomial ℂ}
    (hdeg : ∀ m, (P m).natDegree ≤ D) (hdeg₀ : P₀.natDegree ≤ D) (hp₀ : P₀ ≠ 0)
    (hcoeff : ∀ k ≤ D, Tendsto (fun m ↦ (P m).coeff k) atTop (𝓝 (P₀.coeff k)))
    {w₀ : ℂ} (hw₀ : Polynomial.eval w₀ P₀ = 0) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ m in atTop, ∃ w ∈ Metric.ball w₀ r, Polynomial.eval w (P m) = 0 := by
  classical
  set bad : Finset ℝ := (P₀.roots.map fun z ↦ ‖z - w₀‖).toFinset
  rcases ((Set.Ioo_infinite hr).sdiff bad.finite_toSet).nonempty with ⟨ρ, hρ_Ioo, hρ_not⟩
  have hsphere : ∀ z ∈ Metric.sphere w₀ ρ, Polynomial.eval z P₀ ≠ 0 := fun z hz hzero ↦
    hρ_not <| Multiset.mem_toFinset.mpr <| Multiset.mem_map.mpr
      ⟨z, (Polynomial.mem_roots hp₀).mpr hzero, by simpa [dist_eq_norm] using hz⟩
  obtain ⟨z_min, hz_min, hmin⟩ := (isCompact_sphere w₀ ρ).exists_isMinOn
    ⟨w₀ + (ρ : ℂ), by simp [Complex.norm_real, abs_of_pos hρ_Ioo.1]⟩ P₀.continuous.norm.continuousOn
  have hm₀_pos : 0 < ‖Polynomial.eval z_min P₀‖ := norm_pos_iff.mpr (hsphere z_min hz_min)
  let M : ℝ := max (‖w₀‖ + ρ) 1
  have hz_bound : ∀ z ∈ Metric.sphere w₀ ρ, ∀ k ≤ D, ‖z ^ k‖ ≤ M ^ D := fun z hz k hk ↦ by
    have h1 : ‖z‖ ≤ ‖z - w₀‖ + ‖w₀‖ := by simpa using norm_add_le (z - w₀) w₀
    have h2 : ‖z - w₀‖ = ρ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg z)
      ((by linarith : ‖z‖ ≤ ‖w₀‖ + ρ).trans (le_max_left _ _)) k).trans
      (pow_le_pow_right₀ (le_max_right _ _) hk)
  let err : ℕ → ℝ := fun m ↦ (∑ k ∈ Finset.range (D + 1), ‖P₀.coeff k - (P m).coeff k‖) * M ^ D
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have hsum : Tendsto (fun m ↦ ∑ k ∈ Finset.range (D + 1), ‖P₀.coeff k - (P m).coeff k‖)
        atTop (𝓝 (∑ _k ∈ Finset.range (D + 1), (0 : ℝ))) := tendsto_finsetSum _ fun k hk ↦ by
      simpa using (tendsto_const_nhds (x := P₀.coeff k).sub
        (hcoeff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).norm
    simpa [err] using hsum.mul_const (M ^ D)
  refine (herr_tend.eventually (Iio_mem_nhds hm₀_pos)).mono fun m hm ↦ ?_
  have hrouche : ∀ z ∈ Metric.sphere w₀ ρ,
      ‖Polynomial.eval z P₀ - Polynomial.eval z (P m)‖ < ‖Polynomial.eval z P₀‖ := fun z hz ↦ by
    have hdiff : Polynomial.eval z P₀ - Polynomial.eval z (P m) =
        ∑ k ∈ Finset.range (D + 1), (P₀.coeff k - (P m).coeff k) * z ^ k := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg₀),
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg m)), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hle : ‖Polynomial.eval z P₀ - Polynomial.eval z (P m)‖ ≤ err m := by
      rw [hdiff]; refine (norm_sum_le _ _).trans ?_; dsimp only [err]; rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k hk ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left
          (hz_bound z hz k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (norm_nonneg _)
    exact hle.trans_lt (hm.trans_le (isMinOn_iff.mp hmin z hz))
  rcases (TauCeti.rouche_exists_eq_zero_iff
    ((AnalyticOnNhd.eval_polynomial P₀).mono (Set.subset_univ _))
    ((AnalyticOnNhd.eval_polynomial (P m)).mono (Set.subset_univ _)) hrouche).mp
      ⟨w₀, Metric.mem_ball_self hρ_Ioo.1, hw₀⟩ with ⟨w, hw, hw0⟩
  exact ⟨w, Metric.ball_subset_ball hρ_Ioo.2.le hw, hw0⟩

private lemma complex_root_real_of_splits {p : Polynomial ℝ} (hp0 : p ≠ 0) (hp : p.Splits)
    {z : ℂ} (hz : Polynomial.aeval z p = 0) : z.im = 0 ∧ z.re ∈ p.roots := by
  rw [hp.eq_prod_roots, map_mul, map_multiset_prod, Polynomial.aeval_C] at hz
  have h0 := Multiset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left
    (Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)))
  rcases Multiset.mem_map.mp h0 with ⟨_, hq, hq0⟩
  rcases Multiset.mem_map.mp hq with ⟨a, ha, rfl⟩
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hq0
  rw [sub_eq_zero.mp hq0]; exact ⟨Complex.ofReal_im a, by simpa using ha⟩

private lemma natDegree_rayPoly_le_totalDegree' {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : (MvPolynomial.rayPoly p x).natDegree ≤ p.totalDegree := by
  rw [MvPolynomial.rayPoly_def]; conv_lhs => rw [p.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
  dsimp only [Function.comp_apply]; rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_; rw [Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
    (Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hm))
  exact (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _
    ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))).trans_eq (mul_one _)

private lemma totalDegree_rzIteratedHomotopy_le {n : ℕ} (p₀ p₁ : MvPolynomial (Fin n) ℝ)
    {ε : ℝ → ℝ} (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (rzIteratedHomotopy p₀ p₁ ε t).totalDegree ≤ p₀.totalDegree + p₁.totalDegree := by
  have hε_nn : 0 ≤ ε t := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos; · exact hε0.ge
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1; · exact hε1.ge
    exact (hε_pos t ⟨ht_pos, ht_lt1⟩).le
  rw [rzIteratedHomotopy_eq_iterate_renegarSmoothDeg p₀ p₁ hε0 hε1 hε_pos ht]
  have hstep : ∀ k (q : MvPolynomial (Fin n) ℝ),
      ((MvPolynomial.renegarSmoothDeg (p₀.totalDegree + p₁.totalDegree) (ε t))^[k] q).totalDegree
        = q.totalDegree := fun k q ↦ by
    induction k generalizing q with
    | zero => rfl
    | succ _ ih =>
      rw [Function.iterate_succ_apply, ih, MvPolynomial.totalDegree_renegarSmoothDeg _ hε_nn]
  rw [hstep]; exact totalDegree_rzHatHomotopy_le p₀ p₁ t

private lemma continuousOn_coeff_rayPoly_rzIteratedHomotopy {n : ℕ}
    (p₀ p₁ : MvPolynomial (Fin n) ℝ) {ε : ℝ → ℝ} (hε : ContinuousOn ε (Icc (0 : ℝ) 1))
    (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t) (k : ℕ) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (MvPolynomial.rayPoly (rzIteratedHomotopy p₀ p₁ ε q.1) q.2.ofLp).coeff k)
      (Icc (0 : ℝ) 1 ×ˢ univ) := by
  let F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦
    ∑ m₀ ∈ p₀.support, ∑ m₁ ∈ p₁.support, iterCoeff p₀ p₁ ε m₀ m₁ q.1 *
      if ∑ i ∈ (m₀ + m₁).support, (m₀ + m₁) i = k then
        ∏ i ∈ (m₀ + m₁).support, q.2.ofLp i ^ (m₀ + m₁) i else 0
  have hε_fst : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ε q.1)
      (Icc (0 : ℝ) 1 ×ˢ univ) := hε.comp continuous_fst.continuousOn fun _ h ↦ h.1
  have hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ) :=
    continuousOn_finsetSum _ fun m₀ _ ↦ continuousOn_finsetSum _ fun m₁ _ ↦
      (((continuousOn_const.add (hε_fst.mul continuousOn_const)).pow _).mul
        ((((continuous_const.sub continuous_fst).pow _).mul (continuous_fst.pow _)).mul
          continuous_const |>.mul continuous_const).continuousOn).mul (by
          split_ifs
          · exact continuousOn_finsetProd _ fun i _ ↦
              ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).continuousOn.pow _
          · exact continuousOn_const)
  refine hF.congr fun ⟨t, x⟩ hq ↦ ?_
  rw [rzIteratedHomotopy_eq_double_sum p₀ p₁ hε0 hε1 hε_pos hq.1, MvPolynomial.rayPoly_def,
    map_sum, ← Polynomial.lcoeff_apply, map_sum]
  dsimp only [F]; refine Finset.sum_congr rfl fun m₀ _ ↦ ?_; rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.lcoeff_apply,
    Polynomial.coeff_C_mul, ← MvPolynomial.rayPoly_def]; congr 1
  have hmon : MvPolynomial.rayPoly (MvPolynomial.monomial (m₀ + m₁) (1 : ℝ)) x.ofLp =
      Polynomial.C (∏ i ∈ (m₀ + m₁).support, x.ofLp i ^ (m₀ + m₁) i) *
        Polynomial.X ^ (∑ i ∈ (m₀ + m₁).support, (m₀ + m₁) i) := by
    rw [MvPolynomial.rayPoly_def, MvPolynomial.aeval_monomial, Finsupp.prod]
    simp_rw [map_one, one_mul, mul_pow, Finset.prod_mul_distrib, ← Polynomial.C_pow, ← map_prod,
      Finset.prod_pow_eq_pow_sum]
  rw [hmon, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hdeg : ∑ i ∈ (m₀ + m₁).support, (m₀ + m₁) i = k
  · simp only [← hdeg, ↓reduceIte, mul_one]
  · simp only [hdeg, Ne.symm hdeg, ↓reduceIte, mul_zero]

private lemma rouche_rayPoly_root_near {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsRealZero) (hp₁ : p₁.IsRealZero) {ε : ℝ → ℝ}
    (hε : ContinuousOn ε (Icc (0 : ℝ) 1)) (hε0 : ε 0 = 0) (hε1 : ε 1 = 0)
    (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    {t_seq : ℕ → ℝ} (ht_seq : ∀ m, t_seq m ∈ Icc (0 : ℝ) 1) {tStar : ℝ}
    (htStar : tStar ∈ Icc (0 : ℝ) 1) (ht_tend : Tendsto t_seq atTop (𝓝 tStar))
    {v_seq : ℕ → EuclideanSpace ℝ (Fin n)} {vStar : EuclideanSpace ℝ (Fin n)}
    (hv_tend : Tendsto v_seq atTop (𝓝 vStar)) {s₀ r : ℝ} (hr : 0 < r)
    (hs₀_root : Polynomial.eval s₀
      (MvPolynomial.rayPoly (rzIteratedHomotopy p₀ p₁ ε tStar) vStar.ofLp) = 0) :
    ∀ᶠ m in atTop, ∃ w : ℝ, |w - s₀| < r ∧
      Polynomial.eval w
        (MvPolynomial.rayPoly (rzIteratedHomotopy p₀ p₁ ε (t_seq m)) (v_seq m).ofLp) = 0 := by
  let D : ℕ := p₀.totalDegree + p₁.totalDegree
  let P : ℕ → Polynomial ℂ := fun m ↦
    (MvPolynomial.rayPoly (rzIteratedHomotopy p₀ p₁ ε (t_seq m)) (v_seq m).ofLp).map
      (algebraMap ℝ ℂ)
  let P₀ : Polynomial ℂ :=
    (MvPolynomial.rayPoly (rzIteratedHomotopy p₀ p₁ ε tStar) vStar.ofLp).map (algebraMap ℝ ℂ)
  have hdeg : ∀ m, (P m).natDegree ≤ D := fun m ↦ by
    rw [Polynomial.natDegree_map]; exact (natDegree_rayPoly_le_totalDegree' _ _).trans
      (totalDegree_rzIteratedHomotopy_le p₀ p₁ hε0 hε1 hε_pos (ht_seq m))
  have hdeg₀ : P₀.natDegree ≤ D := by
    rw [Polynomial.natDegree_map]; exact (natDegree_rayPoly_le_totalDegree' _ _).trans
      (totalDegree_rzIteratedHomotopy_le p₀ p₁ hε0 hε1 hε_pos htStar)
  have hrzStar := isRealZero_rzIteratedHomotopy hp₀ hp₁ hε0 hε1 hε_pos htStar
  have hcoeff : ∀ k ≤ D, Tendsto (fun m ↦ (P m).coeff k) atTop (𝓝 (P₀.coeff k)) := fun k _ ↦ by
    simp only [P, P₀, Polynomial.coeff_map]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (((continuousOn_coeff_rayPoly_rzIteratedHomotopy p₀ p₁ hε hε0 hε1 hε_pos k)
        (tStar, vStar) ⟨htStar, mem_univ _⟩).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
          ⟨ht_tend.prodMk_nhds hv_tend, Eventually.of_forall fun m ↦ ⟨ht_seq m, mem_univ _⟩⟩)
  have hw₀ : Polynomial.eval (s₀ : ℂ) P₀ = 0 := by
    dsimp [P₀]; rw [show (s₀ : ℂ) = algebraMap ℝ ℂ s₀ from rfl, Polynomial.eval_map_apply,
      hs₀_root, map_zero]
  refine (rouche_exists_root_ball_seq hdeg hdeg₀
    (Polynomial.map_ne_zero (hrzStar.rayPoly_ne_zero vStar.ofLp)) hcoeff hw₀ hr).mono
      fun m ⟨w, hw_b, hw0⟩ ↦ ?_
  have hrz_m := isRealZero_rzIteratedHomotopy hp₀ hp₁ hε0 hε1 hε_pos (ht_seq m)
  rcases complex_root_real_of_splits (hrz_m.rayPoly_ne_zero _) (hrz_m.rayPoly_splits _)
      (by rwa [Polynomial.aeval_def, ← Polynomial.eval_map]) with ⟨hw_im, hw_mem⟩
  rw [Metric.mem_ball, dist_eq_norm, ← (Complex.ext rfl hw_im.symm : (w.re : ℂ) = w),
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hw_b
  exact ⟨w.re, hw_b, ((Polynomial.mem_roots (hrz_m.rayPoly_ne_zero _)).mp hw_mem).eq_zero⟩

/-- Uniform boundedness of `⋃ t ∈ [0, 1], rzSet (rzIteratedHomotopy p₀ p₁ ε t)` even when `p₁`
is only real-zero (not smooth) and `ε 1 = 0`. -/
theorem isBounded_iUnion_rzSet_rzIteratedHomotopy {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsRealZero) (hp₁ : p₁.IsRealZero)
    (hb₀ : Bornology.IsBounded (rzSet p₀)) (hb₁ : Bornology.IsBounded (rzSet p₁))
    {ε : ℝ → ℝ} (hε : ContinuousOn ε (Icc (0 : ℝ) 1))
    (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t) :
    Bornology.IsBounded (⋃ t ∈ Icc (0 : ℝ) 1, rzSet (rzIteratedHomotopy p₀ p₁ ε t)) := by
  classical
  by_contra hunbdd
  have hex : ∀ m : ℕ, ∃ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ rzSet (rzIteratedHomotopy p₀ p₁ ε t),
      (m : ℝ) + 1 < ‖x‖ := fun m ↦ by
    by_contra hno; push Not at hno
    refine hunbdd ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨(m : ℝ) + 1, fun x hx ↦ ?_⟩)
    rcases mem_iUnion₂.mp hx with ⟨t, ht, hxt⟩
    rw [Metric.mem_closedBall, dist_zero_right]; exact hno t ht x hxt
  choose t_seq ht_seq x_seq hx_mem hx_norm using hex
  let u_seq : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ ‖x_seq m‖⁻¹ • x_seq m
  have hu_sph : ∀ m : ℕ, u_seq m ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun m ↦ by
    have hpos : 0 < ‖x_seq m‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := hx_norm m; rw [h0, norm_zero] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
      inv_mul_cancel₀ hpos.ne']
  obtain ⟨⟨tStar, uStar⟩, ⟨htStar, huStar⟩, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_Icc.prod (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).tendsto_subseq
      (x := fun m ↦ (t_seq m, u_seq m)) fun m ↦ ⟨ht_seq m, hu_sph m⟩
  have huStar_ne : uStar.ofLp ≠ 0 := fun h0 ↦ by
    have hu0 : uStar = 0 := by ext i; exact congr_fun h0 i
    rw [hu0, Metric.mem_sphere, dist_zero_right, norm_zero] at huStar
    exact one_ne_zero huStar.symm
  rcases (MvPolynomial.isBounded_rigidlyConvexSet_iff
      (isRealZero_rzIteratedHomotopy hp₀ hp₁ hε0 hε1 hε_pos htStar)).mp
      (isBounded_rzSet_iff.mp (isBounded_rzSet_rzIteratedHomotopy hp₀ hp₁ hb₀ hb₁ hε0 hε1 hε_pos
        htStar)) uStar.ofLp huStar_ne with ⟨s₀, hs₀_pos, hs₀_root⟩
  have hev_root := rouche_rayPoly_root_near hp₀ hp₁ hε hε0 hε1 hε_pos
    (fun m ↦ ht_seq (φ m)) htStar (continuous_fst.continuousAt.tendsto.comp hφ_tend)
    (continuous_snd.continuousAt.tendsto.comp hφ_tend) (half_pos hs₀_pos) hs₀_root.eq_zero
  have hev_big : ∀ᶠ m in atTop, (3 * s₀ / 2 : ℝ) < ‖x_seq (φ m)‖ :=
    (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ_mono.tendsto_atTop).eventually
      (eventually_gt_atTop (3 * s₀ / 2))).mono fun m hm ↦ by
      dsimp only [Function.comp_apply] at hm
      exact hm.trans (lt_trans (by linarith) (hx_norm (φ m)))
  obtain ⟨m, ⟨w, hw_abs, hw0⟩, hm_big⟩ := (hev_root.and hev_big).exists
  rw [abs_sub_lt_iff] at hw_abs
  have hnorm_pos : 0 < ‖x_seq (φ m)‖ := lt_trans (by linarith) hm_big
  have hu_eq : (w / ‖x_seq (φ m)‖) • (x_seq (φ m)).ofLp = w • (u_seq (φ m)).ofLp := by
    ext i; simp only [u_seq, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    field_simp [hnorm_pos.ne']
  refine MvPolynomial.mem_rigidlyConvexSet_iff.mp (mem_rzSet_iff.mp (hx_mem (φ m)))
    (w / ‖x_seq (φ m)‖) ⟨div_nonneg (by linarith) hnorm_pos.le,
      (div_lt_one hnorm_pos).mpr (by linarith)⟩ ?_
  rw [MvPolynomial.eval_rayPoly, hu_eq, ← MvPolynomial.eval_rayPoly]; exact hw0

private lemma tendsto_one_div_add_two' :
    Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ by
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Cluster-point optimality at `t = 1⁻` for `rzIteratedHomotopy`: any bounded trajectory `a`
tracking maximizers of `f` on `rzSet (rzIteratedHomotopy p₀ p₁ ε t)` for `t ∈ [0, 1)` admits
a `𝓝[<] 1` cluster point, and every such cluster point lies in `rzSet p₁` and maximizes `f`
on `rzSet p₁`. -/
theorem clusterPt_rzIteratedHomotopy_one {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsRealZero) (hp₁ : p₁.IsRealZero)
    (hb₀ : Bornology.IsBounded (rzSet p₀)) (hb₁ : Bornology.IsBounded (rzSet p₁))
    {ε : ℝ → ℝ} (hε : ContinuousOn ε (Icc (0 : ℝ) 1))
    (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {a : ℝ → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ t ∈ Ico (0 : ℝ) 1,
      a t ∈ rzSet (rzIteratedHomotopy p₀ p₁ ε t) ∧
        IsMaxOn f (rzSet (rzIteratedHomotopy p₀ p₁ ε t)) (a t)) :
    Bornology.IsBounded (a '' Ico (0 : ℝ) 1) ∧
      (∃ a₁ ∈ rzSet p₁, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a) ∧
      (∀ a₁, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a → a₁ ∈ rzSet p₁ ∧ IsMaxOn f (rzSet p₁) a₁) := by
  have hbdd : Bornology.IsBounded (a '' Ico (0 : ℝ) 1) :=
    (isBounded_iUnion_rzSet_rzIteratedHomotopy hp₀ hp₁ hb₀ hb₁ hε hε0 hε1 hε_pos).subset
      (by rintro _ ⟨t, ht, rfl⟩; exact mem_iUnion₂.mpr ⟨t, Ico_subset_Icc_self ht, (ha t ht).1⟩)
  have hneBot : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
  let D : ℕ := p₀.totalDegree + p₁.totalDegree
  have hcl_opt : ∀ a₁, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a →
      a₁ ∈ rzSet p₁ ∧ IsMaxOn f (rzSet p₁) a₁ := fun a₁ hcl ↦ by
    have ha₁_mem : a₁ ∈ rzSet p₁ := by
      by_contra hnot
      rw [mem_rzSet_iff, MvPolynomial.mem_rigidlyConvexSet_iff] at hnot; push Not at hnot
      rcases hnot with ⟨s₀, hs₀, hs₀_zero⟩
      have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 fun h0 ↦ by
        rw [← h0, MvPolynomial.eval_rayPoly, zero_smul] at hs₀_zero
        exact hp₁.eval_zero_pos.ne' hs₀_zero
      let r : ℝ := min (s₀ / 2) ((1 - s₀) / 2)
      have hex_seq : ∀ m : ℕ, ∃ t ∈ Ioo (max (0 : ℝ) (1 - 1 / ((m : ℝ) + 2))) 1,
          dist (a t) a₁ < 1 / ((m : ℝ) + 1) := fun m ↦ by
        have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
        have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (max (0 : ℝ) (1 - 1 / ((m : ℝ) + 2))) 1 :=
          Ioo_mem_nhdsLT (max_lt zero_lt_one (by linarith))
        have h2 : ∃ᶠ t in 𝓝[<] (1 : ℝ), dist (a t) a₁ < 1 / ((m : ℝ) + 1) :=
          (mapClusterPt_iff_frequently.mp hcl) _ (ball_mem_nhds a₁ (by positivity))
        exact (h1.and_frequently h2).exists
      choose t_seq ht_seq ha_dist using hex_seq
      have ht_Ioo : ∀ m, t_seq m ∈ Ioo (0 : ℝ) 1 := fun m ↦
        ⟨(le_max_left _ _).trans_lt (ht_seq m).1, (ht_seq m).2⟩
      obtain ⟨m, w, hw_abs, hw0⟩ := (rouche_rayPoly_root_near hp₀ hp₁ hε hε0 hε1 hε_pos
        (fun m ↦ Ioo_subset_Icc_self (ht_Ioo m)) (right_mem_Icc.mpr zero_le_one)
        (tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (ht_seq m).2), neg_sub]
          linarith [(ht_seq m).1, le_max_right (0 : ℝ) (1 - 1 / ((m : ℝ) + 2))])
          tendsto_one_div_add_two')
        (tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
          (fun m ↦ (ha_dist m).le) tendsto_one_div_add_atTop_nhds_zero_nat)
        (lt_min (half_pos hs₀_pos) (half_pos (sub_pos.mpr hs₀.2))) (by
          rw [rzIteratedHomotopy_one p₀ p₁ hε1, MvPolynomial.rayPoly_C_mul, Polynomial.eval_mul,
            hs₀_zero, mul_zero])).exists
      rw [abs_sub_lt_iff] at hw_abs
      exact MvPolynomial.mem_rigidlyConvexSet_iff.mp
        (mem_rzSet_iff.mp (ha (t_seq m) (Ioo_subset_Ico_self (ht_Ioo m))).1) w
        ⟨by linarith [hw_abs.2, min_le_left (s₀ / 2) ((1 - s₀) / 2)],
          by linarith [hw_abs.1, min_le_right (s₀ / 2) ((1 - s₀) / 2)]⟩ hw0
    refine ⟨ha₁_mem, isMaxOn_iff.mpr fun y hy ↦ ?_⟩
    have hy_le : ∀ m : ℕ, f ((1 - (1 : ℝ) / ((m : ℝ) + 2)) • y) ≤ f a₁ := fun m ↦ by
      let η : ℝ := 1 / ((m : ℝ) + 2)
      have hη_pos : 0 < η := by positivity
      have hη_lt1 : η < 1 := by rw [div_lt_one (by positivity)]; linarith
      let ym : EuclideanSpace ℝ (Fin n) := (1 - η) • y
      have hym_open : ym.ofLp ∈ MvPolynomial.openRigidlyConvexSet p₁ := by
        rw [MvPolynomial.mem_openRigidlyConvexSet_iff]; intro s hs
        rw [MvPolynomial.eval_rayPoly, WithLp.ofLp_smul, smul_smul, ← MvPolynomial.eval_rayPoly]
        exact (MvPolynomial.mem_rigidlyConvexSet_iff.mp (mem_rzSet_iff.mp hy)) (s * (1 - η))
          ⟨mul_nonneg hs.1 (sub_pos.mpr hη_lt1).le,
            by nlinarith [hs.1, hs.2, hη_pos, hη_lt1]⟩
      let c_k : ℕ → ℝ → ℝ := fun k t ↦
        (MvPolynomial.rayPoly (rzIteratedHomotopy p₀ p₁ ε t) ym.ofLp).coeff k
      let P₀ : Polynomial ℝ := MvPolynomial.rayPoly (rzIteratedHomotopy p₀ p₁ ε 1) ym.ofLp
      obtain ⟨sMin, hsMin, hmin⟩ := isCompact_Icc.exists_isMinOn
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ P₀.continuous.norm.continuousOn
      have hm₀_pos : 0 < |P₀.eval sMin| := by
        dsimp [P₀]; rw [rzIteratedHomotopy_one p₀ p₁ hε1, MvPolynomial.rayPoly_C_mul,
          Polynomial.eval_mul, Polynomial.eval_C, abs_pos]
        exact mul_ne_zero hp₀.eval_zero_pos.ne'
          ((MvPolynomial.mem_openRigidlyConvexSet_iff.mp hym_open) sMin hsMin)
      have hc_tend : Tendsto
          (fun t ↦ ∑ k ∈ Finset.range (D + 1), |c_k k t - c_k k 1|) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        rw [show (0 : ℝ) = ∑ _k ∈ Finset.range (D + 1), (0 : ℝ) by simp]
        refine tendsto_finsetSum _ fun k _ ↦ ?_
        have hcwa := (continuousOn_coeff_rayPoly_rzIteratedHomotopy p₀ p₁ hε hε0 hε1 hε_pos k).comp
          (continuous_id.prodMk continuous_const).continuousOn
          fun t (ht : t ∈ Icc 0 1) ↦ ⟨ht, mem_univ ym⟩
        have hlim : Tendsto (fun t ↦ c_k k t) (𝓝[<] (1 : ℝ)) (𝓝 (c_k k 1)) :=
          (hcwa 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp <|
            tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
              Filter.mem_of_superset (Ico_mem_nhdsLT zero_lt_one) Ico_subset_Icc_self⟩
        simpa only [Real.norm_eq_abs, sub_self, abs_zero] using (hlim.sub_const (c_k k 1)).norm
      have hdeg_lt : ∀ t ∈ Icc (0 : ℝ) 1,
          (MvPolynomial.rayPoly (rzIteratedHomotopy p₀ p₁ ε t) ym.ofLp).natDegree < D + 1 :=
        fun t ht ↦ Nat.lt_succ_of_le ((natDegree_rayPoly_le_totalDegree' _ _).trans
          (totalDegree_rzIteratedHomotopy_le p₀ p₁ hε0 hε1 hε_pos ht))
      have hev_ym : ∀ᶠ t in 𝓝[<] (1 : ℝ), ym ∈ rzSet (rzIteratedHomotopy p₀ p₁ ε t) := by
        filter_upwards [hc_tend.eventually (Iio_mem_nhds hm₀_pos),
          Ico_mem_nhdsLT zero_lt_one] with t ht_err ht_Ico
        rw [mem_rzSet_iff, MvPolynomial.mem_rigidlyConvexSet_iff]; intro s hs hzero
        have hsum : P₀.eval s = ∑ k ∈ Finset.range (D + 1), (c_k k 1 - c_k k t) * s ^ k := by
          rw [← sub_zero (P₀.eval s), ← hzero,
            Polynomial.eval_eq_sum_range' (hdeg_lt 1 (right_mem_Icc.mpr zero_le_one)),
            Polynomial.eval_eq_sum_range' (hdeg_lt t (Ico_subset_Icc_self ht_Ico)),
            ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by dsimp [c_k, P₀]; ring
        have hle : |P₀.eval s| ≤ ∑ k ∈ Finset.range (D + 1), |c_k k t - c_k k 1| := by
          rw [hsum]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_sub_comm, abs_pow, abs_of_nonneg hs.1]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hs.1 hs.2.le)
        exact not_le_of_gt ht_err ((isMinOn_iff.mp hmin s (Ico_subset_Icc_self hs)).trans hle)
      by_contra hlt; push Not at hlt
      have hf_ev : ∀ᶠ t in 𝓝[<] (1 : ℝ), f ym ≤ f (a t) := by
        filter_upwards [hev_ym, Ioo_mem_nhdsLT zero_lt_one] with t htym ht01
        exact (ha t (Ioo_subset_Ico_self ht01)).2 htym
      obtain ⟨t, ht1, ht2⟩ := (hf_ev.and_frequently ((mapClusterPt_iff_frequently.mp hcl)
        {x | f x < f ym} ((isOpen_lt f.continuous continuous_const).mem_nhds hlt))).exists
      exact not_lt_of_ge ht1 ht2
    exact le_of_tendsto (f.continuous.continuousAt.tendsto.comp <| by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ)).sub tendsto_one_div_add_two').smul_const y))
      (Eventually.of_forall hy_le)
  refine ⟨hbdd, ?_, hcl_opt⟩
  have hmap_cl : Filter.map a (𝓝[<] (1 : ℝ)) ≤ 𝓟 (closure (a '' Ico (0 : ℝ) 1)) :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr <|
      Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦
        subset_closure ⟨t, Ioo_subset_Ico_self ht, rfl⟩)
  obtain ⟨a₁, _, hcl⟩ := (Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure, hbdd.closure⟩).exists_mapClusterPt hmap_cl
  exact ⟨a₁, (hcl_opt a₁ hcl).1, hcl⟩

/-- Convergence of an optimal trajectory of `rzIteratedHomotopy` as `t → 1⁻` when `rzSet p₁`
has a unique maximizer `a₁` of `f`. -/
theorem tendsto_rzIteratedHomotopy_one {n : ℕ} {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsRealZero) (hp₁ : p₁.IsRealZero)
    (hb₀ : Bornology.IsBounded (rzSet p₀)) (hb₁ : Bornology.IsBounded (rzSet p₁))
    {ε : ℝ → ℝ} (hε : ContinuousOn ε (Icc (0 : ℝ) 1))
    (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {a : ℝ → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ t ∈ Ico (0 : ℝ) 1,
      a t ∈ rzSet (rzIteratedHomotopy p₀ p₁ ε t) ∧
        IsMaxOn f (rzSet (rzIteratedHomotopy p₀ p₁ ε t)) (a t))
    {a₁ : EuclideanSpace ℝ (Fin n)}
    (huniq : ∀ y ∈ rzSet p₁, IsMaxOn f (rzSet p₁) y → y = a₁) :
    Tendsto a (𝓝[<] (1 : ℝ)) (𝓝 a₁) := by
  obtain ⟨hbdd, _, hcl⟩ :=
    clusterPt_rzIteratedHomotopy_one hp₀ hp₁ hb₀ hb₁ hε hε0 hε1 hε_pos f ha
  rw [Filter.tendsto_def]; intro U hU_nhds; by_contra hU_not
  obtain ⟨V, hVU, hV_open, ha₁V⟩ := _root_.mem_nhds_iff.mp hU_nhds
  let G : Filter ℝ := 𝓝[<] (1 : ℝ) ⊓ 𝓟 (a ⁻¹' Vᶜ)
  have hG_ne : G.NeBot := Filter.inf_principal_neBot_iff.mpr fun s hs ↦ by
    by_contra hdisj; exact hU_not (Filter.mem_of_superset hs fun t hts ↦
      hVU (by by_contra htV; exact hdisj ⟨t, hts, htV⟩))
  have hmap_pre : a ⁻¹' closure (a '' Ico (0 : ℝ) 1) ∈ 𝓝[<] (1 : ℝ) :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦
      subset_closure ⟨t, Ioo_subset_Ico_self ht, rfl⟩
  have hmapG : Filter.map a G ≤ 𝓟 (closure (a '' Ico (0 : ℝ) 1) ∩ Vᶜ) :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr
      (Filter.inter_mem (Filter.mem_inf_of_left hmap_pre)
        (Filter.mem_inf_of_right (Filter.mem_principal_self _))))
  obtain ⟨b, ⟨_, hb_nV⟩, hb_cl⟩ :=
    ((Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hbdd.closure⟩).inter_right
      hV_open.isClosed_compl).exists_mapClusterPt hmapG
  have hb_cl1 := hb_cl.mono (Filter.map_mono inf_le_left)
  exact hb_nV ((huniq b (hcl b hb_cl1).1 (hcl b hb_cl1).2) ▸ ha₁V)

/-! ### 4. Reparametrization Regularity and Global `[0, 1)` ODE Solution -/

private lemma rayPoly_pos_on_Ico' {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsRealZero) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ rzSet p)
    {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    0 < (MvPolynomial.rayPoly p x.ofLp).eval s := by
  have hx' := MvPolynomial.mem_rigidlyConvexSet_iff.mp (mem_rzSet_iff.mp hx)
  by_contra hle; push Not at hle
  rcases intermediate_value_Icc' hs.1 (MvPolynomial.rayPoly p x.ofLp).continuous.continuousOn
      ⟨(lt_of_le_of_ne hle (hx' s hs)).le, by simpa using hp.eval_zero_pos.le⟩ with ⟨c, hc, hc0⟩
  exact hx' c ⟨hc.1, lt_of_le_of_lt hc.2 hs.2⟩ hc0

private lemma rayPoly_deriv_ne_zero_of_isRoot {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsSmoothRealZero) {x : Fin n → ℝ} (hx : x ≠ 0) {s₀ : ℝ}
    (hroot : (MvPolynomial.rayPoly p x).IsRoot s₀) :
    (MvPolynomial.rayPoly p x).derivative.eval s₀ ≠ 0 := fun hd0 ↦ by
  have hdeg : 0 < (MvPolynomial.rayPoly p x).natDegree := by
    by_contra h0; push Not at h0
    have heq := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
    have e0 := congrArg (Polynomial.eval 0) heq
    have e1 := congrArg (Polynomial.eval s₀) heq
    rw [MvPolynomial.eval_rayPoly, zero_smul, Polynomial.eval_C] at e0
    rw [hroot.eq_zero, Polynomial.eval_C] at e1
    linarith [hp.isRealZero.eval_zero_pos]
  have hm := (Polynomial.rootMultiplicity_pos (Polynomial.derivative_ne_zero.mpr hdeg.ne')).mpr hd0
  rw [Polynomial.rootMultiplicity_derivative_of_isRoot hroot] at hm
  have hsm := (MvPolynomial.isSmoothRealZero_iff.mp hp).2 x hx s₀; omega

private lemma rayPoly_deriv_one_neg' {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsSmoothRealZero) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ rzSet p) (hx0 : rzPolyFun p x = 0) :
    (MvPolynomial.rayPoly p x.ofLp).derivative.eval 1 < 0 := by
  rw [rzPolyFun_apply] at hx0
  have hx_ne : x.ofLp ≠ 0 := fun h0 ↦ hp.isRealZero.eval_zero_pos.ne' (h0 ▸ hx0)
  have hroot1 : (MvPolynomial.rayPoly p x.ofLp).IsRoot 1 := by simp [Polynomial.IsRoot, hx0]
  have hle : (MvPolynomial.rayPoly p x.ofLp).derivative.eval 1 ≤ 0 := by
    have : (𝓝[<] (0 : ℝ)).NeBot := nhdsLT_neBot (0 : ℝ)
    refine le_of_tendsto (x := 𝓝[<] (0 : ℝ))
      (((MvPolynomial.rayPoly p x.ofLp).hasDerivAt 1).tendsto_slope_zero.mono_left
        (nhdsLT_le_nhdsNE (0 : ℝ))) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with t ht
    have hpos := rayPoly_pos_on_Ico' hp.isRealZero hx (s := 1 + t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [smul_eq_mul, hroot1.eq_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht.2.le) hpos.le
  exact lt_of_le_of_ne hle (rayPoly_deriv_ne_zero_of_isRoot hp hx_ne hroot1)

private lemma isRegularHomotopy_of_isSmoothRealZero {n : ℕ} {q : ℝ → MvPolynomial (Fin n) ℝ}
    (hq_sm : ∀ t ∈ Icc (0 : ℝ) 1, (q t).IsSmoothRealZero)
    (hq_c1 : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ rzPolyFun (q t) x)
      (Icc (0 : ℝ) 1 ×ˢ univ)) :
    IsRegularHomotopy (fun t ↦ rzSet (q t)) (fun t x ↦ rzPolyFun (q t) x) := by
  set C : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun t ↦ rzSet (q t)
  set P : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ rzPolyFun (q t) x
  rw [isRegularHomotopy_iff]
  refine ⟨(isSmoothDescriptionHomotopy_iff C P).mpr
    ⟨hq_c1, fun t ht ↦ isSmoothDescription_rzSet (hq_sm t ht)⟩,
    fun tStar htStar δ hδ a ha_c1 ha_star ha_zero ↦ ?_⟩
  set I : Set ℝ := Icc (tStar - δ) (tStar + δ) ∩ Icc (0 : ℝ) 1
  have hI_sub : I ⊆ Icc (0 : ℝ) 1 := inter_subset_right
  have htStar_I : tStar ∈ I := ⟨⟨by linarith, by linarith⟩, htStar⟩
  have : PreconnectedSpace ↥I := Subtype.preconnectedSpace
    ((convex_Icc _ _).inter (convex_Icc 0 1)).ordConnected.isPreconnected
  have ha_cont : Continuous (fun u : ↥I ↦ a u.1) :=
    ha_c1.continuousOn.comp_continuous continuous_subtype_val fun u ↦ u.2
  have ha_eval : ∀ u : ↥I, MvPolynomial.eval (a u.1).ofLp (q u.1) = 0 :=
    fun u ↦ by simpa [P, rzPolyFun_apply] using ha_zero u.1 u.2
  have hmem_fr_iff : ∀ u : ↥I, a u.1 ∈ frontier (C u.1) ↔ a u.1 ∈ C u.1 := fun u ↦ by
    have hrz := (hq_sm u.1 (hI_sub u.2)).isRealZero
    rw [frontier, (isClosed_rzSet hrz).closure_eq, Set.mem_sdiff]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hint ↦ ?_⟩⟩
    rw [interior_rzSet hrz, mem_preimage, MvPolynomial.mem_openRigidlyConvexSet_iff] at hint
    exact hint 1 ⟨zero_le_one, le_rfl⟩
      (by rw [MvPolynomial.eval_rayPoly, one_smul]; exact ha_eval u)
  let g : ↥I × ℝ → ℝ := fun us ↦ P us.1.1 (us.2 • a us.1.1)
  have hg_eq : ∀ (u : ↥I) (s : ℝ),
      g (u, s) = (MvPolynomial.rayPoly (q u.1) (a u.1).ofLp).eval s := fun u s ↦ by
    dsimp [g, P]; rw [MvPolynomial.eval_rayPoly, rzPolyFun_apply, WithLp.ofLp_smul]
  have hg_cont : Continuous g := hq_c1.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_snd.smul
      (ha_cont.comp continuous_fst))) fun us ↦ ⟨hI_sub us.1.2, mem_univ _⟩
  let gd : ↥I × ℝ → ℝ := fun us ↦
    (MvPolynomial.rayPoly (q us.1.1) (a us.1.1).ofLp).derivative.eval us.2
  have hgd_cont : Continuous gd := by
    have heq : gd = fun us : ↥I × ℝ ↦ ∑ i : Fin n,
        (a us.1.1).ofLp i * (∇ (P us.1.1) (us.2 • a us.1.1)).ofLp i := by
      ext us; dsimp [gd, P]; rw [MvPolynomial.eval_derivative_rayPoly]
      simp only [rzPolyFun_def, MvPolynomial.gradient_eval_ofLp_apply, WithLp.ofLp_smul]
    rw [heq]; refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ha_cont.comp continuous_fst)).mul
      ((contDiffOn_uncurry_gradient_coord (m := 0) hq_c1 i).continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_snd.smul (ha_cont.comp continuous_fst)))
        fun us ↦ ⟨hI_sub us.1.2, mem_univ _⟩)
  set J : Set ↥I := {u : ↥I | a u.1 ∈ C u.1}
  have hJ_closed : IsClosed J := by
    rw [← closure_subset_iff_isClosed]; intro u₀ hu₀; change a u₀.1 ∈ C u₀.1
    have hsm₀ := hq_sm u₀.1 (hI_sub u₀.2); have hrz₀ := hsm₀.isRealZero
    have hnn : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ g (u₀, s) := fun s hs ↦
      closure_minimal (fun u hu ↦ by
        dsimp; rw [hg_eq]
        exact (rayPoly_pos_on_Ico' (hq_sm u.1 (hI_sub u.2)).isRealZero hu hs).le)
        (isClosed_le continuous_const (hg_cont.comp (continuous_id.prodMk continuous_const))) hu₀
    rw [mem_rzSet_iff, MvPolynomial.mem_rigidlyConvexSet_iff]; intro s₀ hs₀ hzero
    rcases eq_or_lt_of_le hs₀.1 with rfl | hs₀_pos
    · rw [MvPolynomial.eval_rayPoly, zero_smul] at hzero; exact hrz₀.eval_zero_pos.ne' hzero
    have ha_ne : (a u₀.1).ofLp ≠ 0 := fun h0 ↦ hrz₀.eval_zero_pos.ne'
      (by simpa [h0, MvPolynomial.eval_rayPoly] using ha_eval u₀)
    have hmin : IsLocalMin (fun s ↦ (MvPolynomial.rayPoly (q u₀.1) (a u₀.1).ofLp).eval s) s₀ :=
      Filter.eventually_of_mem (Ioo_mem_nhds hs₀_pos hs₀.2) fun s hs ↦ by
        simpa [hzero, hg_eq] using hnn s (Ioo_subset_Ico_self hs)
    exact rayPoly_deriv_ne_zero_of_isRoot hsm₀ ha_ne hzero
      (hmin.hasDerivAt_eq_zero ((MvPolynomial.rayPoly (q u₀.1) (a u₀.1).ofLp).hasDerivAt s₀))
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_mem_nhds]; intro u₀ hu₀
    have hsm₀ := hq_sm u₀.1 (hI_sub u₀.2)
    rcases mem_nhds_prod_iff.mp ((isOpen_lt hgd_cont continuous_const).mem_nhds
        (rayPoly_deriv_one_neg' hsm₀ hu₀ (ha_zero u₀.1 u₀.2))) with ⟨U₁, hU₁, V₁, hV₁, hUV₁⟩
    rcases Metric.mem_nhds_iff.mp hV₁ with ⟨r, hr_pos, hr_ball⟩
    let η : ℝ := max (1 / 2) (1 - r / 2)
    have hη_lt1 : η < 1 := max_lt (by norm_num) (by linarith)
    have hIcc_ball : Icc η 1 ⊆ V₁ := fun s hs ↦ hr_ball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      linarith [le_max_right (1 / 2) (1 - r / 2), hs.1]
    have hU₂ : ∀ᶠ u in 𝓝 u₀, ∀ s ∈ Icc (0 : ℝ) η, 0 < g (u, s) := by
      refine isCompact_Icc.induction_on (Eventually.of_forall fun _ _ h ↦ h.elim)
        (fun _ _ hst hs ↦ hs.mono fun u hu s hs' ↦ hu s (hst hs'))
        (fun _ _ hs ht ↦ (hs.and ht).mono fun u ⟨h1, h2⟩ s hs' ↦ hs'.elim (h1 s) (h2 s))
        fun s hs ↦ ?_
      have hpos_s : 0 < g (u₀, s) := by
        rw [hg_eq]; exact rayPoly_pos_on_Ico' hsm₀.isRealZero hu₀ ⟨hs.1, lt_of_le_of_lt hs.2 hη_lt1⟩
      rcases mem_nhds_prod_iff.mp ((isOpen_lt continuous_const hg_cont).mem_nhds hpos_s) with
        ⟨U', hU', V', hV', hsub'⟩
      exact ⟨V', mem_nhdsWithin_of_mem_nhds hV',
        Filter.eventually_of_mem hU' fun u hu s' hs' ↦ hsub' ⟨hu, hs'⟩⟩
    filter_upwards [hU₁, hU₂] with u hu₁ hu₂
    rw [Set.mem_ofPred_eq, mem_rzSet_iff, MvPolynomial.mem_rigidlyConvexSet_iff]; intro s hs
    rw [← hg_eq]
    rcases le_or_gt s η with hle_η | hgt_η
    · exact (hu₂ s ⟨hs.1, hle_η⟩).ne'
    · let q_u := MvPolynomial.rayPoly (q u.1) (a u.1).ofLp
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ q_u.eval τ)
        (fun τ ↦ q_u.derivative.eval τ) hs.2 q_u.continuous.continuousOn
        fun τ _ ↦ q_u.hasDerivAt τ
      have hder_neg : q_u.derivative.eval c < 0 := Set.mem_ofPred_eq.mp
        (hUV₁ (mk_mem_prod hu₁ (hIcc_ball ⟨le_trans hgt_η.le hc.1.le, hc.2.le⟩)))
      have hq1 : q_u.eval 1 = 0 := by
        rw [MvPolynomial.eval_rayPoly, one_smul]; exact ha_eval u
      rw [hq1, zero_sub, neg_div] at hslope
      have hpos_s : 0 < q_u.eval s :=
        (div_pos_iff_of_pos_right (sub_pos.mpr hs.2)).mp (by linarith)
      rw [hg_eq]; exact hpos_s.ne'
  have hJ_univ : J = univ := (isClopen_iff.mp ⟨hJ_closed, hJ_open⟩).resolve_left
    (nonempty_iff_ne_empty.mp ⟨⟨tStar, htStar_I⟩, (hmem_fr_iff ⟨tStar, htStar_I⟩).mp ha_star⟩)
  intro t ht
  have hmem : (⟨t, ht⟩ : ↥I) ∈ J := by rw [hJ_univ]; exact mem_univ _
  exact (hmem_fr_iff ⟨t, ht⟩).mpr hmem

private lemma mul_mem_Icc_unit {T s : ℝ} (hT : T ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    T * s ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hT.1 hs.1, by nlinarith [hT.1, hT.2, hs.1, hs.2]⟩

private lemma mul_mem_Ico_unit {T s : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    T * s ∈ Ico (0 : ℝ) 1 := ⟨mul_nonneg hT.1.le hs.1, by nlinarith [hT.1, hT.2, hs.1, hs.2]⟩

/-- Regularity of the `[0, T]` reparametrization `s ↦ rzIteratedHomotopy p₀ p₁ ε (T * s)` for
any `T ∈ (0, 1)`, even when `p₁` is only real-zero (not smooth). -/
theorem isRegularHomotopy_rzIteratedHomotopy_reparam {n : ℕ}
    {p₀ p₁ : MvPolynomial (Fin n) ℝ} (hp₀ : p₀.IsSmoothRealZero) (hp₁ : p₁.IsRealZero)
    {ε : ℝ → ℝ} (hε : ContDiffOn ℝ 1 ε (Icc (0 : ℝ) 1)) (hε0 : ε 0 = 0) (hε1 : ε 1 = 0)
    (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t) {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) :
    IsRegularHomotopy (fun s ↦ rzSet (rzIteratedHomotopy p₀ p₁ ε (T * s)))
      (fun s x ↦ rzPolyFun (rzIteratedHomotopy p₀ p₁ ε (T * s)) x) :=
  isRegularHomotopy_of_isSmoothRealZero
    (fun _ hs ↦ isSmoothRealZero_rzIteratedHomotopy_Ico hp₀ hp₁ hε0 hε_pos (mul_mem_Ico_unit hT hs))
    ((contDiffOn_rzPolyFun_rzIteratedHomotopy p₀ p₁ hε hε0 hε1 hε_pos).comp
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun ⟨_, _⟩ h ↦ ⟨mul_mem_Icc_unit (Ioo_subset_Icc_self hT) h.1, mem_univ _⟩)

private lemma derivWithin_comp_mul_left_Icc {g : ℝ → ℝ} {T s : ℝ}
    (hT : T ∈ Ioo (0 : ℝ) 1) (hg : ContDiffOn ℝ 1 g (Icc (0 : ℝ) 1)) (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun τ ↦ g (T * τ)) (Icc 0 1) s = T * derivWithin g (Icc 0 1) (T * s) := by
  have hcomp := (((hg (T * s) (mul_mem_Icc_unit (Ioo_subset_Icc_self hT)
    hs)).differentiableWithinAt one_ne_zero).hasDerivWithinAt.comp s
    (((hasDerivAt_id' s).const_mul T).congr_deriv (mul_one T)).hasDerivWithinAt
    (fun _ hτ ↦ mul_mem_Icc_unit (Ioo_subset_Icc_self hT) hτ)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs)
  rwa [mul_comm] at hcomp

private lemma linearHomotopyMatrix_reparam {n : ℕ} (k : Fin n)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (P : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (T s : ℝ) :
    linearHomotopyMatrix k f (fun τ y ↦ P (T * τ) y) x s =
      linearHomotopyMatrix k f P x (T * s) := by
  ext r c; simp only [linearHomotopyMatrix_apply, homotopyMatrix_apply]

private lemma linearHomotopyRhs_reparam {n : ℕ} (k : Fin n)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) {P : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hP_c3 : ContDiffOn ℝ 3 (Function.uncurry P) (Icc (0 : ℝ) 1 ×ˢ univ))
    {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin n))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    linearHomotopyRhs k f (fun τ y ↦ P (T * τ) y) x s =
      T • linearHomotopyRhs k f P x (T * s) := by
  have hgrad_c1 : ∀ j : Fin n,
      ContDiffOn ℝ 1 (fun τ ↦ (∇ (P τ) x).ofLp j) (Icc (0 : ℝ) 1) := fun j ↦
    (contDiffOn_uncurry_gradient_coord (m := 1) (hP_c3.of_le (by norm_num)) j).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun τ hτ ↦ ⟨hτ, mem_univ x⟩
  have hgQ : ∀ i : Fin n,
      ContDiffOn ℝ 1 (fun τ ↦ parallelQ k i f (P τ) x) (Icc (0 : ℝ) 1) := fun i ↦ by
    rw [show (fun τ ↦ parallelQ k i f (P τ) x) = fun τ ↦
      (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) x).ofLp k * (∇ (P τ) x).ofLp i -
        (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) x).ofLp i * (∇ (P τ) x).ofLp k from
      funext fun τ ↦ parallelQ_apply k i f (P τ) x]
    exact (contDiffOn_const.mul (hgrad_c1 i)).sub (contDiffOn_const.mul (hgrad_c1 k))
  ext r; simp only [linearHomotopyRhs_apply, homotopyRhs_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · exact derivWithin_comp_mul_left_Icc hT ((hP_c3.of_le (by norm_num)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun τ hτ ↦ ⟨hτ, mem_univ x⟩) hs
  · exact derivWithin_comp_mul_left_Icc hT (hgQ _) hs
  · exact derivWithin_comp_mul_left_Icc hT (hgQ _) hs

private lemma reparam_ode_forward {n : ℕ} {k : Fin n} (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {P : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hP_c3 : ContDiffOn ℝ 3 (Function.uncurry P) (Icc (0 : ℝ) 1 ×ˢ univ))
    {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1) {J : Set ℝ} (hTIcc : Icc 0 T ⊆ J)
    {b : ℝ → EuclideanSpace ℝ (Fin n)} (hb_c1 : ContDiffOn ℝ 1 b J)
    (hb_ode : ∀ t ∈ J,
      linearHomotopyMatrix k f P (b t) t *ᵥ (derivWithin b J t).ofLp +
        linearHomotopyRhs k f P (b t) t = 0) :
    ContDiffOn ℝ 1 (fun s ↦ b (T * s)) (Icc (0 : ℝ) 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        linearHomotopyMatrix k f (fun τ y ↦ P (T * τ) y) (b (T * s)) s *ᵥ
          (derivWithin (fun τ ↦ b (T * τ)) (Icc 0 1) s).ofLp +
        linearHomotopyRhs k f (fun τ y ↦ P (T * τ) y) (b (T * s)) s = 0 := by
  have hmap : MapsTo (fun s : ℝ ↦ T * s) (Icc 0 1) J := fun _ hs ↦
    hTIcc ⟨mul_nonneg hT.1.le hs.1, mul_le_of_le_one_right hT.1.le hs.2⟩
  refine ⟨hb_c1.comp (contDiff_const.mul contDiff_id).contDiffOn hmap, fun s hs ↦ ?_⟩
  have hderiv : derivWithin (fun τ ↦ b (T * τ)) (Icc 0 1) s = T • derivWithin b J (T * s) :=
    (((hb_c1 (T * s) (hmap hs)).differentiableWithinAt one_ne_zero).hasDerivWithinAt.scomp s
      (((hasDerivAt_id' s).const_mul T).congr_deriv (mul_one T)).hasDerivWithinAt hmap).derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)
  rw [hderiv, WithLp.ofLp_smul, linearHomotopyRhs_reparam k f hP_c3 hT (b (T * s)) hs,
    linearHomotopyMatrix_reparam, mulVec_smul, ← smul_add, hb_ode (T * s) (hmap hs), smul_zero]

private lemma reparam_ode_backward {n : ℕ} {k : Fin n} (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {P : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hP_c3 : ContDiffOn ℝ 3 (Function.uncurry P) (Icc (0 : ℝ) 1 ×ˢ univ))
    {T : ℝ} (hT : T ∈ Ioo (0 : ℝ) 1)
    {aT : ℝ → EuclideanSpace ℝ (Fin n)} (haT_c1 : ContDiffOn ℝ 1 aT (Icc (0 : ℝ) 1))
    (haT_ode : ∀ s ∈ Icc (0 : ℝ) 1,
      linearHomotopyMatrix k f (fun τ y ↦ P (T * τ) y) (aT s) s *ᵥ
        (derivWithin aT (Icc 0 1) s).ofLp +
      linearHomotopyRhs k f (fun τ y ↦ P (T * τ) y) (aT s) s = 0) :
    ContDiffOn ℝ 1 (fun t ↦ aT (t / T)) (Icc (0 : ℝ) T) ∧
      ∀ t ∈ Ico (0 : ℝ) T,
        linearHomotopyMatrix k f P (aT (t / T)) t *ᵥ
          (derivWithin (fun τ ↦ aT (τ / T)) (Ico 0 T) t).ofLp +
        linearHomotopyRhs k f P (aT (t / T)) t = 0 := by
  have hmap : MapsTo (fun t : ℝ ↦ t / T) (Icc 0 T) (Icc 0 1) := fun _ ht ↦
    ⟨div_nonneg ht.1 hT.1.le, (div_le_one hT.1).mpr ht.2⟩
  refine ⟨haT_c1.comp (contDiff_id.div_const T).contDiffOn hmap, fun t ht ↦ ?_⟩
  have ht_Icc : t ∈ Icc (0 : ℝ) T := Ico_subset_Icc_self ht
  have hs_Icc : t / T ∈ Icc (0 : ℝ) 1 := hmap ht_Icc
  have hderiv_Icc : derivWithin (fun τ ↦ aT (τ / T)) (Icc 0 T) t =
      T⁻¹ • derivWithin aT (Icc 0 1) (t / T) := by
    have hda := ((haT_c1 (t / T) hs_Icc).differentiableWithinAt one_ne_zero).hasDerivWithinAt
    have hd := (hda.scomp t ((hasDerivAt_id' t).div_const T).hasDerivWithinAt hmap).derivWithin
      (uniqueDiffOn_Icc hT.1 t ht_Icc)
    simpa [Function.comp_def, one_div] using hd
  have hderiv_eq : derivWithin (fun τ ↦ aT (τ / T)) (Ico 0 T) t =
      derivWithin (fun τ ↦ aT (τ / T)) (Icc 0 T) t := by
    rw [show Ico (0 : ℝ) T = Icc 0 T ∩ Iio T from
      Set.ext fun u ↦ ⟨fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩]
    exact derivWithin_inter (isOpen_Iio.mem_nhds ht.2)
  have hrhs := linearHomotopyRhs_reparam k f hP_c3 hT (aT (t / T)) hs_Icc
  rw [mul_div_cancel₀ t hT.1.ne'] at hrhs
  rw [hderiv_eq, hderiv_Icc, WithLp.ofLp_smul,
    show linearHomotopyRhs k f P (aT (t / T)) t =
      T⁻¹ • linearHomotopyRhs k f (fun τ y ↦ P (T * τ) y) (aT (t / T)) (t / T) by
      rw [hrhs, smul_smul, inv_mul_cancel₀ hT.1.ne', one_smul],
    show linearHomotopyMatrix k f P (aT (t / T)) t =
      linearHomotopyMatrix k f (fun τ y ↦ P (T * τ) y) (aT (t / T)) (t / T) by
      rw [linearHomotopyMatrix_reparam, mul_div_cancel₀ t hT.1.ne'],
    mulVec_smul, ← smul_add, haT_ode (t / T) hs_Icc, smul_zero]

/-- Global `[0, 1)` optimal trajectory existence and uniqueness for `rzIteratedHomotopy` without
target smoothness: when `p₀` is smooth real-zero, `p₁` is real-zero, `rzSet p₀` and `rzSet p₁`
are bounded, `ε` is $C^3$ on `[0, 1]` with `ε 0 = ε 1 = 0` and `ε t > 0` on `(0, 1)`, and
`f (EuclideanSpace.single k 1) ≠ 0`, there is a unique `f`-maximizer `a₀ ∈ rzSet p₀` and a unique
$C^1$ trajectory `a` on `[0, 1)` solving the homotopy ODE, tracking the unique `f`-maximizer on
`rzSet (rzIteratedHomotopy p₀ p₁ ε t)`, remaining bounded, and admitting `t → 1⁻` cluster points
that are optimal in `rzSet p₁`. -/
theorem existsUnique_rzIteratedHomotopy_ode_solution {n : ℕ} {k : Fin n}
    {p₀ p₁ : MvPolynomial (Fin n) ℝ}
    (hp₀ : p₀.IsSmoothRealZero) (hp₁ : p₁.IsRealZero)
    (hb₀ : Bornology.IsBounded (rzSet p₀)) (hb₁ : Bornology.IsBounded (rzSet p₁))
    {ε : ℝ → ℝ} (hε_c3 : ContDiffOn ℝ 3 ε (Icc (0 : ℝ) 1))
    (hε0 : ε 0 = 0) (hε1 : ε 1 = 0) (hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t)
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (hfk : f (EuclideanSpace.single k 1) ≠ 0) :
    (∃! x : EuclideanSpace ℝ (Fin n), x ∈ rzSet p₀ ∧ IsMaxOn f (rzSet p₀) x) ∧
    ∀ {a₀ : EuclideanSpace ℝ (Fin n)}, a₀ ∈ rzSet p₀ ∧ IsMaxOn f (rzSet p₀) a₀ →
      ∃ a : ℝ → EuclideanSpace ℝ (Fin n),
        ContDiffOn ℝ 1 a (Ico (0 : ℝ) 1) ∧ a 0 = a₀ ∧
        (∀ t ∈ Ico (0 : ℝ) 1,
          linearHomotopyMatrix k f (fun s x ↦ rzPolyFun (rzIteratedHomotopy p₀ p₁ ε s) x)
            (a t) t *ᵥ (derivWithin a (Ico (0 : ℝ) 1) t).ofLp +
          linearHomotopyRhs k f (fun s x ↦ rzPolyFun (rzIteratedHomotopy p₀ p₁ ε s) x)
            (a t) t = 0) ∧
        (∀ t ∈ Ico (0 : ℝ) 1,
          a t ∈ rzSet (rzIteratedHomotopy p₀ p₁ ε t) ∧
            IsMaxOn f (rzSet (rzIteratedHomotopy p₀ p₁ ε t)) (a t)) ∧
        Bornology.IsBounded (a '' Ico (0 : ℝ) 1) ∧
        (∃ a₁ ∈ rzSet p₁, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a) ∧
        (∀ a₁, MapClusterPt a₁ (𝓝[<] (1 : ℝ)) a → a₁ ∈ rzSet p₁ ∧ IsMaxOn f (rzSet p₁) a₁) ∧
        (∀ b : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 b (Ico (0 : ℝ) 1) → b 0 = a₀ →
          (∀ t ∈ Ico (0 : ℝ) 1,
            linearHomotopyMatrix k f (fun s x ↦ rzPolyFun (rzIteratedHomotopy p₀ p₁ ε s) x)
              (b t) t *ᵥ (derivWithin b (Ico (0 : ℝ) 1) t).ofLp +
            linearHomotopyRhs k f (fun s x ↦ rzPolyFun (rzIteratedHomotopy p₀ p₁ ε s) x)
              (b t) t = 0) →
          EqOn b a (Ico (0 : ℝ) 1)) := by
  classical
  let C : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun t ↦ rzSet (rzIteratedHomotopy p₀ p₁ ε t)
  let P : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ rzPolyFun (rzIteratedHomotopy p₀ p₁ ε t) x
  have hfk_grad : (∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) 0).ofLp k ≠ 0 := by
    have h1 : ⟪∇ (f : EuclideanSpace ℝ (Fin n) → ℝ) 0, EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
        f (EuclideanSpace.single k 1) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply, f.fderiv]
    rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at h1
    rwa [h1]
  have hC0 : C 0 = rzSet p₀ :=
    rzSet_rzIteratedHomotopy_zero p₀ hε0 (by simpa using hp₁.eval_zero_pos)
  refine ⟨existsUnique_isMaxOn_linear (isCompact_rzSet hp₀.isRealZero hb₀)
    (convex_rzSet hp₀.isRealZero) ⟨0, zero_mem_interior_rzSet hp₀.isRealZero⟩
    (isSmoothDescription_rzSet hp₀) (contDiff_rzPolyFun p₀)
    (fun x hx ↦ isStrictlyQuasiConcaveAt_rzPolyFun hp₀ hb₀
      ((isClosed_rzSet hp₀.isRealZero).closure_subset hx.1))
    (fun h0 ↦ hfk (by simp [h0])), fun {a₀} ha₀ ↦ ?_⟩
  have hP_c3 : ContDiffOn ℝ 3 (Function.uncurry P) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    contDiffOn_rzPolyFun_rzIteratedHomotopy p₀ p₁ hε_c3 hε0 hε1 hε_pos
  have hε_c1 : ContDiffOn ℝ 1 ε (Icc (0 : ℝ) 1) := hε_c3.of_le (by norm_num)
  let Tm : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hTm_Ioo : ∀ m : ℕ, Tm m ∈ Ioo (0 : ℝ) 1 := fun m ↦
    ⟨by have : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
        dsimp [Tm]; linarith,
      by dsimp [Tm]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]⟩
  have hTm_strict : StrictMono Tm := fun m₁ m₂ hm ↦ by
    have hm' : (m₁ : ℝ) + 2 < (m₂ : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hm 2
    dsimp [Tm]; linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (m₁ : ℝ) + 2) hm']
  have hsol_ex : ∀ m : ℕ, ∃ aT : ℝ → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 1 aT (Icc (0 : ℝ) 1) ∧ aT 0 = a₀ ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        linearHomotopyMatrix k f (fun τ y ↦ P (Tm m * τ) y) (aT s) s *ᵥ
          (derivWithin aT (Icc 0 1) s).ofLp +
        linearHomotopyRhs k f (fun τ y ↦ P (Tm m * τ) y) (aT s) s = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, aT s ∈ C (Tm m * s) ∧ IsMaxOn f (C (Tm m * s)) (aT s)) ∧
      (∀ b : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 b (Icc (0 : ℝ) 1) → b 0 = a₀ →
        (∀ s ∈ Icc (0 : ℝ) 1,
          linearHomotopyMatrix k f (fun τ y ↦ P (Tm m * τ) y) (b s) s *ᵥ
            (derivWithin b (Icc 0 1) s).ofLp +
          linearHomotopyRhs k f (fun τ y ↦ P (Tm m * τ) y) (b s) s = 0) →
        EqOn b aT (Icc (0 : ℝ) 1)) := fun m ↦ by
    have hC_T : ∀ s ∈ Icc (0 : ℝ) 1, IsCompact (C (Tm m * s)) ∧ Convex ℝ (C (Tm m * s)) ∧
        (interior (C (Tm m * s))).Nonempty := fun s hs ↦ by
      have hTs := mul_mem_Icc_unit (Ioo_subset_Icc_self (hTm_Ioo m)) hs
      have hrz := isRealZero_rzIteratedHomotopy hp₀.isRealZero hp₁ hε0 hε1 hε_pos hTs
      exact ⟨isCompact_rzSet_rzIteratedHomotopy hp₀.isRealZero hp₁ hb₀ hb₁ hε0 hε1 hε_pos hTs,
        convex_rzSet hrz, ⟨0, zero_mem_interior_rzSet hrz⟩⟩
    exact existsUnique_optimal_homotopy_path_Icc hC_T
      (isRegularHomotopy_rzIteratedHomotopy_reparam hp₀ hp₁ hε_c1 hε0 hε1 hε_pos (hTm_Ioo m))
      (hP_c3.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun ⟨_, _⟩ h ↦ ⟨mul_mem_Icc_unit (Ioo_subset_Icc_self (hTm_Ioo m)) h.1, mem_univ _⟩)
      (fun s hs x hx ↦ by
        have hTs := mul_mem_Ico_unit (hTm_Ioo m) hs
        have hsm := isSmoothRealZero_rzIteratedHomotopy_Ico hp₀ hp₁ hε0 hε_pos hTs
        exact isStrictlyQuasiConcaveAt_rzPolyFun hsm
          (isBounded_rzSet_rzIteratedHomotopy hp₀.isRealZero hp₁ hb₀ hb₁ hε0 hε1 hε_pos
            (Ico_subset_Icc_self hTs)) ((isClosed_rzSet hsm.isRealZero).closure_subset hx.1))
      f hfk_grad (by simpa [C, hC0] using ha₀)
  choose sol hsol_c1 hsol_0 hsol_ode hsol_max hsol_uniq using hsol_ex
  let x_m : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun m t ↦ sol m (t / Tm m)
  have hx_m_bw := fun m ↦ reparam_ode_backward f hP_c3 (hTm_Ioo m) (hsol_c1 m) (hsol_ode m)
  have hx_m_max : ∀ m, ∀ t ∈ Icc (0 : ℝ) (Tm m), x_m m t ∈ C t ∧ IsMaxOn f (C t) (x_m m t) :=
    fun m t ht ↦ by
      have hmax := hsol_max m (t / Tm m)
        ⟨div_nonneg ht.1 (hTm_Ioo m).1.le, (div_le_one (hTm_Ioo m).1).mpr ht.2⟩
      rwa [mul_div_cancel₀ t (hTm_Ioo m).1.ne'] at hmax
  have hx_m_zero : ∀ m, x_m m 0 = a₀ := fun m ↦ by simp [x_m, hsol_0 m]
  have hx_m_compat : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ t ∈ Icc (0 : ℝ) (Tm m₁),
      x_m m₂ t = x_m m₁ t := fun {m₁ m₂} hm t ht ↦ by
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · obtain ⟨hfc1, hfode⟩ := reparam_ode_forward f hP_c3 (hTm_Ioo m₁)
        (J := Ico (0 : ℝ) (Tm m₂))
        (fun _ hτ ↦ ⟨hτ.1, hτ.2.trans_lt (hTm_strict hlt)⟩)
        ((hx_m_bw m₂).1.mono Ico_subset_Icc_self) (hx_m_bw m₂).2
      have heq := hsol_uniq m₁ (fun s ↦ x_m m₂ (Tm m₁ * s)) hfc1 (by simp [hx_m_zero m₂]) hfode
      have hs : t / Tm m₁ ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 (hTm_Ioo m₁).1.le, (div_le_one (hTm_Ioo m₁).1).mpr ht.2⟩
      simpa [x_m, mul_div_cancel₀ t (hTm_Ioo m₁).1.ne'] using heq hs
  let m_of : ℝ → ℕ := fun t ↦ Nat.floor (1 / (1 - t))
  have hm_of : ∀ {t : ℝ}, t ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) (Tm (m_of t)) := fun {t} ht ↦ by
    have hrec : 1 / ((m_of t : ℝ) + 2) < 1 - t := by
      simpa using one_div_lt_one_div_of_lt (div_pos one_pos (sub_pos.mpr ht.2))
        ((Nat.lt_floor_add_one _).trans (by linarith))
    exact ⟨ht.1, by dsimp [Tm]; linarith⟩
  let a : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x_m (m_of t) t
  have ha_eqOn : ∀ M : ℕ, EqOn a (x_m M) (Ico (0 : ℝ) (Tm M)) := fun M τ hτ ↦
    (hx_m_compat (le_max_right M (m_of τ)) τ (Ico_subset_Icc_self (hm_of
      ⟨hτ.1, hτ.2.trans (hTm_Ioo M).2⟩))).symm.trans
      (hx_m_compat (le_max_left M (m_of τ)) τ (Ico_subset_Icc_self hτ))
  have ha_nhd : ∀ {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1),
      Ico (0 : ℝ) (Tm (m_of t)) ∈ 𝓝[Ico (0 : ℝ) 1] t := fun {t} ht ↦
    mem_nhdsWithin.mpr ⟨Iio (Tm (m_of t)), isOpen_Iio, (hm_of ht).2, fun _ hu ↦ ⟨hu.2.1, hu.1⟩⟩
  have ha_c1 : ContDiffOn ℝ 1 a (Ico (0 : ℝ) 1) := fun t ht ↦
    (((hx_m_bw (m_of t)).1 t (Ico_subset_Icc_self (hm_of ht))).mono
      Ico_subset_Icc_self).mono_of_mem_nhdsWithin (ha_nhd ht) |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem (ha_nhd ht) fun _ hτ ↦ ha_eqOn (m_of t) hτ)
      (ha_eqOn (m_of t) (hm_of ht))
  have ha_ode : ∀ t ∈ Ico (0 : ℝ) 1,
      linearHomotopyMatrix k f P (a t) t *ᵥ (derivWithin a (Ico (0 : ℝ) 1) t).ofLp +
        linearHomotopyRhs k f P (a t) t = 0 := fun t ht ↦ by
    let M := m_of t; have hM := hm_of ht
    have hderiv_M := (((hx_m_bw M).1 t (Ico_subset_Icc_self hM)).differentiableWithinAt
      one_ne_zero).hasDerivWithinAt.mono Ico_subset_Icc_self
    have hderiv_a := (hderiv_M.mono_of_mem_nhdsWithin (ha_nhd ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (ha_nhd ht) fun _ hτ ↦ ha_eqOn M hτ) (ha_eqOn M hM)
    rw [hderiv_a.derivWithin (uniqueDiffOn_Ico (0 : ℝ) 1 t ht),
      ← hderiv_M.derivWithin (uniqueDiffOn_Ico (0 : ℝ) (Tm M) t hM), ha_eqOn M hM]
    exact (hx_m_bw M).2 t hM
  have ha_max : ∀ t ∈ Ico (0 : ℝ) 1, a t ∈ C t ∧ IsMaxOn f (C t) (a t) := fun t ht ↦ by
    rw [ha_eqOn (m_of t) (hm_of ht)]; exact hx_m_max (m_of t) t (Ico_subset_Icc_self (hm_of ht))
  obtain ⟨hbdd, hcl_ex, hcl_opt⟩ := clusterPt_rzIteratedHomotopy_one hp₀.isRealZero hp₁ hb₀ hb₁
    hε_c1.continuousOn hε0 hε1 hε_pos f ha_max
  refine ⟨a, ha_c1, by rw [ha_eqOn 0 ⟨le_rfl, (hTm_Ioo 0).1⟩, hx_m_zero 0], ha_ode, ha_max,
    hbdd, hcl_ex, hcl_opt, fun b hb_c1 hb0 hb_ode t ht ↦ ?_⟩
  let M := m_of t; have hM := hm_of ht
  obtain ⟨hfc1, hfode⟩ := reparam_ode_forward f hP_c3 (hTm_Ioo M) (J := Ico (0 : ℝ) 1)
    (fun _ hτ ↦ ⟨hτ.1, hτ.2.trans_lt (hTm_Ioo M).2⟩) hb_c1 hb_ode
  have heq := hsol_uniq M (fun s ↦ b (Tm M * s)) hfc1 (by simp [hb0]) hfode
  have hs : t / Tm M ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 (hTm_Ioo M).1.le, (div_le_one (hTm_Ioo M).1).mpr hM.2.le⟩
  have hbt : b t = x_m M t := by simpa [x_m, mul_div_cancel₀ t (hTm_Ioo M).1.ne'] using heq hs
  exact hbt.trans (ha_eqOn M hM).symm

private lemma mem_rzSet_unitSquarePoly_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rzSet MvPolynomial.unitSquarePoly ↔ |x.ofLp 0| ≤ 1 ∧ |x.ofLp 1| ≤ 1 := by
  rw [mem_rzSet_iff, MvPolynomial.mem_rigidlyConvexSet_iff]
  have hev : ∀ s : ℝ, Polynomial.eval s (MvPolynomial.rayPoly MvPolynomial.unitSquarePoly x.ofLp) =
      (1 - (s * x.ofLp 0) ^ 2) * (1 - (s * x.ofLp 1) ^ 2) := fun s ↦ by
    rw [MvPolynomial.eval_rayPoly, MvPolynomial.unitSquarePoly_def]; simp [smul_eq_mul]
  have hbd : ∀ i : Fin 2,
      (∀ s ∈ Ico (0 : ℝ) 1, (MvPolynomial.rayPoly MvPolynomial.unitSquarePoly x.ofLp).eval s ≠ 0) →
      |x.ofLp i| ≤ 1 := fun i h ↦ by
    by_contra hgt; push Not at hgt
    have hap : 0 < |x.ofLp i| := zero_lt_one.trans hgt
    have hi : (|x.ofLp i|⁻¹ * x.ofLp i) ^ 2 = 1 := by
      rw [mul_pow, inv_pow, sq_abs, inv_mul_cancel₀ (pow_ne_zero 2 (abs_pos.mp hap))]
    refine h |x.ofLp i|⁻¹ ⟨inv_nonneg.mpr hap.le, inv_lt_one_of_one_lt₀ hgt⟩ ?_
    rw [hev]; fin_cases i <;> (dsimp at hi; simp [hi])
  refine ⟨fun h ↦ ⟨hbd 0 h, hbd 1 h⟩, fun ⟨h0, h1⟩ s hs ↦ ?_⟩
  rw [hev]
  have hsq : ∀ t : ℝ, |t| ≤ 1 → (s * t) ^ 2 < 1 := fun t ht ↦ by
    have : |t| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) ht
    rw [mul_pow]; nlinarith [hs.1, hs.2, sq_nonneg s, sq_abs t]
  exact mul_ne_zero (sub_pos.mpr (hsq _ h0)).ne' (sub_pos.mpr (hsq _ h1)).ne'

/-- Concrete non-smooth planar witness for `rzIteratedHomotopy`: from the unit disk
`p₀ = unitBallPoly 2` to the non-smooth unit square `p₁ = unitSquarePoly` with `ε(t) = t (1 - t)`
and `f(x₀, x₁) = x₀ + x₁`, there is a unique global $C^1$ optimal ODE trajectory `a` on `[0, 1)`
solving the homotopy ODE, tracking the unique maximizer at each `t ∈ [0, 1)`, and converging as
`t → 1⁻` to the unique corner maximizer `(1, 1)` of `[-1, 1]²`. -/
theorem unitBall_to_unitSquare_iterated_ode_witness :
    let p₀ : MvPolynomial (Fin 2) ℝ := MvPolynomial.unitBallPoly 2
    let p₁ : MvPolynomial (Fin 2) ℝ := MvPolynomial.unitSquarePoly
    let ε : ℝ → ℝ := fun t ↦ t * (1 - t)
    let f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let a₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    p₀.IsSmoothRealZero ∧ p₁.IsRealZero ∧ ¬ p₁.IsSmoothRealZero ∧
      Bornology.IsBounded (rzSet p₀) ∧ Bornology.IsBounded (rzSet p₁) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, (rzIteratedHomotopy p₀ p₁ ε t).IsSmoothRealZero) ∧
      (∀ T ∈ Ioo (0 : ℝ) 1, IsRegularHomotopy
        (fun s ↦ rzSet (rzIteratedHomotopy p₀ p₁ ε (T * s)))
        (fun s x ↦ rzPolyFun (rzIteratedHomotopy p₀ p₁ ε (T * s)) x)) ∧
      (a₁ ∈ rzSet p₁ ∧ IsMaxOn f (rzSet p₁) a₁ ∧
        ∀ y ∈ rzSet p₁, IsMaxOn f (rzSet p₁) y → y = a₁) ∧
      ∃ a : ℝ → EuclideanSpace ℝ (Fin 2),
        ContDiffOn ℝ 1 a (Ico (0 : ℝ) 1) ∧
        (a 0 ∈ rzSet p₀ ∧ IsMaxOn f (rzSet p₀) (a 0)) ∧
        (∀ t ∈ Ico (0 : ℝ) 1, a t ∈ rzSet (rzIteratedHomotopy p₀ p₁ ε t) ∧
          IsMaxOn f (rzSet (rzIteratedHomotopy p₀ p₁ ε t)) (a t)) ∧
        (∀ t ∈ Ico (0 : ℝ) 1,
          linearHomotopyMatrix (0 : Fin 2) f
            (fun s x ↦ rzPolyFun (rzIteratedHomotopy p₀ p₁ ε s) x) (a t) t *ᵥ
              (derivWithin a (Ico (0 : ℝ) 1) t).ofLp +
          linearHomotopyRhs (0 : Fin 2) f
            (fun s x ↦ rzPolyFun (rzIteratedHomotopy p₀ p₁ ε s) x) (a t) t = 0) ∧
        (∀ b : ℝ → EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ 1 b (Ico (0 : ℝ) 1) → b 0 = a 0 →
          (∀ t ∈ Ico (0 : ℝ) 1,
            linearHomotopyMatrix (0 : Fin 2) f
              (fun s x ↦ rzPolyFun (rzIteratedHomotopy p₀ p₁ ε s) x) (b t) t *ᵥ
                (derivWithin b (Ico (0 : ℝ) 1) t).ofLp +
            linearHomotopyRhs (0 : Fin 2) f
              (fun s x ↦ rzPolyFun (rzIteratedHomotopy p₀ p₁ ε s) x) (b t) t = 0) →
          EqOn b a (Ico (0 : ℝ) 1)) ∧
        Tendsto a (𝓝[<] (1 : ℝ)) (𝓝 a₁) := by
  intro p₀ p₁ ε f a₁
  have hp₀ : p₀.IsSmoothRealZero := MvPolynomial.isSmoothRealZero_unitBallPoly 2
  have hp₁ : p₁.IsRealZero := MvPolynomial.isRealZero_unitSquarePoly
  have hb₀ : Bornology.IsBounded (rzSet p₀) :=
    isBounded_rzSet_iff.mpr (MvPolynomial.isBounded_rigidlyConvexSet_unitBallPoly 2)
  have hb₁ : Bornology.IsBounded (rzSet p₁) := (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨2, fun x hx ↦ by
      obtain ⟨h0, h1⟩ := (mem_rzSet_unitSquarePoly_iff x).mp hx
      have hs0 : |x.ofLp 0| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) h0
      have hs1 : |x.ofLp 1| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩; simp only [Real.norm_eq_abs]; linarith⟩
  have hε_c3 : ContDiffOn ℝ 3 ε (Icc (0 : ℝ) 1) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  have hε_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ε t := fun _ ht ↦ mul_pos ht.1 (sub_pos.mpr ht.2)
  have hfk : f (EuclideanSpace.single (0 : Fin 2) 1) ≠ 0 := by simp [f, EuclideanSpace.single]
  have ha₁_mem : a₁ ∈ rzSet p₁ := (mem_rzSet_unitSquarePoly_iff a₁).mpr ⟨by simp [a₁], by simp [a₁]⟩
  have ha₁_max : IsMaxOn f (rzSet p₁) a₁ := isMaxOn_iff.mpr fun y hy ↦ by
    obtain ⟨h0, h1⟩ := (mem_rzSet_unitSquarePoly_iff y).mp hy
    have := (le_abs_self _).trans h0; have := (le_abs_self _).trans h1
    have hfy : f y = y.ofLp 0 + y.ofLp 1 := by simp [f]
    have hfa₁ : f a₁ = 2 := by simp [f, a₁]; norm_num
    linarith
  have ha₁_uniq : ∀ y ∈ rzSet p₁, IsMaxOn f (rzSet p₁) y → y = a₁ := fun y hy hy_max ↦ by
    obtain ⟨h0, h1⟩ := (mem_rzSet_unitSquarePoly_iff y).mp hy
    have := (le_abs_self _).trans h0; have := (le_abs_self _).trans h1
    have hle : f a₁ ≤ f y := hy_max ha₁_mem
    have hfy : f y = y.ofLp 0 + y.ofLp 1 := by simp [f]
    have hfa₁ : f a₁ = 2 := by simp [f, a₁]; norm_num
    ext i; fin_cases i <;> simp [a₁] <;> linarith
  obtain ⟨⟨a₀, ha₀, _⟩, hsol⟩ := existsUnique_rzIteratedHomotopy_ode_solution hp₀ hp₁ hb₀ hb₁
    hε_c3 (by simp [ε]) (by simp [ε]) hε_pos f hfk
  obtain ⟨a, ha_c1, ha0_eq, ha_ode, ha_max, _, _, _, ha_uniq⟩ := hsol ha₀
  refine ⟨hp₀, hp₁, MvPolynomial.not_isSmoothRealZero_unitSquarePoly, hb₀, hb₁,
    fun _ ht ↦ isSmoothRealZero_rzIteratedHomotopy_Ico hp₀ hp₁ (by simp [ε]) hε_pos ht,
    fun _ hT ↦ isRegularHomotopy_rzIteratedHomotopy_reparam hp₀ hp₁ (hε_c3.of_le (by norm_num))
      (by simp [ε]) (by simp [ε]) hε_pos hT,
    ⟨ha₁_mem, ha₁_max, ha₁_uniq⟩, a, ha_c1, ha0_eq ▸ ha₀, ha_max, ha_ode,
    fun b hb_c1 hb0 hb_ode ↦ ha_uniq b hb_c1 (hb0.trans ha0_eq) hb_ode,
    tendsto_rzIteratedHomotopy_one hp₀.isRealZero hp₁ hb₀ hb₁ hε_c3.continuousOn
      (by simp [ε]) (by simp [ε]) hε_pos f ha_max ha₁_uniq⟩

end Papers.arxiv_2403_02095
