module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.FiniteMassCenterBasic
public import Papers.arxiv_2412_03080.OneDimCircleEqs
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Deformed One-Dimensional Operations $\mathcal{F}_k$ and Hyperbolic-Euclidean Bridge

Coordinate isometries for $\mathbb{E}^1$ and $\mathbb{H}^1$, the deformed mass $\mathfrak{M}_k$
and coordinate $\mathfrak{X}_k$, the operations `oneDimDeformedEvalEuclidean` and
`oneDimDeformedEvalHyperbolic`, the ambient material-vector bridge `eucToHyp`, and zero-mass
growth/continuity estimates, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.euclideanOneCoordEquiv`,
  `Papers.arxiv_2412_03080.hyperbolicOneCoordEquiv`:
  coordinate isometries $\mathbb{E}^1 \simeq_i \mathbb{R}$ and $\mathbb{H}^1 \simeq_i \mathbb{R}$.
* `Papers.arxiv_2412_03080.oneDimDeformedMass`,
  `Papers.arxiv_2412_03080.oneDimDeformedCoord`,
  `Papers.arxiv_2412_03080.oneDimDeformedEvalEuclidean`,
  `Papers.arxiv_2412_03080.oneDimDeformedEvalHyperbolic`:
  deformed mass $\mathfrak{M}_k$, coordinate $\mathfrak{X}_k$, and operations $\mathcal{F}_k$ on
  $\mathbb{E}^1$ and $\mathbb{H}^1$.
* `Papers.arxiv_2412_03080.eucToHyp`,
  `Papers.arxiv_2412_03080.oneDimDeformedEvalEuclidean_eq_symm_hyp`,
  `Papers.arxiv_2412_03080.two_mul_cosh_le_oneDimDeformedMass_sq`,
  `Papers.arxiv_2412_03080.mass_at_zero_contra`:
  the bridge between $\mathbb{E}^1$ and $\mathbb{H}^1$ material vectors and zero-mass blow-up
  helpers.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  3.5.2 (lines 1081–1120).

## Formalization Notes

* See `Papers/arxiv_2412_03080/OneDimUniqueness.lean` and `README.md#formalization-notes` for
  the ambient-cone zero-mass continuity boundary ($k \in [0, 1]$ on $\mathbb{H}^1$ vs. $k = 0$ on
  $\mathbb{E}^1$).
-/

public section
noncomputable section

open Filter Function Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_03080

/-! ### 1. Coordinate Isometries on $\mathbb{E}^1$ and $\mathbb{H}^1$ -/

/-- Coordinate isometry $\mathbf{p} \mapsto p_0$ between $\mathbb{E}^1$ and $\mathbb{R}$. -/
def euclideanOneCoordEquiv : ModelSpace .euclidean 1 ≃ᵢ ℝ where
  toFun p := p.val 0
  invFun x := ⟨WithLp.toLp 2 ![x, 1], by rw [mem_modelSet_euclidean]; rfl⟩
  left_inv p := ModelSpace.ext <| ambient_one_ext rfl p.last_val_euclidean.symm
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    rw [Real.dist_eq, ModelSpace.dist_euclidean_eq, ← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _),
      sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hp := p.last_val_euclidean; have hq := q.last_val_euclidean
    simp only [Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    change (p.val 0 - q.val 0) ^ 2 = (p.val 0 - q.val 0) ^ 2 + (p.val 1 - q.val 1) ^ 2
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, hp, hq]; ring

@[simp, grind =] theorem euclideanOneCoordEquiv_apply (p : ModelSpace .euclidean 1) :
    euclideanOneCoordEquiv p = p.val 0 := by rfl

@[simp, grind =] theorem val_euclideanOneCoordEquiv_symm_zero (x : ℝ) :
    (euclideanOneCoordEquiv.symm x).val 0 = x := by rfl

@[simp, grind =] theorem val_euclideanOneCoordEquiv_symm_one (x : ℝ) :
    (euclideanOneCoordEquiv.symm x).val 1 = 1 := by rfl

private lemma hyperbolic_val_one_eq_cosh (p : ModelSpace .hyperbolic 1) :
    p.val 1 = Real.cosh (Real.arsinh (p.val 0)) := by
  have hp := p.ambientBilin_val_self_hyperbolic; rw [ambientBilin_apply, deltaSign_hyperbolic] at hp
  simp only [Fin.sum_univ_one, Fin.castSucc_zero, Fin.last, Fin.mk_one] at hp
  have hc := Real.cosh_sq_sub_sinh_sq (Real.arsinh (p.val 0)); rw [Real.sinh_arsinh] at hc
  change p.val 0 * p.val 0 + -1 * (p.val 1 * p.val 1) = -1 at hp
  exact (sq_eq_sq₀ (by simpa using p.last_val_pos_hyperbolic.le) (Real.cosh_pos _).le).mp
    (by nlinarith)

/-- Signed-arclength isometry $\mathbf{p} \mapsto \mathrm{arsinh}(p_0)$ on $\mathbb{H}^1$. -/
def hyperbolicOneCoordEquiv : ModelSpace .hyperbolic 1 ≃ᵢ ℝ where
  toFun p := Real.arsinh (p.val 0)
  invFun x := ⟨WithLp.toLp 2 ![Real.sinh x, Real.cosh x], by
    rw [mem_modelSet_hyperbolic, ambientBilin_apply, deltaSign_hyperbolic]
    refine ⟨?_, Real.cosh_pos x⟩
    simp only [Fin.sum_univ_one, Fin.castSucc_zero, Fin.last, Fin.mk_one]
    change Real.sinh x * Real.sinh x + -1 * (Real.cosh x * Real.cosh x) = -1
    linarith [Real.cosh_sq_sub_sinh_sq x]⟩
  left_inv p :=
    ModelSpace.ext <| ambient_one_ext (Real.sinh_arsinh _) (hyperbolic_val_one_eq_cosh p).symm
  right_inv x := Real.arsinh_sinh x
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    set x := Real.arsinh (p.val 0); set y := Real.arsinh (q.val 0)
    have hcosh : Real.cosh (dist x y) = Real.cosh (dist p q) := by
      rw [Real.dist_eq, Real.cosh_abs, Real.cosh_sub, ModelSpace.cosh_dist_hyperbolic,
        ambientBilin_apply, deltaSign_hyperbolic]
      simp only [Fin.sum_univ_one, Fin.castSucc_zero, Fin.last, Fin.mk_one,
        hyperbolic_val_one_eq_cosh p, hyperbolic_val_one_eq_cosh q,
        show p.val 0 = Real.sinh x from (Real.sinh_arsinh _).symm,
        show q.val 0 = Real.sinh y from (Real.sinh_arsinh _).symm, Real.arsinh_sinh]; ring
    have habs := le_antisymm (Real.cosh_le_cosh.mp hcosh.le) (Real.cosh_le_cosh.mp hcosh.ge)
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at habs

@[simp, grind =] theorem hyperbolicOneCoordEquiv_apply (p : ModelSpace .hyperbolic 1) :
    hyperbolicOneCoordEquiv p = Real.arsinh (p.val 0) := by rfl

@[simp, grind =] theorem val_hyperbolicOneCoordEquiv_symm_zero (x : ℝ) :
    (hyperbolicOneCoordEquiv.symm x).val 0 = Real.sinh x := by rfl

@[simp, grind =] theorem val_hyperbolicOneCoordEquiv_symm_one (x : ℝ) :
    (hyperbolicOneCoordEquiv.symm x).val 1 = Real.cosh x := by rfl

/-- Any isometry equivalence of $\mathbb{R}$ is an affine map $x \mapsto s x + p$ with
$s \in \{1, -1\}$. -/
theorem exists_sign_shift_of_isometry_real (h : ℝ ≃ᵢ ℝ) :
    ∃ s p : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x : ℝ, h x = s * x + p := by
  set p := h 0; set s := h 1 - p
  have hs_abs : |s| = 1 := by
    have hd := h.dist_eq 1 0; simp only [Real.dist_eq, sub_zero] at hd; simpa [s, p] using hd
  have hs_sq : s ^ 2 = 1 := by rw [← sq_abs, hs_abs, one_pow]
  refine ⟨s, p, abs_eq (zero_le_one' ℝ) |>.mp hs_abs, fun x ↦ ?_⟩
  have hx0 : (h x - p) ^ 2 = x ^ 2 := by
    have hd := h.dist_eq x 0; simp only [Real.dist_eq, sub_zero] at hd
    rw [← sq_abs, ← sq_abs x, show h x - p = h x - h 0 from rfl, hd]
  have hx1 : (h x - p - s) ^ 2 = (x - 1) ^ 2 := by
    have hd := h.dist_eq x 1; simp only [Real.dist_eq] at hd
    rw [← sq_abs, ← sq_abs (x - 1), show h x - p - s = h x - h 1 by dsimp [s, p]; ring, hd]
  have h1 : s * (h x - p) = x := by linear_combination (hx0 - hx1 + hs_sq) / 2
  linear_combination congrArg (s * ·) h1 - (h x - p) * hs_sq

/-! ### 2. Deformed Mass $\mathfrak{M}_k$, Coordinate $\mathfrak{X}_k$, and $\mathcal{F}_k$ -/

/-- Deformed one-dimensional centered mass $\mathfrak{M}_k$. -/
def oneDimDeformedMass (k : ℝ) {N : ℕ} (m x : Fin N → ℝ) : ℝ :=
  if k = 0 then ∑ i, m i
  else Real.sqrt ((∑ i, m i ^ 2) +
    2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), m i * m j * Real.cosh (k * (x i - x j)))

theorem oneDimDeformedMass_def (k : ℝ) {N : ℕ} (m x : Fin N → ℝ) :
    oneDimDeformedMass k m x = if k = 0 then ∑ i, m i
      else Real.sqrt ((∑ i, m i ^ 2) + 2 * ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (i < ·), m i * m j * Real.cosh (k * (x i - x j))) := by rfl

/-- Deformed one-dimensional mass-center coordinate $\mathfrak{X}_k$. -/
def oneDimDeformedCoord (k : ℝ) {N : ℕ} (m x : Fin N → ℝ) : ℝ :=
  let M := oneDimDeformedMass k m x
  if M = 0 then 0 else if k = 0 then M⁻¹ * ∑ i, m i * x i
  else k⁻¹ * Real.arsinh (M⁻¹ * ∑ i, m i * Real.sinh (k * x i))

theorem oneDimDeformedCoord_def (k : ℝ) {N : ℕ} (m x : Fin N → ℝ) :
    oneDimDeformedCoord k m x = let M := oneDimDeformedMass k m x
      if M = 0 then 0 else if k = 0 then M⁻¹ * ∑ i, m i * x i
      else k⁻¹ * Real.arsinh (M⁻¹ * ∑ i, m i * Real.sinh (k * x i)) := by rfl

theorem oneDimDeformedMass_nonneg (k : ℝ) {N : ℕ} {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i)
    (x : Fin N → ℝ) : 0 ≤ oneDimDeformedMass k m x := by
  rw [oneDimDeformedMass_def]; split_ifs
  · exact Finset.sum_nonneg fun i _ ↦ hm i
  · exact Real.sqrt_nonneg _

/-- Quadratic Lorentz identity $\mathfrak{M}_k^2 = (\sum_i m_i \cosh(k x_i))^2 -
(\sum_i m_i \sinh(k x_i))^2$. -/
theorem oneDimDeformedMass_sq_eq_sum_cosh_sq_sub_sum_sinh_sq (k : ℝ) {N : ℕ} {m : Fin N → ℝ}
    (hm : ∀ i, 0 ≤ m i) (x : Fin N → ℝ) :
    oneDimDeformedMass k m x ^ 2 =
      (∑ i, m i * Real.cosh (k * x i)) ^ 2 - (∑ i, m i * Real.sinh (k * x i)) ^ 2 := by
  rw [oneDimDeformedMass_def]; split_ifs with hk
  · subst hk; simp
  · have hrad : 0 ≤ (∑ i, m i ^ 2) + 2 * ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (i < ·), m i * m j * Real.cosh (k * (x i - x j)) :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (hm i) (hm j)) (Real.cosh_pos _).le))
    rw [Real.sq_sqrt hrad]
    let g : Fin N → Fin N → ℝ := fun i j ↦ m i * m j * Real.cosh (k * (x i - x j))
    have hdiag : (∑ i : Fin N, m i ^ 2) + 2 * ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (i < ·), g i j = ∑ i : Fin N, ∑ j : Fin N, g i j := by
      simp only [Finset.sum_filter]
      have hcomm : (∑ i : Fin N, ∑ j : Fin N, if i < j then g i j else 0) =
          ∑ i : Fin N, ∑ j : Fin N, if j < i then g i j else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [g]; split_ifs
        · rw [show k * (x j - x i) = -(k * (x i - x j)) by ring, Real.cosh_neg]; ring
        · rfl
      rw [two_mul]; nth_rw 2 [hcomm]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, show m i ^ 2 = ∑ j : Fin N, if j = i then g i j else 0 by
        simp [g, sq], ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne.symm, h.not_gt]
      · simp
      · simp [h, h.ne, h.not_gt]
    rw [show (∑ i : Fin N, m i ^ 2) + 2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        m i * m j * Real.cosh (k * (x i - x j)) = ∑ i : Fin N, ∑ j : Fin N, g i j from hdiag]
    simp only [g, mul_sub k, Real.cosh_sub, mul_sub, Finset.sum_sub_distrib]
    congr 1 <;> (rw [sq, Fintype.sum_mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring)

theorem eq_zero_of_oneDimDeformedMass_eq_zero {k : ℝ} {N : ℕ} {m : Fin N → ℝ}
    (hm : ∀ i, 0 ≤ m i) {x : Fin N → ℝ} (h0 : oneDimDeformedMass k m x = 0) (i : Fin N) :
    m i = 0 := by
  by_cases hk : k = 0
  · subst hk; rw [oneDimDeformedMass_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hm j).mp h0 i (Finset.mem_univ i)
  · rw [oneDimDeformedMass_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)] at h0
    have hnn : 0 ≤ 2 * ∑ a : Fin N,
        ∑ b ∈ Finset.univ.filter (a < ·), m a * m b * Real.cosh (k * (x a - x b)) :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        mul_nonneg (mul_nonneg (hm a) (hm b)) (Real.cosh_pos _).le)
    have hrad0 := congrArg (· ^ 2) h0
    rw [Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hnn),
      zero_pow two_ne_zero] at hrad0
    have hsum_sq : ∑ j, m j ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hsum_sq i (Finset.mem_univ i))

theorem oneDimDeformedMass_mul_sinh (k : ℝ) {N : ℕ} {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i)
    (x : Fin N → ℝ) :
    oneDimDeformedMass k m x * Real.sinh (k * oneDimDeformedCoord k m x) =
      ∑ i, m i * Real.sinh (k * x i) := by
  rw [oneDimDeformedCoord_def]; by_cases hM : oneDimDeformedMass k m x = 0
  · simp only [hM, ↓reduceIte, mul_zero, zero_mul]
    exact (Finset.sum_eq_zero fun i _ ↦ by
      rw [eq_zero_of_oneDimDeformedMass_eq_zero hm hM i, zero_mul]).symm
  · by_cases hk : k = 0
    · subst hk; simp
    · simp only [hM, hk, ↓reduceIte]
      rw [mul_inv_cancel_left₀ hk, Real.sinh_arsinh, mul_inv_cancel_left₀ hM]

theorem oneDimDeformedMass_mul_cosh (k : ℝ) {N : ℕ} {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i)
    (x : Fin N → ℝ) :
    oneDimDeformedMass k m x * Real.cosh (k * oneDimDeformedCoord k m x) =
      ∑ i, m i * Real.cosh (k * x i) := by
  refine (sq_eq_sq₀ (mul_nonneg (oneDimDeformedMass_nonneg k hm x) (Real.cosh_pos _).le)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i) (Real.cosh_pos _).le)).mp ?_
  linear_combination oneDimDeformedMass_sq_eq_sum_cosh_sq_sub_sum_sinh_sq k hm x +
    oneDimDeformedMass k m x ^ 2 * Real.cosh_sq_sub_sinh_sq (k * oneDimDeformedCoord k m x) +
    (oneDimDeformedMass k m x * Real.sinh (k * oneDimDeformedCoord k m x) +
      ∑ i, m i * Real.sinh (k * x i)) * oneDimDeformedMass_mul_sinh k hm x

@[simp, grind =] theorem oneDimDeformedMass_neg (k : ℝ) {N : ℕ} (m x : Fin N → ℝ) :
    oneDimDeformedMass (-k) m x = oneDimDeformedMass k m x := by
  by_cases hk : k = 0; · subst hk; simp [oneDimDeformedMass_def]
  simp only [oneDimDeformedMass_def, neg_eq_zero, hk, ite_false]
  congr 3; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [neg_mul, Real.cosh_neg]

@[simp, grind =] theorem oneDimDeformedCoord_neg (k : ℝ) {N : ℕ} (m x : Fin N → ℝ) :
    oneDimDeformedCoord (-k) m x = oneDimDeformedCoord k m x := by
  by_cases hk : k = 0; · subst hk; simp [oneDimDeformedCoord_def]
  simp only [oneDimDeformedCoord_def, oneDimDeformedMass_neg, neg_eq_zero, hk, ite_false]
  split_ifs <;> simp [neg_mul, Real.sinh_neg, mul_neg, Finset.sum_neg_distrib, Real.arsinh_neg]

theorem oneDimDeformedMass_sign_shift (k : ℝ) {N : ℕ} (m x : Fin N → ℝ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (p : ℝ) :
    oneDimDeformedMass k m (fun i ↦ s * x i + p) = oneDimDeformedMass k m x := by
  rw [oneDimDeformedMass_def, oneDimDeformedMass_def]; split_ifs with hk; · rfl
  congr 3; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hs with rfl | rfl
  · congr 2; ring
  · rw [show k * (-1 * x i + p - (-1 * x j + p)) = -(k * (x i - x j)) by ring, Real.cosh_neg]

theorem oneDimDeformedCoord_sign_shift (k : ℝ) {N : ℕ} {m : Fin N → ℝ} (hm : ∀ i, 0 ≤ m i)
    (x : Fin N → ℝ) (hM : oneDimDeformedMass k m x ≠ 0) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (p : ℝ) :
    oneDimDeformedCoord k m (fun i ↦ s * x i + p) = s * oneDimDeformedCoord k m x + p := by
  set M := oneDimDeformedMass k m x; set X := oneDimDeformedCoord k m x
  rw [oneDimDeformedCoord_def, oneDimDeformedMass_sign_shift k m x hs p]
  simp only [show oneDimDeformedMass k m x = M from rfl, hM, ite_false]
  split_ifs with hk
  · subst hk
    have hM0 : M = ∑ i, m i := by simp [M, oneDimDeformedMass_def]
    have hsum : (∑ i, m i * (s * x i + p)) = s * (∑ i, m i * x i) + p * M := by
      rw [hM0, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hX0 : X = M⁻¹ * ∑ i, m i * x i := by simp [X, oneDimDeformedCoord_def, M, hM]
    rw [hsum, hX0]; field_simp [hM]
  · have hsinh_s : ∀ u : ℝ, Real.sinh (k * (s * u)) = s * Real.sinh (k * u) := fun u ↦ by
      rcases hs with rfl | rfl <;> simp [Real.sinh_neg]
    have hcosh_s : ∀ u : ℝ, Real.cosh (k * (s * u)) = Real.cosh (k * u) := fun u ↦ by
      rcases hs with rfl | rfl <;> simp [Real.cosh_neg]
    have hsum :
        (∑ i, m i * Real.sinh (k * (s * x i + p))) = M * Real.sinh (k * (s * X + p)) := by
      have h1 : (∑ i, m i * Real.sinh (k * (s * x i + p))) =
          s * Real.cosh (k * p) * (∑ i, m i * Real.sinh (k * x i)) +
            Real.sinh (k * p) * (∑ i, m i * Real.cosh (k * x i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [mul_add k, Real.sinh_add, hsinh_s, hcosh_s]; ring
      rw [h1, ← oneDimDeformedMass_mul_sinh k hm x, ← oneDimDeformedMass_mul_cosh k hm x,
        mul_add k, Real.sinh_add, hsinh_s, hcosh_s]; ring
    rw [hsum, inv_mul_cancel_left₀ hM, Real.arsinh_sinh, inv_mul_cancel_left₀ hk]

/-- Deformed 1D operation $\mathcal{F}_k$ on Euclidean material vectors. -/
def oneDimDeformedEvalEuclidean (k : ℝ) {N : ℕ} (a : Fin N → MaterialVec .euclidean 1) :
    MaterialVec .euclidean 1 :=
  let m := fun i ↦ (a i).mass; let x := fun i ↦ (a i).pointVec 0
  MaterialVec.ofMassPoint (oneDimDeformedMass k m x)
    (oneDimDeformedMass_nonneg k (fun i ↦ (a i).mass_nonneg) x)
    (euclideanOneCoordEquiv.symm (oneDimDeformedCoord k m x))

theorem oneDimDeformedEvalEuclidean_def (k : ℝ) {N : ℕ} (a : Fin N → MaterialVec .euclidean 1) :
    oneDimDeformedEvalEuclidean k a =
      let m := fun i ↦ (a i).mass; let x := fun i ↦ (a i).pointVec 0
      MaterialVec.ofMassPoint (oneDimDeformedMass k m x)
        (oneDimDeformedMass_nonneg k (fun i ↦ (a i).mass_nonneg) x)
        (euclideanOneCoordEquiv.symm (oneDimDeformedCoord k m x)) := by rfl

/-- Deformed 1D operation $\mathcal{F}_k$ on hyperbolic material vectors. -/
def oneDimDeformedEvalHyperbolic (k : ℝ) {N : ℕ} (a : Fin N → MaterialVec .hyperbolic 1) :
    MaterialVec .hyperbolic 1 :=
  let m := fun i ↦ (a i).mass; let x := fun i ↦ Real.arsinh ((a i).pointVec 0)
  MaterialVec.ofMassPoint (oneDimDeformedMass k m x)
    (oneDimDeformedMass_nonneg k (fun i ↦ (a i).mass_nonneg) x)
    (hyperbolicOneCoordEquiv.symm (oneDimDeformedCoord k m x))

theorem oneDimDeformedEvalHyperbolic_def (k : ℝ) {N : ℕ}
    (a : Fin N → MaterialVec .hyperbolic 1) :
    oneDimDeformedEvalHyperbolic k a =
      let m := fun i ↦ (a i).mass; let x := fun i ↦ Real.arsinh ((a i).pointVec 0)
      MaterialVec.ofMassPoint (oneDimDeformedMass k m x)
        (oneDimDeformedMass_nonneg k (fun i ↦ (a i).mass_nonneg) x)
        (hyperbolicOneCoordEquiv.symm (oneDimDeformedCoord k m x)) := by rfl

@[simp, grind =] theorem oneDimDeformedEvalEuclidean_neg (k : ℝ) {N : ℕ}
    (a : Fin N → MaterialVec .euclidean 1) :
    oneDimDeformedEvalEuclidean (-k) a = oneDimDeformedEvalEuclidean k a :=
  MaterialVec.ext (by simp [oneDimDeformedEvalEuclidean_def, MaterialVec.vec_ofMassPoint])

@[simp, grind =] theorem oneDimDeformedEvalHyperbolic_neg (k : ℝ) {N : ℕ}
    (a : Fin N → MaterialVec .hyperbolic 1) :
    oneDimDeformedEvalHyperbolic (-k) a = oneDimDeformedEvalHyperbolic k a :=
  MaterialVec.ext (by simp [oneDimDeformedEvalHyperbolic_def, MaterialVec.vec_ofMassPoint])

/-! ### 3. Shared Bridge $\mathbb{E}^1 \simeq \mathbb{H}^1$ and Continuity/Blow-Up Helpers -/

theorem ambient_sum_apply {N : ℕ} (f : Fin N → Ambient 1) (j : Fin 2) :
    (∑ i, f i) j = ∑ i, f i j := by
  induction N with
  | zero => simp
  | succ _ ih => rw [Fin.sum_univ_succ, Fin.sum_univ_succ, PiLp.add_apply, ih]

theorem eq_ofMassPoint_euc (u : MaterialVec .euclidean 1) :
    u = MaterialVec.ofMassPoint u.mass u.mass_nonneg
      (euclideanOneCoordEquiv.symm (u.pointVec 0)) := by
  by_cases hu : u = 0; · subst hu; simp
  refine MaterialVec.ext (ambient_one_ext ?_ ?_)
  · rw [MaterialVec.vec_ofMassPoint, PiLp.smul_apply, smul_eq_mul,
      val_euclideanOneCoordEquiv_symm_zero, u.vec_eq_mass_smul_pointVec, PiLp.smul_apply,
      smul_eq_mul]
  · rw [MaterialVec.vec_ofMassPoint, PiLp.smul_apply, smul_eq_mul,
      val_euclideanOneCoordEquiv_symm_one, mul_one]
    exact (MaterialVec.mass_euclidean u).symm

theorem eq_ofMassPoint_hyp (u : MaterialVec .hyperbolic 1) :
    u = MaterialVec.ofMassPoint u.mass u.mass_nonneg
      (hyperbolicOneCoordEquiv.symm (Real.arsinh (u.pointVec 0))) := by
  by_cases hu : u = 0; · subst hu; simp
  apply MaterialVec.ext; rw [MaterialVec.vec_ofMassPoint]
  have hpv : hyperbolicOneCoordEquiv.symm (Real.arsinh (u.pointVec 0)) = u.toModelSpace hu :=
    ModelSpace.ext <| ambient_one_ext (by simp [MaterialVec.val_toModelSpace])
      (by rw [val_hyperbolicOneCoordEquiv_symm_one,
        (congrArg (fun x : Ambient 1 ↦ x 0) (MaterialVec.val_toModelSpace hu)).symm,
        ← hyperbolic_val_one_eq_cosh (u.toModelSpace hu), MaterialVec.val_toModelSpace])
  rw [hpv, MaterialVec.val_toModelSpace]; exact u.vec_eq_mass_smul_pointVec

/-- Bijection between 1D Euclidean and hyperbolic material vectors preserving mass and intrinsic
arclength coordinate. -/
def eucToHyp : MaterialVec .euclidean 1 ≃ MaterialVec .hyperbolic 1 where
  toFun u := MaterialVec.ofMassPoint u.mass u.mass_nonneg
    (hyperbolicOneCoordEquiv.symm (u.pointVec 0))
  invFun v := MaterialVec.ofMassPoint v.mass v.mass_nonneg
    (euclideanOneCoordEquiv.symm (Real.arsinh (v.pointVec 0)))
  left_inv u := by
    by_cases hu : u = 0; · subst hu; simp
    let w :=
      MaterialVec.ofMassPoint u.mass u.mass_nonneg (hyperbolicOneCoordEquiv.symm (u.pointVec 0))
    have hpv : w.pointVec 0 = Real.sinh (u.pointVec 0) := by
      rw [MaterialVec.pointVec_ofMassPoint_of_pos (u.mass_pos_iff.mpr hu),
        val_hyperbolicOneCoordEquiv_symm_zero]
    conv_rhs => rw [eq_ofMassPoint_euc u]
    exact MaterialVec.ext (by
      rw [MaterialVec.vec_ofMassPoint, MaterialVec.vec_ofMassPoint, MaterialVec.mass_ofMassPoint,
        hpv, Real.arsinh_sinh])
  right_inv v := by
    by_cases hv : v = 0; · subst hv; simp
    let w := MaterialVec.ofMassPoint v.mass v.mass_nonneg
      (euclideanOneCoordEquiv.symm (Real.arsinh (v.pointVec 0)))
    have hpv : w.pointVec 0 = Real.arsinh (v.pointVec 0) := by
      rw [MaterialVec.pointVec_ofMassPoint_of_pos (v.mass_pos_iff.mpr hv),
        val_euclideanOneCoordEquiv_symm_zero]
    conv_rhs => rw [eq_ofMassPoint_hyp v]
    exact MaterialVec.ext (by
      rw [MaterialVec.vec_ofMassPoint, MaterialVec.vec_ofMassPoint, MaterialVec.mass_ofMassPoint,
        hpv])

theorem eucToHyp_apply (u : MaterialVec .euclidean 1) :
    eucToHyp u = MaterialVec.ofMassPoint u.mass u.mass_nonneg
      (hyperbolicOneCoordEquiv.symm (u.pointVec 0)) := by rfl

theorem eucToHyp_symm_apply (v : MaterialVec .hyperbolic 1) :
    eucToHyp.symm v = MaterialVec.ofMassPoint v.mass v.mass_nonneg
      (euclideanOneCoordEquiv.symm (Real.arsinh (v.pointVec 0))) := by rfl

theorem mass_eucToHyp (u : MaterialVec .euclidean 1) :
    (eucToHyp u).mass = u.mass := by
  rw [eucToHyp_apply, MaterialVec.mass_ofMassPoint]

theorem mass_eucToHyp_symm (v : MaterialVec .hyperbolic 1) :
    (eucToHyp.symm v).mass = v.mass := by
  rw [eucToHyp_symm_apply, MaterialVec.mass_ofMassPoint]

@[simp, grind =] theorem eucToHyp_zero : eucToHyp 0 = 0 :=
  MaterialVec.ext (by simp [eucToHyp_apply])

@[simp, grind =] theorem eucToHyp_symm_zero : eucToHyp.symm 0 = 0 :=
  MaterialVec.ext (by simp [eucToHyp_symm_apply])

theorem coord_eucToHyp {u : MaterialVec .euclidean 1} (hu : u ≠ 0) :
    Real.arsinh ((eucToHyp u).pointVec 0) = u.pointVec 0 := by
  rw [eucToHyp_apply, MaterialVec.pointVec_ofMassPoint_of_pos (u.mass_pos_iff.mpr hu),
    val_hyperbolicOneCoordEquiv_symm_zero, Real.arsinh_sinh]

theorem eucToHyp_scaleNonneg (r : ℝ) (hr : 0 ≤ r) (u : MaterialVec .euclidean 1) :
    eucToHyp (MaterialVec.scaleNonneg r hr u) = MaterialVec.scaleNonneg r hr (eucToHyp u) := by
  rcases eq_or_lt_of_le hr with rfl | hr0; · simp
  exact MaterialVec.ext (by
    rw [eucToHyp_apply, MaterialVec.vec_scaleNonneg, eucToHyp_apply, MaterialVec.vec_ofMassPoint,
      MaterialVec.vec_ofMassPoint, MaterialVec.mass_scaleNonneg,
      MaterialVec.pointVec_scaleNonneg_of_pos hr0, smul_smul])

theorem oneDimDeformedEvalEuclidean_eq_symm_hyp (k : ℝ) {N : ℕ}
    (a : Fin N → MaterialVec .euclidean 1) :
    oneDimDeformedEvalEuclidean k a =
      eucToHyp.symm (oneDimDeformedEvalHyperbolic k (fun i ↦ eucToHyp (a i))) := by
  have hc : ∀ i (f : ℝ → ℝ),
      (eucToHyp (a i)).mass * f (Real.arsinh ((eucToHyp (a i)).pointVec 0)) =
        (a i).mass * f ((a i).pointVec 0) := fun i f ↦ by
    by_cases hi : a i = 0; · simp [hi]
    · rw [mass_eucToHyp, coord_eucToHyp hi]
  have hM : oneDimDeformedMass k (fun i ↦ (eucToHyp (a i)).mass)
        (fun i ↦ Real.arsinh ((eucToHyp (a i)).pointVec 0)) =
      oneDimDeformedMass k (fun i ↦ (a i).mass) (fun i ↦ (a i).pointVec 0) := by
    rw [oneDimDeformedMass_def, oneDimDeformedMass_def]; simp only [mass_eucToHyp]
    split_ifs; · rfl
    refine congrArg Real.sqrt (congrArg ((∑ i, (a i).mass ^ 2) + 2 * ·)
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_))
    by_cases hi : a i = 0; · simp [hi]
    by_cases hj : a j = 0; · simp [hj]
    rw [coord_eucToHyp hi, coord_eucToHyp hj]
  have hX : oneDimDeformedCoord k (fun i ↦ (eucToHyp (a i)).mass)
        (fun i ↦ Real.arsinh ((eucToHyp (a i)).pointVec 0)) =
      oneDimDeformedCoord k (fun i ↦ (a i).mass) (fun i ↦ (a i).pointVec 0) := by
    rw [oneDimDeformedCoord_def, oneDimDeformedCoord_def, hM]
    dsimp only
    split_ifs <;> try rfl
    · exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ hc i id)
    · exact congrArg (k⁻¹ * Real.arsinh ·)
        (congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ hc i fun t ↦ Real.sinh (k * t)))
  by_cases hM0 : oneDimDeformedMass k (fun i ↦ (a i).mass) (fun i ↦ (a i).pointVec 0) = 0
  · have h0 : oneDimDeformedEvalHyperbolic k (fun i ↦ eucToHyp (a i)) = 0 := MaterialVec.ext (by
      rw [oneDimDeformedEvalHyperbolic_def, MaterialVec.vec_ofMassPoint, hM, hM0, zero_smul,
        MaterialVec.vec_zero])
    rw [h0, eucToHyp_symm_zero]; exact MaterialVec.ext (by
      rw [oneDimDeformedEvalEuclidean_def, MaterialVec.vec_ofMassPoint, hM0, zero_smul,
        MaterialVec.vec_zero])
  · have hM_pos : 0 < oneDimDeformedMass k (fun i ↦ (a i).mass) (fun i ↦ (a i).pointVec 0) :=
      lt_of_le_of_ne (oneDimDeformedMass_nonneg k (fun i ↦ (a i).mass_nonneg) _) (Ne.symm hM0)
    have hm_hyp : (oneDimDeformedEvalHyperbolic k (fun i ↦ eucToHyp (a i))).mass =
        oneDimDeformedMass k (fun i ↦ (a i).mass) (fun i ↦ (a i).pointVec 0) := by
      rw [oneDimDeformedEvalHyperbolic_def, MaterialVec.mass_ofMassPoint, hM]
    have hpv_hyp : (oneDimDeformedEvalHyperbolic k (fun i ↦ eucToHyp (a i))).pointVec 0 =
        Real.sinh (oneDimDeformedCoord k (fun i ↦ (a i).mass) (fun i ↦ (a i).pointVec 0)) := by
      rw [oneDimDeformedEvalHyperbolic_def, MaterialVec.pointVec_ofMassPoint_of_pos (hM ▸ hM_pos),
        val_hyperbolicOneCoordEquiv_symm_zero, hX]
    exact MaterialVec.ext (by
      rw [oneDimDeformedEvalEuclidean_def, MaterialVec.vec_ofMassPoint, eucToHyp_symm_apply,
        MaterialVec.vec_ofMassPoint, hm_hyp, hpv_hyp, Real.arsinh_sinh])

theorem hyp_vec_bounds (u : MaterialVec .hyperbolic 1) :
    0 ≤ u.vec 1 ∧ u.mass ≤ u.vec 1 ∧ ‖u.vec‖ ≤ 2 * u.vec 1 ∧
      u.vec 1 = u.mass * Real.cosh (Real.arsinh (u.pointVec 0)) := by
  have h1 : 0 ≤ u.vec 1 := by
    rcases mem_materialCone_hyperbolic_iff.mp u.mem_cone with h0 | ⟨_, hp⟩
    · simp [h0]
    · exact hp.le
  have hsq : u.vec 0 ^ 2 + u.mass ^ 2 = u.vec 1 ^ 2 := by
    have hb := u.ambientBilin_vec_self (by decide)
    rw [ambientBilin_apply, deltaSign_hyperbolic] at hb
    simp only [Fin.sum_univ_one, Fin.castSucc_zero, Fin.last, Fin.mk_one] at hb
    change u.vec 0 * u.vec 0 + -1 * (u.vec 1 * u.vec 1) = -1 * u.mass ^ 2 at hb; linarith
  refine ⟨h1, (sq_le_sq₀ u.mass_nonneg h1).mp (by linarith [sq_nonneg (u.vec 0)]),
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg u.mass]), ?_⟩
  by_cases hu : u = 0; · subst hu; simp
  conv_lhs => rw [eq_ofMassPoint_hyp u]
  rw [MaterialVec.vec_ofMassPoint, PiLp.smul_apply, smul_eq_mul,
    val_hyperbolicOneCoordEquiv_symm_one]

theorem continuousOn_compl_ofMassPoint {G₁ G₂ : GeometryKind}
    {φ : ℝ → ModelSpace G₂ 1} (hφ : Continuous φ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ContinuousOn (fun u : MaterialVec G₁ 1 ↦
      MaterialVec.ofMassPoint u.mass u.mass_nonneg (φ (ψ (u.pointVec 0)))) {0}ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict, (MaterialVec.isInducing_vec G₂ 1).continuous_iff]
  have hpv : Continuous (fun z : ({0}ᶜ : Set (MaterialVec G₁ 1)) ↦ z.1.pointVec 0) :=
    (PiLp.continuous_apply 2 _ 0).comp
      ((show (fun z : ({0}ᶜ : Set (MaterialVec G₁ 1)) ↦ z.1.pointVec) =
        fun z ↦ z.1.mass⁻¹ • z.1.vec from funext fun z ↦ MaterialVec.pointVec_of_ne_zero z.2) ▸
        (((MaterialVec.continuous_mass G₁ 1).comp continuous_subtype_val).inv₀
          fun z ↦ (z.1.mass_pos_iff.mpr z.2).ne').smul
          ((MaterialVec.continuous_vec G₁ 1).comp continuous_subtype_val))
  rw [show MaterialVec.vec ∘ ({0}ᶜ : Set (MaterialVec G₁ 1)).domRestrict (fun u ↦
      MaterialVec.ofMassPoint u.mass u.mass_nonneg (φ (ψ (u.pointVec 0)))) =
      fun z ↦ z.1.mass • (φ (ψ (z.1.pointVec 0))).val from
    funext fun _ ↦ MaterialVec.vec_ofMassPoint _ _ _]
  exact ((MaterialVec.continuous_mass G₁ 1).comp continuous_subtype_val).smul
    (ModelSpace.continuous_val.comp (hφ.comp (hψ.comp hpv)))

theorem continuousOn_eucToHyp : ContinuousOn eucToHyp {0}ᶜ :=
  continuousOn_compl_ofMassPoint hyperbolicOneCoordEquiv.symm.continuous continuous_id

theorem tendsto_zero_of_vec_norm_le {G : GeometryKind} {T : Type*} [TopologicalSpace T]
    {x₀ : T} {f : T → MaterialVec G 1} {b : T → ℝ} (hb0 : Tendsto b (𝓝 x₀) (𝓝 0))
    (hle : ∀ x, ‖(f x).vec‖ ≤ b x) : Tendsto (fun x ↦ (f x).vec) (𝓝 x₀) (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb0 (fun _ ↦ norm_nonneg _) hle

theorem continuous_eucToHyp_symm : Continuous eucToHyp.symm := by
  rw [(MaterialVec.isInducing_vec .euclidean 1).continuous_iff]
  refine continuous_iff_continuousAt.mpr fun v₀ ↦ ?_
  by_cases hv₀ : v₀ = 0
  · subst hv₀; rw [ContinuousAt, Function.comp_apply, eucToHyp_symm_zero, MaterialVec.vec_zero]
    have hcont : Continuous (fun v : MaterialVec .hyperbolic 1 ↦ (3 : ℝ) * v.vec 1) :=
      continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp
        (MaterialVec.continuous_vec .hyperbolic 1))
    have hb0 : Tendsto (fun v : MaterialVec .hyperbolic 1 ↦ (3 : ℝ) * v.vec 1) (𝓝 0) (𝓝 0) := by
      simpa [MaterialVec.vec_zero] using hcont.continuousAt (x := 0).tendsto
    refine tendsto_zero_of_vec_norm_le hb0 fun v ↦ ?_
    rcases hyp_vec_bounds v with ⟨hv1, hm_le, _, hv_eq⟩; set x := Real.arsinh (v.pointVec 0)
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [eucToHyp_symm_apply]; simp only [MaterialVec.vec_ofMassPoint, PiLp.smul_apply, smul_eq_mul,
      val_euclideanOneCoordEquiv_symm_zero, val_euclideanOneCoordEquiv_symm_one, mul_one,
      Real.norm_eq_abs, sq_abs]
    have hx_le : |x| ≤ 2 * Real.cosh x := by
      have := Real.add_one_le_exp |x|; have hc := Real.cosh_eq |x|
      rw [Real.cosh_abs] at hc; linarith [Real.exp_pos (-|x|)]
    have hmx : |v.mass * x| ≤ 2 * v.vec 1 := by
      rw [abs_mul, abs_of_nonneg v.mass_nonneg, hv_eq]; nlinarith [v.mass_nonneg]
    have hmx_sq : (v.mass * x) ^ 2 ≤ (2 * v.vec 1) ^ 2 :=
      (sq_abs (v.mass * x)) ▸ (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hmx
    nlinarith [(sq_le_sq₀ v.mass_nonneg hv1).mpr hm_le]
  · exact ((MaterialVec.continuous_vec .euclidean 1).comp_continuousOn
      (continuousOn_compl_ofMassPoint euclideanOneCoordEquiv.symm.continuous
        Real.continuous_arsinh)).continuousAt (isOpen_compl_singleton.mem_nhds hv₀)

theorem two_mul_cosh_le_oneDimDeformedMass_sq {k m x : ℝ} (hk : k ≠ 0) (hm : 0 ≤ m) :
    1 + 2 * m * Real.cosh (k * x) ≤ oneDimDeformedMass k ![m, 1] ![x, 0] ^ 2 := by
  have hm_nn : ∀ i : Fin 2, 0 ≤ ![m, 1] i := fun i ↦ by
    fin_cases i <;> [exact hm; exact zero_le_one]
  rw [oneDimDeformedMass_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
  have hrad_nn : 0 ≤ (∑ i : Fin 2, ![m, 1] i ^ 2) + 2 * ∑ i : Fin 2,
      ∑ j ∈ Finset.univ.filter (i < ·), ![m, 1] i * ![m, 1] j *
        Real.cosh (k * (![x, 0] i - ![x, 0] j)) :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg zero_le_two (Finset.sum_nonneg
      fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (hm_nn _) (hm_nn _))
        (Real.cosh_pos _).le))
  rw [Real.sq_sqrt hrad_nn, show (∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (i < ·),
      ![m, 1] i * ![m, 1] j * Real.cosh (k * (![x, 0] i - ![x, 0] j))) =
      ![m, 1] 0 * ![m, 1] 1 * Real.cosh (k * (![x, 0] 0 - ![x, 0] 1)) by
    rw [Fin.sum_univ_two, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
    simp]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, sub_zero,
    mul_one]
  nlinarith [sq_nonneg m]

theorem mass_at_zero_contra {G : GeometryKind}
    {eval : (Fin 2 → MaterialVec G 1) → MaterialVec G 1} {a b : ℝ → MaterialVec G 1}
    (hcont : Continuous (fun t ↦ eval ![a t, b t])) (hm0 : (eval ![a 0, b 0]).mass = 1)
    (hd : ∀ r > 0, ∃ t₁ > 0, t₁ < r ∧ 4 ≤ (eval ![a t₁, b t₁]).mass ^ 2) : False := by
  have hm_cont := ((MaterialVec.continuous_mass G 1).comp hcont).continuousAt (x := 0)
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hm_cont 1 zero_lt_one
  obtain ⟨t₁, ht₁, htr, hsq⟩ := hd r hr
  have hb := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht₁]; exact htr)
  change |(eval ![a t₁, b t₁]).mass - (eval ![a 0, b 0]).mass| < 1 at hb
  rw [hm0] at hb; have hlt2 : (eval ![a t₁, b t₁]).mass < 2 := by linarith [(abs_lt.mp hb).2]
  nlinarith [MaterialVec.mass_nonneg (eval ![a t₁, b t₁])]

end Papers.arxiv_2412_03080
