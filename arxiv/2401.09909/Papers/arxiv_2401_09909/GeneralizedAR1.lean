module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, "One-to-one
   correspondences between discrete multivariate stationary, self-similar and stationary
   increment fields", arXiv:2401.09909 (v1), https://arxiv.org/abs/2401.09909v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09909.Bijection

/-!
# Generalized Multivariate AR(1) Equations and Stationary Solutions

This module formalizes the lagged matrix coefficients $\hat{\Theta}_i$, lagged field evaluations
$\hat{X}_{t, i}$, generalized AR(1) predictor $\hat{\Theta} \star \hat{X}_t$ (including its
$N = 1, 2$ specializations), previous-value field $X_t^- = X_t - \Delta_t X$, and the existence,
uniqueness, and characterization of strictly stationary solutions to generalized multivariate AR(1)
equations driven by noise in $\mathcal{G}_\Theta$ and $\mathcal{G}_{\Theta, 0}$, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_09909.hatTheta`, `Papers.arxiv_2401_09909.hatField`,
  `Papers.arxiv_2401_09909.card_nonzero_hypercube`, `Papers.arxiv_2401_09909.ar1Predictor`,
  `Papers.arxiv_2401_09909.prevValueField`:
  lagged coefficients $\hat{\Theta}_i$, lagged values $\hat{X}_{t, i}$, predictor $\hat{\Theta}
  \star \hat{X}_t$ ($N = 1, 2$ specializations), and previous-value field $X_t^- = X_t - \Delta_t
  X$.
* `Papers.arxiv_2401_09909.stationary_of_ar1`, `Papers.arxiv_2401_09909.stationary_of_ar1_ae`,
  `Papers.arxiv_2401_09909.stationary_ar1_unique`,
  `Papers.arxiv_2401_09909.ar1_of_isStationaryField`,
  `Papers.arxiv_2401_09909.isStationaryField_iff_ar1`,
  `Papers.arxiv_2401_09909.isStationaryField_iff_ar1_ae`,
  `Papers.arxiv_2401_09909.ar1_classGZero_connection`:
  existence, uniqueness, and characterization of stationary generalized AR(1) solutions.

## Source correspondence

* Subsection 2.2 (`\label{sec:results}`, lines 405–461): Definition `\label{defi:hassu}`,
  Example ($N = 1, 2$), Theorem `\label{theorem:first}`, uniqueness Remark, Theorem
  `\label{theorem:second}`, and Theorem `\label{theorem:main}`.
* Section 3 (`\label{sec:proofs}`, lines 760–885): proofs of Theorems `\label{theorem:first}`,
  and the `prevValueField` definition
  (lines 848–852).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator ENNReal Topology

namespace Papers.arxiv_2401_09909

section AR1Algebra

variable {N n : ℕ} {Ω : Type*}

/-! ### Generalized AR(1) predictor $\hat{\Theta} \star \hat{X}_t$ and previous-value field -/

/-- Lagged matrix coefficient $\hat{\Theta}_i = (-1)^{1 + \sum_{l=1}^N i_l} e^{-i \ast \Theta}$
indexed by nonzero binary tuples $i \in \{0, 1\}^N \setminus \{\mathbf{0}\}$. -/
noncomputable def hatTheta (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (i : {i : Fin N → Fin 2 // i ≠ 0}) : Matrix (Fin n) (Fin n) ℝ :=
  ((-1 : ℝ) ^ (1 + ∑ l : Fin N, (i.1 l : ℕ))) •
    NormedSpace.exp (-intTupleMatrixOp (fun l ↦ (i.1 l : ℤ)) Θ)

theorem hatTheta_def (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) (i : {i : Fin N → Fin 2 // i ≠ 0}) :
    hatTheta Θ i = ((-1 : ℝ) ^ (1 + ∑ l : Fin N, (i.1 l : ℕ))) •
      NormedSpace.exp (-intTupleMatrixOp (fun l ↦ (i.1 l : ℤ)) Θ) := by rfl

@[simp, grind =] theorem hatTheta_apply (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (i : {i : Fin N → Fin 2 // i ≠ 0}) :
    hatTheta Θ i = ((-1 : ℝ) ^ (1 + ∑ l : Fin N, (i.1 l : ℕ))) •
      NormedSpace.exp (-intTupleMatrixOp (fun l ↦ (i.1 l : ℤ)) Θ) := by rfl

/-- When $\Theta \in (S_+^n)^N$, every matrix $\hat{\Theta}_i$ is symmetric. -/
theorem IsPosDefTuple.isSymm_hatTheta {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsPosDefTuple Θ) (i : {i : Fin N → Fin 2 // i ≠ 0}) : (hatTheta Θ i).IsSymm :=
  ((hΘ.isSymm_intTupleMatrixOp (fun l ↦ (i.1 l : ℤ))).neg.exp).smul _

/-- Lagged field evaluation $\hat{X}_{t, i} = X_{t_1 - i_1, \dots, t_N - i_N}$ for
$i \in \{0, 1\}^N \setminus \{\mathbf{0}\}$. -/
def hatField (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω)
    (i : {i : Fin N → Fin 2 // i ≠ 0}) : EuclideanSpace ℝ (Fin n) :=
  X (fun l ↦ t l - (i.1 l : ℤ)) ω

theorem hatField_def (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω)
    (i : {i : Fin N → Fin 2 // i ≠ 0}) : hatField X t ω i = X (fun l ↦ t l - (i.1 l : ℤ)) ω := by
  rfl

@[simp, grind =] theorem hatField_apply (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℤ) (ω : Ω) (i : {i : Fin N → Fin 2 // i ≠ 0}) :
    hatField X t ω i = X (fun l ↦ t l - (i.1 l : ℤ)) ω := by rfl

/-- Generalized AR(1) predictor $\hat{\Theta} \star \hat{X}_t = \sum_{i \in \{0,1\}^N, i \neq
\mathbf{0}} (-1)^{1 + \sum_{l=1}^N i_l} e^{-i \ast \Theta} X_{t - i}$. -/
noncomputable def ar1Predictor (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N → Fin 2 ↦ i ≠ 0),
    (-1 : ℤ) ^ (1 + ∑ l : Fin N, (i l : ℕ)) •
      (NormedSpace.exp (-intTupleMatrixOp (fun l ↦ (i l : ℤ)) Θ)).toEuclideanLin
        (X (fun l ↦ t l - (i l : ℤ)) ω)

theorem ar1Predictor_def (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    ar1Predictor Θ X t ω = ∑ i ∈ Finset.univ.filter (fun i : Fin N → Fin 2 ↦ i ≠ 0),
      (-1 : ℤ) ^ (1 + ∑ l : Fin N, (i l : ℕ)) •
        (NormedSpace.exp (-intTupleMatrixOp (fun l ↦ (i l : ℤ)) Θ)).toEuclideanLin
          (X (fun l ↦ t l - (i l : ℤ)) ω) := by rfl

@[simp, grind =] theorem ar1Predictor_apply (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    ar1Predictor Θ X t ω = ∑ i ∈ Finset.univ.filter (fun i : Fin N → Fin 2 ↦ i ≠ 0),
      (-1 : ℤ) ^ (1 + ∑ l : Fin N, (i l : ℕ)) •
        (NormedSpace.exp (-intTupleMatrixOp (fun l ↦ (i l : ℤ)) Θ)).toEuclideanLin
          (X (fun l ↦ t l - (i l : ℤ)) ω) := by rfl

theorem ar1Predictor_add (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (X₁ X₂ : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    ar1Predictor Θ (X₁ + X₂) t ω = ar1Predictor Θ X₁ t ω + ar1Predictor Θ X₂ t ω := by
  simp [smul_add, Finset.sum_add_distrib]

theorem ar1Predictor_sub (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (X₁ X₂ : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω) :
    ar1Predictor Θ (X₁ - X₂) t ω = ar1Predictor Θ X₁ t ω - ar1Predictor Θ X₂ t ω := by
  simp [smul_sub, Finset.sum_sub_distrib]

/-- The index set $\{0, 1\}^N \setminus \{\mathbf{0}\}$ has cardinality $2^N - 1$. -/
theorem card_nonzero_hypercube (N : ℕ) :
    Fintype.card {i : Fin N → Fin 2 // i ≠ 0} = 2 ^ N - 1 := by
  rw [Fintype.card_subtype_compl (fun i : Fin N → Fin 2 ↦ i = 0),
    Fintype.card_subtype_eq (0 : Fin N → Fin 2), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- Under any consistent ordering `e : Fin (2 ^ N - 1) ≃ {i : Fin N → Fin 2 // i ≠ 0}` of
$\hat{\Theta}$ and $\hat{X}_t$, $\hat{\Theta} \star \hat{X}_t$ equals `ar1Predictor Θ X t ω`. -/
theorem matrixTupleVecOp_hatTheta_hatField (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) (ω : Ω)
    (e : Fin (2 ^ N - 1) ≃ {i : Fin N → Fin 2 // i ≠ 0}) :
    matrixTupleVecOp (hatTheta Θ ∘ e) (hatField X t ω ∘ e) = ar1Predictor Θ X t ω := by
  rw [matrixTupleVecOp_def]; dsimp only [Function.comp_apply]
  rw [Equiv.sum_comp e (fun i ↦ (hatTheta Θ i).toEuclideanLin (hatField X t ω i))]
  have hterm (i : {i : Fin N → Fin 2 // i ≠ 0}) :
      (hatTheta Θ i).toEuclideanLin (hatField X t ω i) =
        (-1 : ℤ) ^ (1 + ∑ l : Fin N, (i.1 l : ℕ)) •
          (NormedSpace.exp (-intTupleMatrixOp (fun l ↦ (i.1 l : ℤ)) Θ)).toEuclideanLin
            (X (fun l ↦ t l - (i.1 l : ℤ)) ω) := by
    rw [hatTheta_def, hatField_def, map_smul, LinearMap.smul_apply]
    have hcast : ((-1 : ℝ) ^ (1 + ∑ l : Fin N, (i.1 l : ℕ))) =
        (((-1 : ℤ) ^ (1 + ∑ l : Fin N, (i.1 l : ℕ)) : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, Int.cast_smul_eq_zsmul]
  simp_rw [hterm]; rw [ar1Predictor_def]
  exact (Finset.sum_subtype (Finset.univ.filter fun i : Fin N → Fin 2 ↦ i ≠ 0) (fun _ ↦ by simp)
    (fun i ↦ (-1 : ℤ) ^ (1 + ∑ l : Fin N, (i l : ℕ)) •
      (NormedSpace.exp (-intTupleMatrixOp (fun l ↦ (i l : ℤ)) Θ)).toEuclideanLin
        (X (fun l ↦ t l - (i l : ℤ)) ω))).symm

/-- One-parameter ($N = 1$) specialization: $\hat{\Theta} \star \hat{X}_t = e^{-\Theta_0} X_{t-1}$.
-/
theorem ar1Predictor_fin_one (Θ : Fin 1 → Matrix (Fin n) (Fin n) ℝ)
    (X : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin 1 → ℤ) (ω : Ω) :
    ar1Predictor Θ X t ω = (NormedSpace.exp (-Θ 0)).toEuclideanLin (X (t - 1) ω) := by
  let i₁ : Fin 1 → Fin 2 := fun _ ↦ 1
  have hfilt : Finset.univ.filter (fun i : Fin 1 → Fin 2 ↦ i ≠ 0) = {i₁} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hne ↦ ?_, ?_⟩
    · funext l; fin_cases l
      have h0 : i 0 ≠ 0 := fun h0 ↦ hne (funext fun k ↦ by fin_cases k; exact h0)
      have hilt := (i 0).isLt; have hne0 : (i 0 : ℕ) ≠ 0 := fun h ↦ h0 (Fin.ext h)
      exact Fin.ext (by change (i 0 : ℕ) = 1; omega)
    · rintro rfl h0; exact absurd (congrFun h0 0) (by decide)
  rw [ar1Predictor_def, hfilt, Finset.sum_singleton]
  have hsum : (1 + ∑ l : Fin 1, (i₁ l : ℕ)) = 2 := by decide
  have hop : intTupleMatrixOp (fun l : Fin 1 ↦ (i₁ l : ℤ)) Θ = Θ 0 := by
    rw [intTupleMatrixOp_def, Fintype.sum_unique]; simp [i₁]
  have harg : (fun l : Fin 1 ↦ t l - (i₁ l : ℤ)) = t - 1 := by funext l; fin_cases l; simp [i₁]
  rw [hsum, hop, harg]; simp

/-- Two-parameter ($N = 2$) specialization:
$\hat{\Theta} \star \hat{X}_t = e^{-\Theta_1} X_{t_1 - 1, t_2} + e^{-\Theta_2} X_{t_1, t_2 - 1} -
e^{-\Theta_1 - \Theta_2} X_{t_1 - 1, t_2 - 1}$. -/
theorem ar1Predictor_fin_two (Θ : Fin 2 → Matrix (Fin n) (Fin n) ℝ)
    (X : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin 2 → ℤ) (ω : Ω) :
    ar1Predictor Θ X t ω =
      (NormedSpace.exp (-Θ 0)).toEuclideanLin (X ![t 0 - 1, t 1] ω) +
        (NormedSpace.exp (-Θ 1)).toEuclideanLin (X ![t 0, t 1 - 1] ω) -
        (NormedSpace.exp (-Θ 0 - Θ 1)).toEuclideanLin (X ![t 0 - 1, t 1 - 1] ω) := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun i ↦ (i 0, i 1), left_inv := fun ⟨_, _⟩ ↦ rfl,
      right_inv := fun i ↦ by funext k; fin_cases k <;> rfl }
  rw [ar1Predictor_def, Finset.sum_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have he00 : e (0, 0) = 0 := by funext l; fin_cases l <;> rfl
  have he01 : e (0, 1) ≠ 0 := fun h ↦ by have := congrFun h 1; simp [e] at this
  have he10 : e (1, 0) ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e] at this
  have he11 : e (1, 1) ≠ 0 := fun h ↦ by have := congrFun h 0; simp [e] at this
  have hop01 : -intTupleMatrixOp (fun l ↦ (e (0, 1) l : ℤ)) Θ = -Θ 1 := by
    rw [intTupleMatrixOp_def, Fin.sum_univ_two]; simp [e]
  have hop10 : -intTupleMatrixOp (fun l ↦ (e (1, 0) l : ℤ)) Θ = -Θ 0 := by
    rw [intTupleMatrixOp_def, Fin.sum_univ_two]; simp [e]
  have hop11 : -intTupleMatrixOp (fun l ↦ (e (1, 1) l : ℤ)) Θ = -Θ 0 - Θ 1 := by
    rw [intTupleMatrixOp_def, Fin.sum_univ_two]
    have h10 : ((e (1, 1) 0 : ℤ)) = 1 := rfl
    have h11 : ((e (1, 1) 1 : ℤ)) = 1 := rfl
    rw [h10, h11, one_smul, one_smul]; abel
  have hx (a b : Fin 2) : (fun l : Fin 2 ↦ t l - (e (a, b) l : ℤ)) =
      ![t 0 - (a : ℤ), t 1 - (b : ℤ)] := by funext l; fin_cases l <;> rfl
  have hs01 : 1 + ((e (0, 1) 0 : ℕ) + (e (0, 1) 1 : ℕ)) = 2 := by decide
  have hs10 : 1 + ((e (1, 0) 0 : ℕ) + (e (1, 0) 1 : ℕ)) = 2 := by decide
  have hs11 : 1 + ((e (1, 1) 0 : ℕ) + (e (1, 1) 1 : ℕ)) = 3 := by decide
  have hp3 : (-1 : ℤ) ^ 3 = -1 := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ absurd he00 h, ite_eq_left_iff.mpr fun h ↦ absurd he01 h,
    ite_eq_left_iff.mpr fun h ↦ absurd he10 h, ite_eq_left_iff.mpr fun h ↦ absurd he11 h,
    hop01, hop10, hop11, hx 0 1, hx 1 0, hx 1 1, hs01, hs10, hs11, neg_one_sq, hp3, one_smul,
    neg_one_smul]
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_one, Nat.cast_one]; abel

/-- Previous-value field $X_t^- = X_t - \Delta_t X$ of a field $X$ at $t \in \mathbb{Z}^N$. -/
def prevValueField {E : Type*} [AddCommGroup E] (X : (Fin N → ℤ) → Ω → E) (t : Fin N → ℤ)
    (ω : Ω) : E := X t ω - unitCubeIncrement X t ω

theorem prevValueField_def {E : Type*} [AddCommGroup E] (X : (Fin N → ℤ) → Ω → E) (t : Fin N → ℤ)
    (ω : Ω) : prevValueField X t ω = X t ω - unitCubeIncrement X t ω := by rfl

@[simp, grind =] theorem prevValueField_apply {E : Type*} [AddCommGroup E]
    (X : (Fin N → ℤ) → Ω → E) (t : Fin N → ℤ) (ω : Ω) :
    prevValueField X t ω = X t ω - unitCubeIncrement X t ω := by rfl

/-- Alternating-sum representation $X_t^- = \sum_{i \in \{0,1\}^N, i \neq \mathbf{0}}
(-1)^{1 + \sum_{l=1}^N i_l} X_{t - i}$. -/
theorem prevValueField_eq_sum {E : Type*} [AddCommGroup E] (X : (Fin N → ℤ) → Ω → E)
    (t : Fin N → ℤ) (ω : Ω) : prevValueField X t ω =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N → Fin 2 ↦ i ≠ 0),
        (-1 : ℤ) ^ (1 + ∑ l : Fin N, (i l : ℕ)) • X (fun l ↦ t l - (i l : ℤ)) ω := by
  classical
  rw [prevValueField_def, unitCubeIncrement_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin N → Fin 2))]
  have h0 : (-1 : ℤ) ^ (∑ l : Fin N, ((0 : Fin N → Fin 2) l : ℕ)) •
      X (fun l ↦ t l - ((0 : Fin N → Fin 2) l : ℤ)) ω = X t ω := by
    have harg : (fun l : Fin N ↦ t l - ((0 : Fin N → Fin 2) l : ℤ)) = t := by funext l; simp
    rw [harg]; simp
  have herase : (Finset.univ.erase (0 : Fin N → Fin 2)) =
      Finset.univ.filter (fun i : Fin N → Fin 2 ↦ i ≠ 0) := by ext i; simp [and_comm]
  rw [h0, sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib, herase]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add, pow_one, neg_one_mul, neg_smul]

/-- For $\Theta \in (S_+^n)^N_c$, applying $e^{-t \ast \Theta}$ to $X_t^-$ of $\mathcal{L}_\Theta
X$ yields $\hat{\Theta} \star \hat{X}_t$. -/
theorem toEuclideanLin_exp_neg_prevValueField_lamperti {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsCommPosDefTuple Θ) (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ)
    (ω : Ω) : (NormedSpace.exp (-intTupleMatrixOp t Θ)).toEuclideanLin
      (prevValueField (lamperti Θ X) t ω) = ar1Predictor Θ X t ω := by
  rw [prevValueField_eq_sum, map_sum, ar1Predictor_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, lamperti_apply, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
  have hlin : -intTupleMatrixOp t Θ + intTupleMatrixOp (fun l ↦ t l - (i l : ℤ)) Θ =
      -intTupleMatrixOp (fun l ↦ (i l : ℤ)) Θ := by
    change -intTupleMatrixOp t Θ + intTupleMatrixOp (t - fun l ↦ (i l : ℤ)) Θ = _
    rw [intTupleMatrixOp_sub_left]; abel
  rw [← exp_add_of_commute _ _ (hΘ.commute_intTupleMatrixOp t (fun l ↦ t l - (i l : ℤ))).neg_left,
    hlin]

/-- Key algebraic bridge: for $\Theta \in (S_+^n)^N_c$,
$e^{-t \ast \Theta} \Delta_t (\mathcal{L}_\Theta X) = X_t - \hat{\Theta} \star \hat{X}_t$. -/
theorem toEuclideanLin_exp_neg_unitCubeIncrement_lamperti {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsCommPosDefTuple Θ) (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ)
    (ω : Ω) : (NormedSpace.exp (-intTupleMatrixOp t Θ)).toEuclideanLin
      (unitCubeIncrement (lamperti Θ X) t ω) = X t ω - ar1Predictor Θ X t ω := by
  have hprev : unitCubeIncrement (lamperti Θ X) t ω =
      lamperti Θ X t ω - prevValueField (lamperti Θ X) t ω := by rw [prevValueField_def]; abel
  rw [hprev, map_sub, lamperti_apply, toEuclideanLin_exp_neg_apply_exp,
    toEuclideanLin_exp_neg_prevValueField_lamperti hΘ]

/-- Inverted form $\Delta_t (\mathcal{L}_\Theta X) = e^{t \ast \Theta} (X_t - \hat{\Theta} \star
\hat{X}_t)$ for $\Theta \in (S_+^n)^N_c$. -/
theorem unitCubeIncrement_lamperti_eq {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsCommPosDefTuple Θ) (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ)
    (ω : Ω) : unitCubeIncrement (lamperti Θ X) t ω =
      (NormedSpace.exp (intTupleMatrixOp t Θ)).toEuclideanLin (X t ω - ar1Predictor Θ X t ω) := by
  rw [← toEuclideanLin_exp_neg_unitCubeIncrement_lamperti hΘ, toEuclideanLin_exp_apply_exp_neg]

/-- Deterministic generalized AR(1) decomposition: for any $\Theta \in (S_+^n)^N_c$ and field $X$,
$X_t = \hat{\Theta} \star \hat{X}_t + \Delta_t ((\mathcal{M}_\Theta \circ \mathcal{L}_\Theta)(X))$
pointwise for all $t \in \mathbb{Z}^N$. -/
theorem ar1_identity_incrementTransform_lamperti {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsCommPosDefTuple Θ) (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ)
    (ω : Ω) : X t ω = ar1Predictor Θ X t ω +
      unitCubeIncrement (incrementTransform Θ (lamperti Θ X)) t ω := by
  rw [unitCubeIncrement_incrementTransform, toEuclideanLin_exp_neg_unitCubeIncrement_lamperti hΘ,
    add_sub_cancel]

private def partialInc {E : Type*} [AddCommGroup E] (k : ℕ) (Z : (Fin N → ℤ) → Ω → E)
    (t : Fin N → ℤ) (ω : Ω) : E :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N → Fin 2 ↦ ∀ l : Fin N, k ≤ (l : ℕ) → i l = 0),
    (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) • Z (fun l ↦ t l - (i l : ℤ)) ω

private theorem partialInc_zero {E : Type*} [AddCommGroup E] (Z : (Fin N → ℤ) → Ω → E)
    (t : Fin N → ℤ) (ω : Ω) : partialInc 0 Z t ω = Z t ω := by
  have hfilt : Finset.univ.filter (fun i : Fin N → Fin 2 ↦ ∀ l : Fin N, 0 ≤ (l : ℕ) → i l = 0) =
      {0} := by ext i; simp [funext_iff]
  have harg : (fun l : Fin N ↦ t l - ((0 : Fin N → Fin 2) l : ℤ)) = t := by funext l; simp
  rw [partialInc, hfilt, Finset.sum_singleton, harg]; simp

private theorem partialInc_self {E : Type*} [AddCommGroup E] (Z : (Fin N → ℤ) → Ω → E)
    (t : Fin N → ℤ) (ω : Ω) : partialInc N Z t ω = unitCubeIncrement Z t ω := by
  have hfilt : Finset.univ.filter (fun i : Fin N → Fin 2 ↦ ∀ l : Fin N, N ≤ (l : ℕ) → i l = 0) =
      Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fun l hl ↦ absurd l.isLt (not_lt.mpr hl)
  rw [partialInc, hfilt, unitCubeIncrement_def]

private theorem partialInc_succ {E : Type*} [AddCommGroup E] {k : ℕ} (hk : k < N)
    (Z : (Fin N → ℤ) → Ω → E) (t : Fin N → ℤ) (ω : Ω) :
    partialInc (k + 1) Z t ω =
      partialInc k Z t ω - partialInc k Z (Function.update t ⟨k, hk⟩ (t ⟨k, hk⟩ - 1)) ω := by
  let j₀ : Fin N := ⟨k, hk⟩
  let S₀ := Finset.univ.filter (fun i : Fin N → Fin 2 ↦ ∀ l : Fin N, k ≤ (l : ℕ) → i l = 0)
  let S₁ := Finset.univ.filter (fun i : Fin N → Fin 2 ↦ ∀ l : Fin N, k + 1 ≤ (l : ℕ) → i l = 0)
  let term (s : Fin N → ℤ) (i : Fin N → Fin 2) : E :=
    (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) • Z (fun l ↦ s l - (i l : ℤ)) ω
  change (∑ i ∈ S₁, term t i) =
    (∑ i ∈ S₀, term t i) - ∑ i ∈ S₀, term (Function.update t j₀ (t j₀ - 1)) i
  rw [← Finset.sum_filter_add_sum_filter_not S₁ (fun i ↦ i j₀ = 0)]
  have hzero : S₁.filter (fun i ↦ i j₀ = 0) = S₀ := by
    ext i; simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨h1, hj⟩ l hlk ↦ ?_, fun h ↦ ⟨fun l hl ↦ h l (by omega), h j₀ le_rfl⟩⟩
    by_cases hkeq : (l : ℕ) = k
    · exact (Fin.ext hkeq : l = j₀) ▸ hj
    · exact h1 l (by omega)
  have hone : (∑ i ∈ S₁.filter (fun i ↦ ¬ i j₀ = 0), term t i) =
      -∑ g ∈ S₀, term (Function.update t j₀ (t j₀ - 1)) g := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun i ↦ Function.update i j₀ 0) (fun g ↦ Function.update g j₀ 1)
      ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro l hlk; by_cases hlj : l = j₀
      · subst hlj; simp
      · have : (l : ℕ) ≠ k := fun h ↦ hlj (Fin.ext h)
        rw [Function.update_of_ne hlj]; exact hi.1 l (by omega)
    · intro g hg; simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      refine ⟨fun l hl ↦ ?_, by simp⟩
      have hlj : l ≠ j₀ := fun heq ↦ by have : (l : ℕ) = k := congrArg Fin.val heq; omega
      rw [Function.update_of_ne hlj]; exact hg l (by omega)
    · intro i hi; simp only [Finset.mem_filter] at hi; funext l; by_cases hlj : l = j₀
      · subst hlj; have := (i j₀).isLt; have : (i j₀ : ℕ) ≠ 0 := fun h ↦ hi.2 (Fin.ext h)
        rw [Function.update_idem, Function.update_self]; exact Fin.ext (by change 1 = _; omega)
      · simp [Function.update_of_ne hlj]
    · intro g hg; simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hg; funext l
      by_cases hlj : l = j₀
      · subst hlj; simp [hg j₀ le_rfl]
      · simp [Function.update_of_ne hlj]
    · intro i hi; simp only [Finset.mem_filter] at hi; dsimp only [term]
      have hi1 : i j₀ = 1 := Fin.ext <| by
        have := (i j₀).isLt; have : (i j₀ : ℕ) ≠ 0 := fun h ↦ hi.2 (Fin.ext h); omega
      have hsum : (∑ l : Fin N, (i l : ℕ)) =
          (∑ l : Fin N, (Function.update i j₀ 0 l : ℕ)) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ (fun l ↦ (Function.update i j₀ 0 l : ℕ)) (Finset.mem_univ j₀)]
        have her := Finset.sum_congr rfl fun l (hl : l ∈ Finset.univ.erase j₀) ↦
          congrArg Fin.val (Function.update_of_ne (Finset.ne_of_mem_erase hl) 0 i)
        rw [her, Function.update_self, hi1]; simp [add_comm]
      have harg : (fun l : Fin N ↦ t l - (i l : ℤ)) =
          fun l ↦ Function.update t j₀ (t j₀ - 1) l - (Function.update i j₀ 0 l : ℤ) := by
        funext l; by_cases hlj : l = j₀
        · subst hlj; simp [hi1]
        · simp [Function.update_of_ne hlj]
      rw [hsum, harg, pow_add, pow_one, mul_neg, mul_one, neg_smul]
  rw [hzero, hone, ← sub_eq_add_neg]

end AR1Algebra

section AR1Helpers

variable {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem ar1Predictor_congr (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {X X' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (h : ∀ u : Fin N → ℤ, X u =ᵐ[P] X' u)
    (t : Fin N → ℤ) : ar1Predictor Θ X t =ᵐ[P] ar1Predictor Θ X' t := by
  let S := Finset.univ.filter (fun i : Fin N → Fin 2 ↦ i ≠ 0)
  filter_upwards [S.eventually_all.mpr fun i _ ↦ h (fun l ↦ t l - (i l : ℤ))] with ω hω
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hω i hi]

theorem AEMeasurable.ar1Predictor (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hX : ∀ u : Fin N → ℤ, AEMeasurable (X u) P)
    (t : Fin N → ℤ) : AEMeasurable (Papers.arxiv_2401_09909.ar1Predictor Θ X t) P :=
  Finset.aemeasurable_fun_sum _ fun i _ ↦
    (continuous_zsmul ((-1 : ℤ) ^ (1 + ∑ l : Fin N, (i l : ℕ)))).measurable.comp_aemeasurable <|
      (toEuclideanCLM (𝕜 := ℝ)
        (NormedSpace.exp (-intTupleMatrixOp (fun l ↦ (i l : ℤ)) Θ))).continuous.measurable
        |>.comp_aemeasurable (hX (fun l ↦ t l - (i l : ℤ)))

/-- For every $G \in \mathcal{G}_\Theta$, the field
$X^* = (\mathcal{L}_\Theta^{-1} \circ \mathcal{M}_\Theta^{-1})(G)$ satisfies
$X^*_t = \hat{\Theta} \star \hat{X}^*_t + \Delta_t G$ $P$-almost surely at every $t \in
\mathbb{Z}^N$. -/
theorem MemClassG.ar1_lampertiInv_incrementTransformInv_ae_eq
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hG : MemClassG P Θ G) (t : Fin N → ℤ) :
    lampertiInv Θ (incrementTransformInv P Θ G) t =ᵐ[P]
      fun ω ↦ ar1Predictor Θ (lampertiInv Θ (incrementTransformInv P Θ G)) t ω +
        unitCubeIncrement G t ω := by
  let X_star := lampertiInv Θ (incrementTransformInv P Θ G)
  filter_upwards [hG.unitCubeIncrement_ae_eq_exp_neg_weightedIncrementLimit t] with ω hω
  have hid := toEuclideanLin_exp_neg_unitCubeIncrement_lamperti hG.isCommPosDefTuple X_star t ω
  have hlam : lamperti Θ X_star = weightedIncrementLimit P Θ G := by
    rw [lamperti_lampertiInv, incrementTransformInv_eq_weightedIncrementLimit]
  rw [hlam, ← hω] at hid
  change X_star t ω = ar1Predictor Θ X_star t ω + unitCubeIncrement G t ω
  rw [hid, add_sub_cancel]

private theorem tendstoInMeasure_add_zero {ι E : Type*} [SeminormedAddCommGroup E] {l : Filter ι}
    {f f' : ι → Ω → E} (hf : TendstoInMeasure P f l 0) (hf' : TendstoInMeasure P f' l 0) :
    TendstoInMeasure P (fun i ω ↦ f i ω + f' i ω) l 0 := by
  rw [tendstoInMeasure_iff_norm] at hf hf' ⊢; intro ε hε
  have h0 : Tendsto
      (fun i ↦ P {ω | ε / 2 ≤ ‖f i ω - 0‖} + P {ω | ε / 2 ≤ ‖f' i ω - 0‖}) l (𝓝 0) := by
    simpa using (hf (ε / 2) (half_pos hε)).add (hf' (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ ↦ zero_le) fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.zero_apply, sub_zero] at hω ⊢
  by_contra! hlt; linarith [norm_add_le (f i ω) (f' i ω), hlt.1, hlt.2]

private theorem tendstoInMeasure_of_norm_le_zero {ι E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {l : Filter ι} {f : ι → Ω → E} {f' : ι → Ω → F} {C : ℝ}
    (hC : 0 ≤ C) (hle : ∀ i ω, ‖f' i ω‖ ≤ C * ‖f i ω‖) (hf : TendstoInMeasure P f l 0) :
    TendstoInMeasure P f' l 0 := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢; intro ε hε
  have hK : 0 < C + 1 := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hf (ε / (C + 1)) (div_pos hε hK)) (fun _ ↦ zero_le) fun i ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
  rw [div_le_iff₀ hK]; nlinarith [hle i ω, norm_nonneg (f i ω)]

private theorem tendstoInMeasure_zsmul_zero {ι E : Type*} [SeminormedAddCommGroup E] {l : Filter ι}
    {f : ι → Ω → E} (c : ℤ) (hf : TendstoInMeasure P f l 0) :
    TendstoInMeasure P (fun i ω ↦ c • f i ω) l 0 :=
  tendstoInMeasure_of_norm_le_zero (norm_nonneg c) (fun _ _ ↦ norm_zsmul_le _ _) hf

private theorem tendstoInMeasure_sub_zero {ι E : Type*} [SeminormedAddCommGroup E] {l : Filter ι}
    {f f' : ι → Ω → E} (hf : TendstoInMeasure P f l 0) (hf' : TendstoInMeasure P f' l 0) :
    TendstoInMeasure P (fun i ω ↦ f i ω - f' i ω) l 0 := by
  simpa only [sub_eq_add_neg, neg_one_smul] using
    tendstoInMeasure_add_zero hf (tendstoInMeasure_zsmul_zero (-1) hf')

private theorem tendstoInMeasure_clm_comp_zero {ι E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {f : ι → Ω → E}
    (T : E →L[ℝ] F) (hf : TendstoInMeasure P f l 0) :
    TendstoInMeasure P (fun i ω ↦ T (f i ω)) l 0 :=
  tendstoInMeasure_of_norm_le_zero (norm_nonneg T) (fun _ _ ↦ T.le_opNorm _) hf

private theorem tendstoInMeasure_finset_sum_zero {ι α E : Type*} [SeminormedAddCommGroup E]
    {l : Filter ι} (s : Finset α) {f : α → ι → Ω → E}
    (hf : ∀ a ∈ s, TendstoInMeasure P (f a) l 0) :
    TendstoInMeasure P (fun i ω ↦ ∑ a ∈ s, f a i ω) l 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    have hemp : {ω : Ω | ε ≤ edist (0 : E) (0 : E)} = ∅ := by ext ω; simp [edist_self, hε.not_ge]
    simpa only [Finset.sum_empty, Pi.zero_apply, hemp, measure_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using tendstoInMeasure_add_zero
      (hf a (Finset.mem_insert_self a s)) (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem ae_eq_zero_of_tendstoInMeasure_const {ι E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} [NeBot l] [IsCountablyGenerated l] {g : Ω → E}
    (h : TendstoInMeasure P (fun _ : ι ↦ g) l 0) : g =ᵐ[P] 0 := by
  refine tendstoInMeasure_ae_unique (fun ε hε ↦ ?_) h
  have hemp : {ω : Ω | ε ≤ edist (g ω) (g ω)} = ∅ := by ext ω; simp [edist_self, hε.not_ge]
  simpa only [hemp, measure_empty] using tendsto_const_nhds

/-- Single-coordinate exponential decay in probability for any strictly stationary field: when
$\Theta \in (S_+^n)^N$, $e^{m \Theta_j} X_{t_1, \dots, m, \dots, t_N} \to 0$ in probability as
$m \to -\infty$. -/
theorem IsStationaryField.tendstoInMeasure_exp_zsmul_atBot_zero [IsFiniteMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsPosDefTuple Θ)
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsStationaryField X P)
    (j : Fin N) (t : Fin N → ℤ) :
    TendstoInMeasure P
      (fun m : ℤ ↦ fun ω ↦
        (NormedSpace.exp (m • Θ j)).toEuclideanLin (X (Function.update t j m) ω)) atBot 0 := by
  rw [tendstoInMeasure_iff_norm]; intro ε hε
  have hid (m : ℤ) :
      IdentDistrib
        (fun ω ↦ (NormedSpace.exp (m • Θ j)).toEuclideanLin (X (Function.update t j m) ω))
        (fun ω ↦ (NormedSpace.exp (m • Θ j)).toEuclideanLin (X 0 ω)) P P :=
    (hX.identDistrib_eval (Function.update t j m) 0).comp
      (toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (m • Θ j))).continuous.measurable
  have heq (m : ℤ) :
      P {ω | ε ≤ ‖(NormedSpace.exp (m • Θ j)).toEuclideanLin (X (Function.update t j m) ω) - 0‖} =
        P {ω | ε ≤ ‖(NormedSpace.exp (m • Θ j)).toEuclideanLin (X 0 ω)‖} := by
    have hm := (hid m).measure_mem_eq (s := {v : EuclideanSpace ℝ (Fin n) | ε ≤ ‖v‖})
      (measurableSet_Ici.preimage continuous_norm.measurable)
    simpa only [Set.preimage_ofPred_eq, Pi.zero_apply, sub_zero] using hm
  simp_rw [Pi.zero_apply, heq]; rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
  let S : ℕ → Set Ω := fun K ↦ {ω | (K : ℝ) < ‖X 0 ω‖}
  have hS_null (K : ℕ) : NullMeasurableSet (S K) P :=
    (hX.aemeasurable 0).nullMeasurable (measurableSet_Ioi.preimage continuous_norm.measurable)
  have hS_anti : Antitone S := fun _ _ hK _ (hω : _ < ‖X 0 _‖) ↦
    lt_of_le_of_lt (Nat.cast_le.mpr hK) hω
  have hS_inter : (⋂ K : ℕ, S K) = ∅ := by
    ext ω; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, S,
      Set.mem_ofPred_eq, not_lt]; exact ⟨⌈‖X 0 ω‖⌉₊, Nat.le_ceil _⟩
  have hS_tendsto : Tendsto (P ∘ S) atTop (𝓝 0) := by
    simpa only [hS_inter, measure_empty] using
      tendsto_measure_iInter_atTop hS_null hS_anti ⟨0, measure_ne_top P _⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hS_tendsto δ hδ)
  have hKpos : 0 < ((K + 1 : ℕ) : ℝ) := by positivity
  have hA := tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_exp_zsmul_atBot_zero hΘ j)
  filter_upwards [hA.eventually (gt_mem_nhds (div_pos hε hKpos))] with m hm
  refine (measure_mono fun ω hω ↦ ?_).trans (hK (K + 1) (Nat.le_succ K))
  simp only [Set.mem_ofPred_eq, S] at hω ⊢; by_contra! hle
  have hop : ‖(NormedSpace.exp (m • Θ j)).toEuclideanLin (X 0 ω)‖ ≤
      ‖NormedSpace.exp (m • Θ j)‖ * ‖X 0 ω‖ := by
    have h1 := (toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (m • Θ j))).le_opNorm (X 0 ω)
    rwa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] at h1
  have hlt : ‖NormedSpace.exp (m • Θ j)‖ * ‖X 0 ω‖ < ε := calc
    ‖NormedSpace.exp (m • Θ j)‖ * ‖X 0 ω‖ ≤
        ‖NormedSpace.exp (m • Θ j)‖ * ((K + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ < (ε / ((K + 1 : ℕ) : ℝ)) * ((K + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_right hm hKpos
    _ = ε := div_mul_cancel₀ ε hKpos.ne'
  linarith

private theorem partialInc_descent_step {k : ℕ} (hk : k < N)
    {Z : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hZ_decay : ∀ (j : Fin N) (s : Fin N → ℤ),
      TendstoInMeasure P (fun m : ℤ ↦ Z (Function.update s j m)) atBot 0)
    (hsucc : ∀ u : Fin N → ℤ, partialInc (k + 1) Z u =ᵐ[P] 0) :
    ∀ t : Fin N → ℤ, partialInc k Z t =ᵐ[P] 0 := fun t ↦ by
  let j₀ : Fin N := ⟨k, hk⟩
  have hiter (d : ℕ) :
      partialInc k Z t =ᵐ[P] partialInc k Z (Function.update t j₀ (t j₀ - (d : ℤ))) := by
    induction d with
    | zero => simp
    | succ d ih =>
      let u : Fin N → ℤ := Function.update t j₀ (t j₀ - (d : ℤ))
      have hu_step : partialInc k Z u =ᵐ[P] partialInc k Z (Function.update u j₀ (u j₀ - 1)) := by
        filter_upwards [hsucc u] with ω hω
        rw [partialInc_succ hk Z u ω] at hω; exact sub_eq_zero.mp hω
      have hupd : Function.update u j₀ (u j₀ - 1) =
          Function.update t j₀ (t j₀ - ((d + 1 : ℕ) : ℤ)) := by
        dsimp only [u]; rw [Function.update_self, Function.update_idem]; congr 1; push_cast; ring
      exact ih.trans (hupd ▸ hu_step)
  have hev : ∀ᶠ m : ℤ in atBot,
      partialInc k Z (Function.update t j₀ m) =ᵐ[P] partialInc k Z t := by
    filter_upwards [eventually_le_atBot (t j₀)] with m hm
    have hm_eq : m = t j₀ - ((t j₀ - m).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hm)]; ring
    rw [hm_eq]; exact (hiter (t j₀ - m).toNat).symm
  let S₀ := Finset.univ.filter (fun i : Fin N → Fin 2 ↦ ∀ l : Fin N, k ≤ (l : ℕ) → i l = 0)
  have htend : TendstoInMeasure P
      (fun m : ℤ ↦ partialInc k Z (Function.update t j₀ m)) atBot 0 := by
    have hrew (m : ℤ) (ω : Ω) :
        partialInc k Z (Function.update t j₀ m) ω = ∑ i ∈ S₀,
          (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) •
            Z (Function.update (fun l ↦ t l - (i l : ℤ)) j₀ m) ω := by
      rw [partialInc]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij0 : i j₀ = 0 := (Finset.mem_filter.mp hi).2 j₀ le_rfl
      congr 2; funext l; by_cases hlj : l = j₀
      · subst hlj; simp [hij0]
      · simp [Function.update_of_ne hlj]
    simp_rw [fun m ↦ funext (hrew m)]
    exact tendstoInMeasure_finset_sum_zero S₀ fun i _ ↦
      tendstoInMeasure_zsmul_zero ((-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)))
        (hZ_decay j₀ (fun l ↦ t l - (i l : ℤ)))
  exact ae_eq_zero_of_tendstoInMeasure_const (htend.congr' hev EventuallyEq.rfl)

private theorem homogeneous_ar1_ae_eq_zero {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΘ : IsCommPosDefTuple Θ) {D : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hD_decay : ∀ (j : Fin N) (t : Fin N → ℤ),
      TendstoInMeasure P
        (fun m : ℤ ↦ fun ω ↦
          (NormedSpace.exp (m • Θ j)).toEuclideanLin (D (Function.update t j m) ω)) atBot 0)
    (hD_ar1 : ∀ t : Fin N → ℤ, D t =ᵐ[P] ar1Predictor Θ D t) :
    ∀ t : Fin N → ℤ, D t =ᵐ[P] 0 := by
  let Z := lamperti Θ D
  have hZ_inc (t : Fin N → ℤ) : unitCubeIncrement Z t =ᵐ[P] 0 := by
    filter_upwards [hD_ar1 t] with ω hω
    rw [unitCubeIncrement_lamperti_eq hΘ D t ω, hω, sub_self, map_zero]; rfl
  have hZ_decay (j : Fin N) (s : Fin N → ℤ) :
      TendstoInMeasure P (fun m : ℤ ↦ Z (Function.update s j m)) atBot 0 := by
    let T := toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (intTupleMatrixOp (Function.update s j 0) Θ))
    have hfac (m : ℤ) (ω : Ω) : Z (Function.update s j m) ω =
        T ((NormedSpace.exp (m • Θ j)).toEuclideanLin (D (Function.update s j m) ω)) := by
      have hupd : Function.update s j m = Pi.single j m + Function.update s j 0 := by
        ext l; by_cases hlj : l = j
        · subst hlj; simp
        · simp [Function.update_of_ne hlj, Pi.single_eq_of_ne hlj]
      have hexp : NormedSpace.exp (intTupleMatrixOp (Function.update s j m) Θ) =
          NormedSpace.exp (intTupleMatrixOp (Function.update s j 0) Θ) *
            NormedSpace.exp (m • Θ j) := by
        rw [hupd, hΘ.exp_intTupleMatrixOp_add, intTupleMatrixOp_single]
      dsimp only [Z, T]
      rw [lamperti_apply, toEuclideanCLM_apply, hexp, toEuclideanLin, toLpLin_mul_same,
        LinearMap.comp_apply]
    simpa only [fun m ↦ funext (hfac m)] using tendstoInMeasure_clm_comp_zero T (hD_decay j s)
  have hdesc (d : ℕ) : d ≤ N → ∀ u : Fin N → ℤ, partialInc (N - d) Z u =ᵐ[P] 0 := by
    induction d with
    | zero => intro _ u; simpa only [Nat.sub_zero, funext (partialInc_self Z u)] using hZ_inc u
    | succ d ih =>
      intro hd u; have hsub : N - (d + 1) + 1 = N - d := by omega
      have hprev : ∀ v : Fin N → ℤ, partialInc (N - (d + 1) + 1) Z v =ᵐ[P] 0 := fun v ↦ by
        rw [hsub]; exact ih (Nat.le_of_succ_le hd) v
      exact partialInc_descent_step (by omega) hZ_decay hprev u
  intro t
  have hZ0 : Z t =ᵐ[P] 0 := by
    have h0 := hdesc N le_rfl t; rw [Nat.sub_self] at h0
    simpa only [funext (partialInc_zero Z t)] using h0
  filter_upwards [hZ0] with ω hω
  have hinv : D t ω = lampertiInv Θ Z t ω := by simp [Z]
  rw [hinv, lampertiInv_apply, hω, Pi.zero_apply, map_zero]

end AR1Helpers

section AR1Theorems

variable {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}

/-- Existence and formula for stationary solutions of generalized AR(1) equations ($P$-a.e. form):
if $\Theta \in (S_+^n)^N_c$, $e^{m \Theta_j} X_{t_1, \dots, m, \dots, t_N} \to 0$ in probability
as $m \to -\infty$ for every coordinate $j$, $G \in \mathcal{G}_\Theta$, and
$X_t = \hat{\Theta} \star \hat{X}_t + \Delta_t G$ $P$-a.e. for every $t \in \mathbb{Z}^N$, then
$X$ is strictly stationary and $X = (\mathcal{L}_\Theta^{-1} \circ \mathcal{M}_\Theta^{-1})(G)$
$P$-almost surely. -/
theorem stationary_of_ar1_ae (hΘ : IsCommPosDefTuple Θ)
    {X G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hdecay : ∀ (j : Fin N) (t : Fin N → ℤ),
      TendstoInMeasure P
        (fun m : ℤ ↦ fun ω ↦
          (NormedSpace.exp (m • Θ j)).toEuclideanLin (X (Function.update t j m) ω)) atBot 0)
    (hG : MemClassG P Θ G)
    (har1 : ∀ t : Fin N → ℤ,
      X t =ᵐ[P] fun ω ↦ ar1Predictor Θ X t ω + unitCubeIncrement G t ω) :
    IsStationaryField X P ∧
      ∀ t : Fin N → ℤ, X t =ᵐ[P] lampertiInv Θ (incrementTransformInv P Θ G) t := by
  let X_star := lampertiInv Θ (incrementTransformInv P Θ G)
  have hX_star_stat : IsStationaryField X_star P :=
    hG.isStationaryField_lampertiInv_incrementTransformInv
  have hX_star_decay := hX_star_stat.tendstoInMeasure_exp_zsmul_atBot_zero hΘ.isPosDefTuple
  have hX_star_ar1 := hG.ar1_lampertiInv_incrementTransformInv_ae_eq
  let D : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n) := X - X_star
  have hD_decay (j : Fin N) (t : Fin N → ℤ) :
      TendstoInMeasure P
        (fun m : ℤ ↦ fun ω ↦
          (NormedSpace.exp (m • Θ j)).toEuclideanLin (D (Function.update t j m) ω)) atBot 0 := by
    refine (tendstoInMeasure_sub_zero (hdecay j t) (hX_star_decay j t)).congr_left
      fun m ↦ Eventually.of_forall fun ω ↦ ?_
    change (NormedSpace.exp (m • Θ j)).toEuclideanLin (X (Function.update t j m) ω) -
        (NormedSpace.exp (m • Θ j)).toEuclideanLin (X_star (Function.update t j m) ω) =
      (NormedSpace.exp (m • Θ j)).toEuclideanLin
        (X (Function.update t j m) ω - X_star (Function.update t j m) ω)
    exact (map_sub _ _ _).symm
  have hD_ar1 (t : Fin N → ℤ) : D t =ᵐ[P] ar1Predictor Θ D t := by
    filter_upwards [har1 t, hX_star_ar1 t] with ω h1 h2
    change X_star t ω = ar1Predictor Θ X_star t ω + unitCubeIncrement G t ω at h2
    change X t ω - X_star t ω = ar1Predictor Θ (X - X_star) t ω
    rw [ar1Predictor_sub, h1, h2]; abel
  have hD_zero := homogeneous_ar1_ae_eq_zero hΘ hD_decay hD_ar1
  have hX_eq (t : Fin N → ℤ) : X t =ᵐ[P] X_star t := by
    filter_upwards [hD_zero t] with ω hω; exact sub_eq_zero.mp hω
  exact ⟨hX_star_stat.congr fun t ↦ (hX_eq t).symm, hX_eq⟩

/-- Pointwise-equation version of `stationary_of_ar1_ae`. -/
theorem stationary_of_ar1 (hΘ : IsCommPosDefTuple Θ)
    {X G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hdecay : ∀ (j : Fin N) (t : Fin N → ℤ),
      TendstoInMeasure P
        (fun m : ℤ ↦ fun ω ↦
          (NormedSpace.exp (m • Θ j)).toEuclideanLin (X (Function.update t j m) ω)) atBot 0)
    (hG : MemClassG P Θ G)
    (har1 : ∀ (t : Fin N → ℤ) (ω : Ω),
      X t ω = ar1Predictor Θ X t ω + unitCubeIncrement G t ω) :
    IsStationaryField X P ∧
      ∀ t : Fin N → ℤ, X t =ᵐ[P] lampertiInv Θ (incrementTransformInv P Θ G) t :=
  stationary_of_ar1_ae hΘ hdecay hG fun t ↦ Eventually.of_forall (har1 t)

/-- Uniqueness of stationary solutions to generalized AR(1) equations ($P$-a.e. form):
$(\mathcal{L}_\Theta^{-1} \circ \mathcal{M}_\Theta^{-1})(G)$ is the unique strictly stationary
solution up to $P$-a.e. equality of $X_t = \hat{\Theta} \star \hat{X}_t + \Delta_t G$ for
$G \in \mathcal{G}_\Theta$. -/
theorem stationary_ar1_unique_ae (hΘ : IsCommPosDefTuple Θ)
    {X G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : MemClassG P Θ G)
    (hX : IsStationaryField X P)
    (har1 : ∀ t : Fin N → ℤ,
      X t =ᵐ[P] fun ω ↦ ar1Predictor Θ X t ω + unitCubeIncrement G t ω) :
    ∀ t : Fin N → ℤ, X t =ᵐ[P] lampertiInv Θ (incrementTransformInv P Θ G) t :=
  (stationary_of_ar1_ae hΘ (hX.tendstoInMeasure_exp_zsmul_atBot_zero hΘ.isPosDefTuple) hG har1).2

/-- Pointwise-equation version of `stationary_ar1_unique_ae`. -/
theorem stationary_ar1_unique (hΘ : IsCommPosDefTuple Θ)
    {X G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : MemClassG P Θ G)
    (hX : IsStationaryField X P)
    (har1 : ∀ (t : Fin N → ℤ) (ω : Ω),
      X t ω = ar1Predictor Θ X t ω + unitCubeIncrement G t ω) :
    ∀ t : Fin N → ℤ, X t =ᵐ[P] lampertiInv Θ (incrementTransformInv P Θ G) t :=
  stationary_ar1_unique_ae hΘ hG hX fun t ↦ Eventually.of_forall (har1 t)

/-- Every strictly stationary field $X$ solves $X_t = \hat{\Theta} \star \hat{X}_t + \Delta_t G$
pointwise with driving noise $G = (\mathcal{M}_\Theta \circ \mathcal{L}_\Theta)(X) \in
\mathcal{G}_{\Theta, 0}$ when $\Theta \in (S_+^n)^N_c$. -/
theorem ar1_of_isStationaryField (hΘ : IsCommPosDefTuple Θ)
    {X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsStationaryField X P) :
    MemClassGZero P Θ (incrementTransform Θ (lamperti Θ X)) ∧
      ∀ (t : Fin N → ℤ) (ω : Ω),
        X t ω = ar1Predictor Θ X t ω +
          unitCubeIncrement (incrementTransform Θ (lamperti Θ X)) t ω :=
  ⟨hX.memClassGZero_incrementTransform_lamperti hΘ, ar1_identity_incrementTransform_lamperti hΘ X⟩

/-- Connection and mutual uniqueness between a generalized AR(1) solution $X$ and its driving noise
$G \in \mathcal{G}_{\Theta, 0}$ ($P$-a.e. form): under single-coordinate decay, $X$ is strictly
stationary, $X = (\mathcal{L}_\Theta^{-1} \circ \mathcal{M}_\Theta^{-1})(G)$ $P$-a.e., and
$G = (\mathcal{M}_\Theta \circ \mathcal{L}_\Theta)(X)$ $P$-a.e. -/
theorem ar1_classGZero_connection_ae (hΘ : IsCommPosDefTuple Θ)
    {X G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hdecay : ∀ (j : Fin N) (t : Fin N → ℤ),
      TendstoInMeasure P
        (fun m : ℤ ↦ fun ω ↦
          (NormedSpace.exp (m • Θ j)).toEuclideanLin (X (Function.update t j m) ω)) atBot 0)
    (hG : MemClassGZero P Θ G)
    (har1 : ∀ t : Fin N → ℤ,
      X t =ᵐ[P] fun ω ↦ ar1Predictor Θ X t ω + unitCubeIncrement G t ω) :
    IsStationaryField X P ∧
      (∀ t : Fin N → ℤ, X t =ᵐ[P] lampertiInv Θ (incrementTransformInv P Θ G) t) ∧
      (∀ t : Fin N → ℤ, G t =ᵐ[P] incrementTransform Θ (lamperti Θ X) t) := by
  obtain ⟨hX, hX_eq⟩ := stationary_of_ar1_ae hΘ hdecay hG.memClassG har1
  refine ⟨hX, hX_eq, fun t ↦ ?_⟩
  have hlam (j : Fin N → ℤ) : lamperti Θ X j =ᵐ[P] incrementTransformInv P Θ G j := by
    filter_upwards [hX_eq j] with ω hω; simp [hω]
  exact (hG.incrementTransform_incrementTransformInv_ae_eq t).symm.trans
    (incrementTransform_congr Θ hlam t).symm

/-- Pointwise-equation version of `ar1_classGZero_connection_ae`. -/
theorem ar1_classGZero_connection (hΘ : IsCommPosDefTuple Θ)
    {X G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hdecay : ∀ (j : Fin N) (t : Fin N → ℤ),
      TendstoInMeasure P
        (fun m : ℤ ↦ fun ω ↦
          (NormedSpace.exp (m • Θ j)).toEuclideanLin (X (Function.update t j m) ω)) atBot 0)
    (hG : MemClassGZero P Θ G)
    (har1 : ∀ (t : Fin N → ℤ) (ω : Ω),
      X t ω = ar1Predictor Θ X t ω + unitCubeIncrement G t ω) :
    IsStationaryField X P ∧
      (∀ t : Fin N → ℤ, X t =ᵐ[P] lampertiInv Θ (incrementTransformInv P Θ G) t) ∧
      (∀ t : Fin N → ℤ, G t =ᵐ[P] incrementTransform Θ (lamperti Θ X) t) :=
  ar1_classGZero_connection_ae hΘ hdecay hG fun t ↦ Eventually.of_forall (har1 t)

/-- Uniqueness of the driving noise field in $\mathcal{G}_{\Theta, 0}$ for a strictly stationary
solution $X$: if $G \in \mathcal{G}_{\Theta, 0}$ satisfies
$X_t = \hat{\Theta} \star \hat{X}_t + \Delta_t G$ $P$-a.e., then
$G = (\mathcal{M}_\Theta \circ \mathcal{L}_\Theta)(X)$ $P$-a.e. -/
theorem stationary_ar1_classGZero_unique_noise_ae (hΘ : IsCommPosDefTuple Θ)
    {X G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hX : IsStationaryField X P)
    (hG : MemClassGZero P Θ G)
    (har1 : ∀ t : Fin N → ℤ,
      X t =ᵐ[P] fun ω ↦ ar1Predictor Θ X t ω + unitCubeIncrement G t ω) :
    (∀ t : Fin N → ℤ, X t =ᵐ[P] lampertiInv Θ (incrementTransformInv P Θ G) t) ∧
      (∀ t : Fin N → ℤ, G t =ᵐ[P] incrementTransform Θ (lamperti Θ X) t) :=
  (ar1_classGZero_connection_ae hΘ
    (hX.tendstoInMeasure_exp_zsmul_atBot_zero hΘ.isPosDefTuple) hG har1).2

/-- Characterization of strictly stationary fields via generalized AR(1) equations driven by noise
in $\mathcal{G}_{\Theta, 0}$ (pointwise equation form): for $\Theta \in (S_+^n)^N_c$, $X$ is
strictly stationary if and only if $e^{m \Theta_j} X_{t_1, \dots, m, \dots, t_N} \to 0$ in
probability as $m \to -\infty$ for all $j$ and $X_t = \hat{\Theta} \star \hat{X}_t + \Delta_t G$
for some $G \in \mathcal{G}_{\Theta, 0}$. -/
theorem isStationaryField_iff_ar1 (hΘ : IsCommPosDefTuple Θ)
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) :
    IsStationaryField X P ↔
      (∀ (j : Fin N) (t : Fin N → ℤ),
        TendstoInMeasure P
          (fun m : ℤ ↦ fun ω ↦
            (NormedSpace.exp (m • Θ j)).toEuclideanLin (X (Function.update t j m) ω)) atBot 0) ∧
      ∃ G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
        MemClassGZero P Θ G ∧
          ∀ (t : Fin N → ℤ) (ω : Ω), X t ω = ar1Predictor Θ X t ω + unitCubeIncrement G t ω :=
  ⟨fun hX ↦ ⟨hX.tendstoInMeasure_exp_zsmul_atBot_zero hΘ.isPosDefTuple,
      incrementTransform Θ (lamperti Θ X), ar1_of_isStationaryField hΘ hX⟩,
   fun ⟨hdecay, _, hG, har1⟩ ↦ (stationary_of_ar1 hΘ hdecay hG.memClassG har1).1⟩

/-- Almost-everywhere equation counterpart of `isStationaryField_iff_ar1`. -/
theorem isStationaryField_iff_ar1_ae (hΘ : IsCommPosDefTuple Θ)
    (X : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) :
    IsStationaryField X P ↔
      (∀ (j : Fin N) (t : Fin N → ℤ),
        TendstoInMeasure P
          (fun m : ℤ ↦ fun ω ↦
            (NormedSpace.exp (m • Θ j)).toEuclideanLin (X (Function.update t j m) ω)) atBot 0) ∧
      ∃ G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n),
        MemClassGZero P Θ G ∧
          ∀ t : Fin N → ℤ, X t =ᵐ[P] fun ω ↦ ar1Predictor Θ X t ω + unitCubeIncrement G t ω :=
  ⟨fun hX ↦ ⟨hX.tendstoInMeasure_exp_zsmul_atBot_zero hΘ.isPosDefTuple,
      incrementTransform Θ (lamperti Θ X), hX.memClassGZero_incrementTransform_lamperti hΘ,
      fun t ↦ Eventually.of_forall (ar1_identity_incrementTransform_lamperti hΘ X t)⟩,
   fun ⟨hdecay, _, hG, har1⟩ ↦ (stationary_of_ar1_ae hΘ hdecay hG.memClassG har1).1⟩

end AR1Theorems

end Papers.arxiv_2401_09909
