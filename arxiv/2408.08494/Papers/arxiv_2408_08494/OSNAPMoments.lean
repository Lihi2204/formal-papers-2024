module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.CountSketchPCP
public import Papers.arxiv_2408_08494.OSNAPLieb
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Matrix.FunctionalCalculus
import CslibFrontier.Foundations.Probability.Gaussian.ExpSq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Rademacher Hypercontractivity, Gaussianization MGF, and Finite Chernoff Bounds

Auxiliary concentration inequalities over finite Rademacher and product spaces used by
`OSNAPCore` and `OSNAPPCP` to prove the block-OSNAP projection-cost preservation theorem
(Lemma 3.5(3)).

## Main results

- `Papers.arxiv_2408_08494.rademacher_deg1_fourth_moment`: degree-1 Rademacher 4th-moment bound.
- `Papers.arxiv_2408_08494.rademacher_deg2_fourth_moment`: degree-2 Rademacher 4th-moment bound.
- `Papers.arxiv_2408_08494.rademacher_vec_deg2_fourth_moment`: vector degree-2 4th-moment bound.
- `Papers.arxiv_2408_08494.rademacher_quad_mgf_le`: Gaussianization quadratic-form MGF bound.
- `Papers.arxiv_2408_08494.fin_chernoff_bounded_sum`: finite-product Chernoff bound.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2408_08494

public section

/-! ### Degree-2 Rademacher 4th-moment hypercontractivity -/

/-- Degree-1 Rademacher 4th-moment bound: `𝔼[L(σ)⁴] ≤ 3 (𝔼[L(σ)²])²` for any affine linear
function `L(σ) = a + ∑ i, b i * csSign (σ i)` on `Fin m → Bool`. -/
theorem rademacher_deg1_fourth_moment :
    ∀ (m : ℕ) (a : ℝ) (b : Fin m → ℝ),
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, (a + ∑ i : Fin m, b i * csSign (σ i)) ^ 4 ≤
        3 * (((2 : ℝ) ^ m)⁻¹ *
          ∑ σ : Fin m → Bool, (a + ∑ i : Fin m, b i * csSign (σ i)) ^ 2) ^ 2
  | 0, a, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, pow_zero, inv_one, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      pow_zero, one_nsmul]
    nlinarith [sq_nonneg (a ^ 2)]
  | m + 1, a, b => by
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun σ ↦ (σ 0, fun i ↦ σ i.succ)
        invFun := fun q ↦ Fin.cases q.1 q.2
        left_inv := fun σ ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let L₀ : (Fin m → Bool) → ℝ := fun τ ↦ a + ∑ i : Fin m, b i.succ * csSign (τ i)
    have hsplit : ∀ k : ℕ,
        ((2 : ℝ) ^ (m + 1))⁻¹ *
            ∑ σ : Fin (m + 1) → Bool, (a + ∑ i : Fin (m + 1), b i * csSign (σ i)) ^ k =
          ((2 : ℝ) ^ m)⁻¹ *
            ∑ τ : Fin m → Bool, (((L₀ τ + b 0) ^ k + (L₀ τ - b 0) ^ k) / 2) := by
      intro k
      rw [Fintype.sum_equiv e _ (fun q ↦ (L₀ q.2 + b 0 * csSign q.1) ^ k) (fun σ ↦ by
        dsimp only [e, Equiv.coe_fn_mk, L₀]
        rw [Fin.sum_univ_succ]
        ring)]
      rw [Fintype.sum_prod_type_right]
      have hpow : ((2 : ℝ) ^ (m + 1))⁻¹ = ((2 : ℝ) ^ m)⁻¹ * (1 / 2) := by
        rw [pow_succ]; ring
      rw [hpow, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Fintype.sum_bool]
      simp only [csSign_true, csSign_false, mul_one, mul_neg]
      ring
    rw [hsplit 4, hsplit 2]
    have havg4 : ∀ τ : Fin m → Bool,
        ((L₀ τ + b 0) ^ 4 + (L₀ τ - b 0) ^ 4) / 2 =
          L₀ τ ^ 4 + 6 * b 0 ^ 2 * L₀ τ ^ 2 + b 0 ^ 4 := fun τ ↦ by ring
    have havg2 : ∀ τ : Fin m → Bool,
        ((L₀ τ + b 0) ^ 2 + (L₀ τ - b 0) ^ 2) / 2 = L₀ τ ^ 2 + b 0 ^ 2 := fun τ ↦ by ring
    simp_rw [havg4, havg2, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hconst : ∀ c : ℝ, ((2 : ℝ) ^ m)⁻¹ * ∑ _τ : Fin m → Bool, c = c := fun c ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0)]
    rw [mul_add, mul_add, hconst (b 0 ^ 4), mul_add, hconst (b 0 ^ 2)]
    have hih := rademacher_deg1_fourth_moment m a (fun i ↦ b i.succ)
    change ((2 : ℝ) ^ m)⁻¹ * ∑ τ : Fin m → Bool, L₀ τ ^ 4 ≤
      3 * (((2 : ℝ) ^ m)⁻¹ * ∑ τ : Fin m → Bool, L₀ τ ^ 2) ^ 2 at hih
    have hpull : ((2 : ℝ) ^ m)⁻¹ * (6 * b 0 ^ 2 * ∑ τ : Fin m → Bool, L₀ τ ^ 2) =
        6 * b 0 ^ 2 * (((2 : ℝ) ^ m)⁻¹ * ∑ τ : Fin m → Bool, L₀ τ ^ 2) := by ring
    rw [hpull]
    have hnn : 0 ≤ b 0 ^ 4 := by positivity
    nlinarith

/-- Degree-2 Rademacher 4th-moment bound: `𝔼[Q(σ)⁴] ≤ 27 (𝔼[Q(σ)²])²` for any multilinear
degree-2 polynomial `Q(σ) = a + ∑ i, b i * σ_i + ∑ i, ∑ j, c i j * σ_i * σ_j` with `c i i = 0`. -/
theorem rademacher_deg2_fourth_moment :
    ∀ (m : ℕ) (a : ℝ) (b : Fin m → ℝ) (c : Fin m → Fin m → ℝ) (_hc : ∀ i, c i i = 0),
      let Q : (Fin m → Bool) → ℝ := fun σ ↦
        a + ∑ i : Fin m, b i * csSign (σ i) +
          ∑ i : Fin m, ∑ j : Fin m, c i j * csSign (σ i) * csSign (σ j)
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, Q σ ^ 4 ≤
        27 * (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, Q σ ^ 2) ^ 2
  | 0, a, _, _, _ => by
    intro Q
    have hQ : ∀ σ : Fin 0 → Bool, Q σ = a := fun σ ↦ by simp [Q]
    simp only [hQ, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, pow_zero, one_nsmul, inv_one, one_mul]
    nlinarith [sq_nonneg (a ^ 2)]
  | m + 1, a, b, c, hc => by
    intro Q
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun σ ↦ (σ 0, fun i ↦ σ i.succ)
        invFun := fun q ↦ Fin.cases q.1 q.2
        left_inv := fun σ ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    let Q₀ : (Fin m → Bool) → ℝ := fun τ ↦
      a + ∑ i : Fin m, b i.succ * csSign (τ i) +
        ∑ i : Fin m, ∑ j : Fin m, c i.succ j.succ * csSign (τ i) * csSign (τ j)
    let L₁ : (Fin m → Bool) → ℝ := fun τ ↦
      b 0 + ∑ j : Fin m, (c 0 j.succ + c j.succ 0) * csSign (τ j)
    have hQ_eq : ∀ σ : Fin (m + 1) → Bool,
        Q σ = Q₀ (fun i ↦ σ i.succ) + csSign (σ 0) * L₁ (fun i ↦ σ i.succ) := by
      intro σ
      dsimp only [Q, Q₀, L₁]
      rw [Fin.sum_univ_succ (f := fun i ↦ b i * csSign (σ i)),
        Fin.sum_univ_succ (f := fun i ↦ ∑ j : Fin (m + 1), c i j * csSign (σ i) * csSign (σ j)),
        Fin.sum_univ_succ (f := fun j ↦ c 0 j * csSign (σ 0) * csSign (σ j))]
      have hsucc : ∑ i : Fin m, ∑ j : Fin (m + 1), c i.succ j * csSign (σ i.succ) * csSign (σ j) =
          (∑ i : Fin m, c i.succ 0 * csSign (σ i.succ) * csSign (σ 0)) +
            ∑ i : Fin m, ∑ j : Fin m, c i.succ j.succ * csSign (σ i.succ) * csSign (σ j.succ) := by
        simp_rw [Fin.sum_univ_succ (f := fun j ↦ c _ j * csSign _ * csSign (σ j))]
        exact Finset.sum_add_distrib
      rw [hsucc, hc 0, zero_mul, zero_mul, zero_add]
      have hlin : csSign (σ 0) *
          (b 0 + ∑ j : Fin m, (c 0 j.succ + c j.succ 0) * csSign (σ j.succ)) =
          b 0 * csSign (σ 0) +
            (∑ j : Fin m, c 0 j.succ * csSign (σ 0) * csSign (σ j.succ)) +
            ∑ i : Fin m, c i.succ 0 * csSign (σ i.succ) * csSign (σ 0) := by
        rw [mul_add, Finset.mul_sum, add_assoc]
        congr 1
        · ring
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hlin]
      ring
    have hsplit : ∀ k : ℕ,
        ((2 : ℝ) ^ (m + 1))⁻¹ * ∑ σ : Fin (m + 1) → Bool, Q σ ^ k =
          ((2 : ℝ) ^ m)⁻¹ * ∑ τ : Fin m → Bool, (((Q₀ τ + L₁ τ) ^ k + (Q₀ τ - L₁ τ) ^ k) / 2) := by
      intro k
      rw [Fintype.sum_equiv e _ (fun q ↦ (Q₀ q.2 + csSign q.1 * L₁ q.2) ^ k) (fun σ ↦ by
        dsimp only [e, Equiv.coe_fn_mk]
        rw [hQ_eq σ])]
      rw [Fintype.sum_prod_type_right]
      have hpow : ((2 : ℝ) ^ (m + 1))⁻¹ = ((2 : ℝ) ^ m)⁻¹ * (1 / 2) := by rw [pow_succ]; ring
      rw [hpow, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Fintype.sum_bool]
      simp only [csSign_true, csSign_false, one_mul, neg_mul]
      ring
    rw [hsplit 4, hsplit 2]
    have havg4 : ∀ τ : Fin m → Bool,
        ((Q₀ τ + L₁ τ) ^ 4 + (Q₀ τ - L₁ τ) ^ 4) / 2 =
          Q₀ τ ^ 4 + 6 * (Q₀ τ ^ 2 * L₁ τ ^ 2) + L₁ τ ^ 4 := fun τ ↦ by ring
    have havg2 : ∀ τ : Fin m → Bool,
        ((Q₀ τ + L₁ τ) ^ 2 + (Q₀ τ - L₁ τ) ^ 2) / 2 = Q₀ τ ^ 2 + L₁ τ ^ 2 := fun τ ↦ by ring
    simp_rw [havg4, havg2, Finset.sum_add_distrib, ← Finset.mul_sum]
    set u : ℝ := ((2 : ℝ) ^ m)⁻¹ * ∑ τ : Fin m → Bool, Q₀ τ ^ 2
    set v : ℝ := ((2 : ℝ) ^ m)⁻¹ * ∑ τ : Fin m → Bool, L₁ τ ^ 2
    set E4Q : ℝ := ((2 : ℝ) ^ m)⁻¹ * ∑ τ : Fin m → Bool, Q₀ τ ^ 4
    set E4L : ℝ := ((2 : ℝ) ^ m)⁻¹ * ∑ τ : Fin m → Bool, L₁ τ ^ 4
    have hu_nn : 0 ≤ u := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hv_nn : 0 ≤ v := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hE4L_nn : 0 ≤ E4L := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hih : E4Q ≤ 27 * u ^ 2 :=
      rademacher_deg2_fourth_moment m a (fun i ↦ b i.succ) (fun i j ↦ c i.succ j.succ)
        (fun i ↦ hc i.succ)
    have hdeg1 : E4L ≤ 3 * v ^ 2 :=
      rademacher_deg1_fourth_moment m (b 0) (fun j ↦ c 0 j.succ + c j.succ 0)
    have hcs : (((2 : ℝ) ^ m)⁻¹ * ∑ τ : Fin m → Bool, Q₀ τ ^ 2 * L₁ τ ^ 2) ≤ 9 * u * v := by
      have hsq : (((2 : ℝ) ^ m)⁻¹ * ∑ τ : Fin m → Bool, Q₀ τ ^ 2 * L₁ τ ^ 2) ^ 2 ≤ E4Q * E4L := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool))
          (fun τ ↦ Q₀ τ ^ 2) (fun τ ↦ L₁ τ ^ 2)
        have h2 : (∑ τ : Fin m → Bool, (Q₀ τ ^ 2) ^ 2) = ∑ τ : Fin m → Bool, Q₀ τ ^ 4 :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        have h3 : (∑ τ : Fin m → Bool, (L₁ τ ^ 2) ^ 2) = ∑ τ : Fin m → Bool, L₁ τ ^ 4 :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h2, h3] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (((2 : ℝ) ^ m)⁻¹))
        calc (((2 : ℝ) ^ m)⁻¹ * ∑ τ : Fin m → Bool, Q₀ τ ^ 2 * L₁ τ ^ 2) ^ 2
            = (((2 : ℝ) ^ m)⁻¹) ^ 2 * (∑ τ : Fin m → Bool, Q₀ τ ^ 2 * L₁ τ ^ 2) ^ 2 := by ring
          _ ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2 *
                ((∑ τ : Fin m → Bool, Q₀ τ ^ 4) * ∑ τ : Fin m → Bool, L₁ τ ^ 4) := hmul
          _ = E4Q * E4L := by dsimp [E4Q, E4L]; ring
      have hprod : E4Q * E4L ≤ (9 * u * v) ^ 2 := by
        calc E4Q * E4L ≤ (27 * u ^ 2) * (3 * v ^ 2) := mul_le_mul hih hdeg1 hE4L_nn (by positivity)
          _ = (9 * u * v) ^ 2 := by ring
      nlinarith [hsq.trans hprod, mul_nonneg (by positivity : (0 : ℝ) ≤ 9 * u) hv_nn,
        mul_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹)
          (Finset.sum_nonneg fun τ (_ : τ ∈ Finset.univ) ↦ mul_nonneg (sq_nonneg (Q₀ τ))
            (sq_nonneg (L₁ τ)))]
    have hlhs : ((2 : ℝ) ^ m)⁻¹ *
        ((∑ τ : Fin m → Bool, Q₀ τ ^ 4) + 6 * ∑ τ : Fin m → Bool, Q₀ τ ^ 2 * L₁ τ ^ 2 +
          ∑ τ : Fin m → Bool, L₁ τ ^ 4) =
        E4Q + 6 * (((2 : ℝ) ^ m)⁻¹ * ∑ τ : Fin m → Bool, Q₀ τ ^ 2 * L₁ τ ^ 2) + E4L := by
      dsimp [E4Q, E4L]; ring
    have hrhs : ((2 : ℝ) ^ m)⁻¹ * ((∑ τ : Fin m → Bool, Q₀ τ ^ 2) + ∑ τ : Fin m → Bool, L₁ τ ^ 2) =
        u + v := by
      dsimp [u, v]; ring
    rw [hlhs, hrhs]
    nlinarith [sq_nonneg v]

/-- Vector-valued degree-2 Rademacher 4th-moment bound (via coordinatewise Minkowski):
`𝔼[‖f(σ)‖⁴] ≤ 27 (𝔼[‖f(σ)‖²])²` for `f(σ)_r = ∑ i, ∑ j, C r i j * σ_i * σ_j` (`C r i i = 0`). -/
theorem rademacher_vec_deg2_fourth_moment {m d : ℕ} (C : Fin d → Fin m → Fin m → ℝ)
    (hC : ∀ r i, C r i i = 0) :
    let f : (Fin m → Bool) → Fin d → ℝ := fun σ r ↦
      ∑ i : Fin m, ∑ j : Fin m, C r i j * csSign (σ i) * csSign (σ j)
    ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, (∑ r : Fin d, f σ r ^ 2) ^ 2 ≤
      27 * (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ∑ r : Fin d, f σ r ^ 2) ^ 2 := by
  intro f
  let A : Fin d → ℝ := fun r ↦ ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, f σ r ^ 2
  have hcoord : ∀ r : Fin d,
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, f σ r ^ 4 ≤ 27 * A r ^ 2 := by
    intro r
    have h := rademacher_deg2_fourth_moment m 0 (fun _ ↦ 0) (C r) (hC r)
    simpa [f, A] using h
  have hexp : ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, (∑ r : Fin d, f σ r ^ 2) ^ 2 =
      ∑ r : Fin d, ∑ r' : Fin d,
        ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, f σ r ^ 2 * f σ r' ^ 2 := by
    simp_rw [sq (∑ r : Fin d, f _ r ^ 2), Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hexp]
  have hpair : ∀ r r' : Fin d,
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, f σ r ^ 2 * f σ r' ^ 2 ≤ 27 * A r * A r' := by
    intro r r'
    set B4r := ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, f σ r ^ 4
    set B4r' := ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, f σ r' ^ 4
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool))
      (fun σ ↦ f σ r ^ 2) (fun σ ↦ f σ r' ^ 2)
    have h4r : (∑ σ : Fin m → Bool, (f σ r ^ 2) ^ 2) = ∑ σ : Fin m → Bool, f σ r ^ 4 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have h4r' : (∑ σ : Fin m → Bool, (f σ r' ^ 2) ^ 2) = ∑ σ : Fin m → Bool, f σ r' ^ 4 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h4r, h4r'] at hcs
    have hsq : (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, f σ r ^ 2 * f σ r' ^ 2) ^ 2 ≤
        (27 * A r * A r') ^ 2 := by
      have h1 : (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, f σ r ^ 2 * f σ r' ^ 2) ^ 2 ≤
          B4r * B4r' := by
        have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg (((2 : ℝ) ^ m)⁻¹))
        calc (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, f σ r ^ 2 * f σ r' ^ 2) ^ 2
            = (((2 : ℝ) ^ m)⁻¹) ^ 2 * (∑ σ : Fin m → Bool, f σ r ^ 2 * f σ r' ^ 2) ^ 2 := by ring
          _ ≤ (((2 : ℝ) ^ m)⁻¹) ^ 2 *
                ((∑ σ : Fin m → Bool, f σ r ^ 4) * ∑ σ : Fin m → Bool, f σ r' ^ 4) := hmul
          _ = B4r * B4r' := by dsimp [B4r, B4r']; ring
      have h2 : B4r * B4r' ≤ (27 * A r ^ 2) * (27 * A r' ^ 2) :=
        mul_le_mul (hcoord r) (hcoord r')
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
          (by positivity)
      calc (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, f σ r ^ 2 * f σ r' ^ 2) ^ 2
          ≤ B4r * B4r' := h1
        _ ≤ (27 * A r ^ 2) * (27 * A r' ^ 2) := h2
        _ = (27 * A r * A r') ^ 2 := by ring
    have hAr_nn : 0 ≤ A r := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hAr'_nn : 0 ≤ A r' := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 27 * A r) hAr'_nn]
  calc ∑ r : Fin d, ∑ r' : Fin d,
        ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, f σ r ^ 2 * f σ r' ^ 2
      ≤ ∑ r : Fin d, ∑ r' : Fin d, 27 * A r * A r' :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun r' _ ↦ hpair r r'
    _ = 27 * (∑ r : Fin d, A r) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' _ ↦ by ring
    _ = 27 * (((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool, ∑ r : Fin d, f σ r ^ 2) ^ 2 := by
        congr 2
        dsimp only [A]
        rw [Finset.sum_comm, Finset.mul_sum]

/-! ### Gaussianization quadratic-form MGF bound -/

private lemma posSemidef_transpose_mul_self {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ) :
    (Bᵀ * B).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self B

private lemma integral_exp_quad_gaussianReal {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4) :
    ∫ x : ℝ, Real.exp (c * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) ≤ Real.exp (2 * c) := by
  have hpdf : ∀ x : ℝ,
      ProbabilityTheory.gaussianPDFReal 0 1 x * Real.exp (c * x ^ 2) =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - c) * x ^ 2) := by
    intro x
    rw [ProbabilityTheory.gaussianPDFReal_def, mul_assoc, ← Real.exp_add]
    congr 1
    · simp only [NNReal.coe_one, one_mul, mul_comm]
    · congr 1
      simp only [NNReal.coe_one, mul_one, sub_zero]
      ring
  have h12c : 0 < 1 / 2 - c := by linarith
  have hint_eq : ∫ x : ℝ, Real.exp (c * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) =
      (Real.sqrt (1 - 2 * c))⁻¹ := by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero]
    simp_rw [smul_eq_mul, hpdf]
    rw [MeasureTheory.integral_const_mul, integral_gaussian (1 / 2 - c)]
    have hpi : 0 < Real.pi := Real.pi_pos
    have h12 : 1 - 2 * c = 2 * (1 / 2 - c) := by ring
    rw [h12, Real.sqrt_div hpi.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv, mul_inv]
    field_simp [(Real.sqrt_pos.mpr hpi).ne', (Real.sqrt_pos.mpr h12c).ne',
      (Real.sqrt_pos.mpr two_pos).ne']
  rw [hint_eq]
  have h1m : 0 < 1 - 2 * c := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - 2 * c) := Real.sqrt_pos.mpr h1m
  rw [inv_le_iff_one_le_mul₀' hsq_pos]
  have h1 : 1 ≤ (1 - 2 * c) * Real.exp (4 * c) := by
    have hexp : 1 + 4 * c + (4 * c) ^ 2 / 2 ≤ Real.exp (4 * c) := by
      have h3 := Real.sum_le_exp_of_nonneg (show 0 ≤ 4 * c by linarith) 3
      simpa [Finset.sum_range_succ, Nat.factorial] using h3
    have hmul := mul_le_mul_of_nonneg_left hexp h1m.le
    have hpoly : 1 ≤ (1 - 2 * c) * (1 + 4 * c + (4 * c) ^ 2 / 2) := by
      have : (1 - 2 * c) * (1 + 4 * c + (4 * c) ^ 2 / 2) - 1 = 2 * c * (1 - 8 * c ^ 2) := by ring
      have hc2 : 8 * c ^ 2 ≤ 1 / 2 := by nlinarith
      nlinarith
    exact hpoly.trans hmul
  have hsq2 : (1 : ℝ) ^ 2 ≤ (Real.exp (2 * c) * Real.sqrt (1 - 2 * c)) ^ 2 := by
    rw [one_pow, mul_pow, Real.sq_sqrt h1m.le, ← Real.exp_nat_mul]
    have h4c : ((2 : ℕ) : ℝ) * (2 * c) = 4 * c := by push_cast; ring
    rw [h4c, mul_comm]
    exact h1
  nlinarith [mul_nonneg (Real.exp_pos (2 * c)).le hsq_pos.le]

/-- **Gaussianization quadratic-form MGF bound**: for any matrix `B : Matrix (Fin m) (Fin d) ℝ`
with `Bᵀ * B ≤ 1` and `0 ≤ lam ≤ 1 / 4`,
`𝔼_σ[exp(lam * ‖Bᵀ σ‖²)] ≤ exp(2 * lam * tr(Bᵀ B))`. -/
theorem rademacher_quad_mgf_le {m d : ℕ} (B : Matrix (Fin m) (Fin d) ℝ)
    (hB1 : (1 - Bᵀ * B).PosSemidef) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 4) :
    ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
        Real.exp (lam * ∑ j : Fin d, (∑ i : Fin m, csSign (σ i) * B i j) ^ 2) ≤
      Real.exp (2 * lam * (Bᵀ * B).trace) := by
  let G : Matrix (Fin d) (Fin d) ℝ := Bᵀ * B
  have hG_psd : G.PosSemidef := posSemidef_transpose_mul_self B
  have hG : G.IsHermitian := hG_psd.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := (hG.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hUU : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hG.eigenvectorUnitary
  have hU_orth : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hG.eigenvectorUnitary
  let Bt : Matrix (Fin m) (Fin d) ℝ := B * U
  have hBt_gram : Btᵀ * Bt = Matrix.diagonal hG.eigenvalues := by
    have hsp := hG.spectral_theorem
    have hG_eq : G = U * Matrix.diagonal hG.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using hsp
    calc Btᵀ * Bt = Uᵀ * (Bᵀ * B) * U := by
          simp [Bt, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * (U * Matrix.diagonal hG.eigenvalues * Uᵀ) * U := by rw [← hG_eq]
      _ = (Uᵀ * U) * Matrix.diagonal hG.eigenvalues * (Uᵀ * U) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal hG.eigenvalues := by rw [hU_orth, Matrix.one_mul, Matrix.mul_one]
  have hnorm_eq : ∀ σ : Fin m → Bool,
      ∑ j : Fin d, (∑ i : Fin m, csSign (σ i) * B i j) ^ 2 =
        ∑ j : Fin d, (∑ i : Fin m, csSign (σ i) * Bt i j) ^ 2 := by
    intro σ
    let w : Fin d → ℝ := fun j ↦ ∑ i : Fin m, csSign (σ i) * B i j
    have hwt : ∀ j : Fin d, (∑ i : Fin m, csSign (σ i) * Bt i j) = (Uᵀ *ᵥ w) j := by
      intro j
      simp only [Bt, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, w,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hwt]
    have hdot : (Uᵀ *ᵥ w) ⬝ᵥ (Uᵀ *ᵥ w) = w ⬝ᵥ w := by
      calc (Uᵀ *ᵥ w) ⬝ᵥ (Uᵀ *ᵥ w) = (w ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ w) := by
            rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose]
        _ = w ⬝ᵥ U *ᵥ (Uᵀ *ᵥ w) := (Matrix.dotProduct_mulVec w U (Uᵀ *ᵥ w)).symm
        _ = w ⬝ᵥ (U * Uᵀ) *ᵥ w := by rw [Matrix.mulVec_mulVec]
        _ = w ⬝ᵥ w := by rw [hUU, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot.symm
  simp_rw [hnorm_eq]
  let γ₁ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let γ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ γ₁
  have hmgf_1d : ∀ a : ℝ, ∫ x : ℝ, Real.exp (a * x) ∂γ₁ = Real.exp (a ^ 2 / 2) := fun a ↦ by
    have h := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := 1)) a
    simpa [ProbabilityTheory.mgf, γ₁] using h
  have hint_1d : ∀ a : ℝ, Integrable (fun x : ℝ ↦ Real.exp (a * x)) γ₁ := fun a ↦ by
    have h := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := 1) a
    simpa [γ₁] using h
  have hgauss_id : ∀ σ : Fin m → Bool,
      Real.exp (lam * ∑ j : Fin d, (∑ i : Fin m, csSign (σ i) * Bt i j) ^ 2) =
        ∫ g : Fin d → ℝ,
          Real.exp (Real.sqrt (2 * lam) *
            ∑ j : Fin d, g j * (∑ i : Fin m, csSign (σ i) * Bt i j)) ∂γ := by
    intro σ
    let a : Fin d → ℝ := fun j ↦ Real.sqrt (2 * lam) * (∑ i : Fin m, csSign (σ i) * Bt i j)
    have hexp_prod : ∀ g : Fin d → ℝ,
        Real.exp (Real.sqrt (2 * lam) *
            ∑ j : Fin d, g j * (∑ i : Fin m, csSign (σ i) * Bt i j)) =
          ∏ j : Fin d, Real.exp (a j * g j) := by
      intro g
      rw [← Real.exp_sum, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by dsimp [a]; ring
    simp_rw [hexp_prod]
    rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin d ↦ γ₁)
      (f := fun j x ↦ Real.exp (a j * x))]
    simp_rw [hmgf_1d]
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have hint_σ : ∀ σ : Fin m → Bool,
      Integrable (fun g : Fin d → ℝ ↦
        Real.exp (Real.sqrt (2 * lam) *
          ∑ j : Fin d, g j * (∑ i : Fin m, csSign (σ i) * Bt i j))) γ := by
    intro σ
    let a : Fin d → ℝ := fun j ↦ Real.sqrt (2 * lam) * (∑ i : Fin m, csSign (σ i) * Bt i j)
    have hexp_prod : (fun g : Fin d → ℝ ↦
        Real.exp (Real.sqrt (2 * lam) *
          ∑ j : Fin d, g j * (∑ i : Fin m, csSign (σ i) * Bt i j))) =
        fun g ↦ ∏ j : Fin d, Real.exp (a j * g j) := by
      ext g; rw [← Real.exp_sum, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by dsimp [a]; ring
    rw [hexp_prod]
    exact Integrable.fintype_prod fun j ↦ hint_1d (a j)
  simp_rw [hgauss_id]
  rw [← MeasureTheory.integral_finsetSum Finset.univ (fun σ _ ↦ hint_σ σ),
    ← MeasureTheory.integral_const_mul]
  have hpt : ∀ g : Fin d → ℝ,
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
          Real.exp (Real.sqrt (2 * lam) *
            ∑ j : Fin d, g j * (∑ i : Fin m, csSign (σ i) * Bt i j)) ≤
        ∏ j : Fin d, Real.exp (lam * hG.eigenvalues j * g j ^ 2) := by
    intro g
    let c : Fin m → ℝ := fun i ↦ Real.sqrt (2 * lam) * ∑ j : Fin d, Bt i j * g j
    have hfactor : ∑ σ : Fin m → Bool,
          Real.exp (Real.sqrt (2 * lam) *
            ∑ j : Fin d, g j * (∑ i : Fin m, csSign (σ i) * Bt i j)) =
        ∏ i : Fin m, (Real.exp (c i) + Real.exp (-c i)) := by
      have hterm : ∀ σ : Fin m → Bool,
          Real.exp (Real.sqrt (2 * lam) *
              ∑ j : Fin d, g j * (∑ i : Fin m, csSign (σ i) * Bt i j)) =
            ∏ i : Fin m, Real.exp (c i * csSign (σ i)) := by
        intro σ
        rw [← Real.exp_sum]
        congr 1
        simp only [c, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun i (b : Bool) ↦ Real.exp (c i * csSign b))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_bool]
      simp only [csSign_true, csSign_false, mul_one, mul_neg]
    rw [hfactor]
    have hcosh : ∀ x : ℝ, (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) :=
      fun x ↦ by simpa [Real.cosh_eq] using Real.cosh_le_exp_half_sq x
    have hprod_le : ((2 : ℝ) ^ m)⁻¹ * ∏ i : Fin m, (Real.exp (c i) + Real.exp (-c i)) ≤
        Real.exp (∑ i : Fin m, c i ^ 2 / 2) := by
      have h2m : ((2 : ℝ) ^ m)⁻¹ = ∏ _i : Fin m, (2 : ℝ)⁻¹ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
      rw [h2m, ← Finset.prod_mul_distrib, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
      simpa [div_eq_inv_mul] using hcosh (c i)
    refine hprod_le.trans_eq ?_
    rw [← Real.exp_sum]
    congr 1
    have hsum_c : ∑ i : Fin m, c i ^ 2 / 2 =
        lam * ∑ i : Fin m, (∑ j : Fin d, Bt i j * g j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [c]
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      ring
    rw [hsum_c]
    have hgram_q : ∑ i : Fin m, (∑ j : Fin d, Bt i j * g j) ^ 2 =
        ∑ j : Fin d, hG.eigenvalues j * g j ^ 2 := by
      have h1 : (Bt *ᵥ g) ⬝ᵥ (Bt *ᵥ g) = g ⬝ᵥ (Btᵀ * Bt) *ᵥ g := by
        calc (Bt *ᵥ g) ⬝ᵥ (Bt *ᵥ g) = (g ᵥ* Btᵀ) ⬝ᵥ (Bt *ᵥ g) := by
              rw [Matrix.vecMul_transpose]
          _ = g ⬝ᵥ Btᵀ *ᵥ (Bt *ᵥ g) := (Matrix.dotProduct_mulVec g Btᵀ (Bt *ᵥ g)).symm
          _ = g ⬝ᵥ (Btᵀ * Bt) *ᵥ g := by rw [Matrix.mulVec_mulVec]
      rw [hBt_gram] at h1
      simpa [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, sq, mul_comm, mul_left_comm,
        mul_assoc] using h1
    rw [hgram_q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have heig_bounds : ∀ j : Fin d, 0 ≤ lam * hG.eigenvalues j ∧ lam * hG.eigenvalues j ≤ 1 / 4 := by
    intro j
    have h0 : 0 ≤ hG.eigenvalues j := hG_psd.eigenvalues_nonneg j
    have h1 : hG.eigenvalues j ≤ 1 := by
      let v : Fin d → ℝ := hG.eigenvectorBasis j
      have hv_norm : v ⬝ᵥ v = 1 := by
        have hsq : ‖hG.eigenvectorBasis j‖ ^ 2 = 1 := by
          rw [hG.eigenvectorBasis.orthonormal.1 j, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq, v] using hsq
      have hnn := hB1.dotProduct_mulVec_nonneg v
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hG.mulVec_eigenvectorBasis j,
        dotProduct_smul, smul_eq_mul, star_trivial, hv_norm, mul_one] at hnn
      linarith
    exact ⟨mul_nonneg hlam0 h0, by nlinarith⟩
  have hint_rhs : Integrable (fun g : Fin d → ℝ ↦
      ∏ j : Fin d, Real.exp (lam * hG.eigenvalues j * g j ^ 2)) γ := by
    dsimp only [γ]
    refine Integrable.fintype_prod (μ := fun _ : Fin d ↦ γ₁)
      (f := fun j x ↦ Real.exp (lam * hG.eigenvalues j * x ^ 2)) fun j ↦
        ProbabilityTheory.integrable_exp_mul_sq_gaussianReal (v := 1)
          (by simpa using (show lam * hG.eigenvalues j < 1 / 2 by linarith [(heig_bounds j).2]))
  have hint_lhs : Integrable (fun g : Fin d → ℝ ↦
      ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
        Real.exp (Real.sqrt (2 * lam) *
          ∑ j : Fin d, g j * (∑ i : Fin m, csSign (σ i) * Bt i j))) γ :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun σ _ ↦ hint_σ σ).const_mul _
  calc ∫ g : Fin d → ℝ, ((2 : ℝ) ^ m)⁻¹ * ∑ σ : Fin m → Bool,
          Real.exp (Real.sqrt (2 * lam) *
            ∑ j : Fin d, g j * (∑ i : Fin m, csSign (σ i) * Bt i j)) ∂γ
      ≤ ∫ g : Fin d → ℝ, ∏ j : Fin d, Real.exp (lam * hG.eigenvalues j * g j ^ 2) ∂γ :=
        MeasureTheory.integral_mono hint_lhs hint_rhs hpt
    _ = ∏ j : Fin d, ∫ x : ℝ, Real.exp (lam * hG.eigenvalues j * x ^ 2) ∂γ₁ :=
        MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin d ↦ γ₁)
          (f := fun j x ↦ Real.exp (lam * hG.eigenvalues j * x ^ 2))
    _ ≤ ∏ j : Fin d, Real.exp (2 * (lam * hG.eigenvalues j)) :=
        Finset.prod_le_prod₀ (fun j _ ↦ MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le)
          fun j _ ↦ integral_exp_quad_gaussianReal (heig_bounds j).1 (heig_bounds j).2
    _ = Real.exp (2 * lam * G.trace) := by
        rw [← Real.exp_sum]
        have htr : G.trace = ∑ j : Fin d, hG.eigenvalues j := by
          simpa [cfc_id' ℝ G] using hG.trace_cfc id
        rw [htr, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Finite-product scalar Chernoff bound for `[0, 1]`-bounded independent variables -/

/-- Universal finite-space scalar Chernoff bound: for independent `[0, 1]`-valued functions
`f_j : Ω_j → ℝ` with total expectation `∑ j, 𝔼[f_j] ≤ μ`, any `θ > 0` and `t : ℝ`,
`P(∑ j, f_j(ω_j) ≥ t) ≤ exp(-θ * t + (exp θ - 1) * μ)`. -/
theorem fin_chernoff_bounded_sum {m : ℕ} {Ω : Fin m → Type*} [∀ j, Fintype (Ω j)]
    (p : ∀ j, Ω j → ℝ) (hp_nn : ∀ j ω, 0 ≤ p j ω) (hp_sum : ∀ j, ∑ ω, p j ω = 1)
    (f : ∀ j, Ω j → ℝ) (hf0 : ∀ j ω, 0 ≤ f j ω) (hf1 : ∀ j ω, f j ω ≤ 1)
    {μ θ t : ℝ} (hμ : ∑ j : Fin m, ∑ ω : Ω j, p j ω * f j ω ≤ μ) (hθ : 0 < θ) :
    ∑ ω ∈ @Finset.filter _ (fun ω : ∀ j, Ω j ↦ t ≤ ∑ j, f j (ω j))
        (Classical.decPred _) Finset.univ, (∏ j, p j (ω j)) ≤
      Real.exp (-(θ * t) + (Real.exp θ - 1) * μ) := by
  classical
  have hprod_nn : ∀ ω : ∀ j, Ω j, 0 ≤ ∏ j, p j (ω j) :=
    fun ω ↦ Finset.prod_nonneg fun j _ ↦ hp_nn j (ω j)
  have hmarkov : Real.exp (θ * t) *
      ∑ ω ∈ (Finset.univ.filter fun ω : ∀ j, Ω j ↦ t ≤ ∑ j, f j (ω j)), (∏ j, p j (ω j)) ≤
      ∑ ω : ∀ j, Ω j, (∏ j, p j (ω j)) * Real.exp (θ * ∑ j, f j (ω j)) := by
    rw [Finset.mul_sum]
    calc ∑ ω ∈ (Finset.univ.filter fun ω : ∀ j, Ω j ↦ t ≤ ∑ j, f j (ω j)),
            Real.exp (θ * t) * (∏ j, p j (ω j))
        ≤ ∑ ω ∈ (Finset.univ.filter fun ω : ∀ j, Ω j ↦ t ≤ ∑ j, f j (ω j)),
            (∏ j, p j (ω j)) * Real.exp (θ * ∑ j, f j (ω j)) := by
          refine Finset.sum_le_sum fun ω hω ↦ ?_
          rw [mul_comm (Real.exp (θ * t))]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 hθ.le))
            (hprod_nn ω)
      _ ≤ ∑ ω : ∀ j, Ω j, (∏ j, p j (ω j)) * Real.exp (θ * ∑ j, f j (ω j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun ω _ _ ↦ mul_nonneg (hprod_nn ω) (Real.exp_pos _).le
  have hmgf_eq : ∑ ω : ∀ j, Ω j, (∏ j, p j (ω j)) * Real.exp (θ * ∑ j, f j (ω j)) =
      ∏ j : Fin m, ∑ ω : Ω j, p j ω * Real.exp (θ * f j ω) := by
    have hterm : ∀ ω : ∀ j, Ω j,
        (∏ j, p j (ω j)) * Real.exp (θ * ∑ j, f j (ω j)) =
          ∏ j : Fin m, p j (ω j) * Real.exp (θ * f j (ω j)) := fun ω ↦ by
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    exact (Fintype.prod_sum fun j ω ↦ p j ω * Real.exp (θ * f j ω)).symm
  have hfac : ∀ j : Fin m,
      ∑ ω : Ω j, p j ω * Real.exp (θ * f j ω) ≤
        Real.exp ((Real.exp θ - 1) * ∑ ω : Ω j, p j ω * f j ω) := by
    intro j
    have hlin : ∑ ω : Ω j, p j ω * Real.exp (θ * f j ω) ≤
        1 + (Real.exp θ - 1) * ∑ ω : Ω j, p j ω * f j ω := by
      have h1 : ∀ ω : Ω j, Real.exp (θ * f j ω) ≤ 1 + (Real.exp θ - 1) * f j ω := by
        intro ω
        have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ θ)
          (show 0 ≤ 1 - f j ω by linarith [hf1 j ω]) (hf0 j ω) (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] at hconv
        rw [mul_comm (f j ω) θ] at hconv
        linarith
      calc ∑ ω : Ω j, p j ω * Real.exp (θ * f j ω)
          ≤ ∑ ω : Ω j, p j ω * (1 + (Real.exp θ - 1) * f j ω) :=
            Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h1 ω) (hp_nn j ω)
        _ = (∑ ω : Ω j, p j ω) + (Real.exp θ - 1) * ∑ ω : Ω j, p j ω * f j ω := by
            simp_rw [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 1 + (Real.exp θ - 1) * ∑ ω : Ω j, p j ω * f j ω := by rw [hp_sum j]
    have hexp_le := Real.add_one_le_exp ((Real.exp θ - 1) * ∑ ω : Ω j, p j ω * f j ω)
    linarith
  have hprod_le : ∏ j : Fin m, ∑ ω : Ω j, p j ω * Real.exp (θ * f j ω) ≤
      Real.exp ((Real.exp θ - 1) * μ) := by
    calc ∏ j : Fin m, ∑ ω : Ω j, p j ω * Real.exp (θ * f j ω)
        ≤ ∏ j : Fin m, Real.exp ((Real.exp θ - 1) * ∑ ω : Ω j, p j ω * f j ω) :=
          Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun ω _ ↦
            mul_nonneg (hp_nn j ω) (Real.exp_pos _).le) fun j _ ↦ hfac j
      _ = Real.exp ((Real.exp θ - 1) * ∑ j : Fin m, ∑ ω : Ω j, p j ω * f j ω) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp ((Real.exp θ - 1) * μ) := by
          have he : 0 ≤ Real.exp θ - 1 := by linarith [Real.add_one_le_exp θ]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hμ he)
  have hcomb : Real.exp (θ * t) *
      ∑ ω ∈ (Finset.univ.filter fun ω : ∀ j, Ω j ↦ t ≤ ∑ j, f j (ω j)), (∏ j, p j (ω j)) ≤
      Real.exp ((Real.exp θ - 1) * μ) := hmarkov.trans (hmgf_eq ▸ hprod_le)
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-(θ * t))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
  exact hmul

end

end Papers.arxiv_2408_08494
