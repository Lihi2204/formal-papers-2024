module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas A. Corbin, Boris Kramer, "Scalable
   Computation of $\mathcal{H}_\infty$ Energy Functions for Polynomial Control-Affine Systems",
   arXiv:2408.08970v1, https://arxiv.org/abs/2408.08970v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08970.PolynomialRHS
public import Papers.arxiv_2408_08970.LinearizedHInfty

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial HJB Component Expansions (Lemmas 1–3, Corollaries 1–2)

This module embeds `PolyControlAffineSystem` into `ControlAffineSystem` and establishes the
componentwise degree-by-degree Kronecker expansions of the drift, quadratic input-gradient, and
output terms entering the past and future $\mathcal{H}_\infty$ Hamilton–Jacobi–Bellman (HJB) PDEs
in Section III.A (`arXiv:2408.08970v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_08970.PolyControlAffineSystem.toControlAffineSystem`: embeds a polynomial
  control-affine system into `ControlAffineSystem n m pOut`.
* `Papers.arxiv_2408_08970.coordGrad_polyEnergy_of_isSymmetricCoeff`,
  `Papers.arxiv_2408_08970.differentiable_polyEnergy`: coordinate gradient and differentiability
  of symmetric polynomial energy approximations.
* `Papers.arxiv_2408_08970.forall_eq_zero_of_sum_kronPow_isLittleO`,
  `Papers.arxiv_2408_08970.sum_kronPow_isLittleO_of_gt`: homogeneous degree extraction from
  `o(‖x‖ ^ d)` as `x → 0` and remainder vanishing for degrees `k > d`.
* `Papers.arxiv_2408_08970.hjbMaxDeg`,
  `Papers.arxiv_2408_08970.polyDrift_linear_dot_polyEnergyGrad`,
  `Papers.arxiv_2408_08970.kronPow_dot_polyEnergyGrad_f_split`,
  `Papers.arxiv_2408_08970.polyInput_dot_polyEnergyGrad_sq`,
  `Papers.arxiv_2408_08970.polyOutput_sq_eq`: exact degree-by-degree Kronecker expansions of all
  four HJB PDE terms (Lemmas 1–3, Corollaries 1–2).

## Source correspondence

Corresponds to Nicholas A. Corbin and Boris Kramer, `arXiv:2408.08970v1`:
* Section III, Eq. (8): `PolyControlAffineSystem.toControlAffineSystem`.
* Section III.A: Lemma 1, Lemma 2, Lemma 3, Corollary 1, and
  Corollary 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08970

open Matrix Filter
open scoped Kronecker Topology Asymptotics

/-! ### 1. Embedding into `ControlAffineSystem` and homogeneous polynomial extraction -/

/-- Embeds a `PolyControlAffineSystem n m pOut` into `ControlAffineSystem n m pOut` via
`(polyDrift, polyInput, polyOutput)`. -/
def PolyControlAffineSystem.toControlAffineSystem {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) : ControlAffineSystem n m pOut where
  drift := sys.polyDrift
  inputMap := sys.polyInput
  outputMap := sys.polyOutput

/-- Definitional expansion of `PolyControlAffineSystem.toControlAffineSystem`. -/
theorem PolyControlAffineSystem.toControlAffineSystem_def {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) :
    sys.toControlAffineSystem = ⟨sys.polyDrift, sys.polyInput, sys.polyOutput⟩ := by rfl

@[simp, grind =]
theorem PolyControlAffineSystem.toControlAffineSystem_drift {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) :
    sys.toControlAffineSystem.drift = sys.polyDrift := by rfl

@[simp, grind =]
theorem PolyControlAffineSystem.toControlAffineSystem_inputMap {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) :
    sys.toControlAffineSystem.inputMap = sys.polyInput := by rfl

@[simp, grind =]
theorem PolyControlAffineSystem.toControlAffineSystem_outputMap {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) :
    sys.toControlAffineSystem.outputMap = sys.polyOutput := by rfl

/-- On symmetric degree-`2..d` energy polynomials `polyEnergy d coeff`, the coordinate gradient
`coordGrad (polyEnergy d coeff) x` equals `polyEnergyGrad d coeff x`. -/
theorem coordGrad_polyEnergy_of_isSymmetricCoeff {n : ℕ} (d : ℕ)
    {coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hcoeff : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (coeff i)) (x : Fin n → ℝ) :
    coordGrad (polyEnergy d coeff) x = polyEnergyGrad d coeff x := by
  ext r
  rw [coordGrad_apply, fderiv_polyEnergy_apply_of_isSymmetricCoeff d hcoeff x (Pi.single r 1),
    dotProduct_single, mul_one]

/-- Every polynomial energy function `polyEnergy d coeff` is everywhere differentiable on
`Fin n → ℝ`. -/
theorem differentiable_polyEnergy {n : ℕ} (d : ℕ) (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ) :
    Differentiable ℝ (polyEnergy d coeff) := fun x ↦
  (hasFDerivAt_polyEnergy d coeff x).differentiableAt

/-- Homogeneous polynomial extraction from `o(‖x‖ ^ d)` as `x → 0`: if `1 ≤ a` and a finite
Kronecker-power sum `∑ k ∈ Icc a b, c k ⬝ᵥ x^{[k]}` is `o(‖x‖ ^ d)` as `x → 0`, then every
component `c k ⬝ᵥ x^{[k]}` with `a ≤ k ≤ min b d` vanishes identically on `Fin n → ℝ`. -/
theorem forall_eq_zero_of_sum_kronPow_isLittleO {n a b d : ℕ} (ha : 1 ≤ a)
    {c : ∀ k : ℕ, Fin (n ^ k) → ℝ}
    (hO : (fun x : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc a b, c k ⬝ᵥ kronPow x k) =o[𝓝 0]
      fun x : Fin n → ℝ ↦ ‖x‖ ^ d) :
    ∀ k ∈ Finset.Icc a (min b d), ∀ x : Fin n → ℝ, c k ⬝ᵥ kronPow x k = 0 := by
  have hrec : ∀ m : ℕ, ∀ k ∈ Finset.Icc a (min b (min d m)),
      ∀ x : Fin n → ℝ, c k ⬝ᵥ kronPow x k = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk x
      rcases Finset.mem_Icc.mp hk with ⟨hak, hkmin⟩
      have hkb : k ≤ b := (le_min_iff.mp hkmin).1
      have hkd : k ≤ d := (le_min_iff.mp (le_min_iff.mp hkmin).2).1
      have hkm : k ≤ m := (le_min_iff.mp (le_min_iff.mp hkmin).2).2
      by_cases hx0 : x = 0
      · subst hx0; rw [kronPow_zero_vec (by omega), dotProduct_zero]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hlt : ∀ j ∈ Finset.Icc a b, j < k → c j ⬝ᵥ kronPow x j = 0 := fun j hj hjk ↦
          ih (k - 1) (by omega) j (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hj).1,
              le_min (Finset.mem_Icc.mp hj).2 (le_min (by omega) (by omega))⟩) x
        have hsum_tail : ∀ t : ℝ,
            (∑ j ∈ Finset.Icc a b, c j ⬝ᵥ kronPow (t • x) j) =
              t ^ k * (c k ⬝ᵥ kronPow x k +
                ∑ j ∈ (Finset.Icc a b).filter (k < ·),
                  t ^ (j - k) * (c j ⬝ᵥ kronPow x j)) := by
          intro t
          have hsub : Finset.Icc a b =
              ((Finset.Icc a b).filter (· < k)) ∪
                insert k ((Finset.Icc a b).filter (k < ·)) := by
            ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_Icc]; omega
          have hdisj : Disjoint ((Finset.Icc a b).filter (· < k))
              (insert k ((Finset.Icc a b).filter (k < ·))) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_Icc] at hj1 hj2
            omega
          have hnot : k ∉ (Finset.Icc a b).filter (k < ·) := by simp
          rw [hsub, Finset.sum_union hdisj, Finset.sum_insert hnot]
          have hlow : (∑ j ∈ (Finset.Icc a b).filter (· < k),
              c j ⬝ᵥ kronPow (t • x) j) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [kronPow_smul, dotProduct_smul, smul_eq_mul,
              hlt j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2, mul_zero]
          have hfil_eq : (Finset.Icc a b).filter (k < ·) =
              ((Finset.Icc a b).filter (· < k) ∪
                insert k ((Finset.Icc a b).filter (k < ·))).filter (k < ·) := by
            rw [← hsub]
          rw [hlow, zero_add, kronPow_smul, dotProduct_smul, smul_eq_mul, mul_add,
            Finset.mul_sum]
          congr 1
          rw [← hfil_eq]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hkj : k ≤ j := (Finset.mem_filter.mp hj).2.le
          rw [kronPow_smul, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← pow_add,
            Nat.add_sub_cancel' hkj]
        have htend_smul : Tendsto (fun t : ℝ ↦ t • x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h0 : (0 : ℝ) • x = 0 := zero_smul ℝ x
          rw [← h0]
          exact ((continuous_id.smul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
        have hcomp : (fun t : ℝ ↦ ∑ j ∈ Finset.Icc a b, c j ⬝ᵥ kronPow (t • x) j)
            =o[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ ‖t • x‖ ^ d :=
          hO.comp_tendsto htend_smul
        have hdiv : Tendsto (fun t : ℝ ↦ (∑ j ∈ Finset.Icc a b, c j ⬝ᵥ kronPow (t • x) j) /
            (t ^ k)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hbound : (fun t : ℝ ↦ t ^ d) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ k := by
            refine Asymptotics.IsBigO.of_bound 1 ?_
            filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with t ht
            simp only [one_mul, Real.norm_eq_abs, abs_pow, abs_of_pos ht.1]
            exact pow_le_pow_of_le_one ht.1.le ht.2.le hkd
          have hnorm_eq : (fun t : ℝ ↦ ‖t • x‖ ^ d) =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ d := by
            refine Asymptotics.IsBigO.of_bound (‖x‖ ^ d) ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            have htpos : 0 < t := Set.mem_Ioi.mp ht
            rw [norm_smul, Real.norm_of_nonneg htpos.le, mul_pow, mul_comm,
              Real.norm_eq_abs, abs_of_nonneg (by positivity),
              Real.norm_of_nonneg (pow_pos htpos d).le]
          have htot : (fun t : ℝ ↦ ∑ j ∈ Finset.Icc a b, c j ⬝ᵥ kronPow (t • x) j)
              =o[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ k :=
            (hcomp.trans_isBigO hnorm_eq).trans_isBigO hbound
          simpa using htot.tendsto_div_nhds_zero
        have hval : Tendsto (fun t : ℝ ↦ c k ⬝ᵥ kronPow x k +
              ∑ j ∈ (Finset.Icc a b).filter (k < ·), t ^ (j - k) * (c j ⬝ᵥ kronPow x j))
            (𝓝[>] (0 : ℝ)) (𝓝 (c k ⬝ᵥ kronPow x k)) := by
          have hsum_zero : Tendsto (fun t : ℝ ↦ ∑ j ∈ (Finset.Icc a b).filter (k < ·),
              t ^ (j - k) * (c j ⬝ᵥ kronPow x j)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have h0 : (∑ j ∈ (Finset.Icc a b).filter (k < ·),
                (0 : ℝ) ^ (j - k) * (c j ⬝ᵥ kronPow x j)) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by
                have hpos : 0 < j - k := Nat.sub_pos_of_lt (Finset.mem_filter.mp hj).2
                simp [zero_pow hpos.ne']
            have hsum_tendsto : ∀ s : Finset ℕ, Tendsto (fun t : ℝ ↦
                ∑ j ∈ s, t ^ (j - k) * (c j ⬝ᵥ kronPow x j)) (𝓝[>] (0 : ℝ))
                (𝓝 (∑ j ∈ s, (0 : ℝ) ^ (j - k) * (c j ⬝ᵥ kronPow x j))) := fun s ↦ by
              induction s using Finset.induction_on with
              | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
              | @insert j s hj ih =>
                simp only [Finset.sum_insert hj]
                exact ((((continuous_id.pow (j - k)).mul continuous_const).tendsto 0).mono_left
                  nhdsWithin_le_nhds).add ih
            have ht := hsum_tendsto ((Finset.Icc a b).filter (k < ·))
            have heq : 𝓝 (∑ j ∈ (Finset.Icc a b).filter (k < ·),
                (0 : ℝ) ^ (j - k) * (c j ⬝ᵥ kronPow x j)) = 𝓝 (0 : ℝ) := by rw [h0]
            rwa [heq] at ht
          simpa using tendsto_const_nhds.add hsum_zero
        have heq_on : (fun t : ℝ ↦ (∑ j ∈ Finset.Icc a b, c j ⬝ᵥ kronPow (t • x) j) / (t ^ k))
            =ᶠ[𝓝[>] (0 : ℝ)]
            fun t : ℝ ↦ c k ⬝ᵥ kronPow x k +
              ∑ j ∈ (Finset.Icc a b).filter (k < ·), t ^ (j - k) * (c j ⬝ᵥ kronPow x j) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have htk : t ^ k ≠ 0 := (pow_pos (Set.mem_Ioi.mp ht) k).ne'
          rw [hsum_tail t, mul_div_cancel_left₀ _ htk]
        exact tendsto_nhds_unique (hval.congr' heq_on.symm) hdiv
  intro k hk x
  exact hrec d k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
    le_min ((le_min_iff.mp (Finset.mem_Icc.mp hk).2).1)
      (le_min ((le_min_iff.mp (Finset.mem_Icc.mp hk).2).2)
        ((le_min_iff.mp (Finset.mem_Icc.mp hk).2).2))⟩) x

/-- Conversely, every sum of higher-order homogeneous Kronecker terms `k > d` is `o(‖x‖ ^ d)` as
`x → 0`. -/
theorem sum_kronPow_isLittleO_of_gt {n a b d : ℕ} (ha : d < a)
    (c : ∀ k : ℕ, Fin (n ^ k) → ℝ) :
    (fun x : Fin n → ℝ ↦ ∑ k ∈ Finset.Icc a b, c k ⬝ᵥ kronPow x k) =o[𝓝 0]
      fun x : Fin n → ℝ ↦ ‖x‖ ^ d := by
  have hsum : (∑ k ∈ Finset.Icc a b, fun x : Fin n → ℝ ↦ c k ⬝ᵥ kronPow x k) =o[𝓝 0]
      fun x : Fin n → ℝ ↦ ‖x‖ ^ d := by
    refine Asymptotics.IsLittleO.sum fun k hk ↦ ?_
    have hdk : d < k := lt_of_lt_of_le ha (Finset.mem_Icc.mp hk).1
    have h1 : (fun x : Fin n → ℝ ↦ c k ⬝ᵥ kronPow x k) =O[𝓝 0] fun x : Fin n → ℝ ↦ ‖x‖ ^ k := by
      refine Asymptotics.IsBigO.of_bound (∑ idx : Fin (n ^ k), |c k idx|) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, dotProduct, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) k)]
      calc |∑ idx : Fin (n ^ k), c k idx * kronPow x k idx|
          ≤ ∑ idx : Fin (n ^ k), |c k idx * kronPow x k idx| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ idx : Fin (n ^ k), |c k idx| * |kronPow x k idx| :=
            Finset.sum_congr rfl fun idx _ ↦ abs_mul _ _
        _ ≤ ∑ idx : Fin (n ^ k), |c k idx| * ‖x‖ ^ k := by
            refine Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (kronPow x k) idx)
              (norm_kronPow_le x k)
        _ = (∑ idx : Fin (n ^ k), |c k idx|) * ‖x‖ ^ k := (Finset.sum_mul _ _ _).symm
    have h2 : (fun x : Fin n → ℝ ↦ ‖x‖ ^ k) =o[𝓝 0] fun x : Fin n → ℝ ↦ ‖x‖ ^ d := by
      have hk_eq : k = d + (k - d) := (Nat.add_sub_cancel' hdk.le).symm
      have hpos : 0 < k - d := Nat.sub_pos_of_lt hdk
      have hsub : (fun x : Fin n → ℝ ↦ ‖x‖ ^ (k - d)) =o[𝓝 0] fun _ : Fin n → ℝ ↦ (1 : ℝ) := by
        refine Asymptotics.isLittleO_of_tendsto (fun _ h ↦ absurd h one_ne_zero) ?_
        have ht : Tendsto (fun x : Fin n → ℝ ↦ ‖x‖ ^ (k - d)) (𝓝 0)
            (𝓝 ((0 : ℝ) ^ (k - d))) := by
          have h0 : ‖(0 : Fin n → ℝ)‖ ^ (k - d) = (0 : ℝ) ^ (k - d) := by simp
          exact (continuous_norm.pow (k - d)).tendsto' 0 ((0 : ℝ) ^ (k - d)) h0
        simpa [zero_pow hpos.ne'] using ht
      have hmul :=
        (Asymptotics.isBigO_refl (fun x : Fin n → ℝ ↦ ‖x‖ ^ d) (𝓝 0)).mul_isLittleO hsub
      simpa [← pow_add, ← hk_eq, mul_one] using hmul
    exact h1.trans_isLittleO h2
  convert hsum using 1
  funext x
  simp only [Finset.sum_apply]

/-! ### 2. Componentwise degree-by-degree Kronecker expansions -/

/-- Upper degree bound on all polynomial terms occurring in `pastHJBOp`/`futureHJBOp` of
`polyEnergy d coeff` for a `PolyControlAffineSystem`. -/
def hjbMaxDeg {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut) (d : ℕ) : ℕ :=
  2 * d + 2 * max 1 sys.deg + 2

/-- Definitional expansion of `hjbMaxDeg`. -/
theorem hjbMaxDeg_def {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut) (d : ℕ) :
    hjbMaxDeg sys d = 2 * d + 2 * max 1 sys.deg + 2 := by rfl

private lemma finset_Icc_split_two {d : ℕ} (hd : 2 ≤ d) :
    Finset.Icc 2 d = insert 2 (Finset.Icc 3 d) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma hjbMaxDeg_ge {n m pOut : ℕ} (sys : PolyControlAffineSystem n m pOut) (d : ℕ) :
    2 ≤ hjbMaxDeg sys d ∧
      d ≤ hjbMaxDeg sys d ∧
      d + sys.deg - 1 ≤ hjbMaxDeg sys d ∧
      2 * d + 2 * sys.deg - 2 ≤ hjbMaxDeg sys d ∧
      2 * max 1 sys.deg ≤ hjbMaxDeg sys d := by
  have h1 : 1 ≤ max 1 sys.deg := le_max_left 1 sys.deg
  have h2 : sys.deg ≤ max 1 sys.deg := le_max_right 1 sys.deg
  dsimp [hjbMaxDeg]; omega

private lemma degreeCoeffMat_succ_mulVec {n : ℕ} (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ)
    (k : ℕ) (x : Fin n → ℝ) :
    degreeCoeffMat coeff (k + 1) *ᵥ kronPow x ((k + 1) - 1) =
      coeffMat k (coeff (k + 1)) *ᵥ kronPow x k := by
  have h1 : 1 ≤ k + 1 := by omega
  rw [degreeCoeffMat_of_one_le coeff h1]
  simp [reindexVec_rfl]

private lemma dotProduct_vecFlat_transpose_coeffMat {n k : ℕ}
    {v : Fin (n ^ (k + 1)) → ℝ} (hv : IsSymmetricCoeff v) (w x : Fin n → ℝ) :
    v ⬝ᵥ reindexVec (pow_succ' n k).symm (kronVec w (kronPow x k)) =
      (coeffMat k v *ᵥ kronPow x k) ⬝ᵥ w := by
  rw [dotProduct_reindexVec_right, ← hv.vecFlat_transpose_coeffMat,
    ← dotProduct_mulVec_eq_vecFlat_kronVec, dotProduct_comm,
    ← vecMul_transpose, ← dotProduct_mulVec, dotProduct_comm, transpose_transpose]

/-- Degree-by-degree expansion of the linear drift contribution `∇E(x) ⬝ᵥ (A x)` for a symmetric
polynomial energy function `polyEnergy d coeff`. -/
theorem polyDrift_linear_dot_polyEnergyGrad {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (d : ℕ) (hd : 2 ≤ d)
    {coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hcoeff : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (coeff i)) (x : Fin n → ℝ) :
    polyEnergyGrad d coeff x ⬝ᵥ (sys.A *ᵥ x) =
      (1 / 2 : ℝ) * (x ⬝ᵥ ((sys.Aᵀ * quadEnergyMat (coeff 2) +
          quadEnergyMat (coeff 2) * sys.A) *ᵥ x)) +
        (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 3 d,
          ((kWayLyapunov i sys.A)ᵀ *ᵥ coeff i) ⬝ᵥ kronPow x i := by
  have h2 : IsSymmetricCoeff (coeff 2) := hcoeff 2 (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)
  have hnot2 : (2 : ℕ) ∉ Finset.Icc 3 d := by simp
  rw [polyEnergyGrad_def, smul_dotProduct, sum_dotProduct, finset_Icc_split_two hd,
    Finset.sum_insert hnot2, smul_eq_mul]
  have hdeg2 : ((2 : ℕ) : ℝ) • (degreeCoeffMat coeff 2 *ᵥ kronPow x (2 - 1)) ⬝ᵥ (sys.A *ᵥ x) =
      x ⬝ᵥ ((sys.Aᵀ * quadEnergyMat (coeff 2) + quadEnergyMat (coeff 2) * sys.A) *ᵥ x) := by
    rw [smul_dotProduct, smul_eq_mul, h2.degreeCoeffMat_two_mulVec x]
    have hV : (quadEnergyMat (coeff 2))ᵀ = quadEnergyMat (coeff 2) := h2.isSymm_quadEnergyMat.eq
    have h1 : x ⬝ᵥ ((sys.Aᵀ * quadEnergyMat (coeff 2)) *ᵥ x) =
        (quadEnergyMat (coeff 2) *ᵥ x) ⬝ᵥ (sys.A *ᵥ x) := by
      calc x ⬝ᵥ ((sys.Aᵀ * quadEnergyMat (coeff 2)) *ᵥ x)
          = x ⬝ᵥ (sys.Aᵀ *ᵥ (quadEnergyMat (coeff 2) *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
        _ = (x ᵥ* sys.Aᵀ) ⬝ᵥ (quadEnergyMat (coeff 2) *ᵥ x) := by rw [dotProduct_mulVec]
        _ = (sys.A *ᵥ x) ⬝ᵥ (quadEnergyMat (coeff 2) *ᵥ x) := by rw [vecMul_transpose]
        _ = (quadEnergyMat (coeff 2) *ᵥ x) ⬝ᵥ (sys.A *ᵥ x) := dotProduct_comm _ _
    have h2' : x ⬝ᵥ ((quadEnergyMat (coeff 2) * sys.A) *ᵥ x) =
        (quadEnergyMat (coeff 2) *ᵥ x) ⬝ᵥ (sys.A *ᵥ x) := by
      calc x ⬝ᵥ ((quadEnergyMat (coeff 2) * sys.A) *ᵥ x)
          = x ⬝ᵥ (quadEnergyMat (coeff 2) *ᵥ (sys.A *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
        _ = (x ᵥ* quadEnergyMat (coeff 2)) ⬝ᵥ (sys.A *ᵥ x) := by rw [dotProduct_mulVec]
        _ = (quadEnergyMat (coeff 2) *ᵥ x) ⬝ᵥ (sys.A *ᵥ x) := by
            rw [← mulVec_transpose, hV]
    rw [Matrix.add_mulVec, dotProduct_add, h1, h2']
    push_cast; ring
  have hge3 : (∑ i ∈ Finset.Icc 3 d,
        (i : ℝ) • (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1)) ⬝ᵥ (sys.A *ᵥ x)) =
      ∑ i ∈ Finset.Icc 3 d, ((kWayLyapunov i sys.A)ᵀ *ᵥ coeff i) ⬝ᵥ kronPow x i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi3 : 3 ≤ i := (Finset.mem_Icc.mp hi).1
    have hvi : IsSymmetricCoeff (coeff i) := hcoeff i (Finset.mem_Icc.mpr ⟨by omega,
      (Finset.mem_Icc.mp hi).2⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr (by omega : 1 ≤ i)
    rw [smul_dotProduct, smul_eq_mul, degreeCoeffMat_succ_mulVec coeff k x]
    have hk_eq := kWayLyapunov_contraction_symmetric sys.A hvi x
    have hdot := dotProduct_vecFlat_transpose_coeffMat hvi (sys.A *ᵥ x) x
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [← hdot, hk_eq]
    push_cast
    field_simp [hne]
  rw [hdeg2, hge3, mul_add]

private lemma kronPow_dot_polyEnergyGrad_f {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (d : ℕ)
    {coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hcoeff : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (coeff i)) (x : Fin n → ℝ) :
    polyEnergyGrad d coeff x ⬝ᵥ (∑ p ∈ Finset.Icc 2 sys.deg, sys.F p *ᵥ kronPow x p) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 (hjbMaxDeg sys d),
        ((∑ ip ∈ fIndexSet k with ip.1 ≤ d ∧ ip.2 ≤ sys.deg,
          fCouplingTerm sys coeff k ip.1 ip.2) ⬝ᵥ kronPow x k) := by
  have hmax : ∀ i ∈ Finset.Icc 2 d, ∀ p ∈ Finset.Icc 2 sys.deg,
      (i - 1) + p ∈ Finset.Icc 3 (hjbMaxDeg sys d) := fun i hi p hp ↦ by
    have hi2 := (Finset.mem_Icc.mp hi).1; have hid := (Finset.mem_Icc.mp hi).2
    have hp2 := (Finset.mem_Icc.mp hp).1; have hpd := (Finset.mem_Icc.mp hp).2
    exact Finset.mem_Icc.mpr ⟨by omega, by have h3 := (hjbMaxDeg_ge sys d).2.2.1; omega⟩
  rw [polyEnergyGrad_def, smul_dotProduct, dotProduct_sum, smul_eq_mul]
  congr 1
  simp_rw [sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hterm : ∀ i ∈ Finset.Icc 2 d, ∀ p ∈ Finset.Icc 2 sys.deg,
      (i : ℝ) * ((degreeCoeffMat coeff i *ᵥ kronPow x (i - 1)) ⬝ᵥ (sys.F p *ᵥ kronPow x p)) =
        fCouplingTerm sys coeff ((i - 1) + p) i p ⬝ᵥ kronPow x ((i - 1) + p) := by
    intro i hi p hp
    have hi2 := (Finset.mem_Icc.mp hi).1
    rw [← sys.driftCoeff_of_mem_Icc hp]
    exact fCouplingTerm_dotProduct_kronPow sys (by omega) rfl (hcoeff i hi) x
  have h1 : (∑ p ∈ Finset.Icc 2 sys.deg, ∑ i ∈ Finset.Icc 2 d,
        (i : ℝ) * ((degreeCoeffMat coeff i *ᵥ kronPow x (i - 1)) ⬝ᵥ (sys.F p *ᵥ kronPow x p))) =
      ∑ ip ∈ Finset.Icc 2 d ×ˢ Finset.Icc 2 sys.deg,
        fCouplingTerm sys coeff ((ip.1 - 1) + ip.2) ip.1 ip.2 ⬝ᵥ
          kronPow x ((ip.1 - 1) + ip.2) := by
    rw [Finset.sum_comm, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun ip hip ↦
      hterm ip.1 (Finset.mem_product.mp hip).1 ip.2 (Finset.mem_product.mp hip).2
  rw [h1]
  have h3 : (∑ k ∈ Finset.Icc 3 (hjbMaxDeg sys d),
        ∑ ip ∈ fIndexSet k with ip.1 ≤ d ∧ ip.2 ≤ sys.deg,
          fCouplingTerm sys coeff k ip.1 ip.2 ⬝ᵥ kronPow x k) =
      ∑ kip ∈ (Finset.Icc 3 (hjbMaxDeg sys d)).sigma
        (fun k ↦ (fIndexSet k).filter (fun ip ↦ ip.1 ≤ d ∧ ip.2 ≤ sys.deg)),
          fCouplingTerm sys coeff kip.1 kip.2.1 kip.2.2 ⬝ᵥ kronPow x kip.1 := by
    rw [Finset.sum_sigma]
  rw [h3]
  symm
  refine Finset.sum_bij'
    (fun kip _ ↦ kip.2)
    (fun ip _ ↦ ⟨(ip.1 - 1) + ip.2, ip⟩)
    (fun kip hkip ↦ ?_)
    (fun ip hip ↦ ?_)
    (fun kip hkip ↦ ?_)
    (fun _ _ ↦ rfl)
    (fun kip hkip ↦ ?_)
  · rcases Finset.mem_sigma.mp hkip with ⟨_, hip⟩
    rcases Finset.mem_filter.mp hip with ⟨hipF, hi_d, hp_deg⟩
    rcases mem_fIndexSet.mp hipF with ⟨hi2, hp2, _⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi2, hi_d⟩,
      Finset.mem_Icc.mpr ⟨hp2, hp_deg⟩⟩
  · rcases Finset.mem_product.mp hip with ⟨hi, hp⟩
    refine Finset.mem_sigma.mpr ⟨hmax ip.1 hi ip.2 hp, Finset.mem_filter.mpr
      ⟨mem_fIndexSet.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hp).1, ?_⟩,
        (Finset.mem_Icc.mp hi).2, (Finset.mem_Icc.mp hp).2⟩⟩
    have hi2 := (Finset.mem_Icc.mp hi).1
    dsimp only; omega
  · rcases Finset.mem_sigma.mp hkip with ⟨_, hip⟩
    rcases Finset.mem_filter.mp hip with ⟨hipF, _, _⟩
    rcases mem_fIndexSet.mp hipF with ⟨hi2, _, hsum⟩
    have heq : (kip.2.1 - 1) + kip.2.2 = kip.1 := by omega
    exact Sigma.ext heq (by simp)
  · rcases Finset.mem_sigma.mp hkip with ⟨_, hip⟩
    rcases Finset.mem_filter.mp hip with ⟨hipF, _, _⟩
    rcases mem_fIndexSet.mp hipF with ⟨hi2, _, hsum⟩
    have heq : (kip.2.1 - 1) + kip.2.2 = kip.1 := by omega
    rw [heq]

/-- Degree-by-degree expansion of the nonlinear drift contribution `∇E(x) ⬝ᵥ ∑_{p ≥ 2} F_p x^{[p]}`,
split into degrees `3..d` (`rhsFSum`) and remainder degrees `d+1..hjbMaxDeg`. -/
theorem kronPow_dot_polyEnergyGrad_f_split {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (d : ℕ) (hd : 2 ≤ d)
    {coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hcoeff : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (coeff i)) (x : Fin n → ℝ) :
    polyEnergyGrad d coeff x ⬝ᵥ (∑ p ∈ Finset.Icc 2 sys.deg, sys.F p *ᵥ kronPow x p) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, rhsFSum sys coeff k ⬝ᵥ kronPow x k +
        ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
          ((1 / 2 : ℝ) • (∑ ip ∈ fIndexSet k with ip.1 ≤ d ∧ ip.2 ≤ sys.deg,
            fCouplingTerm sys coeff k ip.1 ip.2)) ⬝ᵥ kronPow x k := by
  rw [kronPow_dot_polyEnergyGrad_f sys d hcoeff x]
  have hd_le : d ≤ hjbMaxDeg sys d := (hjbMaxDeg_ge sys d).2.1
  have hIcc_split : Finset.Icc 3 (hjbMaxDeg sys d) =
      Finset.Icc 3 d ∪ Finset.Icc (d + 1) (hjbMaxDeg sys d) := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 3 d) (Finset.Icc (d + 1) (hjbMaxDeg sys d)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2; omega
  have hf_vanish : ∀ k, ∀ ip ∈ fIndexSet k, ¬(ip.1 ≤ d ∧ ip.2 ≤ sys.deg) →
      k ≤ d → fCouplingTerm sys coeff k ip.1 ip.2 = 0 := by
    intro k ip hip hnot hkd
    rcases mem_fIndexSet.mp hip with ⟨hi2, hp2, hsum⟩
    rcases not_and_or.mp hnot with hi | hp
    · exfalso; omega
    · rw [fCouplingTerm_def, sys.driftCoeff_of_gt_deg (Nat.lt_of_not_le hp)]
      split_ifs <;> simp
  rw [hIcc_split, Finset.sum_union hdisj, mul_add]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkd := (Finset.mem_Icc.mp hk).2
    rw [rhsFSum_def, sum_dotProduct, sum_dotProduct, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ip hip ↦ ?_
    by_cases hcond : ip.1 ≤ d ∧ ip.2 ≤ sys.deg
    · rw [ite_eq_left hcond]
    · rw [ite_eq_right hcond, hf_vanish k ip hip hcond hkd, zero_dotProduct]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_dotProduct, smul_eq_mul]

private lemma bCouplingTerm_two_right_eq_kWayLyapunov {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) {coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ}
    {k : ℕ} (hk : 3 ≤ k) (h2 : IsSymmetricCoeff (coeff 2))
    (hk_sym : IsSymmetricCoeff (coeff k)) (x : Fin n → ℝ) :
    ((k : ℝ) * (2 : ℝ)) *
        ((sys.Bᵀ *ᵥ (degreeCoeffMat coeff k *ᵥ kronPow x (k - 1))) ⬝ᵥ
          (sys.Bᵀ *ᵥ (degreeCoeffMat coeff 2 *ᵥ kronPow x (2 - 1)))) =
      (2 : ℝ) * (((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)))ᵀ *ᵥ coeff k) ⬝ᵥ
        kronPow x k) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.mpr (by omega : 1 ≤ k)
  have h1 : (2 : ℝ) *
      ((sys.Bᵀ *ᵥ (degreeCoeffMat coeff (k' + 1) *ᵥ kronPow x ((k' + 1) - 1))) ⬝ᵥ
        (sys.Bᵀ *ᵥ (degreeCoeffMat coeff 2 *ᵥ kronPow x (2 - 1)))) =
      2 * ((coeffMat k' (coeff (k' + 1)) *ᵥ kronPow x k') ⬝ᵥ
        ((sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)) *ᵥ x)) := by
    rw [degreeCoeffMat_succ_mulVec coeff k' x, h2.degreeCoeffMat_two_mulVec x]
    have hL : (sys.Bᵀ *ᵥ (coeffMat k' (coeff (k' + 1)) *ᵥ kronPow x k')) ⬝ᵥ
        (sys.Bᵀ *ᵥ (quadEnergyMat (coeff 2) *ᵥ x)) =
        (coeffMat k' (coeff (k' + 1)) *ᵥ kronPow x k') ⬝ᵥ
          ((sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)) *ᵥ x) := by
      calc (sys.Bᵀ *ᵥ (coeffMat k' (coeff (k' + 1)) *ᵥ kronPow x k')) ⬝ᵥ
            (sys.Bᵀ *ᵥ (quadEnergyMat (coeff 2) *ᵥ x))
          = ((coeffMat k' (coeff (k' + 1)) *ᵥ kronPow x k') ᵥ* sys.B) ⬝ᵥ
              (sys.Bᵀ *ᵥ (quadEnergyMat (coeff 2) *ᵥ x)) := by rw [← mulVec_transpose]
        _ = (coeffMat k' (coeff (k' + 1)) *ᵥ kronPow x k') ⬝ᵥ
              (sys.B *ᵥ (sys.Bᵀ *ᵥ (quadEnergyMat (coeff 2) *ᵥ x))) :=
            (dotProduct_mulVec _ _ _).symm
        _ = (coeffMat k' (coeff (k' + 1)) *ᵥ kronPow x k') ⬝ᵥ
              ((sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)) *ᵥ x) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hL]
  rw [mul_assoc, h1, Nat.cast_add, Nat.cast_one]
  have hk_eq := kWayLyapunov_contraction_symmetric (sys.B * sys.Bᵀ * quadEnergyMat (coeff 2))
    hk_sym x
  have hdot := dotProduct_vecFlat_transpose_coeffMat hk_sym
    ((sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)) *ᵥ x) x
  have hne : ((k' : ℝ) + 1) ≠ 0 := by positivity
  rw [← hdot, hk_eq]
  field_simp [hne]

private lemma bCouplingTerm_two_left_eq_kWayLyapunov {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) {coeff : ∀ r : ℕ, Fin (n ^ r) → ℝ}
    {k : ℕ} (hk : 3 ≤ k) (h2 : IsSymmetricCoeff (coeff 2))
    (hk_sym : IsSymmetricCoeff (coeff k)) (x : Fin n → ℝ) :
    ((2 : ℝ) * (k : ℝ)) *
        ((sys.Bᵀ *ᵥ (degreeCoeffMat coeff 2 *ᵥ kronPow x (2 - 1))) ⬝ᵥ
          (sys.Bᵀ *ᵥ (degreeCoeffMat coeff k *ᵥ kronPow x (k - 1)))) =
      (2 : ℝ) * (((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)))ᵀ *ᵥ coeff k) ⬝ᵥ
        kronPow x k) := by
  rw [mul_comm (2 : ℝ) (k : ℝ),
    dotProduct_comm (sys.Bᵀ *ᵥ (degreeCoeffMat coeff 2 *ᵥ kronPow x (2 - 1)))]
  exact bCouplingTerm_two_right_eq_kWayLyapunov sys hk h2 hk_sym x

private lemma bSum_all_eq {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (d : ℕ) (hd : 2 ≤ d)
    {coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hcoeff : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (coeff i)) (x : Fin n → ℝ) :
    (1 / 4 : ℝ) *
        ((∑ i ∈ Finset.Icc 2 d, (i : ℝ) • (sys.Bᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))))
          ⬝ᵥ
          (∑ j ∈ Finset.Icc 2 d,
            (j : ℝ) • (sys.Bᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1))))) =
      (x ⬝ᵥ ((quadEnergyMat (coeff 2) * sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)) *ᵥ x)) +
        ∑ k ∈ Finset.Icc 3 d,
          ((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)))ᵀ *ᵥ coeff k +
            (1 / 4 : ℝ) • rhsBSum sys coeff k) ⬝ᵥ kronPow x k +
        ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
          ((1 / 4 : ℝ) *
            ((∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
              if (j - 1) + (i - 1) = k then bCouplingTerm sys coeff k i j else 0) ⬝ᵥ
                kronPow x k)) := by
  have h2 : IsSymmetricCoeff (coeff 2) := hcoeff 2 (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)
  have hmax : ∀ i ∈ Finset.Icc 2 d, ∀ j ∈ Finset.Icc 2 d,
      (j - 1) + (i - 1) ∈ Finset.Icc 2 (hjbMaxDeg sys d) := fun i hi j hj ↦ by
    have hi2 := (Finset.mem_Icc.mp hi).1; have hid := (Finset.mem_Icc.mp hi).2
    have hj2 := (Finset.mem_Icc.mp hj).1; have hjd := (Finset.mem_Icc.mp hj).2
    exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [hjbMaxDeg]; omega⟩
  have hprod :
      ((∑ i ∈ Finset.Icc 2 d, (i : ℝ) • (sys.Bᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))))
        ⬝ᵥ
        (∑ j ∈ Finset.Icc 2 d,
          (j : ℝ) • (sys.Bᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1))))) =
      ∑ k ∈ Finset.Icc 2 (hjbMaxDeg sys d),
        ((∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
          if (j - 1) + (i - 1) = k then bCouplingTerm sys coeff k i j else 0) ⬝ᵥ
            kronPow x k) := by
    rw [sum_dotProduct]
    simp_rw [dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hrearr : (∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
          (i : ℝ) * ((j : ℝ) * ((sys.Bᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))) ⬝ᵥ
            (sys.Bᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1)))))) =
        ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
          bCouplingTerm sys coeff ((j - 1) + (i - 1)) i j ⬝ᵥ kronPow x ((j - 1) + (i - 1)) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [← mul_assoc]; exact bCouplingTerm_dotProduct_kronPow sys coeff rfl x
    rw [hrearr]
    have hsplit : ∀ i ∈ Finset.Icc 2 d, ∀ j ∈ Finset.Icc 2 d,
        bCouplingTerm sys coeff ((j - 1) + (i - 1)) i j ⬝ᵥ kronPow x ((j - 1) + (i - 1)) =
          ∑ k ∈ Finset.Icc 2 (hjbMaxDeg sys d),
            if (j - 1) + (i - 1) = k then bCouplingTerm sys coeff k i j ⬝ᵥ kronPow x k
            else 0 := fun i hi j hj ↦ by
      rw [Finset.sum_eq_single ((j - 1) + (i - 1))]
      · simp
      · intro k _ hk_ne; rw [ite_eq_right hk_ne.symm]
      · intro hnot; exact absurd (hmax i hi j hj) hnot
    calc ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
          bCouplingTerm sys coeff ((j - 1) + (i - 1)) i j ⬝ᵥ kronPow x ((j - 1) + (i - 1))
        = ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d, ∑ k ∈ Finset.Icc 2 (hjbMaxDeg sys d),
            if (j - 1) + (i - 1) = k then bCouplingTerm sys coeff k i j ⬝ᵥ kronPow x k
            else 0 := Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
              hsplit i hi j hj
      _ = ∑ k ∈ Finset.Icc 2 (hjbMaxDeg sys d), ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
            (if (j - 1) + (i - 1) = k then bCouplingTerm sys coeff k i j else 0) ⬝ᵥ
              kronPow x k := by
          have hcalc_inner : ∀ i ∈ Finset.Icc 2 d,
              (∑ j ∈ Finset.Icc 2 d, ∑ k ∈ Finset.Icc 2 (hjbMaxDeg sys d),
                if j - 1 + (i - 1) = k then bCouplingTerm sys coeff k i j ⬝ᵥ kronPow x k else 0) =
              ∑ k ∈ Finset.Icc 2 (hjbMaxDeg sys d), ∑ j ∈ Finset.Icc 2 d,
                (if j - 1 + (i - 1) = k then bCouplingTerm sys coeff k i j else 0) ⬝ᵥ
                  kronPow x k := fun i _ ↦ by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hc : j - 1 + (i - 1) = k
            · rw [ite_eq_left hc, ite_eq_left hc]
            · rw [ite_eq_right hc, ite_eq_right hc, zero_dotProduct]
          rw [Finset.sum_congr rfl hcalc_inner, Finset.sum_comm]
      _ = ∑ k ∈ Finset.Icc 2 (hjbMaxDeg sys d),
            (∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
              if (j - 1) + (i - 1) = k then bCouplingTerm sys coeff k i j else 0) ⬝ᵥ
                kronPow x k :=
          Finset.sum_congr rfl fun _ _ ↦ by simp_rw [sum_dotProduct]
  have hd_max : d ≤ hjbMaxDeg sys d := (hjbMaxDeg_ge sys d).2.1
  have hIcc_split : Finset.Icc 2 (hjbMaxDeg sys d) =
      insert 2 (Finset.Icc 3 d ∪ Finset.Icc (d + 1) (hjbMaxDeg sys d)) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj1 : Disjoint (Finset.Icc 3 d) (Finset.Icc (d + 1) (hjbMaxDeg sys d)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2; omega
  have hnot2 : (2 : ℕ) ∉ Finset.Icc 3 d ∪ Finset.Icc (d + 1) (hjbMaxDeg sys d) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdeg2_term : (1 / 4 : ℝ) *
      ((∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
        if (j - 1) + (i - 1) = 2 then bCouplingTerm sys coeff 2 i j else 0) ⬝ᵥ kronPow x 2) =
      x ⬝ᵥ ((quadEnergyMat (coeff 2) * sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)) *ᵥ x) := by
    have h2sum : (∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
        if (j - 1) + (i - 1) = 2 then bCouplingTerm sys coeff 2 i j else 0) ⬝ᵥ kronPow x 2 =
        bCouplingTerm sys coeff 2 2 2 ⬝ᵥ kronPow x 2 := by
      congr 1
      rw [Finset.sum_eq_single 2]
      · rw [Finset.sum_eq_single 2]
        · simp
        · intro j hj hne; have hj2 := (Finset.mem_Icc.mp hj).1; rw [ite_eq_right (by omega)]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩) hnot
      · intro i hi hne
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hi2 := (Finset.mem_Icc.mp hi).1; have hj2 := (Finset.mem_Icc.mp hj).1
        rw [ite_eq_right (by omega)]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩) hnot
    rw [h2sum, ← bCouplingTerm_dotProduct_kronPow sys coeff (rfl : (2 - 1) + (2 - 1) = 2) x,
      h2.degreeCoeffMat_two_mulVec x]
    have hV : (quadEnergyMat (coeff 2))ᵀ = quadEnergyMat (coeff 2) := h2.isSymm_quadEnergyMat.eq
    have hdot : (sys.Bᵀ *ᵥ (quadEnergyMat (coeff 2) *ᵥ x)) ⬝ᵥ
        (sys.Bᵀ *ᵥ (quadEnergyMat (coeff 2) *ᵥ x)) =
        x ⬝ᵥ ((quadEnergyMat (coeff 2) * sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)) *ᵥ x) := by
      calc (sys.Bᵀ *ᵥ (quadEnergyMat (coeff 2) *ᵥ x)) ⬝ᵥ
            (sys.Bᵀ *ᵥ (quadEnergyMat (coeff 2) *ᵥ x))
          = ((quadEnergyMat (coeff 2) *ᵥ x) ᵥ* sys.B) ⬝ᵥ
              (sys.Bᵀ *ᵥ (quadEnergyMat (coeff 2) *ᵥ x)) := by rw [← mulVec_transpose]
        _ = (quadEnergyMat (coeff 2) *ᵥ x) ⬝ᵥ
              (sys.B *ᵥ (sys.Bᵀ *ᵥ (quadEnergyMat (coeff 2) *ᵥ x))) :=
            (dotProduct_mulVec _ _ _).symm
        _ = ((x ᵥ* quadEnergyMat (coeff 2))) ⬝ᵥ
              (sys.B *ᵥ (sys.Bᵀ *ᵥ (quadEnergyMat (coeff 2) *ᵥ x))) := by
            rw [← mulVec_transpose, hV]
        _ = x ⬝ᵥ (quadEnergyMat (coeff 2) *ᵥ
              (sys.B *ᵥ (sys.Bᵀ *ᵥ (quadEnergyMat (coeff 2) *ᵥ x)))) :=
            (dotProduct_mulVec _ _ _).symm
        _ = x ⬝ᵥ ((quadEnergyMat (coeff 2) * sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)) *ᵥ x) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hdot]; push_cast; ring
  have hmid_term : (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
        ((∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
          if (j - 1) + (i - 1) = k then bCouplingTerm sys coeff k i j else 0) ⬝ᵥ kronPow x k) =
      ∑ k ∈ Finset.Icc 3 d,
        ((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)))ᵀ *ᵥ coeff k +
          (1 / 4 : ℝ) • rhsBSum sys coeff k) ⬝ᵥ kronPow x k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
    have hksym : IsSymmetricCoeff (coeff k) := hcoeff k (Finset.mem_Icc.mpr ⟨by omega, hkd⟩)
    have hsplit_k : (∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
          (if (j - 1) + (i - 1) = k then bCouplingTerm sys coeff k i j else 0)) ⬝ᵥ
            kronPow x k =
        bCouplingTerm sys coeff k k 2 ⬝ᵥ kronPow x k +
          bCouplingTerm sys coeff k 2 k ⬝ᵥ kronPow x k +
          rhsBSum sys coeff k ⬝ᵥ kronPow x k := by
      have hdot1 : (∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
            (if (j - 1) + (i - 1) = k then bCouplingTerm sys coeff k i j else 0)) ⬝ᵥ
              kronPow x k =
          ∑ ij ∈ (Finset.Icc 2 d ×ˢ Finset.Icc 2 d).filter
              (fun ij ↦ (ij.2 - 1) + (ij.1 - 1) = k),
            bCouplingTerm sys coeff k ij.1 ij.2 ⬝ᵥ kronPow x k := by
        simp_rw [sum_dotProduct, ← Finset.sum_product']
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        by_cases hc : ij.2 - 1 + (ij.1 - 1) = k
        · rw [ite_eq_left hc, ite_eq_left hc]
        · rw [ite_eq_right hc, ite_eq_right hc, zero_dotProduct]
      rw [hdot1, rhsBSum_def, sum_dotProduct]
      have hFk_eq : (Finset.Icc 2 d ×ˢ Finset.Icc 2 d).filter
          (fun ij ↦ (ij.2 - 1) + (ij.1 - 1) = k) =
          insert (k, 2) (insert (2, k) (bIndexSet k)) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_insert, mem_bIndexSet, Prod.ext_iff]
        constructor
        · rintro ⟨⟨⟨hi2, hid⟩, ⟨hj2, hjd⟩⟩, hsum⟩
          by_cases hj_eq : j = 2
          · left; exact ⟨by omega, hj_eq⟩
          · by_cases hi_eq : i = 2
            · right; left; exact ⟨hi_eq, by omega⟩
            · right; right; exact ⟨by omega, by omega, by omega⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hi2, hj2, hsum⟩)
          · exact ⟨⟨⟨by omega, hkd⟩, ⟨le_rfl, hd⟩⟩, by omega⟩
          · exact ⟨⟨⟨le_rfl, hd⟩, ⟨by omega, hkd⟩⟩, by omega⟩
          · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
      have hnot_k2 : (k, 2) ∉ insert (2, k) (bIndexSet k) := by
        simp only [Finset.mem_insert, Prod.ext_iff, mem_bIndexSet]
        rintro (⟨h1, _⟩ | ⟨_, h2', _⟩) <;> omega
      have hnot_2k : (2, k) ∉ bIndexSet k := by simp only [mem_bIndexSet]; omega
      rw [hFk_eq, Finset.sum_insert hnot_k2, Finset.sum_insert hnot_2k]
      ring
    rw [hsplit_k, mul_add, mul_add,
      ← bCouplingTerm_dotProduct_kronPow sys coeff (by omega : (2 - 1) + (k - 1) = k) x,
      ← bCouplingTerm_dotProduct_kronPow sys coeff (by omega : (k - 1) + (2 - 1) = k) x,
      Nat.cast_ofNat, bCouplingTerm_two_right_eq_kWayLyapunov sys hk3 h2 hksym x,
      bCouplingTerm_two_left_eq_kWayLyapunov sys hk3 h2 hksym x,
      add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  rw [hprod, hIcc_split, Finset.sum_insert hnot2, Finset.sum_union hdisj1, mul_add, mul_add,
    hdeg2_term, hmid_term, Finset.mul_sum]
  ring

private lemma gSum_all_eq {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (d : ℕ) (hd : 2 ≤ d)
    (coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ) (x : Fin n → ℝ) :
    let Xmat : ∀ p : ℕ, Matrix (Fin (n ^ p * m)) (Fin m) ℝ := fun p ↦
      reindexMat rfl (Nat.one_mul m)
        (kronMat (colMat (kronPow x p)) (1 : Matrix (Fin m) (Fin m) ℝ))
    (1 / 4 : ℝ) *
        (∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
          ((i : ℝ) * (j : ℝ)) *
            ((∑ p ∈ Finset.Iic sys.deg,
                ∑ q ∈ Finset.Iic sys.deg,
                  if 1 ≤ p + q then
                    ((sys.inputCoeff p * Xmat p)ᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1)))
                      ⬝ᵥ
                    ((sys.inputCoeff q * Xmat q)ᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1)))
                  else 0))) =
      ∑ k ∈ Finset.Icc 3 d, ((1 / 4 : ℝ) • rhsGSum sys coeff k) ⬝ᵥ kronPow x k +
        ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
          ((1 / 4 : ℝ) *
            ((∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
              ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
                if i + j + o = k + 2 then gCouplingTerm sys coeff k pq.1 pq.2 i j else 0)
                  ⬝ᵥ kronPow x k)) := by
  intro Xmat
  have hmax : ∀ o ∈ Finset.Icc 1 (2 * sys.deg), ∀ i ∈ Finset.Icc 2 d, ∀ j ∈ Finset.Icc 2 d,
      i + j + o - 2 ∈ Finset.Icc 3 (hjbMaxDeg sys d) := fun o ho i hi j hj ↦ by
    have ho1 := (Finset.mem_Icc.mp ho).1; have hod := (Finset.mem_Icc.mp ho).2
    have hi2 := (Finset.mem_Icc.mp hi).1; have hid := (Finset.mem_Icc.mp hi).2
    have hj2 := (Finset.mem_Icc.mp hj).1; have hjd := (Finset.mem_Icc.mp hj).2
    exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [hjbMaxDeg]; omega⟩
  have hrearr_pq : ∀ i ∈ Finset.Icc 2 d, ∀ j ∈ Finset.Icc 2 d,
      ((i : ℝ) * (j : ℝ)) *
        (∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
          if 1 ≤ p + q then
            ((sys.inputCoeff p * Xmat p)ᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))) ⬝ᵥ
              ((sys.inputCoeff q * Xmat q)ᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1)))
          else 0) =
      ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
        if pq.1 ≤ sys.deg ∧ pq.2 ≤ sys.deg then
          gCouplingTerm sys coeff (i + j + o - 2) pq.1 pq.2 i j ⬝ᵥ kronPow x (i + j + o - 2)
        else 0 := by
    intro i hi j hj
    have hi2 := (Finset.mem_Icc.mp hi).1; have hj2 := (Finset.mem_Icc.mp hj).1
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    have hterm : ∀ p ∈ Finset.Iic sys.deg, ∀ q ∈ Finset.Iic sys.deg,
        ((i : ℝ) * (j : ℝ)) *
          (if 1 ≤ p + q then
            ((sys.inputCoeff p * Xmat p)ᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))) ⬝ᵥ
              ((sys.inputCoeff q * Xmat q)ᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1)))
          else 0) =
        ∑ o ∈ Finset.Icc 1 (2 * sys.deg),
          if p + q = o then
            gCouplingTerm sys coeff (i + j + o - 2) p q i j ⬝ᵥ kronPow x (i + j + o - 2)
          else 0 := by
      intro p hp q hq
      have hpd := Finset.mem_Iic.mp hp; have hqd := Finset.mem_Iic.mp hq
      by_cases hpq : 1 ≤ p + q
      · rw [ite_eq_left hpq, Finset.sum_eq_single (p + q)]
        · rw [ite_eq_left rfl]
          exact gCouplingTerm_dotProduct_kronPow sys coeff hi2 hj2 (by omega) x
        · intro o _ hone; rw [ite_eq_right hone.symm]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hpq, by omega⟩) hnot
      · rw [ite_eq_right hpq, mul_zero]; symm
        exact Finset.sum_eq_zero fun o ho ↦ by
          have ho1 := (Finset.mem_Icc.mp ho).1; rw [ite_eq_right (by omega)]
    calc ∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
          ((i : ℝ) * (j : ℝ)) *
            (if 1 ≤ p + q then
              ((sys.inputCoeff p * Xmat p)ᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))) ⬝ᵥ
                ((sys.inputCoeff q * Xmat q)ᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1)))
            else 0)
        = ∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
            ∑ o ∈ Finset.Icc 1 (2 * sys.deg),
              if p + q = o then
                gCouplingTerm sys coeff (i + j + o - 2) p q i j ⬝ᵥ kronPow x (i + j + o - 2)
              else 0 := Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦
                hterm p hp q hq
      _ = ∑ o ∈ Finset.Icc 1 (2 * sys.deg),
            ∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
              if p + q = o then
                gCouplingTerm sys coeff (i + j + o - 2) p q i j ⬝ᵥ kronPow x (i + j + o - 2)
              else 0 := by
          have hinner : ∀ p ∈ Finset.Iic sys.deg,
              (∑ q ∈ Finset.Iic sys.deg, ∑ o ∈ Finset.Icc 1 (2 * sys.deg),
                if p + q = o then
                  gCouplingTerm sys coeff (i + j + o - 2) p q i j ⬝ᵥ kronPow x (i + j + o - 2)
                else 0) =
              ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ q ∈ Finset.Iic sys.deg,
                if p + q = o then
                  gCouplingTerm sys coeff (i + j + o - 2) p q i j ⬝ᵥ kronPow x (i + j + o - 2)
                else 0 := fun p _ ↦ Finset.sum_comm
          rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      _ = ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
            if pq.1 ≤ sys.deg ∧ pq.2 ≤ sys.deg then
              gCouplingTerm sys coeff (i + j + o - 2) pq.1 pq.2 i j ⬝ᵥ kronPow x (i + j + o - 2)
            else 0 := by
          refine Finset.sum_congr rfl fun o _ ↦ ?_
          rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
          have hfeq : (Finset.Iic sys.deg ×ˢ Finset.Iic sys.deg).filter
              (fun pq ↦ pq.1 + pq.2 = o) =
              (pqIndexSet o).filter (fun pq ↦ pq.1 ≤ sys.deg ∧ pq.2 ≤ sys.deg) := by
            ext pq
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, mem_pqIndexSet]
            tauto
          rw [hfeq]
  have hg_vanish : ∀ o ∈ Finset.Icc 1 (2 * sys.deg), ∀ pq ∈ pqIndexSet o,
      ¬(pq.1 ≤ sys.deg ∧ pq.2 ≤ sys.deg) → ∀ k i j,
        gCouplingTerm sys coeff k pq.1 pq.2 i j = 0 := by
    intro _ _ pq _ hnot _ _ _
    rcases not_and_or.mp hnot with hp | hq
    · exact gCouplingTerm_eq_zero_of_inputCoeff_left sys coeff
        (sys.inputCoeff_of_gt_deg (Nat.lt_of_not_le hp))
    · exact gCouplingTerm_eq_zero_of_inputCoeff_right sys coeff
        (sys.inputCoeff_of_gt_deg (Nat.lt_of_not_le hq))
  have hrearr_pq' : ∀ i ∈ Finset.Icc 2 d, ∀ j ∈ Finset.Icc 2 d,
      ((i : ℝ) * (j : ℝ)) *
        (∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
          if 1 ≤ p + q then
            ((sys.inputCoeff p * Xmat p)ᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))) ⬝ᵥ
              ((sys.inputCoeff q * Xmat q)ᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1)))
          else 0) =
      ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
        gCouplingTerm sys coeff (i + j + o - 2) pq.1 pq.2 i j ⬝ᵥ kronPow x (i + j + o - 2) := by
    intro i hi j hj
    rw [hrearr_pq i hi j hj]
    refine Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun pq hpq ↦ ?_
    by_cases hcond : pq.1 ≤ sys.deg ∧ pq.2 ≤ sys.deg
    · rw [ite_eq_left hcond]
    · rw [ite_eq_right hcond, hg_vanish o ho pq hpq hcond, zero_dotProduct]
  have hsum_eq :
      (∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
        ((i : ℝ) * (j : ℝ)) *
          (∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
            if 1 ≤ p + q then
              ((sys.inputCoeff p * Xmat p)ᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))) ⬝ᵥ
                ((sys.inputCoeff q * Xmat q)ᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1)))
            else 0)) =
      ∑ k ∈ Finset.Icc 3 (hjbMaxDeg sys d),
        ((∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
          ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
            if i + j + o = k + 2 then gCouplingTerm sys coeff k pq.1 pq.2 i j else 0) ⬝ᵥ
              kronPow x k) := by
    calc _ = ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
          ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
            ∑ k ∈ Finset.Icc 3 (hjbMaxDeg sys d),
              if i + j + o = k + 2 then
                gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
              else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hrearr_pq' i hi j hj]
          refine Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun pq _ ↦ ?_
          have hi2 := (Finset.mem_Icc.mp hi).1; have hj2 := (Finset.mem_Icc.mp hj).1
          have ho1 := (Finset.mem_Icc.mp ho).1
          rw [Finset.sum_eq_single (i + j + o - 2)]
          · rw [ite_eq_left (by omega)]
          · intro k hk_mem hk_ne
            have hk3 := (Finset.mem_Icc.mp hk_mem).1; rw [ite_eq_right (by omega)]
          · intro hnot; exact absurd (hmax o ho i hi j hj) hnot
      _ = ∑ k ∈ Finset.Icc 3 (hjbMaxDeg sys d),
            ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
              ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
                (if i + j + o = k + 2 then gCouplingTerm sys coeff k pq.1 pq.2 i j else 0) ⬝ᵥ
                  kronPow x k := by
          have hswap1 : ∀ i ∈ Finset.Icc 2 d, ∀ j ∈ Finset.Icc 2 d,
              (∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
                ∑ k ∈ Finset.Icc 3 (hjbMaxDeg sys d),
                  if i + j + o = k + 2 then
                    gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                  else 0) =
              ∑ k ∈ Finset.Icc 3 (hjbMaxDeg sys d),
                ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
                  if i + j + o = k + 2 then
                    gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                  else 0 := fun i _ j _ ↦ by
            have hinner : ∀ o ∈ Finset.Icc 1 (2 * sys.deg),
                (∑ pq ∈ pqIndexSet o, ∑ k ∈ Finset.Icc 3 (hjbMaxDeg sys d),
                  if i + j + o = k + 2 then
                    gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                  else 0) =
                ∑ k ∈ Finset.Icc 3 (hjbMaxDeg sys d), ∑ pq ∈ pqIndexSet o,
                  if i + j + o = k + 2 then
                    gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                  else 0 := fun _ _ ↦ Finset.sum_comm
            rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
          have hswap2 : (∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
              ∑ k ∈ Finset.Icc 3 (hjbMaxDeg sys d),
                ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
                  if i + j + o = k + 2 then
                    gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                  else 0) =
              ∑ k ∈ Finset.Icc 3 (hjbMaxDeg sys d),
                ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
                  ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
                    if i + j + o = k + 2 then
                      gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                    else 0 := by
            have hinner : ∀ i ∈ Finset.Icc 2 d,
                (∑ j ∈ Finset.Icc 2 d, ∑ k ∈ Finset.Icc 3 (hjbMaxDeg sys d),
                  ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
                    if i + j + o = k + 2 then
                      gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                    else 0) =
                ∑ k ∈ Finset.Icc 3 (hjbMaxDeg sys d), ∑ j ∈ Finset.Icc 2 d,
                  ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
                    if i + j + o = k + 2 then
                      gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                    else 0 := fun _ _ ↦ Finset.sum_comm
            rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
          rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hswap1 i hi j hj,
            hswap2]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hswap3 : ∀ o ∈ Finset.Icc 1 (2 * sys.deg),
              (∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d, ∑ pq ∈ pqIndexSet o,
                if i + j + o = k + 2 then
                  gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                else 0) =
              ∑ pq ∈ pqIndexSet o, ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
                if i + j + o = k + 2 then
                  gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                else 0 := fun o _ ↦ by
            have hinner : ∀ i ∈ Finset.Icc 2 d,
                (∑ j ∈ Finset.Icc 2 d, ∑ pq ∈ pqIndexSet o,
                  if i + j + o = k + 2 then
                    gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                  else 0) =
                ∑ pq ∈ pqIndexSet o, ∑ j ∈ Finset.Icc 2 d,
                  if i + j + o = k + 2 then
                    gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                  else 0 := fun _ _ ↦ Finset.sum_comm
            rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
          have hswap4 : (∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
              ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
                if i + j + o = k + 2 then
                  gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                else 0) =
              ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
                ∑ pq ∈ pqIndexSet o,
                  if i + j + o = k + 2 then
                    gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                  else 0 := by
            have hinner : ∀ i ∈ Finset.Icc 2 d,
                (∑ j ∈ Finset.Icc 2 d, ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
                  if i + j + o = k + 2 then
                    gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                  else 0) =
                ∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ j ∈ Finset.Icc 2 d, ∑ pq ∈ pqIndexSet o,
                  if i + j + o = k + 2 then
                    gCouplingTerm sys coeff k pq.1 pq.2 i j ⬝ᵥ kronPow x k
                  else 0 := fun _ _ ↦ Finset.sum_comm
            rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
          rw [hswap4]
          refine Finset.sum_congr rfl fun o ho ↦ ?_
          rw [hswap3 o ho]
          refine Finset.sum_congr rfl fun pq _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by simp_rw [sum_dotProduct]
  rw [hsum_eq]
  have hd_le : d ≤ hjbMaxDeg sys d := (hjbMaxDeg_ge sys d).2.1
  have hIcc_split : Finset.Icc 3 (hjbMaxDeg sys d) =
      Finset.Icc 3 d ∪ Finset.Icc (d + 1) (hjbMaxDeg sys d) := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 3 d) (Finset.Icc (d + 1) (hjbMaxDeg sys d)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2; omega
  rw [hIcc_split, Finset.sum_union hdisj, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk3 := (Finset.mem_Icc.mp hk).1; have hkd := (Finset.mem_Icc.mp hk).2
  rw [rhsGSum_def, smul_dotProduct, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun pq _ ↦ ?_
  have ho1 := (Finset.mem_Icc.mp ho).1
  rw [← Finset.sum_product', ← Finset.sum_filter]
  have hfeq : (Finset.Icc 2 d ×ˢ Finset.Icc 2 d).filter (fun ij ↦ ij.1 + ij.2 + o = k + 2) =
      gIJIndexSet k o := by
    ext ij
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_gIJIndexSet ho1]
    omega
  rw [hfeq]

/-- Degree-by-degree expansion of the quadratic control-input gradient term
`(1 / 2) * ‖g(x)ᵀ ∇E(x)‖²` into degree `2` (`quadEnergyMat * B * Bᵀ * quadEnergyMat`), degrees
`3..d` (`kWayLyapunov` + `rhsBSum` + `rhsGSum`), and higher-order remainder `d+1..hjbMaxDeg`. -/
theorem polyInput_dot_polyEnergyGrad_sq {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (d : ℕ) (hd : 2 ≤ d)
    {coeff : ∀ i : ℕ, Fin (n ^ i) → ℝ}
    (hcoeff : ∀ i ∈ Finset.Icc 2 d, IsSymmetricCoeff (coeff i)) (x : Fin n → ℝ) :
    (1 / 2 : ℝ) * (((sys.polyInput x)ᵀ *ᵥ polyEnergyGrad d coeff x) ⬝ᵥ
        ((sys.polyInput x)ᵀ *ᵥ polyEnergyGrad d coeff x)) =
      (1 / 2 : ℝ) * (x ⬝ᵥ ((quadEnergyMat (coeff 2) * sys.B * sys.Bᵀ *
          quadEnergyMat (coeff 2)) *ᵥ x)) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
          ((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)))ᵀ *ᵥ coeff k +
            (1 / 4 : ℝ) • (rhsBSum sys coeff k + rhsGSum sys coeff k)) ⬝ᵥ kronPow x k +
        ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
          (((1 / 8 : ℝ) • (∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
              if (j - 1) + (i - 1) = k then bCouplingTerm sys coeff k i j else 0) +
            (1 / 8 : ℝ) • (∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
              ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
                if i + j + o = k + 2 then gCouplingTerm sys coeff k pq.1 pq.2 i j else 0)) ⬝ᵥ
              kronPow x k) := by
  let Xmat : ∀ p : ℕ, Matrix (Fin (n ^ p * m)) (Fin m) ℝ := fun p ↦
    reindexMat rfl (Nat.one_mul m)
      (kronMat (colMat (kronPow x p)) (1 : Matrix (Fin m) (Fin m) ℝ))
  have hB_exp : (sys.polyInput x)ᵀ *ᵥ polyEnergyGrad d coeff x =
      (1 / 2 : ℝ) •
        (∑ p ∈ Finset.Iic sys.deg, ∑ i ∈ Finset.Icc 2 d,
          (i : ℝ) • ((sys.inputCoeff p * Xmat p)ᵀ *ᵥ
            (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1)))) := by
    rw [sys.polyInput_eq_sum_Iic_inputCoeff x, polyEnergyGrad_def, mulVec_smul, transpose_sum,
      sum_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mulVec_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mulVec_smul _ _ _
  have hfull : ((sys.polyInput x)ᵀ *ᵥ polyEnergyGrad d coeff x) ⬝ᵥ
        ((sys.polyInput x)ᵀ *ᵥ polyEnergyGrad d coeff x) =
      (1 / 4 : ℝ) *
        ((∑ i ∈ Finset.Icc 2 d, (i : ℝ) • (sys.Bᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))))
          ⬝ᵥ
          (∑ j ∈ Finset.Icc 2 d,
            (j : ℝ) • (sys.Bᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1)))) +
        ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
          ((i : ℝ) * (j : ℝ)) *
            (∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
              if 1 ≤ p + q then
                ((sys.inputCoeff p * Xmat p)ᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))) ⬝ᵥ
                  ((sys.inputCoeff q * Xmat q)ᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1)))
              else 0)) := by
    rw [hB_exp, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hquarter : (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 4 : ℝ) := by norm_num
    rw [hquarter]
    congr 1
    let F : ℕ → ℕ → Fin m → ℝ := fun p i ↦
      (i : ℝ) • ((sys.inputCoeff p * Xmat p)ᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1)))
    have hF0 : ∀ i ∈ Finset.Icc 2 d, F 0 i =
        (i : ℝ) • (sys.Bᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))) := fun i _ ↦ by
      have h0 : sys.inputCoeff 0 * Xmat 0 = sys.B := sys.inputCoeff_zero_mul_kronMat x
      exact congrArg (fun M : Matrix (Fin n) (Fin m) ℝ ↦
        (i : ℝ) • (Mᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1)))) h0
    have hprod : (∑ p ∈ Finset.Iic sys.deg, ∑ i ∈ Finset.Icc 2 d, F p i) ⬝ᵥ
          (∑ q ∈ Finset.Iic sys.deg, ∑ j ∈ Finset.Icc 2 d, F q j) =
        ∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
          ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d, F p i ⬝ᵥ F q j := by
      rw [sum_dotProduct]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [sum_dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ dotProduct_sum _ _ _
    rw [hprod]
    have hsplit : ∀ p ∈ Finset.Iic sys.deg, ∀ q ∈ Finset.Iic sys.deg,
        (∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d, F p i ⬝ᵥ F q j) =
          (if p = 0 ∧ q = 0 then
            ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d, F 0 i ⬝ᵥ F 0 j else 0) +
          (if 1 ≤ p + q then
            ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d, F p i ⬝ᵥ F q j else 0) := by
      intro p _ q _
      by_cases hpq : p = 0 ∧ q = 0
      · rcases hpq with ⟨rfl, rfl⟩; simp
      · have h1 : 1 ≤ p + q := by omega
        rw [ite_eq_right hpq, ite_eq_left h1, zero_add]
    calc ∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
          ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d, F p i ⬝ᵥ F q j
        = (∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
            if p = 0 ∧ q = 0 then
              ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d, F 0 i ⬝ᵥ F 0 j else 0) +
          (∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
            if 1 ≤ p + q then
              ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d, F p i ⬝ᵥ F q j else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ hsplit p hp q hq
      _ = (∑ i ∈ Finset.Icc 2 d, F 0 i) ⬝ᵥ (∑ j ∈ Finset.Icc 2 d, F 0 j) +
          ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
            ((i : ℝ) * (j : ℝ)) *
              (∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
                if 1 ≤ p + q then
                  ((sys.inputCoeff p * Xmat p)ᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1)))
                    ⬝ᵥ
                  ((sys.inputCoeff q * Xmat q)ᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1)))
                else 0) := by
          congr 1
          · rw [Finset.sum_eq_single 0]
            · rw [Finset.sum_eq_single 0]
              · rw [ite_eq_left ⟨rfl, rfl⟩, sum_dotProduct]
                exact Finset.sum_congr rfl fun _ _ ↦ (dotProduct_sum _ _ _).symm
              · intro q _ hq; simp [hq]
              · intro h0; exact absurd (Finset.mem_Iic.mpr (Nat.zero_le _)) h0
            · intro p _ hp; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hp]
            · intro h0; exact absurd (Finset.mem_Iic.mpr (Nat.zero_le _)) h0
          · have hpush : ∀ p ∈ Finset.Iic sys.deg, ∀ q ∈ Finset.Iic sys.deg,
                (if 1 ≤ p + q then
                  ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d, F p i ⬝ᵥ F q j else 0) =
                ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
                  if 1 ≤ p + q then F p i ⬝ᵥ F q j else 0 := fun p _ q _ ↦ by
              by_cases h1 : 1 ≤ p + q
              · simp [h1]
              · simp [h1]
            have h1 : (∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
                if 1 ≤ p + q then
                  ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d, F p i ⬝ᵥ F q j else 0) =
                ∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
                  ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
                    if 1 ≤ p + q then F p i ⬝ᵥ F q j else 0 :=
              Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ hpush p hp q hq
            rw [h1]
            have hswap_q : ∀ p ∈ Finset.Iic sys.deg,
                (∑ q ∈ Finset.Iic sys.deg, ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
                  if 1 ≤ p + q then F p i ⬝ᵥ F q j else 0) =
                ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d, ∑ q ∈ Finset.Iic sys.deg,
                  if 1 ≤ p + q then F p i ⬝ᵥ F q j else 0 := fun p _ ↦ by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            rw [Finset.sum_congr rfl hswap_q, Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            by_cases h1 : 1 ≤ p + q
            · rw [ite_eq_left h1, ite_eq_left h1]
              dsimp [F]
              rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
            · rw [ite_eq_right h1, ite_eq_right h1, mul_zero]
      _ = _ := by
          congr 2
          · exact Finset.sum_congr rfl hF0
          · exact Finset.sum_congr rfl hF0
  have hb := bSum_all_eq sys d hd hcoeff x
  have hg := gSum_all_eq sys d hd coeff x
  dsimp only at hg
  rw [hfull, show (1 / 2 : ℝ) * ((1 / 4 : ℝ) *
      ((∑ i ∈ Finset.Icc 2 d, (i : ℝ) • (sys.Bᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))))
        ⬝ᵥ
        (∑ j ∈ Finset.Icc 2 d,
          (j : ℝ) • (sys.Bᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1)))) +
      ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
        ((i : ℝ) * (j : ℝ)) *
          (∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
            if 1 ≤ p + q then
              ((sys.inputCoeff p * Xmat p)ᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))) ⬝ᵥ
                ((sys.inputCoeff q * Xmat q)ᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1)))
            else 0))) =
      (1 / 2 : ℝ) * ((1 / 4 : ℝ) *
        ((∑ i ∈ Finset.Icc 2 d, (i : ℝ) • (sys.Bᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))))
          ⬝ᵥ
          (∑ j ∈ Finset.Icc 2 d,
            (j : ℝ) • (sys.Bᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1)))))) +
      (1 / 2 : ℝ) * ((1 / 4 : ℝ) *
        (∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
          ((i : ℝ) * (j : ℝ)) *
            (∑ p ∈ Finset.Iic sys.deg, ∑ q ∈ Finset.Iic sys.deg,
              if 1 ≤ p + q then
                ((sys.inputCoeff p * Xmat p)ᵀ *ᵥ (degreeCoeffMat coeff i *ᵥ kronPow x (i - 1))) ⬝ᵥ
                  ((sys.inputCoeff q * Xmat q)ᵀ *ᵥ (degreeCoeffMat coeff j *ᵥ kronPow x (j - 1)))
              else 0))) by ring]
  rw [hb, hg]
  have hmid : (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
        ((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)))ᵀ *ᵥ coeff k +
          (1 / 4 : ℝ) • rhsBSum sys coeff k) ⬝ᵥ kronPow x k +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, ((1 / 4 : ℝ) • rhsGSum sys coeff k) ⬝ᵥ kronPow x k =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d,
        ((kWayLyapunov k (sys.B * sys.Bᵀ * quadEnergyMat (coeff 2)))ᵀ *ᵥ coeff k +
          (1 / 4 : ℝ) • (rhsBSum sys coeff k + rhsGSum sys coeff k)) ⬝ᵥ kronPow x k := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [add_dotProduct, smul_add, smul_dotProduct, smul_eq_mul]; ring
  have hrem : (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
        ((1 / 4 : ℝ) *
          ((∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
            if (j - 1) + (i - 1) = k then bCouplingTerm sys coeff k i j else 0) ⬝ᵥ kronPow x k)) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
        ((1 / 4 : ℝ) *
          ((∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
            ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
              if i + j + o = k + 2 then gCouplingTerm sys coeff k pq.1 pq.2 i j else 0) ⬝ᵥ
                kronPow x k)) =
      ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
        (((1 / 8 : ℝ) • (∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
            if (j - 1) + (i - 1) = k then bCouplingTerm sys coeff k i j else 0) +
          (1 / 8 : ℝ) • (∑ o ∈ Finset.Icc 1 (2 * sys.deg), ∑ pq ∈ pqIndexSet o,
            ∑ i ∈ Finset.Icc 2 d, ∑ j ∈ Finset.Icc 2 d,
              if i + j + o = k + 2 then gCouplingTerm sys coeff k pq.1 pq.2 i j else 0)) ⬝ᵥ
            kronPow x k) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  linarith

/-- Degree-by-degree expansion of the output energy term `(1 / 2) * ‖h(x)‖²` into degree `2`
(`Cᵀ C`), degrees `3..d` (`rhsHSum`), and higher-order remainder `d+1..hjbMaxDeg`. -/
theorem polyOutput_sq_eq {n m pOut : ℕ}
    (sys : PolyControlAffineSystem n m pOut) (d : ℕ) (hd : 2 ≤ d) (x : Fin n → ℝ) :
    (1 / 2 : ℝ) * (sys.polyOutput x ⬝ᵥ sys.polyOutput x) =
      (1 / 2 : ℝ) * (x ⬝ᵥ ((sys.Cᵀ * sys.C) *ᵥ x)) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 3 d, rhsHSum sys k ⬝ᵥ kronPow x k +
        ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
          ((1 / 2 : ℝ) • (∑ pq ∈ hIndexSet k with
              pq.1 ≤ max 1 sys.deg ∧ pq.2 ≤ max 1 sys.deg,
            hCouplingTerm sys k pq.1 pq.2)) ⬝ᵥ kronPow x k := by
  have hmax : ∀ p ∈ Finset.Icc 1 (max 1 sys.deg), ∀ q ∈ Finset.Icc 1 (max 1 sys.deg),
      p + q ∈ Finset.Icc 2 (hjbMaxDeg sys d) := fun p hp q hq ↦ by
    have hp1 := (Finset.mem_Icc.mp hp).1; have hpm := (Finset.mem_Icc.mp hp).2
    have hq1 := (Finset.mem_Icc.mp hq).1; have hqm := (Finset.mem_Icc.mp hq).2
    exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [hjbMaxDeg]; omega⟩
  have hprod : sys.polyOutput x ⬝ᵥ sys.polyOutput x =
      ∑ k ∈ Finset.Icc 2 (hjbMaxDeg sys d),
        (∑ pq ∈ hIndexSet k with pq.1 ≤ max 1 sys.deg ∧ pq.2 ≤ max 1 sys.deg,
          hCouplingTerm sys k pq.1 pq.2) ⬝ᵥ kronPow x k := by
    rw [sys.polyOutput_eq_sum_Icc_outputCoeff x, sum_dotProduct]
    simp_rw [dotProduct_sum]
    have hterm : ∀ p ∈ Finset.Icc 1 (max 1 sys.deg), ∀ q ∈ Finset.Icc 1 (max 1 sys.deg),
        (sys.outputCoeff p *ᵥ kronPow x p) ⬝ᵥ (sys.outputCoeff q *ᵥ kronPow x q) =
          ∑ k ∈ Finset.Icc 2 (hjbMaxDeg sys d),
            if p + q = k then hCouplingTerm sys k p q ⬝ᵥ kronPow x k else 0 := by
      intro p hp q hq
      rw [Finset.sum_eq_single (p + q)]
      · rw [ite_eq_left rfl, hCouplingTerm_dotProduct_kronPow sys rfl x]
      · intro k _ hne; rw [ite_eq_right hne.symm]
      · intro hnot; exact absurd (hmax p hp q hq) hnot
    calc ∑ p ∈ Finset.Icc 1 (max 1 sys.deg), ∑ q ∈ Finset.Icc 1 (max 1 sys.deg),
          (sys.outputCoeff p *ᵥ kronPow x p) ⬝ᵥ (sys.outputCoeff q *ᵥ kronPow x q)
        = ∑ p ∈ Finset.Icc 1 (max 1 sys.deg), ∑ q ∈ Finset.Icc 1 (max 1 sys.deg),
            ∑ k ∈ Finset.Icc 2 (hjbMaxDeg sys d),
              if p + q = k then hCouplingTerm sys k p q ⬝ᵥ kronPow x k else 0 :=
          Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ hterm p hp q hq
      _ = ∑ k ∈ Finset.Icc 2 (hjbMaxDeg sys d),
            ∑ p ∈ Finset.Icc 1 (max 1 sys.deg), ∑ q ∈ Finset.Icc 1 (max 1 sys.deg),
              if p + q = k then hCouplingTerm sys k p q ⬝ᵥ kronPow x k else 0 := by
          have hinner : ∀ p ∈ Finset.Icc 1 (max 1 sys.deg),
              (∑ q ∈ Finset.Icc 1 (max 1 sys.deg), ∑ k ∈ Finset.Icc 2 (hjbMaxDeg sys d),
                if p + q = k then hCouplingTerm sys k p q ⬝ᵥ kronPow x k else 0) =
              ∑ k ∈ Finset.Icc 2 (hjbMaxDeg sys d), ∑ q ∈ Finset.Icc 1 (max 1 sys.deg),
                if p + q = k then hCouplingTerm sys k p q ⬝ᵥ kronPow x k else 0 :=
            fun _ _ ↦ Finset.sum_comm
          rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [sum_dotProduct, ← Finset.sum_product', ← Finset.sum_filter]
          congr 1; ext pq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_hIndexSet]
          omega
  have hout_vanish : ∀ k, ∀ pq ∈ hIndexSet k,
      ¬(pq.1 ≤ max 1 sys.deg ∧ pq.2 ≤ max 1 sys.deg) → hCouplingTerm sys k pq.1 pq.2 = 0 := by
    intro k pq _ hnot
    rw [hCouplingTerm_def]
    split_ifs
    · rcases not_and_or.mp hnot with hp | hq
      · simp [sys.outputCoeff_of_gt_max (Nat.lt_of_not_le hp)]
      · simp [sys.outputCoeff_of_gt_max (Nat.lt_of_not_le hq)]
    · rfl
  have hd_le : d ≤ hjbMaxDeg sys d := (hjbMaxDeg_ge sys d).2.1
  have hIcc_split : Finset.Icc 2 (hjbMaxDeg sys d) =
      insert 2 (Finset.Icc 3 d ∪ Finset.Icc (d + 1) (hjbMaxDeg sys d)) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 3 d) (Finset.Icc (d + 1) (hjbMaxDeg sys d)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2; omega
  have hnot2 : (2 : ℕ) ∉ Finset.Icc 3 d ∪ Finset.Icc (d + 1) (hjbMaxDeg sys d) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdeg2 : (∑ pq ∈ hIndexSet 2 with pq.1 ≤ max 1 sys.deg ∧ pq.2 ≤ max 1 sys.deg,
        hCouplingTerm sys 2 pq.1 pq.2) ⬝ᵥ kronPow x 2 =
      x ⬝ᵥ ((sys.Cᵀ * sys.C) *ᵥ x) := by
    have h2_eq : (hIndexSet 2).filter (fun pq ↦ pq.1 ≤ max 1 sys.deg ∧ pq.2 ≤ max 1 sys.deg) =
        {(1, 1)} := by
      ext pq; simp only [Finset.mem_filter, mem_hIndexSet, Finset.mem_singleton, Prod.ext_iff]
      omega
    rw [h2_eq, Finset.sum_singleton, ← hCouplingTerm_dotProduct_kronPow sys (rfl : 1 + 1 = 2) x,
      sys.outputCoeff_one]
    have hx : kronPow x 1 = reindexVec (pow_one n).symm x := by
      conv_rhs => rw [← kronPow_one x]
      rw [reindexVec_trans, reindexVec_rfl]
    rw [hx, reindexMat_mulVec, reindexVec_rfl]
    calc (sys.C *ᵥ x) ⬝ᵥ (sys.C *ᵥ x)
        = (x ᵥ* sys.Cᵀ) ⬝ᵥ (sys.C *ᵥ x) := by rw [vecMul_transpose]
      _ = x ⬝ᵥ (sys.Cᵀ *ᵥ (sys.C *ᵥ x)) := (dotProduct_mulVec _ _ _).symm
      _ = x ⬝ᵥ ((sys.Cᵀ * sys.C) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
  have hmid : (∑ k ∈ Finset.Icc 3 d,
        (∑ pq ∈ hIndexSet k with pq.1 ≤ max 1 sys.deg ∧ pq.2 ≤ max 1 sys.deg,
          hCouplingTerm sys k pq.1 pq.2) ⬝ᵥ kronPow x k) =
      ∑ k ∈ Finset.Icc 3 d, rhsHSum sys k ⬝ᵥ kronPow x k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [rhsHSum_def, sum_dotProduct, sum_dotProduct, Finset.sum_filter]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    by_cases hcond : pq.1 ≤ max 1 sys.deg ∧ pq.2 ≤ max 1 sys.deg
    · rw [ite_eq_left hcond]
    · rw [ite_eq_right hcond, hout_vanish k pq hpq hcond, zero_dotProduct]
  have hrem : (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
        (∑ pq ∈ hIndexSet k with pq.1 ≤ max 1 sys.deg ∧ pq.2 ≤ max 1 sys.deg,
          hCouplingTerm sys k pq.1 pq.2) ⬝ᵥ kronPow x k =
      ∑ k ∈ Finset.Icc (d + 1) (hjbMaxDeg sys d),
        ((1 / 2 : ℝ) • (∑ pq ∈ hIndexSet k with pq.1 ≤ max 1 sys.deg ∧ pq.2 ≤ max 1 sys.deg,
          hCouplingTerm sys k pq.1 pq.2)) ⬝ᵥ kronPow x k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_dotProduct, smul_eq_mul]
  rw [hprod, hIcc_split, Finset.sum_insert hnot2, Finset.sum_union hdisj, hdeg2, hmid, mul_add,
    mul_add, hrem]
  ring

end Papers.arxiv_2408_08970
