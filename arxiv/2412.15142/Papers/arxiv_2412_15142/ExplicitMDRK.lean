module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigal Gottlieb, Zachary J. Grant, "A review
   of high order strong stability preserving two-derivative explicit, implicit, and IMEX
   methods", arXiv:2412.15142 (arXiv:2412.15142v1), https://arxiv.org/abs/2412.15142. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2412_15142.ExplicitSSPRK
public import PaperLib.NumericalAnalysis.TimeIntegration.ImplicitTVD
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 3.1: Second-Derivative SSP MDRK Methods, Optimal Schemes, and TVD Counterexample

Formalization of Section 3.1 of `arXiv:2412.15142v1` under standard Lean axioms,
re-exporting Section 2 from `ExplicitSSPRK`. Optimal 3-stage 5th-order schemes
(`\eqref{3s5p}`) and the non-SSP TV-increasing method (`\eqref{bad2s3p}`) continue in
`ExplicitMDRKSchemes`.

## Main declarations

- Section 3.1 Theorem 1 & Motivating Example: `isSDSSPMethod`,
  `nonpos_of_le_mulVec_of_isUnit_one_sub`, `thmSD_of_isStageSolution`, `thmSD`,
  `isSDSSPMethod.thmSD_of_isStageSolution`, `isSDSSPMethod.thmSD`,
  `periodicTotalVariation_convex`, `upwindFirstDeriv`, `centeredSecondDeriv`,
  `upwindFirstDeriv_satisfiesForwardEuler`, `centeredSecondDeriv_satisfiesSecondDerivative`.
- Section 3.1 Optimal SD-SSP Methods:
  - `method1s2p`, `method1s2p_toTwoDerivativeButcherTableau_eq`, `method1s2p_isOrderTwo`,
    `method1s2p_ssp_optimal`, `method1s2p_max_bound_fails` (`\eqref{TSmethod}`).
  - `method2s3pPrinted`, `method2s3pRepaired`, `repaired2s3pPoly`, `method2s3pPrinted_erratum`,
    `method2s3pRepaired_isOrderThree`, `method2s3pRepaired_ssp_exists`,
    `method2s3pRepaired_cubic_optimal` (`\eqref{2s3p}`).
  - `method2s4p`, `method2s4p_isOrderFour`, `method2s4p_direct_ssp`,
    `method2s4p_ssp_poly_witness` (`\eqref{2s4p}`).

## Source correspondence

- `SSP_MDRKreview.tex` (`arXiv:2412.15142v1`):
  - `\label{thmSD}`, Motivating Example: Theorem 1 matrix characterization (both for arbitrary
    stage solutions with invertible `I + L` and for explicit methods) and periodic TVD
    upwind/centered finite differences ($K = 1 / \sqrt{2}$).
  - `\label{sec:FE-SDmethods}` (`\eqref{TSmethod}`, `\eqref{2s3p}`, `\eqref{2s4p}`): optimal
    explicit second-derivative SSP methods of orders $p = 2, 3, 4$.

## Formalization Notes

- In Section 3.1 (`\eqref{TSmethod}`, `SSP_MDRKreview.tex:526`), the time-step restriction for the
  1-stage 2nd-order convex decomposition prints `\max\{ (1 - \alpha)\Delta t_{\mathrm{FE}},
  \sqrt{2\alpha} K \Delta t_{\mathrm{FE}} \}` in place of `\min\{\dots\}`. At $K = 1/\sqrt{2}$
  and $\alpha = 1/4$, the printed `\max` bound yields $r = 3/4$, which fails `isSDSSPMethod`,
  whereas the `\min` bound yields $r = 1/2$, which satisfies `isSDSSPMethod`
  (`method1s2p_max_bound_fails`).
- In Section 3.1 (`\eqref{2s3p}`), the printed formula for $b_2$ places $-r^2/(3K^2)$ outside the
  fraction $(K a_0 + 2 K^2)^{-1}$ instead of $-r^2/(3 K a_0)$ inside, and the printed cubic
  (`printed2s3pPoly`) evaluates negatively at the optimal SSP threshold; at $K = 1/\sqrt{2}$ and
  $r = 1.04$, the printed $b_2$ is negative (`method2s3pPrinted_erratum`) while the repaired
  coefficients yield a third-order SSP method satisfying all Theorem 1 matrix inequalities at
  $r = 1.04$ (`method2s3pRepaired_ssp_exists`), and `repaired2s3pPoly` (`Q_{20}`) has its exact
  optimality root in $(1.04, 1.0401)$ (`method2s3pRepaired_cubic_optimal`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2412_15142

/-! ### Part 1: Section 3.1 Theorem 1 and Motivating TVD Example -/

section SecondDerivativeTheorem

section Theorem1
variable {s : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Augmented-matrix non-negativity condition (`0 < r`, `0 < K`, invertible `I + L`,
`(I + L)⁻¹ e ≥ 0`, `r (I + L)⁻¹ S ≥ 0`, and `(r^2 / K^2) (I + L)⁻¹ Sdot ≥ 0` where
`L = r S + (r^2 / K^2) Sdot`) for second-derivative SSP methods. -/
def isSDSSPMethod {s : ℕ} (M : MDRKMethod s) (r K : ℝ) : Prop :=
  let L := r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot
  0 < r ∧ 0 < K ∧ IsUnit (1 + L) ∧
    (∀ i : Fin (s + 1), 0 ≤ ((1 + L)⁻¹ *ᵥ (1 : Fin (s + 1) → ℝ)) i) ∧
    (∀ i j : Fin (s + 1), 0 ≤ (r • ((1 + L)⁻¹ * M.augS)) i j) ∧
    (∀ i j : Fin (s + 1), 0 ≤ ((r ^ 2 / K ^ 2) • ((1 + L)⁻¹ * M.augSdot)) i j)

lemma isSDSSPMethod_def {s : ℕ} (M : MDRKMethod s) (r K : ℝ) :
    isSDSSPMethod M r K =
      (0 < r ∧ 0 < K ∧ IsUnit (1 + (r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot)) ∧
        (∀ i : Fin (s + 1),
          0 ≤ ((1 + (r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot))⁻¹ *ᵥ
            (1 : Fin (s + 1) → ℝ)) i) ∧
        (∀ i j : Fin (s + 1),
          0 ≤ (r • ((1 + (r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot))⁻¹ * M.augS)) i j) ∧
        (∀ i j : Fin (s + 1),
          0 ≤ ((r ^ 2 / K ^ 2) •
            ((1 + (r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot))⁻¹ * M.augSdot)) i j)) := by rfl

@[simp, grind =] lemma isSDSSPMethod_iff {s : ℕ} {M : MDRKMethod s} {r K : ℝ} :
    isSDSSPMethod M r K ↔
      0 < r ∧ 0 < K ∧ IsUnit (1 + (r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot)) ∧
        (∀ i : Fin (s + 1),
          0 ≤ ((1 + (r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot))⁻¹ *ᵥ
            (1 : Fin (s + 1) → ℝ)) i) ∧
        (∀ i j : Fin (s + 1),
          0 ≤ (r • ((1 + (r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot))⁻¹ * M.augS)) i j) ∧
        (∀ i j : Fin (s + 1),
          0 ≤ ((r ^ 2 / K ^ 2) •
            ((1 + (r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot))⁻¹ * M.augSdot)) i j) := Iff.rfl

/-- Support-maximum comparison lemma: if `A : Matrix (Fin n) (Fin n) ℝ` is entrywise non-negative
with row sums `≤ 1`, `IsUnit (1 - A)`, and `f i ≤ (A *ᵥ f) i` for all `i`, then `f i ≤ 0` for
all `i`. -/
theorem nonpos_of_le_mulVec_of_isUnit_one_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_nn : ∀ i j : Fin n, 0 ≤ A i j) (hrow : ∀ i : Fin n, (∑ j : Fin n, A i j) ≤ 1)
    (hUnit : IsUnit (1 - A)) {f : Fin n → ℝ} (hf : ∀ i : Fin n, f i ≤ (A *ᵥ f) i) :
    ∀ i : Fin n, f i ≤ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨iMax, _, hiMax⟩ := Finset.univ.exists_max_image f hne_univ
  let m : ℝ := f iMax
  have hm_pos : 0 < m := lt_of_lt_of_le hi₀ (hiMax i₀ (Finset.mem_univ i₀))
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ f i = m)
  have hiMax_S : iMax ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ iMax, rfl⟩
  have hS_row : ∀ i ∈ S, (∑ j ∈ S, A i j) = 1 ∧ ∀ j ∉ S, A i j = 0 := by
    intro i hi
    have hfi : f i = m := (Finset.mem_filter.mp hi).2
    have h1 : m ≤ ∑ j : Fin n, A i j * f j := by simpa [Matrix.mulVec, dotProduct, hfi] using hf i
    have h2 : ∑ j : Fin n, A i j * f j ≤ (∑ j : Fin n, A i j) * m := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hiMax j (Finset.mem_univ j))
        (hA_nn i j)
    have h3 : (∑ j : Fin n, A i j) * m ≤ 1 * m := mul_le_mul_of_nonneg_right (hrow i) hm_pos.le
    have hrow1 : (∑ j : Fin n, A i j) = 1 := by
      have hmle : 1 * m ≤ (∑ j : Fin n, A i j) * m := by linarith
      exact le_antisymm (hrow i) (le_of_mul_le_mul_right hmle hm_pos)
    have hdiff0 : ∑ j : Fin n, A i j * (m - f j) = 0 := by
      have heq : ∑ j : Fin n, A i j * (m - f j) = (∑ j : Fin n, A i j) * m -
          ∑ j : Fin n, A i j * f j := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq, hrow1, one_mul]; linarith
    have hzero : ∀ j ∉ S, A i j = 0 := by
      intro j hj
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hA_nn i k) (sub_nonneg.mpr (hiMax k (Finset.mem_univ k)))).mp
        hdiff0 j (Finset.mem_univ j)
      have hne : m - f j ≠ 0 := fun h ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, (sub_eq_zero.mp h).symm⟩)
      exact (mul_eq_zero.mp hterm).resolve_right hne
    have hsumS : ∑ j ∈ S, A i j = ∑ j : Fin n, A i j :=
      Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ hzero j hj
    exact ⟨hsumS.trans hrow1, hzero⟩
  let B : Matrix (↥S) (↥S) ℝ := Matrix.of fun i j ↦ (1 - A) i.1 j.1
  have hB_one : B *ᵥ (fun _ : ↥S ↦ (1 : ℝ)) = 0 := by
    ext i
    simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.zero_apply,
      Matrix.sub_apply, Matrix.one_apply, Finset.sum_sub_distrib]
    have hsum1 : (∑ j : ↥S, (if i.1 = j.1 then (1 : ℝ) else 0)) = 1 := by
      rw [Finset.sum_coe_sort S (fun j : Fin n ↦ if i.1 = j then (1 : ℝ) else 0)]
      simp [Finset.mem_coe.mp i.2]
    have hsumA : (∑ j : ↥S, A i.1 j.1) = 1 := by
      rw [Finset.sum_coe_sort S (fun j : Fin n ↦ A i.1 j)]; exact (hS_row i.1 i.2).1
    rw [hsum1, hsumA, sub_self]
  have hone_ne : (fun _ : ↥S ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    simpa using congrFun h ⟨iMax, hiMax_S⟩
  have hBdet : B.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hone_ne, hB_one⟩
  have hBTdet : Bᵀ.det = 0 := by rw [Matrix.det_transpose, hBdet]
  obtain ⟨vS, hvS_ne, hvS_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hBTdet
  let v : Fin n → ℝ := fun i ↦ if hi : i ∈ S then vS ⟨i, hi⟩ else 0
  have hv_ne : v ≠ 0 := fun hv0 ↦ hvS_ne (funext fun i ↦ by
    simpa [v, i.2] using congrFun hv0 i.1)
  have hv_mul : v ᵥ* (1 - A) = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    have hsplit : ∑ i : Fin n, v i * (1 - A) i j = ∑ i ∈ S, v i * (1 - A) i j :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
        dsimp only [v]; rw [dite_eq_right hi, zero_mul]).symm
    rw [hsplit]
    by_cases hj : j ∈ S
    · have hcoe : ∑ i ∈ S, v i * (1 - A) i j = ∑ i : ↥S, Bᵀ ⟨j, hj⟩ i * vS i := by
        rw [← Finset.sum_coe_sort S (fun i ↦ v i * (1 - A) i j)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [v, i.2, ↓reduceDIte, B, Matrix.transpose_apply, Matrix.of_apply]; ring
      simpa [Matrix.mulVec, dotProduct] using hcoe.trans (congrFun hvS_zero ⟨j, hj⟩)
    · exact Finset.sum_eq_zero fun i hi ↦ by
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp [Matrix.sub_apply, Matrix.one_apply_ne hij, (hS_row i hi).2 j hj]
  have hv_zero : v = 0 := by
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
    calc v = v ᵥ* ((1 - A) * (1 - A)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
      _ = (v ᵥ* (1 - A)) ᵥ* (1 - A)⁻¹ := (Matrix.vecMul_vecMul v (1 - A) (1 - A)⁻¹).symm
      _ = 0 := by rw [hv_mul, Matrix.zero_vecMul]
  exact hv_ne hv_zero

/-- General second-derivative SSP theorem for arbitrary (possibly implicit)
`MDRKMethod s` stage solutions: if `r, K > 0`, `I + L` (`L = r S + (r^2 / K^2) Sdot`) is
invertible (`IsUnit`), `(I + L)⁻¹ e ≥ 0`, `r (I + L)⁻¹ S ≥ 0`, and `(r^2 / K^2) (I + L)⁻¹ Sdot ≥ 0`,
then for any convex functional `J`, `SatisfiesForwardEuler J F dtFE`,
`SatisfiesSecondDerivative J Fdot (K * dtFE)`, `0 ≤ dt ≤ r * dtFE`, and any stage solution
`M.IsStageSolution F Fdot dt u0 y u1`, every stage `y i` and output `u1` satisfy `J ≤ J u0`. -/
theorem thmSD_of_isStageSolution {M : MDRKMethod s} {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hUnit : IsUnit (1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot))
    (hTe : ∀ i : Fin (s + 1),
      0 ≤ ((1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot)⁻¹ *ᵥ (1 : Fin (s + 1) → ℝ)) i)
    (hP : ∀ i j : Fin (s + 1),
      0 ≤ (r • ((1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot)⁻¹ * M.augS)) i j)
    (hQ : ∀ i j : Fin (s + 1),
      0 ≤ ((r ^ 2 / K ^ 2) •
        ((1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot)⁻¹ * M.augSdot)) i j)
    {J : V → ℝ} (hJ : ConvexOn ℝ Set.univ J) {F Fdot : V → V} {dtFE dt : ℝ}
    (hFE : SatisfiesForwardEuler J F dtFE) (hSD : SatisfiesSecondDerivative J Fdot (K * dtFE))
    (hdt0 : 0 ≤ dt) (hdt_le : dt ≤ r * dtFE) {u0 : V} {y : Fin s → V} {u1 : V}
    (hSol : M.IsStageSolution F Fdot dt u0 y u1) :
    (∀ i : Fin s, J (y i) ≤ J u0) ∧ J u1 ≤ J u0 := by
  let L := r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot
  let T := (1 + L)⁻¹; let P := r • (T * M.augS); let Q := (r ^ 2 / K ^ 2) • (T * M.augSdot)
  have hunit : IsUnit (1 + L) := by simpa [L, add_assoc] using hUnit
  have hT_mul : T * (1 + L) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hid : T + P + Q = 1 := by
    calc T + P + Q = T * 1 + T * (r • M.augS) + T * ((r ^ 2 / K ^ 2) • M.augSdot) := by
          rw [mul_one, Matrix.mul_smul, Matrix.mul_smul]
      _ = T * (1 + L) := by simp only [L]; rw [mul_add, mul_add, add_assoc]
      _ = 1 := hT_mul
  have hUnit_PQ : IsUnit (1 - (P + Q)) := by
    rw [show 1 - (P + Q) = T from (eq_sub_of_add_eq (by rw [← add_assoc, hid])).symm]
    exact isUnit_iff_exists_inv.mpr ⟨1 + L, hT_mul⟩
  have hTe_sum : ∀ i : Fin (s + 1),
      (T *ᵥ (1 : Fin (s + 1) → ℝ)) i + ∑ j : Fin (s + 1), P i j +
        ∑ j : Fin (s + 1), Q i j = 1 := fun i ↦ by
    have hi : ((T + P + Q) *ᵥ (1 : Fin (s + 1) → ℝ)) i = 1 := by rw [hid, Matrix.one_mulVec]; rfl
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply] at hi
    simpa [Matrix.mulVec, dotProduct] using hi
  let Z : Fin (s + 1) → V := Fin.lastCases u1 y
  let FZ : Fin (s + 1) → V := Fin.lastCases 0 (fun j ↦ F (y j))
  let FdotZ : Fin (s + 1) → V := Fin.lastCases 0 (fun j ↦ Fdot (y j))
  rcases MDRKMethod.isStageSolution_iff.mp hSol with ⟨hstage, hu1⟩
  have hZ_eq : ∀ i : Fin (s + 1), Z i = u0 + ∑ j : Fin (s + 1), (dt * M.augS i j) • FZ j +
      ∑ j : Fin (s + 1), (dt ^ 2 * M.augSdot i j) • FdotZ j :=
    Fin.lastCases (by simp [Z, FZ, FdotZ, Fin.sum_univ_castSucc, hu1])
      (fun i' ↦ by simp [Z, FZ, FdotZ, Fin.sum_univ_castSucc, hstage i'])
  have hZ_decomp : ∀ i : Fin (s + 1),
      Z i = (T *ᵥ (1 : Fin (s + 1) → ℝ)) i • u0 +
        ∑ j : Fin (s + 1), P i j • (Z j + (dt / r) • FZ j) +
        ∑ j : Fin (s + 1), Q i j • (Z j + (K ^ 2 * dt ^ 2 / r ^ 2) • FdotZ j) := fun i ↦ by
    have hrne : r ≠ 0 := hr.ne'; have hKne : K ≠ 0 := hK.ne'
    have hT_Z : ∑ m : Fin (s + 1), T i m • Z m = (T *ᵥ (1 : Fin (s + 1) → ℝ)) i • u0 +
        ∑ j : Fin (s + 1), (dt / r) • (P i j • FZ j) +
        ∑ j : Fin (s + 1), (K ^ 2 * dt ^ 2 / r ^ 2) • (Q i j • FdotZ j) := by
      simp_rw [hZ_eq, smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · rw [← Finset.sum_smul]; simp [Matrix.mulVec, dotProduct]
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_smul]; congr 1
          change ∑ m : Fin (s + 1), T i m * (dt * M.augS m j) =
            dt / r * (r * ∑ m : Fin (s + 1), T i m * M.augS m j)
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by field_simp
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_smul]; congr 1
        change ∑ m : Fin (s + 1), T i m * (dt ^ 2 * M.augSdot m j) =
          K ^ 2 * dt ^ 2 / r ^ 2 * ((r ^ 2 / K ^ 2) * ∑ m : Fin (s + 1), T i m * M.augSdot m j)
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by field_simp
    have hZ_sum_eq : Z i = ∑ m : Fin (s + 1), T i m • Z m + ∑ j : Fin (s + 1), P i j • Z j +
        ∑ j : Fin (s + 1), Q i j • Z j := by
      have hid_row : ∀ m : Fin (s + 1), T i m + P i m + Q i m = if i = m then (1 : ℝ) else 0 :=
        fun m ↦ by simpa [Matrix.add_apply, Matrix.one_apply] using congrFun (congrFun hid i) m
      calc Z i = ∑ m : Fin (s + 1), (if i = m then (1 : ℝ) else 0) • Z m := by simp
        _ = ∑ m : Fin (s + 1), (T i m + P i m + Q i m) • Z m :=
            Finset.sum_congr rfl fun m _ ↦ by rw [hid_row m]
        _ = _ := by simp_rw [add_smul, Finset.sum_add_distrib]
    rw [hZ_sum_eq, hT_Z]; simp only [smul_add, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun j _ ↦ smul_comm (P i j) (dt / r) (FZ j)),
      Finset.sum_congr rfl (fun j _ ↦ smul_comm (Q i j) (K ^ 2 * dt ^ 2 / r ^ 2) (FdotZ j))]; abel
  have hFE' := satisfiesForwardEuler_iff.mp hFE
  have hSD' := satisfiesSecondDerivative_iff.mp hSD
  have hP_nn : ∀ i j : Fin (s + 1), 0 ≤ P i j :=
    fun i j ↦ by simpa [P, T, L, add_assoc] using hP i j
  have hQ_nn : ∀ i j : Fin (s + 1), 0 ≤ Q i j :=
    fun i j ↦ by simpa [Q, T, L, add_assoc] using hQ i j
  have hPQ_nn : ∀ i j : Fin (s + 1), 0 ≤ (P + Q) i j := fun i j ↦
    add_nonneg (hP_nn i j) (hQ_nn i j)
  have hPQ_row : ∀ i : Fin (s + 1), (∑ j : Fin (s + 1), (P + Q) i j) ≤ 1 := fun i ↦ by
    have hTe_i : 0 ≤ (T *ᵥ (1 : Fin (s + 1) → ℝ)) i := by simpa [T, L, add_assoc] using hTe i
    simp only [Matrix.add_apply, Finset.sum_add_distrib]; linarith [hTe_sum i]
  have hf_ineq : ∀ i : Fin (s + 1), J (Z i) - J u0 ≤ ((P + Q) *ᵥ (fun j ↦ J (Z j) - J u0)) i :=
    fun i ↦ by
    let w0 := (T *ᵥ (1 : Fin (s + 1) → ℝ)) i
    let v1 : Fin (s + 1) → V := fun j ↦ Z j + (dt / r) • FZ j
    let v2 : Fin (s + 1) → V := fun j ↦ Z j + (K ^ 2 * dt ^ 2 / r ^ 2) • FdotZ j
    have hv1_le : ∀ j : Fin (s + 1), J (v1 j) ≤ J (Z j) := fun j ↦ by
      dsimp [v1]; induction j using Fin.lastCases with
      | last => simp [FZ]
      | cast j' =>
        simp only [Z, FZ, Fin.lastCases_castSucc]
        exact hFE' (dt / r) ⟨div_nonneg hdt0 hr.le, (div_le_iff₀ hr).mpr (by linarith)⟩ (y j')
    have hv2_le : ∀ j : Fin (s + 1), J (v2 j) ≤ J (Z j) := fun j ↦ by
      dsimp [v2]; induction j using Fin.lastCases with
      | last => simp [FdotZ]
      | cast j' =>
        simp only [Z, FdotZ, Fin.lastCases_castSucc]
        rw [show K ^ 2 * dt ^ 2 / r ^ 2 = (K * dt / r) ^ 2 by ring]
        exact hSD' (K * dt / r) ⟨div_nonneg (mul_nonneg hK.le hdt0) hr.le,
          (div_le_iff₀ hr).mpr (by nlinarith [hK.le, hdt_le])⟩ (y j')
    let idx := Unit ⊕ (Fin (s + 1) ⊕ Fin (s + 1))
    let w : idx → ℝ := Sum.elim (fun _ ↦ w0) (Sum.elim (P i) (Q i))
    let pts : idx → V := Sum.elim (fun _ ↦ u0) (Sum.elim v1 v2)
    have hw0 : ∀ x ∈ (Finset.univ : Finset idx), 0 ≤ w x := fun x _ ↦ by
      rcases x with _ | j | j
      · simpa [w, w0, T, L, add_assoc] using hTe i
      · exact hP_nn i j
      · exact hQ_nn i j
    have hjensen := hJ.map_sum_le (p := pts) hw0 (by
      simp only [idx, w, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        Sum.elim_inl, Sum.elim_inr]; rw [← add_assoc]; exact hTe_sum i) (fun _ _ ↦ Set.mem_univ _)
    have hZ_comb : Z i = ∑ x : idx, w x • pts x := by
      simp only [idx, w, pts, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        Sum.elim_inl, Sum.elim_inr]; rw [← add_assoc]; exact hZ_decomp i
    rw [← hZ_comb] at hjensen
    have hsum_le : J (Z i) ≤
        w0 * J u0 + (∑ j : Fin (s + 1), P i j * J (Z j)) + ∑ j : Fin (s + 1), Q i j * J (Z j) := by
      refine hjensen.trans ?_
      simp only [idx, w, pts, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
        Sum.elim_inl, Sum.elim_inr, smul_eq_mul]; rw [add_assoc]
      exact add_le_add le_rfl (add_le_add
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv1_le j) (hP_nn i j))
        (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv2_le j) (hQ_nn i j)))
    have hrhs_eq : w0 * J u0 + (∑ j : Fin (s + 1), P i j * J (Z j)) +
        ∑ j : Fin (s + 1), Q i j * J (Z j) - J u0 =
        ((P + Q) *ᵥ (fun j ↦ J (Z j) - J u0)) i := by
      have hw_sum : w0 = 1 - ((∑ j : Fin (s + 1), P i j) + ∑ j : Fin (s + 1), Q i j) := by
        linarith [hTe_sum i]
      rw [Matrix.mulVec, dotProduct, hw_sum]
      simp only [Matrix.add_apply, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul]; ring
    linarith
  have hZ_le : ∀ i : Fin (s + 1), J (Z i) ≤ J u0 := fun i ↦
    sub_nonpos.mp (nonpos_of_le_mulVec_of_isUnit_one_sub hPQ_nn hPQ_row hUnit_PQ hf_ineq i)
  exact ⟨fun i ↦ by simpa [Z] using hZ_le (Fin.castSucc i), by simpa [Z] using hZ_le (Fin.last s)⟩

/-- If `M : MDRKMethod s` is explicit and `r, K > 0` satisfy
`(I + r S + (r^2 / K^2) Sdot)⁻¹ e ≥ 0`, `r (I + r S + (r^2 / K^2) Sdot)⁻¹ S ≥ 0`, and
`(r^2 / K^2) (I + r S + (r^2 / K^2) Sdot)⁻¹ Sdot ≥ 0`, then for any convex functional `J`, any
`F` satisfying `SatisfiesForwardEuler J F dtFE` (`0 ≤ dtFE`), any `Fdot` satisfying
`SatisfiesSecondDerivative J Fdot (K * dtFE)`, and any `0 ≤ dt ≤ r * dtFE`, every stage
`M.explicitStages F Fdot dt u0 i` and the output step `M.explicitStep F Fdot dt u0` satisfy
`J ≤ J u0`. -/
theorem thmSD {M : MDRKMethod s} (hExp : M.IsExplicit) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hTe : ∀ i : Fin (s + 1),
      0 ≤ ((1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot)⁻¹ *ᵥ (1 : Fin (s + 1) → ℝ)) i)
    (hP : ∀ i j : Fin (s + 1),
      0 ≤ (r • ((1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot)⁻¹ * M.augS)) i j)
    (hQ : ∀ i j : Fin (s + 1),
      0 ≤ ((r ^ 2 / K ^ 2) •
        ((1 + r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot)⁻¹ * M.augSdot)) i j)
    {J : V → ℝ} (hJ : ConvexOn ℝ Set.univ J) {F Fdot : V → V} {dtFE dt : ℝ}
    (hFE : SatisfiesForwardEuler J F dtFE) (hSD : SatisfiesSecondDerivative J Fdot (K * dtFE))
    (hdt0 : 0 ≤ dt) (hdt_le : dt ≤ r * dtFE) (u0 : V) :
    (∀ i : Fin s, J (M.explicitStages F Fdot dt u0 i) ≤ J u0) ∧
      J (M.explicitStep F Fdot dt u0) ≤ J u0 :=
  thmSD_of_isStageSolution hr hK (M.isUnit_one_add_augS_add_augSdot hExp r (r ^ 2 / K ^ 2))
    hTe hP hQ hJ hFE hSD hdt0 hdt_le (M.isStageSolution_explicitStages hExp F Fdot dt u0)

/-- Corollary packaging `isSDSSPMethod` with `thmSD_of_isStageSolution`. -/
theorem isSDSSPMethod.thmSD_of_isStageSolution {M : MDRKMethod s} {r K : ℝ}
    (hSSP : isSDSSPMethod M r K) {J : V → ℝ} (hJ : ConvexOn ℝ Set.univ J) {F Fdot : V → V}
    {dtFE dt : ℝ} (hFE : SatisfiesForwardEuler J F dtFE)
    (hSD : SatisfiesSecondDerivative J Fdot (K * dtFE)) (hdt0 : 0 ≤ dt)
    (hdt_le : dt ≤ r * dtFE) {u0 : V} {y : Fin s → V} {u1 : V}
    (hSol : M.IsStageSolution F Fdot dt u0 y u1) :
    (∀ i : Fin s, J (y i) ≤ J u0) ∧ J u1 ≤ J u0 := by
  obtain ⟨hr, hK, hUnit, hTe, hP, hQ⟩ := isSDSSPMethod_iff.mp hSSP
  exact Papers.arxiv_2412_15142.thmSD_of_isStageSolution hr hK
    (by simpa [add_assoc] using hUnit)
    (fun i ↦ by simpa [add_assoc] using hTe i)
    (fun i j ↦ by simpa [add_assoc] using hP i j)
    (fun i j ↦ by simpa [add_assoc] using hQ i j)
    hJ hFE hSD hdt0 hdt_le hSol

/-- Corollary packaging `isSDSSPMethod` with `thmSD`. -/
theorem isSDSSPMethod.thmSD {M : MDRKMethod s} (hExp : M.IsExplicit) {r K : ℝ}
    (hSSP : isSDSSPMethod M r K) {J : V → ℝ} (hJ : ConvexOn ℝ Set.univ J)
    {F Fdot : V → V} {dtFE dt : ℝ} (hFE : SatisfiesForwardEuler J F dtFE)
    (hSD : SatisfiesSecondDerivative J Fdot (K * dtFE)) (hdt0 : 0 ≤ dt)
    (hdt_le : dt ≤ r * dtFE) (u0 : V) :
    (∀ i : Fin s, J (M.explicitStages F Fdot dt u0 i) ≤ J u0) ∧
      J (M.explicitStep F Fdot dt u0) ≤ J u0 :=
  hSSP.thmSD_of_isStageSolution hJ hFE hSD hdt0 hdt_le
    (M.isStageSolution_explicitStages hExp F Fdot dt u0)

end Theorem1

section PeriodicTVDExample

private lemma periodicNext_eq_add_one {N : ℕ} [NeZero N] (j : Fin N) :
    NumericalAnalysis.periodicNext j = j + 1 := by
  ext
  rw [NumericalAnalysis.periodicNext_val, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private lemma periodicPrev_eq_sub_one {N : ℕ} [NeZero N] (j : Fin N) :
    NumericalAnalysis.periodicPrev j = j - 1 := by
  calc NumericalAnalysis.periodicPrev j
      = NumericalAnalysis.periodicPrev ((j - 1) + 1) := by rw [sub_add_cancel]
    _ = NumericalAnalysis.periodicPrev (NumericalAnalysis.periodicNext (j - 1)) := by
        rw [periodicNext_eq_add_one]
    _ = j - 1 := NumericalAnalysis.periodicPrev_periodicNext (j - 1)

/-- The canonical periodic total variation seminorm `NumericalAnalysis.periodicTotalVariation` is
convex on `Fin N → ℝ`. -/
theorem periodicTotalVariation_convex (N : ℕ) [NeZero N] :
    ConvexOn ℝ Set.univ (NumericalAnalysis.periodicTotalVariation : (Fin N → ℝ) → ℝ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  simp only [NumericalAnalysis.periodicTotalVariation_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hlin : (a • u + b • v) (NumericalAnalysis.periodicNext j) - (a • u + b • v) j =
      a * (u (NumericalAnalysis.periodicNext j) - u j) +
        b * (v (NumericalAnalysis.periodicNext j) - v j) := by
    simp [smul_eq_mul]; ring
  rw [hlin]
  calc |a * (u (NumericalAnalysis.periodicNext j) - u j) +
        b * (v (NumericalAnalysis.periodicNext j) - v j)|
      ≤ |a * (u (NumericalAnalysis.periodicNext j) - u j)| +
          |b * (v (NumericalAnalysis.periodicNext j) - v j)| := abs_add_le _ _
    _ = a * |u (NumericalAnalysis.periodicNext j) - u j| +
          b * |v (NumericalAnalysis.periodicNext j) - v j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Periodic first-order upwind spatial discretization for `U_t = U_x`. -/
noncomputable def upwindFirstDeriv (N : ℕ) [NeZero N] (dx : ℝ) (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  (u (j + 1) - u j) / dx

lemma upwindFirstDeriv_def (N : ℕ) [NeZero N] (dx : ℝ) (u : Fin N → ℝ) :
    upwindFirstDeriv N dx u = fun j ↦ (u (j + 1) - u j) / dx := by rfl

@[simp, grind =] lemma upwindFirstDeriv_apply (N : ℕ) [NeZero N] (dx : ℝ) (u : Fin N → ℝ)
    (j : Fin N) : upwindFirstDeriv N dx u j = (u (j + 1) - u j) / dx := by rfl

/-- Periodic second-order centered spatial discretization for `U_{xx}`. -/
noncomputable def centeredSecondDeriv (N : ℕ) [NeZero N] (dx : ℝ) (u : Fin N → ℝ)
    (j : Fin N) : ℝ :=
  (u (j + 1) - 2 * u j + u (j - 1)) / dx ^ 2

lemma centeredSecondDeriv_def (N : ℕ) [NeZero N] (dx : ℝ) (u : Fin N → ℝ) :
    centeredSecondDeriv N dx u = fun j ↦ (u (j + 1) - 2 * u j + u (j - 1)) / dx ^ 2 := by rfl

@[simp, grind =] lemma centeredSecondDeriv_apply (N : ℕ) [NeZero N] (dx : ℝ) (u : Fin N → ℝ)
    (j : Fin N) :
    centeredSecondDeriv N dx u j = (u (j + 1) - 2 * u j + u (j - 1)) / dx ^ 2 := by rfl

/-- For `dx > 0`, `upwindFirstDeriv N dx` satisfies
`SatisfiesForwardEuler NumericalAnalysis.periodicTotalVariation _ dx`. -/
theorem upwindFirstDeriv_satisfiesForwardEuler (N : ℕ) [NeZero N] {dx : ℝ} (hdx : 0 < dx) :
    SatisfiesForwardEuler (NumericalAnalysis.periodicTotalVariation : (Fin N → ℝ) → ℝ)
      (upwindFirstDeriv N dx) dx := by
  rw [satisfiesForwardEuler_iff]
  intro dt hdt u
  let lam := dt / dx
  have hlam0 : 0 ≤ lam := div_nonneg hdt.1 hdx.le
  have hlam1 : lam ≤ 1 := (div_le_one hdx).mpr hdt.2
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hstep : ∀ j : Fin N,
      (u + dt • upwindFirstDeriv N dx u) (NumericalAnalysis.periodicNext j) -
        (u + dt • upwindFirstDeriv N dx u) j =
        (1 - lam) * (u (NumericalAnalysis.periodicNext j) - u j) +
          lam * (u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicNext j)) -
            u (NumericalAnalysis.periodicNext j)) := fun j ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, upwindFirstDeriv_apply, lam,
      periodicNext_eq_add_one]
    field_simp; ring
  rw [NumericalAnalysis.periodicTotalVariation_apply,
    NumericalAnalysis.periodicTotalVariation_apply]
  calc ∑ j : Fin N,
        |(u + dt • upwindFirstDeriv N dx u) (NumericalAnalysis.periodicNext j) -
          (u + dt • upwindFirstDeriv N dx u) j|
      ≤ ∑ j : Fin N, ((1 - lam) * |u (NumericalAnalysis.periodicNext j) - u j| +
          lam * |u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicNext j)) -
            u (NumericalAnalysis.periodicNext j)|) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [hstep j]
          calc |(1 - lam) * (u (NumericalAnalysis.periodicNext j) - u j) +
                lam * (u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicNext j)) -
                  u (NumericalAnalysis.periodicNext j))|
              ≤ |(1 - lam) * (u (NumericalAnalysis.periodicNext j) - u j)| +
                  |lam * (u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicNext j)) -
                    u (NumericalAnalysis.periodicNext j))| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hlam0]
    _ = (1 - lam) * (∑ j : Fin N, |u (NumericalAnalysis.periodicNext j) - u j|) +
          lam * (∑ j : Fin N,
            |u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicNext j)) -
              u (NumericalAnalysis.periodicNext j)|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = ∑ j : Fin N, |u (NumericalAnalysis.periodicNext j) - u j| := by
        rw [NumericalAnalysis.sum_periodicNext
          (fun j ↦ |u (NumericalAnalysis.periodicNext j) - u j|)]
        ring

/-- For `dx > 0`, `centeredSecondDeriv N dx` satisfies
`SatisfiesSecondDerivative NumericalAnalysis.periodicTotalVariation _ ((1 / Real.sqrt 2) * dx)`
(`K = 1 / √2`). -/
theorem centeredSecondDeriv_satisfiesSecondDerivative (N : ℕ) [NeZero N] {dx : ℝ} (hdx : 0 < dx) :
    SatisfiesSecondDerivative (NumericalAnalysis.periodicTotalVariation : (Fin N → ℝ) → ℝ)
      (centeredSecondDeriv N dx) ((1 / Real.sqrt 2) * dx) := by
  rw [satisfiesSecondDerivative_iff]
  intro dt hdt u
  let c := dt ^ 2 / dx ^ 2
  have hc0 : 0 ≤ c := by positivity
  have hc_le : c ≤ 1 / 2 := by
    have hdt_sq := pow_le_pow_left₀ hdt.1 hdt.2 2
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hdt_sq
    exact (div_le_iff₀ (pow_pos hdx 2)).mpr hdt_sq
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hstep : ∀ j : Fin N,
      (u + dt ^ 2 • centeredSecondDeriv N dx u) (NumericalAnalysis.periodicNext j) -
        (u + dt ^ 2 • centeredSecondDeriv N dx u) j =
        (1 - 2 * c) * (u (NumericalAnalysis.periodicNext j) - u j) +
          c * (u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicNext j)) -
            u (NumericalAnalysis.periodicNext j)) +
          c * (u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicPrev j)) -
            u (NumericalAnalysis.periodicPrev j)) := fun j ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, centeredSecondDeriv_apply, c,
      periodicNext_eq_add_one, periodicPrev_eq_sub_one, add_sub_cancel_right, sub_add_cancel]
    field_simp; ring
  rw [NumericalAnalysis.periodicTotalVariation_apply,
    NumericalAnalysis.periodicTotalVariation_apply]
  calc ∑ j : Fin N,
        |(u + dt ^ 2 • centeredSecondDeriv N dx u) (NumericalAnalysis.periodicNext j) -
          (u + dt ^ 2 • centeredSecondDeriv N dx u) j|
      ≤ ∑ j : Fin N, ((1 - 2 * c) * |u (NumericalAnalysis.periodicNext j) - u j| +
          c * |u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicNext j)) -
            u (NumericalAnalysis.periodicNext j)| +
          c * |u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicPrev j)) -
            u (NumericalAnalysis.periodicPrev j)|) :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [hstep j]
          calc |(1 - 2 * c) * (u (NumericalAnalysis.periodicNext j) - u j) +
                c * (u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicNext j)) -
                  u (NumericalAnalysis.periodicNext j)) +
                c * (u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicPrev j)) -
                  u (NumericalAnalysis.periodicPrev j))|
              ≤ |(1 - 2 * c) * (u (NumericalAnalysis.periodicNext j) - u j)| +
                  |c * (u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicNext j)) -
                    u (NumericalAnalysis.periodicNext j))| +
                  |c * (u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicPrev j)) -
                    u (NumericalAnalysis.periodicPrev j))| :=
                add_le_add (abs_add_le _ _) le_rfl |>.trans' (abs_add_le _ _)
            _ = _ := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hc0]
    _ = (1 - 2 * c) * (∑ j : Fin N, |u (NumericalAnalysis.periodicNext j) - u j|) +
          c * (∑ j : Fin N,
            |u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicNext j)) -
              u (NumericalAnalysis.periodicNext j)|) +
          c * (∑ j : Fin N,
            |u (NumericalAnalysis.periodicNext (NumericalAnalysis.periodicPrev j)) -
              u (NumericalAnalysis.periodicPrev j)|) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = ∑ j : Fin N, |u (NumericalAnalysis.periodicNext j) - u j| := by
        rw [NumericalAnalysis.sum_periodicNext
            (fun j ↦ |u (NumericalAnalysis.periodicNext j) - u j|),
          NumericalAnalysis.sum_periodicPrev
            (fun j ↦ |u (NumericalAnalysis.periodicNext j) - u j|)]
        ring

end PeriodicTVDExample

end SecondDerivativeTheorem

/-! ### Part 2: Optimal SD-SSP Methods (`1s2p`, `2s3p`, `2s4p`) -/

section OptimalSDMethods

private lemma matrix_inv_eq_of_mul_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (h : A * B = 1) : IsUnit A ∧ A⁻¹ = B := by
  have hunit : IsUnit A := isUnit_iff_exists_inv.mpr ⟨B, h⟩
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact ⟨hunit, by calc A⁻¹ = A⁻¹ * (A * B) := by rw [h, mul_one]
    _ = B := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul]⟩

lemma isSDSSPMethod_two_iff (M : MDRKMethod 2) (hExp : M.IsExplicit) (r K : ℝ) :
    isSDSSPMethod M r K ↔
      0 < r ∧ 0 < K ∧
      0 ≤ 1 - (r * M.A 1 0 + (r ^ 2 / K ^ 2) * M.Adot 1 0) ∧
      0 ≤ 1 + (-(r * M.b 0 + (r ^ 2 / K ^ 2) * M.bdot 0) +
        (r * M.b 1 + (r ^ 2 / K ^ 2) * M.bdot 1) *
          (r * M.A 1 0 + (r ^ 2 / K ^ 2) * M.Adot 1 0)) -
        (r * M.b 1 + (r ^ 2 / K ^ 2) * M.bdot 1) ∧
      0 ≤ r * M.A 1 0 ∧
      0 ≤ r * (M.b 0 - (r * M.b 1 + (r ^ 2 / K ^ 2) * M.bdot 1) * M.A 1 0) ∧
      0 ≤ r * M.b 1 ∧
      0 ≤ (r ^ 2 / K ^ 2) * M.Adot 1 0 ∧
      0 ≤ (r ^ 2 / K ^ 2) *
        (M.bdot 0 - (r * M.b 1 + (r ^ 2 / K ^ 2) * M.bdot 1) * M.Adot 1 0) ∧
      0 ≤ (r ^ 2 / K ^ 2) * M.bdot 1 := by
  let L10 := r * M.A 1 0 + (r ^ 2 / K ^ 2) * M.Adot 1 0
  let L20 := r * M.b 0 + (r ^ 2 / K ^ 2) * M.bdot 0
  let L21 := r * M.b 1 + (r ^ 2 / K ^ 2) * M.bdot 1
  let T20 := -L20 + L21 * L10
  let L := r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot
  let T : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; -L10, 1, 0; T20, -L21, 1]
  have hS : ∀ i j : Fin 3, i ≤ j → M.augS i j = 0 := fun i j hij ↦ (M.augS_eq_zero_of_le hExp hij).1
  have hSd : ∀ i j : Fin 3, i ≤ j → M.augSdot i j = 0 :=
    fun i j hij ↦ (M.augS_eq_zero_of_le hExp hij).2
  have hs10 : M.augS 1 0 = M.A 1 0 := M.augS_castSucc_castSucc 1 0
  have hs20 : M.augS 2 0 = M.b 0 := M.augS_last_castSucc 0
  have hs21 : M.augS 2 1 = M.b 1 := M.augS_last_castSucc 1
  have hd10 : M.augSdot 1 0 = M.Adot 1 0 := M.augSdot_castSucc_castSucc 1 0
  have hd20 : M.augSdot 2 0 = M.bdot 0 := M.augSdot_last_castSucc 0
  have hd21 : M.augSdot 2 1 = M.bdot 1 := M.augSdot_last_castSucc 1
  have hmul : (1 + L) * T = 1 := by
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, T, Matrix.mul_apply, Fin.sum_univ_three, L10, L20, L21, T20, hS, hSd,
        hs10, hs20, hs21, hd10, hd20, hd21]); ring
  obtain ⟨hunit, hinv⟩ := matrix_inv_eq_of_mul_eq (1 + L) T hmul
  rw [isSDSSPMethod_def, show (1 + (r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot))⁻¹ = T from hinv]
  constructor
  · rintro ⟨hr, hK, _, hTe, hP, hQ⟩
    have hTe1 : 0 ≤ -L10 + 1 := by
      simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hTe 1
    have hTe2 : 0 ≤ T20 + -L21 + 1 := by
      simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hTe 2
    have hP10 : 0 ≤ r * M.A 1 0 := by
      simpa [T, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hS, hs10, hs20] using hP 1 0
    have hP20 : 0 ≤ r * (-L21 * M.A 1 0 + M.b 0) := by
      simpa [T, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hS, hs10, hs20] using hP 2 0
    have hP21 : 0 ≤ r * M.b 1 := by
      simpa [T, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hS, hs21] using hP 2 1
    have hQ10 : 0 ≤ r ^ 2 / K ^ 2 * M.Adot 1 0 := by
      simpa [T, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hSd, hd10, hd20] using hQ 1 0
    have hQ20 : 0 ≤ r ^ 2 / K ^ 2 * (-L21 * M.Adot 1 0 + M.bdot 0) := by
      simpa [T, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hSd, hd10, hd20] using hQ 2 0
    have hQ21 : 0 ≤ r ^ 2 / K ^ 2 * M.bdot 1 := by
      simpa [T, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hSd, hd21] using hQ 2 1
    dsimp [L10, L20, L21, T20] at hTe1 hTe2 hP20 hQ20
    exact ⟨hr, hK, by linarith, by linarith, hP10, by linarith, hP21, hQ10, by linarith, hQ21⟩
  · rintro ⟨hr, hK, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨hr, hK, hunit, fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;>
        simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three, L10, L20, L21, T20] <;> linarith
    · rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp [T, hS, hs10, hs20, hs21, L21] <;> linarith
    · rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp [T, hSd, hd10, hd20, hd21, L21] <;> linarith

lemma isSDSSPMethod_three_of (M : MDRKMethod 3) (hExp : M.IsExplicit) {r K : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hA21 : M.A 2 1 = 0) (hb1 : M.b 1 = 0) (hb2 : M.b 2 = 0) :
    let c := r ^ 2 / K ^ 2; let L10 := r * M.A 1 0 + c * M.Adot 1 0
    let L20 := r * M.A 2 0 + c * M.Adot 2 0; let L21 := c * M.Adot 2 1
    let L30 := r * M.b 0 + c * M.bdot 0; let L31 := c * M.bdot 1; let L32 := c * M.bdot 2
    let T20 := -L20 + L21 * L10; let T31 := -L31 + L32 * L21
    let T30 := -L30 + L31 * L10 + L32 * (L20 - L21 * L10)
    0 ≤ 1 - L10 → 0 ≤ 1 + T20 - L21 → 0 ≤ 1 + T30 + T31 - L32 →
      0 ≤ r * M.A 1 0 → 0 ≤ r * (-L21 * M.A 1 0 + M.A 2 0) →
      0 ≤ r * (T31 * M.A 1 0 - L32 * M.A 2 0 + M.b 0) →
      0 ≤ c * M.Adot 1 0 → 0 ≤ c * (-L21 * M.Adot 1 0 + M.Adot 2 0) →
      0 ≤ c * M.Adot 2 1 → 0 ≤ c * (T31 * M.Adot 1 0 - L32 * M.Adot 2 0 + M.bdot 0) →
      0 ≤ c * (-L32 * M.Adot 2 1 + M.bdot 1) → 0 ≤ c * M.bdot 2 →
      isSDSSPMethod M r K := by
  intro c L10 L20 L21 L30 L31 L32 T20 T31 T30 hTe1 hTe2 hTe3 hP1 hP2 hP3
    hQ10 hQ20 hQ21 hQ30 hQ31 hQ32
  let L := r • M.augS + c • M.augSdot
  let T : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0; -L10, 1, 0, 0; T20, -L21, 1, 0; T30, T31, -L32, 1]
  have hS : ∀ i j : Fin 4, i ≤ j → M.augS i j = 0 := fun i j hij ↦ (M.augS_eq_zero_of_le hExp hij).1
  have hSd : ∀ i j : Fin 4, i ≤ j → M.augSdot i j = 0 :=
    fun i j hij ↦ (M.augS_eq_zero_of_le hExp hij).2
  have hs10 : M.augS 1 0 = M.A 1 0 := M.augS_castSucc_castSucc 1 0
  have hs20 : M.augS 2 0 = M.A 2 0 := M.augS_castSucc_castSucc 2 0
  have hs21 : M.augS 2 1 = 0 := by simpa [hA21] using M.augS_castSucc_castSucc 2 1
  have hs30 : M.augS 3 0 = M.b 0 := M.augS_last_castSucc 0
  have hs31 : M.augS 3 1 = 0 := by simpa [hb1] using M.augS_last_castSucc 1
  have hs32 : M.augS 3 2 = 0 := by simpa [hb2] using M.augS_last_castSucc 2
  have hd10 : M.augSdot 1 0 = M.Adot 1 0 := M.augSdot_castSucc_castSucc 1 0
  have hd20 : M.augSdot 2 0 = M.Adot 2 0 := M.augSdot_castSucc_castSucc 2 0
  have hd21 : M.augSdot 2 1 = M.Adot 2 1 := M.augSdot_castSucc_castSucc 2 1
  have hd30 : M.augSdot 3 0 = M.bdot 0 := M.augSdot_last_castSucc 0
  have hd31 : M.augSdot 3 1 = M.bdot 1 := M.augSdot_last_castSucc 1
  have hd32 : M.augSdot 3 2 = M.bdot 2 := M.augSdot_last_castSucc 2
  have hmul : (1 + L) * T = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, T, Matrix.mul_apply, Fin.sum_univ_four, L10, L20, L21, L30, L31, L32, T20, T31, T30,
        hS, hSd, hs10, hs20, hs21, hs30, hs31, hs32, hd10, hd20, hd21, hd30, hd31, hd32] <;> ring
  obtain ⟨hunit, hinv⟩ := matrix_inv_eq_of_mul_eq (1 + L) T hmul
  rw [isSDSSPMethod_def, show (1 + (r • M.augS + (r ^ 2 / K ^ 2) • M.augSdot))⁻¹ = T from hinv]
  refine ⟨hr, hK, hunit, fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> linarith
  · rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [T, hS, hs10, hs20, hs21, hs30, hs31, hs32] <;> linarith
  · rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four, smul_eq_mul]
    fin_cases i <;> fin_cases j <;>
      simp [T, hSd, hd10, hd20, hd21, hd30, hd31, hd32] <;> linarith

section Method1s2p

/-- Optimal 1-stage 2nd-order explicit Taylor-series method. -/
noncomputable def method1s2p : MDRKMethod 1 where
  A := 0
  Adot := 0
  b := ![1]
  bdot := ![1 / 2]

lemma method1s2p_def : method1s2p = ⟨0, 0, ![1], ![1 / 2]⟩ := by rfl

/-- Bridge identifying `method1s2p.toTwoDerivativeButcherTableau` with the canonical
`NumericalAnalysis.tdrkTaylorTwoTableau` from `TwoDerivativeRungeKutta.Basic`. -/
theorem method1s2p_toTwoDerivativeButcherTableau_eq :
    method1s2p.toTwoDerivativeButcherTableau = NumericalAnalysis.tdrkTaylorTwoTableau := by
  ext i j <;> fin_cases i <;> (try fin_cases j) <;> simp [method1s2p, MDRKMethod.c_apply]

/-- `method1s2p` is explicit. -/
theorem method1s2p_isExplicit : method1s2p.IsExplicit :=
  MDRKMethod.isExplicit_iff.mpr fun _ _ _ ↦ ⟨rfl, rfl⟩

/-- `method1s2p` has classical and B-series order 2. -/
theorem method1s2p_isOrderTwo : method1s2p.IsOrderTwo ∧ method1s2p.HasBSeriesOrder 2 := by
  have ho : method1s2p.IsOrderTwo := by
    simp [MDRKMethod.isOrderTwo_iff, MDRKMethod.isOrderOne_iff, method1s2p, dotProduct]
  exact ⟨ho, (MDRKMethod.hasBSeriesOrder_two_iff method1s2p).mpr ho⟩

/-- Optimal SD-SSP characterization for `method1s2p`: for every `K > 0` and `r > 0`,
`isSDSSPMethod method1s2p r K` holds iff `r ≤ K * √(2 + K ^ 2) - K ^ 2`, which for
`K = 1 / √2` lies in `(0.6180, 0.6181)`. -/
theorem method1s2p_ssp_optimal {K : ℝ} (hK : 0 < K) :
    let r_opt := K * Real.sqrt (2 + K ^ 2) - K ^ 2
    0 < r_opt ∧ (∀ r : ℝ, 0 < r → (isSDSSPMethod method1s2p r K ↔ r ≤ r_opt)) ∧
      (K = 1 / Real.sqrt 2 → (0.6180 : ℝ) < r_opt ∧ r_opt < 0.6181) := by
  intro r_opt
  have hsqrt_gt : K < Real.sqrt (2 + K ^ 2) :=
    (Real.sqrt_sq hK.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg K) (by linarith))
  have hr_pos : 0 < r_opt := by dsimp [r_opt]; nlinarith
  refine ⟨hr_pos, fun r hr ↦ ?_, fun hKeq ↦ ?_⟩
  · let L := r • method1s2p.augS + (r ^ 2 / K ^ 2) • method1s2p.augSdot
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -(r + r ^ 2 / (2 * K ^ 2)), 1]
    have hS : ∀ i j : Fin 2, i ≤ j → method1s2p.augS i j = 0 :=
      fun i j hij ↦ (method1s2p.augS_eq_zero_of_le method1s2p_isExplicit hij).1
    have hSd : ∀ i j : Fin 2, i ≤ j → method1s2p.augSdot i j = 0 :=
      fun i j hij ↦ (method1s2p.augS_eq_zero_of_le method1s2p_isExplicit hij).2
    have hs10 : method1s2p.augS 1 0 = 1 := method1s2p.augS_last_castSucc 0
    have hd10 : method1s2p.augSdot 1 0 = 1 / 2 := method1s2p.augSdot_last_castSucc 0
    have hmul : (1 + L) * T = 1 := by
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, T, Matrix.mul_apply, Fin.sum_univ_two, hS, hSd, hs10, hd10]); ring
    obtain ⟨hunit, hinv⟩ := matrix_inv_eq_of_mul_eq (1 + L) T hmul
    have hiff : isSDSSPMethod method1s2p r K ↔ 0 ≤ 1 - (r + r ^ 2 / (2 * K ^ 2)) := by
      rw [isSDSSPMethod_def, show (1 + (r • method1s2p.augS +
        (r ^ 2 / K ^ 2) • method1s2p.augSdot))⁻¹ = T from hinv]
      constructor
      · rintro ⟨_, _, _, hTe, _, _⟩
        have h1 := hTe 1; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
        dsimp [T] at h1; linarith
      · intro hge; refine ⟨hr, hK, hunit, fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
        · fin_cases i
          · simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          · simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
              (by linarith : 0 ≤ -(r + r ^ 2 / (2 * K ^ 2)) + 1)
        · rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
          fin_cases i <;> fin_cases j <;> simp [T, hS, hs10, hr.le]
        · rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
          fin_cases i <;> fin_cases j
          · simp [T, hSd]
          · simp [T, hSd]
          · dsimp only
            change 0 ≤ r ^ 2 / K ^ 2 *
              (T 1 0 * method1s2p.augSdot 0 0 + T 1 1 * method1s2p.augSdot 1 0)
            rw [hSd 0 0 le_rfl, hd10, mul_zero, zero_add, show T 1 1 = 1 from rfl]
            positivity
          · simp [T, hSd]
    rw [hiff]
    have hquad : 0 ≤ 1 - (r + r ^ 2 / (2 * K ^ 2)) ↔ r ^ 2 + 2 * K ^ 2 * r ≤ 2 * K ^ 2 := by
      have hK2 : 0 < 2 * K ^ 2 := by positivity
      rw [sub_nonneg, show r + r ^ 2 / (2 * K ^ 2) =
        (r ^ 2 + 2 * K ^ 2 * r) / (2 * K ^ 2) by field_simp; ring, div_le_one hK2]
    rw [hquad]
    have hsq_eq : (r + K ^ 2) ^ 2 = r ^ 2 + 2 * K ^ 2 * r + K ^ 4 := by ring
    have hopt_sq : (r_opt + K ^ 2) ^ 2 = 2 * K ^ 2 + K ^ 4 := by
      dsimp [r_opt]; rw [show K * Real.sqrt (2 + K ^ 2) - K ^ 2 + K ^ 2 =
        K * Real.sqrt (2 + K ^ 2) by ring, mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact ⟨fun h ↦ by nlinarith [sq_nonneg K, show 0 ≤ r + K ^ 2 by positivity],
      fun h ↦ by
        linarith [pow_le_pow_left₀ (by positivity) (by linarith : r + K ^ 2 ≤ r_opt + K ^ 2) 2]⟩
  · subst hKeq
    have hval : r_opt = (Real.sqrt 5 - 1) / 2 := by
      dsimp [r_opt]
      have h1 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      rw [h1, show (2 + 1 / 2 : ℝ) = 5 / 2 by norm_num,
        show (1 / Real.sqrt 2) * Real.sqrt (5 / 2) = Real.sqrt 5 / 2 by
          rw [div_mul_eq_mul_div, one_mul, ← Real.sqrt_div (by norm_num) 2,
            show (5 / 2 : ℝ) / 2 = 5 / 4 by norm_num, Real.sqrt_div (by norm_num) 4,
            show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]; ring
    rw [hval]
    have hs5_lo : (2.2360 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hs5_hi : Real.sqrt 5 < (2.2362 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    constructor <;> linarith

/-- Erratum witness for `\eqref{TSmethod}` (`SSP_MDRKreview.tex:526`): at `K = 1 / √2` and
`α = 1 / 4`, the printed `\max` bound yields `r = 3 / 4`, which fails `isSDSSPMethod`, whereas
the sharp `\min` bound yields `r = 1 / 2`, which satisfies `isSDSSPMethod`. -/
theorem method1s2p_max_bound_fails :
    let K := 1 / Real.sqrt 2
    let α : ℝ := 1 / 4
    max (1 - α) (Real.sqrt (2 * α) * K) = 3 / 4 ∧
      ¬ isSDSSPMethod method1s2p (3 / 4) K ∧
      min (1 - α) (Real.sqrt (2 * α) * K) = 1 / 2 ∧
      isSDSSPMethod method1s2p (1 / 2) K := by
  intro K α
  have hK : 0 < K := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  have hrt : Real.sqrt (2 * α) * K = 1 / 2 := by
    dsimp [α, K]
    rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_div (by norm_num) 2, Real.sqrt_one,
      div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  obtain ⟨_, hiff, hbd⟩ := method1s2p_ssp_optimal hK
  have hlt : K * Real.sqrt (2 + K ^ 2) - K ^ 2 < 0.6181 := (hbd rfl).2
  refine ⟨by rw [hrt]; norm_num [α], fun h ↦ by linarith [(hiff (3 / 4) (by norm_num)).mp h],
    by rw [hrt]; norm_num [α], (hiff (1 / 2) (by norm_num)).mpr ?_⟩
  have hgt : (0.6180 : ℝ) < K * Real.sqrt (2 + K ^ 2) - K ^ 2 := (hbd rfl).1
  linarith

end Method1s2p

section Method2s3p

/-- Parameter `a₀(K) = √(K^2 + 2) - K` for the 2-stage 3rd-order explicit SD-MDRK family. -/
noncomputable def a0_2s3p (K : ℝ) : ℝ := Real.sqrt (K ^ 2 + 2) - K

/-- Stage coefficient `a = K a₀ / r` for the 2-stage 3rd-order explicit SD-MDRK family. -/
noncomputable def a_2s3p (K r : ℝ) : ℝ := K * a0_2s3p K / r

/-- Variant weight `b₂` placing `- r^2 / (3 K^2)` outside the denominator `K a₀ + 2 K^2`. -/
noncomputable def b2Printed_2s3p (K r : ℝ) : ℝ :=
  (2 * K ^ 2 * (1 - 1 / r) + r) / (K * a0_2s3p K + 2 * K ^ 2) - r ^ 2 / (3 * K ^ 2)

/-- Repaired weight `b₂` placing `- r^2 / (3 K a₀)` inside the numerator so
`(I + L)⁻¹ e = (1, 0, 0)^T`. -/
noncomputable def b2Repaired_2s3p (K r : ℝ) : ℝ :=
  (2 * K ^ 2 * (1 - 1 / r) + r - r ^ 2 / (3 * K * a0_2s3p K)) / (K * a0_2s3p K + 2 * K ^ 2)

/-- 2-stage 3rd-order explicit SD-MDRK family parameterized by `(a, b₂)`. -/
noncomputable def method2s3pWith (a b2 : ℝ) : MDRKMethod 2 where
  A := !![0, 0; a, 0]
  Adot := !![0, 0; a ^ 2 / 2, 0]
  b := ![1 - b2, b2]
  bdot := ![1 / 2 - a * b2 / 2 - 1 / (6 * a), 1 / (6 * a) - a * b2 / 2]

/-- Variant 2-stage 3rd-order method instantiated with `b2Printed_2s3p`. -/
noncomputable def method2s3pPrinted (K r : ℝ) : MDRKMethod 2 :=
  method2s3pWith (a_2s3p K r) (b2Printed_2s3p K r)

/-- Repaired 2-stage 3rd-order method instantiated with `b2Repaired_2s3p`. -/
noncomputable def method2s3pRepaired (K r : ℝ) : MDRKMethod 2 :=
  method2s3pWith (a_2s3p K r) (b2Repaired_2s3p K r)

/-- Cubic polynomial in `r` with coefficients parameterized by `K` and `a₀(K)` printed in
`\eqref{2s3p}`. -/
noncomputable def printed2s3pPoly (K r : ℝ) : ℝ :=
  let a0 := a0_2s3p K
  2 * K * (a0 - 2 * K) + 4 * K ^ 3 * a0 - a0 * r +
    (1 - a0) / (2 * K ^ 2) * r ^ 2 - (a0 / (2 * K) + K) / (6 * K ^ 3) * r ^ 3

/-- Exact cubic polynomial governing `Q_{20} = (r^2 / K^2) * (bdot_0 - L_{21} * Adot_{10})` for
`method2s3pRepaired`. -/
noncomputable def repaired2s3pPoly (K r : ℝ) : ℝ :=
  let a0 := a0_2s3p K
  2 * K * (2 * K ^ 2 * a0 - 2 * K + a0) * (1 - r) +
    (1 - 2 * K * a0 + 4 * K ^ 2 * (1 - K * a0)) / (2 * K ^ 2) * r ^ 2 -
    (2 * K ^ 2 * a0 - K + a0) / (6 * K ^ 3) * r ^ 3

/-- Every `method2s3pWith a b2` with `a ≠ 0` has classical and B-series order 3. -/
theorem method2s3pWith_isOrderThree {a b2 : ℝ} (ha : a ≠ 0) :
    (method2s3pWith a b2).IsOrderThree ∧ (method2s3pWith a b2).HasBSeriesOrder 3 := by
  let M := method2s3pWith a b2
  have hc : M.c = ![0, a] := by
    ext i; fin_cases i <;> simp [M, method2s3pWith, MDRKMethod.c_apply, Fin.sum_univ_two]
  have hcd : M.cdot = ![0, a ^ 2 / 2] := by
    ext i; fin_cases i <;> simp [M, method2s3pWith, MDRKMethod.cdot_apply, Fin.sum_univ_two]
  have hAc : M.A *ᵥ M.c = 0 := by
    ext i; rw [hc]; fin_cases i <;>
      simp [M, method2s3pWith, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have ho : M.IsOrderThree := by
    rw [MDRKMethod.isOrderThree_iff, MDRKMethod.isOrderTwo_iff, MDRKMethod.isOrderOne_iff,
      hAc, hc, hcd]
    simp only [M, method2s3pWith, dotProduct, Fin.sum_univ_two, Pi.one_apply, Pi.pow_apply,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_one,
      zero_pow (by norm_num : 2 ≠ 0)]
    refine ⟨⟨by ring, by ring⟩, by field_simp; ring, by field_simp; ring⟩
  exact ⟨ho, (MDRKMethod.hasBSeriesOrder_three_iff M).mpr ho⟩

/-- For all `K > 0` and `r > 0`, `method2s3pRepaired K r` has order 3. -/
theorem method2s3pRepaired_isOrderThree {K r : ℝ} (hK : 0 < K) (hr : 0 < r) :
    (method2s3pRepaired K r).IsOrderThree ∧ (method2s3pRepaired K r).HasBSeriesOrder 3 := by
  have ha0 : 0 < a0_2s3p K := by
    have hlt : K < Real.sqrt (K ^ 2 + 2) :=
      (Real.sqrt_sq hK.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg K) (by linarith))
    dsimp [a0_2s3p]; linarith
  exact method2s3pWith_isOrderThree (div_pos (mul_pos hK ha0) hr).ne'

private lemma golden_u_ident :
    let u := (1 / Real.sqrt 2) * a0_2s3p (1 / Real.sqrt 2)
    u = (Real.sqrt 5 - 1) / 2 ∧ u ^ 2 + u = 1 ∧ 1 / u = u + 1 ∧ 1 / (u + 1) = u := by
  intro u
  have h1 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hs : (1 / Real.sqrt 2) * Real.sqrt (5 / 2) = Real.sqrt 5 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, ← Real.sqrt_div (by norm_num) 2,
      show (5 / 2 : ℝ) / 2 = 5 / 4 by norm_num, Real.sqrt_div (by norm_num) 4,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hu : u = (Real.sqrt 5 - 1) / 2 := by
    dsimp [u, a0_2s3p]
    rw [h1, show (1 / 2 + 2 : ℝ) = 5 / 2 by norm_num, mul_sub, hs,
      show 1 / Real.sqrt 2 * (1 / Real.sqrt 2) = (1 / Real.sqrt 2) ^ 2 by ring, h1]; ring
  have hsq : u ^ 2 + u = 1 := by
    rw [hu, show ((Real.sqrt 5 - 1) / 2) ^ 2 + (Real.sqrt 5 - 1) / 2 =
      (Real.sqrt 5 ^ 2 - 1) / 4 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  have hu_pos : 0 < u := by
    rw [hu]; have : 1 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num); linarith
  have hu1_pos : 0 < u + 1 := by linarith
  exact ⟨hu, hsq, (div_eq_iff hu_pos.ne').mpr (by linarith [hsq]),
    (div_eq_iff hu1_pos.ne').mpr (by linarith [hsq])⟩

/-- At `K = 1 / √2` and `r = 26 / 25` (`1.04`), `method2s3pPrinted K r` has `b₂ < 0` and fails
`isSDSSPMethod`, and `printed2s3pPoly (1 / √2) (26 / 25) < 0`. -/
theorem method2s3pPrinted_erratum :
    let K := 1 / Real.sqrt 2
    let r : ℝ := 26 / 25
    (method2s3pPrinted K r).b 1 < 0 ∧ ¬ isSDSSPMethod (method2s3pPrinted K r) r K ∧
      printed2s3pPoly K r < 0 := by
  intro K r
  have hr_eq : r = 26 / 25 := rfl
  obtain ⟨hu, _, _, hinv_u1⟩ := golden_u_ident
  let u := K * a0_2s3p K
  have hu_eq : u = (Real.sqrt 5 - 1) / 2 := hu
  have hs5_lo : (2.23 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs5_hi : Real.sqrt 5 < (2.24 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hu_hi : u < (0.62 : ℝ) := by rw [hu_eq]; linarith
  have hK2 : K ^ 2 = 1 / 2 := by dsimp [K]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hb2 : (method2s3pPrinted K r).b 1 = (701 / 650 : ℝ) * u - 1352 / 1875 := by
    change b2Printed_2s3p K r = _; dsimp [b2Printed_2s3p]
    rw [hK2, show K * a0_2s3p K + 2 * (1 / 2 : ℝ) = u + 1 by dsimp [u]; ring,
      div_eq_mul_inv, ← one_div, show 1 / (u + 1) = u from hinv_u1, hr_eq]; ring
  have hb2_neg : (method2s3pPrinted K r).b 1 < 0 := by rw [hb2]; linarith
  have hExp : (method2s3pPrinted K r).IsExplicit :=
    MDRKMethod.isExplicit_iff.mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij <;> exact ⟨rfl, rfl⟩
  refine ⟨hb2_neg, fun hssp ↦ ?_, ?_⟩
  · have hP21 := ((isSDSSPMethod_two_iff _ hExp r K).mp hssp).2.2.2.2.2.2.1
    nlinarith [show (0 : ℝ) < r by rw [hr_eq]; norm_num]
  · dsimp [printed2s3pPoly]
    have ha0 : a0_2s3p K = Real.sqrt 2 * u := by
      dsimp [u, K]; have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp
    have ha0_lo : (0.87 : ℝ) < a0_2s3p K := by
      rw [ha0, hu_eq]; have hs2 : (1.414 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hu_lo : (0.615 : ℝ) < u := by rw [hu_eq]; linarith
      nlinarith [show u = (Real.sqrt 5 - 1) / 2 from hu_eq]
    have ha0_hi : a0_2s3p K < (0.88 : ℝ) := by
      rw [ha0, hu_eq]
      have hs2 : Real.sqrt 2 < (1.415 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith
    have hK_lo : (0.707 : ℝ) < K := by
      dsimp [K]; rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have : Real.sqrt 2 < 1.41422 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hK_hi : K < (0.708 : ℝ) := by
      dsimp [K]; rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have : 1.414 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    rw [hK2, show K ^ 3 = K * (1 / 2) by rw [pow_succ', hK2],
      show 6 * (K * (1 / 2)) = 3 * K by ring, hr_eq]
    have hK_pos : 0 < K := by linarith
    have hbound : (0.49 : ℝ) < (a0_2s3p K / (2 * K) + K) / (3 * K) * (26 / 25) ^ 3 := by
      have hfrac : (0.49 : ℝ) * (3 * K) < (a0_2s3p K / (2 * K) + K) * (26 / 25) ^ 3 := by
        have h1 : 0.87 / (2 * 0.708) < a0_2s3p K / (2 * K) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        nlinarith
      rw [div_mul_eq_mul_div]; exact (lt_div_iff₀ (by positivity)).mpr hfrac
    nlinarith

/-- At `K = 1 / √2` and `r = 26 / 25` (`1.04`), `method2s3pRepaired K r` is explicit, third-order,
and satisfies `isSDSSPMethod`. -/
theorem method2s3pRepaired_ssp_exists :
    let K := 1 / Real.sqrt 2
    let r : ℝ := 26 / 25
    (method2s3pRepaired K r).IsExplicit ∧ (method2s3pRepaired K r).IsOrderThree ∧
      isSDSSPMethod (method2s3pRepaired K r) r K := by
  intro K r
  have hr_eq : r = 26 / 25 := rfl
  have hK_pos : 0 < K := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  have hr_pos : 0 < r := by rw [hr_eq]; norm_num
  have hExp : (method2s3pRepaired K r).IsExplicit :=
    MDRKMethod.isExplicit_iff.mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij <;> exact ⟨rfl, rfl⟩
  refine ⟨hExp, (method2s3pRepaired_isOrderThree hK_pos hr_pos).1, ?_⟩
  obtain ⟨hu, hsq, hinv_u, hinv_u1⟩ := golden_u_ident
  let u := K * a0_2s3p K
  have hu_eq : u = (Real.sqrt 5 - 1) / 2 := hu
  have hu2 : u ^ 2 = 1 - u := by
    change (K * a0_2s3p K) ^ 2 = 1 - K * a0_2s3p K; linarith [hsq]
  have hK2 : K ^ 2 = 1 / 2 := by dsimp [K]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have ha_eq : a_2s3p K r = (25 / 26 : ℝ) * u := by dsimp [a_2s3p, u]; rw [hr_eq]; ring
  have hb2_eq : b2Repaired_2s3p K r = -(676 / 1875 : ℝ) + (701 / 650 : ℝ) * u := by
    dsimp [b2Repaired_2s3p]
    rw [hK2, show K * a0_2s3p K = u from rfl,
      show 3 * K * a0_2s3p K = 3 * u by dsimp [u]; ring]
    have hnum : 2 * (1 / 2 : ℝ) * (1 - 1 / r) + r - r ^ 2 / (3 * u) =
        (701 / 650 : ℝ) - (676 / 1875 : ℝ) * (1 / u) := by rw [hr_eq]; ring
    rw [hnum, show 1 / u = u + 1 from hinv_u, show u + 2 * (1 / 2 : ℝ) = u + 1 by ring,
      div_eq_mul_inv, ← one_div, show 1 / (u + 1) = u from hinv_u1]
    nlinarith [hu2]
  have hinv_a : 1 / (6 * a_2s3p K r) = (13 / 75 : ℝ) * (u + 1) := by
    rw [ha_eq, show (1 : ℝ) / (6 * ((25 / 26 : ℝ) * u)) = (13 / 75 : ℝ) * (1 / u) by ring,
      show 1 / u = u + 1 from hinv_u]
  have hbhat2_eq : (method2s3pRepaired K r).bdot 1 =
      -(34999 / 101400 : ℝ) + (87727 / 101400 : ℝ) * u := by
    change 1 / (6 * a_2s3p K r) - a_2s3p K r * b2Repaired_2s3p K r / 2 = _
    rw [hinv_a, ha_eq, hb2_eq]; nlinarith [hu2]
  have hbhat1_eq : (method2s3pRepaired K r).bdot 0 =
      -(19451 / 101400 : ℝ) + (701 / 1352 : ℝ) * u := by
    change 1 / 2 - a_2s3p K r * b2Repaired_2s3p K r / 2 - 1 / (6 * a_2s3p K r) = _
    rw [hinv_a, ha_eq, hb2_eq]; nlinarith [hu2]
  have hs5_lo : (2.23606 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs5_hi : Real.sqrt 5 < (2.23607 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hu_lo : (0.61803 : ℝ) < u := by rw [hu_eq]; linarith
  have hu_hi : u < (0.618035 : ℝ) := by rw [hu_eq]; linarith
  rw [isSDSSPMethod_two_iff (method2s3pRepaired K r) hExp r K]
  dsimp [method2s3pRepaired, method2s3pWith]
  have hAd10 : (a_2s3p K r) ^ 2 / 2 = (625 / 1352 : ℝ) * (1 - u) := by
    rw [ha_eq, mul_pow, hu2]; ring
  rw [hAd10, show 1 / 2 - a_2s3p K r * b2Repaired_2s3p K r / 2 - 1 / (6 * a_2s3p K r) =
      -(19451 / 101400 : ℝ) + (701 / 1352 : ℝ) * u from hbhat1_eq,
    show 1 / (6 * a_2s3p K r) - a_2s3p K r * b2Repaired_2s3p K r / 2 =
      -(34999 / 101400 : ℝ) + (87727 / 101400 : ℝ) * u from hbhat2_eq, ha_eq, hb2_eq, hK2, hr_eq]
  exact ⟨hr_pos, hK_pos, by linarith, by nlinarith [hu2], by linarith, by nlinarith [hu2],
    by linarith, by linarith, by nlinarith [hu2], by linarith⟩

private lemma repaired2s3p_golden_values {r : ℝ} (hr : 0 < r) :
    let K := 1 / Real.sqrt 2; let u := K * a0_2s3p K
    let M := method2s3pRepaired K r; let L21 := r * M.b 1 + (r ^ 2 / K ^ 2) * M.bdot 1
    r * (M.b 0 - L21 * M.A 1 0) =
      (2 * r ^ 3 / 3 + 2 * r ^ 2 + 2 * r - 2) * u + (-r ^ 3 / 3 - 2 * r ^ 2 - r + 2) ∧
    r * M.b 1 = (r ^ 2 + r - 1) * u - r ^ 3 / 3 ∧
    repaired2s3pPoly K r =
      (-4 * r ^ 3 / 3 - 4 * r ^ 2 - 4 * r + 4) * u + (r ^ 3 / 3 + 3 * r ^ 2 + 2 * r - 2) ∧
    (r ^ 2 / K ^ 2) * M.bdot 1 =
      (2 * r ^ 3 / 3 + r ^ 2 + r - 1) * u + (r ^ 3 / 3 - r ^ 2 - r + 1) := by
  intro K u M L21
  obtain ⟨hu_eq, hsq, hinv_u, hinv_u1⟩ := golden_u_ident
  have hu_pos : 0 < u := by
    have : (1 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [show u = (Real.sqrt 5 - 1) / 2 from hu_eq]; linarith
  have hr_ne : r ≠ 0 := hr.ne'; have hu_ne : u ≠ 0 := hu_pos.ne'
  have hK2 : K ^ 2 = 1 / 2 := by dsimp [K]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hK4 : K ^ 4 = 1 / 4 := by rw [show K ^ 4 = (K ^ 2) ^ 2 by ring, hK2]; norm_num
  have ha_eq : a_2s3p K r = u / r := rfl
  have hb2_eq : b2Repaired_2s3p K r = (1 - 1 / r + r - r ^ 2 / 3 * (u + 1)) * u := by
    dsimp [b2Repaired_2s3p]
    rw [hK2, show K * a0_2s3p K = u from rfl, show 3 * K * a0_2s3p K = 3 * u by ring,
      show u + 2 * (1 / 2 : ℝ) = u + 1 by ring, div_eq_mul_inv,
      show (u + 1)⁻¹ = 1 / (u + 1) from (one_div _).symm, hinv_u1,
      show r ^ 2 / (3 * u) = r ^ 2 / 3 * (1 / u) by ring, hinv_u]
    dsimp only [u]; ring
  have hP21 : r * M.b 1 = (r ^ 2 + r - 1) * u - r ^ 3 / 3 := by
    change r * b2Repaired_2s3p K r = _; rw [hb2_eq]
    calc r * ((1 - 1 / r + r - r ^ 2 / 3 * (u + 1)) * u)
        = (r ^ 2 + r - 1) * u - r ^ 3 / 3 * (u ^ 2 + u) := by field_simp; ring
      _ = (r ^ 2 + r - 1) * u - r ^ 3 / 3 := by rw [hsq, mul_one]
  have hQ21 : (r ^ 2 / K ^ 2) * M.bdot 1 =
      (2 * r ^ 3 / 3 + r ^ 2 + r - 1) * u + (r ^ 3 / 3 - r ^ 2 - r + 1) := by
    change (r ^ 2 / K ^ 2) * (1 / (6 * a_2s3p K r) - a_2s3p K r * b2Repaired_2s3p K r / 2) = _
    rw [hK2, ha_eq]
    have hsub : r ^ 2 / (1 / 2 : ℝ) * (1 / (6 * (u / r)) - u / r * b2Repaired_2s3p K r / 2) =
        r ^ 3 / 3 * (1 / u) - (r * M.b 1) * u := by
      change _ = r ^ 3 / 3 * (1 / u) - (r * b2Repaired_2s3p K r) * u; field_simp; ring
    rw [hsub, hinv_u, hP21]
    calc r ^ 3 / 3 * (u + 1) - ((r ^ 2 + r - 1) * u - r ^ 3 / 3) * u
        = (2 * r ^ 3 / 3 + r ^ 2 + r - 1) * u + (r ^ 3 / 3 - r ^ 2 - r + 1) -
            (r ^ 2 + r - 1) * (u ^ 2 + u - 1) := by ring
      _ = _ := by rw [hsq, sub_self, mul_zero, sub_zero]
  have hP20 : r * (M.b 0 - L21 * M.A 1 0) =
      (2 * r ^ 3 / 3 + 2 * r ^ 2 + 2 * r - 2) * u + (-r ^ 3 / 3 - 2 * r ^ 2 - r + 2) := by
    have hb0 : M.b 0 = 1 - M.b 1 := rfl
    have hA10 : M.A 1 0 = u / r := rfl
    have halg : r * (M.b 0 - L21 * M.A 1 0) =
        r - r * M.b 1 - (r * M.b 1 + (r ^ 2 / K ^ 2) * M.bdot 1) * u := by
      rw [hb0, hA10]; dsimp only [L21]; field_simp
    rw [halg, hP21, hQ21]
    calc r - ((r ^ 2 + r - 1) * u - r ^ 3 / 3) -
          ((r ^ 2 + r - 1) * u - r ^ 3 / 3 +
            ((2 * r ^ 3 / 3 + r ^ 2 + r - 1) * u + (r ^ 3 / 3 - r ^ 2 - r + 1))) * u
        = (2 * r ^ 3 / 3 + 2 * r ^ 2 + 2 * r - 2) * u + (-r ^ 3 / 3 - 2 * r ^ 2 - r + 2) -
            (2 * r ^ 3 / 3 + 2 * r ^ 2 + 2 * r - 2) * (u ^ 2 + u - 1) := by ring
      _ = _ := by rw [hsq, sub_self, mul_zero, sub_zero]
  have hpoly : repaired2s3pPoly K r =
      (-4 * r ^ 3 / 3 - 4 * r ^ 2 - 4 * r + 4) * u + (r ^ 3 / 3 + 3 * r ^ 2 + 2 * r - 2) := by
    have hK_ne : K ≠ 0 := (div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))).ne'
    dsimp only [repaired2s3pPoly]
    have h1 : 2 * K * (2 * K ^ 2 * a0_2s3p K - 2 * K + a0_2s3p K) = 4 * u - 2 := by
      calc 2 * K * (2 * K ^ 2 * a0_2s3p K - 2 * K + a0_2s3p K)
          = 4 * K ^ 2 * u - 4 * K ^ 2 + 2 * u := by dsimp [u]; ring
        _ = 4 * u - 2 := by rw [hK2]; ring
    have h2 : (1 - 2 * K * a0_2s3p K + 4 * K ^ 2 * (1 - K * a0_2s3p K)) / (2 * K ^ 2) =
        3 - 4 * u := by rw [hK2, show K * a0_2s3p K = u from rfl]; ring
    have h3 : (2 * K ^ 2 * a0_2s3p K - K + a0_2s3p K) / (6 * K ^ 3) = (4 * u - 1) / 3 := by
      calc (2 * K ^ 2 * a0_2s3p K - K + a0_2s3p K) / (6 * K ^ 3)
          = (2 * K ^ 2 * u - K ^ 2 + u) / (6 * K ^ 4) := by dsimp [u]; field_simp
        _ = (4 * u - 1) / 3 := by rw [hK2, hK4]; ring
    rw [h1, h2, h3]; ring
  exact ⟨hP20, hP21, hpoly, hQ21⟩

/-- Exact `isSDSSPMethod` characterization for `method2s3pRepaired`: for all `K > 0` and `r > 0`,
`1 - L_{10} = 0`, `1 + T_{20} - L_{21} = 0`, `(r^2 / K^2) (bdot_0 - L_{21} Adot_{10}) =
repaired2s3pPoly K r`, and `isSDSSPMethod (method2s3pRepaired K r) r K` reduces to non-negativity
of `(P_{20}, P_{21}, repaired2s3pPoly K r, Q_{21})`. At `K = 1 / √2`, `r = 10401 / 10000` fails
`isSDSSPMethod` and `repaired2s3pPoly K` has an exact root `r_opt ∈ (1.04, 1.0401)` satisfying
`isSDSSPMethod`. -/
theorem method2s3pRepaired_cubic_optimal :
    (∀ {K r : ℝ}, 0 < K → 0 < r →
      let M := method2s3pRepaired K r
      let L21 := r * M.b 1 + (r ^ 2 / K ^ 2) * M.bdot 1
      (r ^ 2 / K ^ 2) * (M.bdot 0 - L21 * M.Adot 1 0) = repaired2s3pPoly K r ∧
      (isSDSSPMethod M r K ↔
        0 ≤ r * (M.b 0 - L21 * M.A 1 0) ∧ 0 ≤ r * M.b 1 ∧
          0 ≤ repaired2s3pPoly K r ∧ 0 ≤ (r ^ 2 / K ^ 2) * M.bdot 1)) ∧
    ¬ isSDSSPMethod (method2s3pRepaired (1 / Real.sqrt 2) (10401 / 10000))
      (10401 / 10000) (1 / Real.sqrt 2) ∧
    (∃ r_opt ∈ Set.Ioo (26 / 25 : ℝ) (10401 / 10000),
      repaired2s3pPoly (1 / Real.sqrt 2) r_opt = 0 ∧
        isSDSSPMethod (method2s3pRepaired (1 / Real.sqrt 2) r_opt) r_opt (1 / Real.sqrt 2)) := by
  have hchar : ∀ {K r : ℝ}, 0 < K → 0 < r →
      let M := method2s3pRepaired K r
      let L21 := r * M.b 1 + (r ^ 2 / K ^ 2) * M.bdot 1
      (r ^ 2 / K ^ 2) * (M.bdot 0 - L21 * M.Adot 1 0) = repaired2s3pPoly K r ∧
      (isSDSSPMethod M r K ↔
        0 ≤ r * (M.b 0 - L21 * M.A 1 0) ∧ 0 ≤ r * M.b 1 ∧
          0 ≤ repaired2s3pPoly K r ∧ 0 ≤ (r ^ 2 / K ^ 2) * M.bdot 1) := by
    intro K r hK hr
    have ha0_pos : 0 < a0_2s3p K := by
      have hlt : K < Real.sqrt (K ^ 2 + 2) :=
        (Real.sqrt_sq hK.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg K) (by linarith))
      dsimp [a0_2s3p]; linarith
    have ha0_sq : a0_2s3p K ^ 2 = 2 - 2 * K * a0_2s3p K := by
      have hsq : (a0_2s3p K + K) ^ 2 = K ^ 2 + 2 := by
        rw [show a0_2s3p K + K = Real.sqrt (K ^ 2 + 2) by dsimp [a0_2s3p]; ring,
          Real.sq_sqrt (by positivity)]
      linarith
    have hinv_den : (K * a0_2s3p K + 2 * K ^ 2)⁻¹ = a0_2s3p K / (2 * K) :=
      inv_eq_of_mul_eq_one_right (by
        calc (K * a0_2s3p K + 2 * K ^ 2) * (a0_2s3p K / (2 * K))
            = (a0_2s3p K ^ 2 + 2 * K * a0_2s3p K) / 2 := by field_simp [hK.ne']
          _ = 1 := by rw [ha0_sq]; ring)
    have hK_ne : K ≠ 0 := hK.ne'; have hr_ne : r ≠ 0 := hr.ne'
    have ha0_ne : a0_2s3p K ≠ 0 := ha0_pos.ne'
    have hExp : (method2s3pRepaired K r).IsExplicit :=
      MDRKMethod.isExplicit_iff.mpr fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij <;> exact ⟨rfl, rfl⟩
    let M := method2s3pRepaired K r
    let L21 := r * M.b 1 + (r ^ 2 / K ^ 2) * M.bdot 1
    have hQ20 : (r ^ 2 / K ^ 2) * (M.bdot 0 - L21 * M.Adot 1 0) = repaired2s3pPoly K r := by
      let a0 := a0_2s3p K; let a := a_2s3p K r; let b2 := b2Repaired_2s3p K r
      have hb2_expr :
          b2 = (2 * K ^ 2 * (1 - 1 / r) + r - r ^ 2 / (3 * K * a0)) * (a0 / (2 * K)) := by
        dsimp only [b2, b2Repaired_2s3p, a0]; rw [div_eq_mul_inv, hinv_den]
      have hdiff : (r ^ 2 / K ^ 2) * (M.bdot 0 - L21 * M.Adot 1 0) - repaired2s3pPoly K r =
          (a0 ^ 2 + 2 * K * a0 - 2) *
            (-48 * K ^ 5 * a0 + 24 * K ^ 4 * a0 ^ 2 - 6 * K ^ 3 * a0 ^ 3 +
              (48 * K ^ 5 * a0 - 24 * K ^ 4 * a0 ^ 2 + 6 * K ^ 3 * a0 ^ 3) * r +
              (24 * K ^ 3 * a0 - 12 * K ^ 2 * a0 ^ 2 + 3 * K * a0 ^ 3) * r ^ 2 +
              (4 * K * a0 - a0 ^ 2 + 2) * r ^ 3) / (24 * K ^ 3 * a0) := by
        change (r ^ 2 / K ^ 2) * (1 / 2 - a * b2 / 2 - 1 / (6 * a) -
            (r * b2 + (r ^ 2 / K ^ 2) * (1 / (6 * a) - a * b2 / 2)) * (a ^ 2 / 2)) -
          repaired2s3pPoly K r = _
        rw [hb2_expr]; dsimp only [a, a_2s3p, a0, repaired2s3pPoly]; field_simp; ring
      have hrel : a0 ^ 2 + 2 * K * a0 - 2 = 0 := by dsimp only [a0]; linarith [ha0_sq]
      rw [hrel, zero_mul, zero_div] at hdiff; exact sub_eq_zero.mp hdiff
    have hL10 : r * M.A 1 0 + (r ^ 2 / K ^ 2) * M.Adot 1 0 = 1 := by
      dsimp only [M, method2s3pRepaired, method2s3pWith, a_2s3p, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show r * (K * a0_2s3p K / r) + r ^ 2 / K ^ 2 * ((K * a0_2s3p K / r) ^ 2 / 2) =
        (a0_2s3p K ^ 2 + 2 * K * a0_2s3p K) / 2 by field_simp; ring, ha0_sq]; ring
    have hL20 : r * M.b 0 + (r ^ 2 / K ^ 2) * M.bdot 0 = 1 := by
      dsimp only [M, method2s3pRepaired, method2s3pWith, a_2s3p, b2Repaired_2s3p,
        Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
    have hP10 : 0 ≤ r * M.A 1 0 := by
      dsimp only [M, method2s3pRepaired, method2s3pWith, a_2s3p, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]; rw [mul_div_cancel₀ _ hr_ne]; positivity
    have hQ10 : 0 ≤ (r ^ 2 / K ^ 2) * M.Adot 1 0 := by
      dsimp only [M, method2s3pRepaired, method2s3pWith, a_2s3p, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]; positivity
    refine ⟨hQ20, ?_⟩
    rw [isSDSSPMethod_two_iff M hExp r K]
    change 0 < r ∧ 0 < K ∧ 0 ≤ 1 - (r * M.A 1 0 + (r ^ 2 / K ^ 2) * M.Adot 1 0) ∧
        0 ≤ 1 + (-(r * M.b 0 + (r ^ 2 / K ^ 2) * M.bdot 0) +
          L21 * (r * M.A 1 0 + (r ^ 2 / K ^ 2) * M.Adot 1 0)) - L21 ∧
        0 ≤ r * M.A 1 0 ∧ 0 ≤ r * (M.b 0 - L21 * M.A 1 0) ∧ 0 ≤ r * M.b 1 ∧
        0 ≤ (r ^ 2 / K ^ 2) * M.Adot 1 0 ∧
        0 ≤ (r ^ 2 / K ^ 2) * (M.bdot 0 - L21 * M.Adot 1 0) ∧ 0 ≤ (r ^ 2 / K ^ 2) * M.bdot 1 ↔ _
    rw [hL10, sub_self, hL20, hQ20, show 1 + (-1 + L21 * 1) - L21 = (0 : ℝ) by ring]
    exact ⟨fun h ↦ ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩,
      fun ⟨hP20, hP21, hpoly, hQ21⟩ ↦ ⟨hr, hK, le_rfl, le_rfl, hP10, hP20, hP21, hQ10, hpoly, hQ21⟩⟩
  let K := 1 / Real.sqrt 2; let u := K * a0_2s3p K
  obtain ⟨hu_eq, _, _, _⟩ := golden_u_ident
  have hK_pos : 0 < K := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  have hs5_lo : (2.23606 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs5_hi : Real.sqrt 5 < (2.23607 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hu_lo : (0.61803 : ℝ) < u := by rw [show u = (Real.sqrt 5 - 1) / 2 from hu_eq]; linarith
  have hu_hi : u < (0.618035 : ℝ) := by rw [show u = (Real.sqrt 5 - 1) / 2 from hu_eq]; linarith
  refine ⟨hchar, fun hssp ↦ ?_, ?_⟩
  · have hQ20_nn := ((hchar hK_pos (by norm_num : (0 : ℝ) < 10401 / 10000)).2.mp hssp).2.2.1
    rw [(repaired2s3p_golden_values (by norm_num : (0 : ℝ) < 10401 / 10000)).2.2.1] at hQ20_nn
    linarith only [hu_lo, hQ20_nn]
  · let f : ℝ → ℝ := fun r ↦
      (-4 * r ^ 3 / 3 - 4 * r ^ 2 - 4 * r + 4) * u + (r ^ 3 / 3 + 3 * r ^ 2 + 2 * r - 2)
    have hf_lo : 0 < f (26 / 25) := by dsimp [f]; linarith only [hu_hi]
    have hf_hi : f (10401 / 10000) < 0 := by dsimp [f]; linarith only [hu_lo]
    obtain ⟨r_opt, hr_mem, hr_zero⟩ := intermediate_value_Icc'
      (by norm_num : (26 / 25 : ℝ) ≤ 10401 / 10000) (by fun_prop : Continuous f).continuousOn
      ⟨hf_hi.le, hf_lo.le⟩
    have hr_oo : r_opt ∈ Set.Ioo (26 / 25 : ℝ) (10401 / 10000) :=
      ⟨lt_of_le_of_ne hr_mem.1 (fun h ↦ by subst h; linarith only [hf_lo, hr_zero]),
        lt_of_le_of_ne hr_mem.2 (fun h ↦ by subst h; linarith only [hf_hi, hr_zero])⟩
    have hr_pos : 0 < r_opt := by linarith only [hr_oo.1]
    obtain ⟨hP20, hP21, hpoly, hQ21⟩ := repaired2s3p_golden_values hr_pos
    have hpoly_zero : repaired2s3pPoly K r_opt = 0 := hpoly.trans hr_zero
    have hr2_lo : (26 / 25 : ℝ) ^ 2 ≤ r_opt ^ 2 := pow_le_pow_left₀ (by norm_num) hr_oo.1.le 2
    have hr2_hi : r_opt ^ 2 ≤ (10401 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_oo.2.le 2
    have hr3_lo : (26 / 25 : ℝ) ^ 3 ≤ r_opt ^ 3 := pow_le_pow_left₀ (by norm_num) hr_oo.1.le 3
    have hr3_hi : r_opt ^ 3 ≤ (10401 / 10000 : ℝ) ^ 3 := pow_le_pow_left₀ hr_pos.le hr_oo.2.le 3
    have hm1 := mul_le_mul_of_nonneg_left hu_lo.le (by linarith only [hr_oo.1, hr2_lo, hr3_lo] :
      (0 : ℝ) ≤ 2 * r_opt ^ 3 / 3 + 2 * r_opt ^ 2 + 2 * r_opt - 2)
    have hm2 := mul_le_mul_of_nonneg_left hu_lo.le (by linarith only [hr_oo.1, hr2_lo] :
      (0 : ℝ) ≤ r_opt ^ 2 + r_opt - 1)
    have hm3 := mul_le_mul_of_nonneg_left hu_lo.le (by linarith only [hr_oo.1, hr2_lo, hr3_lo] :
      (0 : ℝ) ≤ 2 * r_opt ^ 3 / 3 + r_opt ^ 2 + r_opt - 1)
    have hP20_0 : 0 ≤ (2 * r_opt ^ 3 / 3 + 2 * r_opt ^ 2 + 2 * r_opt - 2) * 0.61803 +
        (-r_opt ^ 3 / 3 - 2 * r_opt ^ 2 - r_opt + 2) := by linarith only [hr_oo.1, hr2_hi, hr3_lo]
    have hP21_0 : 0 ≤ (r_opt ^ 2 + r_opt - 1) * 0.61803 - r_opt ^ 3 / 3 := by
      linarith only [hr_oo.1, hr2_lo, hr3_hi]
    have hQ21_0 : 0 ≤ (2 * r_opt ^ 3 / 3 + r_opt ^ 2 + r_opt - 1) * 0.61803 +
        (r_opt ^ 3 / 3 - r_opt ^ 2 - r_opt + 1) := by linarith only [hr_oo.2, hr2_hi, hr3_lo]
    dsimp only [K, u] at hm1 hm2 hm3
    refine ⟨r_opt, hr_oo, hpoly_zero, (hchar hK_pos hr_pos).2.mpr ⟨?_, ?_, hpoly_zero.ge, ?_⟩⟩
    · rw [hP20]; linarith only [hm1, hP20_0]
    · rw [hP21]; linarith only [hm2, hP21_0]
    · rw [hQ21]; linarith only [hm3, hQ21_0]

end Method2s3p

section Method2s4p

/-- Unique explicit 2-stage 2-derivative 4th-order method. -/
noncomputable def method2s4p : MDRKMethod 2 where
  A := !![0, 0; 1 / 2, 0]
  Adot := !![0, 0; 1 / 8, 0]
  b := ![1, 0]
  bdot := ![1 / 6, 1 / 3]

lemma method2s4p_def :
    method2s4p = ⟨!![0, 0; 1 / 2, 0], !![0, 0; 1 / 8, 0], ![1, 0], ![1 / 6, 1 / 3]⟩ := by rfl

/-- `method2s4p` is explicit. -/
theorem method2s4p_isExplicit : method2s4p.IsExplicit :=
  MDRKMethod.isExplicit_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> exact ⟨rfl, rfl⟩

/-- `method2s4p` has classical and B-series order 4. -/
theorem method2s4p_isOrderFour : method2s4p.IsOrderFour ∧ method2s4p.HasBSeriesOrder 4 := by
  have ho : method2s4p.IsOrderFour := by
    simp [MDRKMethod.isOrderFour_iff, MDRKMethod.isOrderThree_iff, MDRKMethod.isOrderTwo_iff,
      MDRKMethod.isOrderOne_iff, method2s4p, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  exact ⟨ho, (MDRKMethod.hasBSeriesOrder_four_iff method2s4p).mpr ho⟩

/-- Direct convex-building-block SSP bound for `method2s4p`: for any `α ∈ (0, 1)` and `β > 0` with
`α + β < 1`, both `y^{(1)}` and `u^{n+1}` preserve any convex functional `J` whenever `0 ≤ dt`
satisfies the five forward-Euler and second-derivative step bounds. -/
theorem method2s4p_direct_ssp {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} (hJ : ConvexOn ℝ Set.univ J) {F Fdot : V → V} {dtFE K dt α β : ℝ}
    (hFE : SatisfiesForwardEuler J F dtFE) (hSD : SatisfiesSecondDerivative J Fdot (K * dtFE))
    (hK : 0 ≤ K) (hdtFE : 0 ≤ dtFE) (hα0 : 0 < α) (hβ0 : 0 < β) (hαβ : α + β < 1)
    (hdt0 : 0 ≤ dt) (hc1 : dt ≤ 2 * α * dtFE)
    (hc2 : dt ^ 2 ≤ 8 * (1 - α) * (K * dtFE) ^ 2)
    (hc3 : (2 - α) * dt ≤ 2 * (1 - α - β) * dtFE)
    (hc4 : (4 - 3 * α) * dt ^ 2 ≤ 24 * β * (K * dtFE) ^ 2)
    (hc5 : dt ^ 2 ≤ 3 * α * (K * dtFE) ^ 2) (u0 : V) :
    J (method2s4p.explicitStages F Fdot dt u0 1) ≤ J u0 ∧
      J (method2s4p.explicitStep F Fdot dt u0) ≤ J u0 := by
  rw [satisfiesForwardEuler_iff] at hFE; rw [satisfiesSecondDerivative_iff] at hSD
  have hα1 : α < 1 := by linarith
  have hy0 : method2s4p.explicitStages F Fdot dt u0 0 = u0 :=
    MDRKMethod.explicitStages_zero _ _ _ _ _
  have hy1_raw : method2s4p.explicitStages F Fdot dt u0 1 =
      u0 + (dt * (1 / 2)) • F u0 + (dt ^ 2 * (1 / 8)) • Fdot u0 := by
    rw [MDRKMethod.explicitStages_apply]
    have hfilt : (Finset.univ.filter (· < (1 : Fin 2))) = {0} := by decide
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton, hy0]; simp [method2s4p]
  have hy1_eq : method2s4p.explicitStages F Fdot dt u0 1 =
      α • (u0 + (dt / (2 * α)) • F u0) +
        (1 - α) • (u0 + (Real.sqrt (dt ^ 2 / (8 * (1 - α)))) ^ 2 • Fdot u0) := by
    have hαne : α ≠ 0 := hα0.ne'; have h1αne : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
    rw [hy1_raw, Real.sq_sqrt (by positivity), smul_add, smul_add, smul_smul, smul_smul,
      show α * (dt / (2 * α)) = dt * (1 / 2) by field_simp,
      show (1 - α) * (dt ^ 2 / (8 * (1 - α))) = dt ^ 2 * (1 / 8) by field_simp]
    rw [show α • u0 + (dt * (1 / 2)) • F u0 + ((1 - α) • u0 + (dt ^ 2 * (1 / 8)) • Fdot u0) =
      (α • u0 + (1 - α) • u0) + (dt * (1 / 2)) • F u0 + (dt ^ 2 * (1 / 8)) • Fdot u0 by abel,
      ← add_smul, add_sub_cancel, one_smul]
  have hJy1 : J (method2s4p.explicitStages F Fdot dt u0 1) ≤ J u0 := by
    rw [hy1_eq]
    refine (hJ.2 (Set.mem_univ _) (Set.mem_univ _) hα0.le (sub_nonneg.mpr hα1.le) (by ring)).trans
      ?_
    have h1 : J (u0 + (dt / (2 * α)) • F u0) ≤ J u0 :=
      hFE _ ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩ u0
    have h2 : J (u0 + (Real.sqrt (dt ^ 2 / (8 * (1 - α)))) ^ 2 • Fdot u0) ≤ J u0 :=
      hSD _ ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨mul_nonneg hK hdtFE,
        (div_le_iff₀ (by positivity)).mpr (by linarith)⟩⟩ u0
    simp only [smul_eq_mul]; nlinarith
  refine ⟨hJy1, ?_⟩
  let y1 := method2s4p.explicitStages F Fdot dt u0 1
  let z0 := u0 + ((2 - α) * dt / (2 * (1 - α - β))) • F u0
  let z1 := u0 + (Real.sqrt ((4 - 3 * α) * dt ^ 2 / (24 * β))) ^ 2 • Fdot u0
  let z2 := y1 + (Real.sqrt (dt ^ 2 / (3 * α))) ^ 2 • Fdot y1
  let w : Fin 3 → ℝ := ![1 - α - β, β, α]; let pts : Fin 3 → V := ![z0, z1, z2]
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i <;> simp [w] <;> linarith
  have hw_sum : ∑ i : Fin 3, w i = 1 := by simp [Fin.sum_univ_three, w]
  have hu1_comb : method2s4p.explicitStep F Fdot dt u0 = ∑ i : Fin 3, w i • pts i := by
    rw [Fin.sum_univ_three, MDRKMethod.explicitStep_apply, Fin.sum_univ_two, Fin.sum_univ_two, hy0]
    change u0 + ((dt * method2s4p.b 0) • F u0 + (dt * method2s4p.b 1) • F y1) +
        ((dt ^ 2 * method2s4p.bdot 0) • Fdot u0 + (dt ^ 2 * method2s4p.bdot 1) • Fdot y1) =
      (1 - α - β) • z0 + β • z1 + α • z2
    dsimp [z0, z1, z2]
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (sq_nonneg dt)) (by positivity)),
      Real.sq_sqrt (by positivity)]
    simp only [method2s4p, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_smul, add_zero,
      mul_one, smul_add, smul_smul]
    have hαne : α ≠ 0 := hα0.ne'; have hβne : β ≠ 0 := hβ0.ne'
    have h1ne : 1 - α - β ≠ 0 := (by linarith : 0 < 1 - α - β).ne'
    rw [show (1 - α - β) * ((2 - α) * dt / (2 * (1 - α - β))) = (1 - α / 2) * dt by field_simp,
      show β * ((4 - 3 * α) * dt ^ 2 / (24 * β)) = (1 / 6 - α / 8) * dt ^ 2 by field_simp; ring,
      show α * (dt ^ 2 / (3 * α)) = dt ^ 2 * (1 / 3) by field_simp,
      show y1 = u0 + (dt * (1 / 2)) • F u0 + (dt ^ 2 * (1 / 8)) • Fdot u0 from hy1_raw,
      smul_add, smul_add, smul_smul, smul_smul,
      show α * (dt * (1 / 2)) = (α / 2) * dt by ring,
      show α * (dt ^ 2 * (1 / 8)) = (α / 8) * dt ^ 2 by ring]
    module
  have hj := hJ.map_sum_le (p := pts) hw_nn hw_sum (fun _ _ ↦ Set.mem_univ _)
  rw [← hu1_comb] at hj; refine hj.trans ?_; rw [Fin.sum_univ_three]
  have hJz0 : J z0 ≤ J u0 :=
    hFE _ ⟨div_nonneg (mul_nonneg (by linarith) hdt0) (by linarith),
      (div_le_iff₀ (by linarith)).mpr (by linarith)⟩ u0
  have hJz1 : J z1 ≤ J u0 :=
    hSD _ ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨mul_nonneg hK hdtFE,
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩⟩ u0
  have hJz2 : J z2 ≤ J u0 :=
    (hSD _ ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨mul_nonneg hK hdtFE,
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩⟩ y1).trans hJy1
  change (1 - α - β) • J z0 + β • J z1 + α • J z2 ≤ J u0
  simp only [smul_eq_mul]; nlinarith

/-- Quartic polynomial `r^4 + 4 K^2 r^3 - 12 K^2 r^2 - 24 K^4 r + 24 K^4` governing the optimal SSP
coefficient of `method2s4p`. -/
def method2s4pPoly (K r : ℝ) : ℝ :=
  r ^ 4 + 4 * K ^ 2 * r ^ 3 - 12 * K ^ 2 * r ^ 2 - 24 * K ^ 4 * r + 24 * K ^ 4

/-- Exact `isSDSSPMethod` characterization for `method2s4p`, plus verification at `K = 1 / √2` that
`r = 1697 / 2500` (`0.6788`) satisfies `isSDSSPMethod` and `method2s4pPoly` has an exact root
`r_opt ∈ (0.6788, 0.6789)` satisfying `isSDSSPMethod`. -/
theorem method2s4p_ssp_poly_witness :
    (∀ {K r : ℝ}, 0 < K → 0 < r →
      (isSDSSPMethod method2s4p r K ↔
        4 * r * K ^ 2 + r ^ 2 ≤ 8 * K ^ 2 ∧ r ^ 2 ≤ 4 * K ^ 2 ∧ 0 ≤ method2s4pPoly K r)) ∧
    isSDSSPMethod method2s4p (1697 / 2500) (1 / Real.sqrt 2) ∧
    (∃ r_opt ∈ Set.Ioo (0.6788 : ℝ) 0.6789,
      method2s4pPoly (1 / Real.sqrt 2) r_opt = 0 ∧
        isSDSSPMethod method2s4p r_opt (1 / Real.sqrt 2)) := by
  have hchar : ∀ {K r : ℝ}, 0 < K → 0 < r →
      (isSDSSPMethod method2s4p r K ↔
        4 * r * K ^ 2 + r ^ 2 ≤ 8 * K ^ 2 ∧ r ^ 2 ≤ 4 * K ^ 2 ∧ 0 ≤ method2s4pPoly K r) := by
    intro K r hK hr
    rw [isSDSSPMethod_two_iff method2s4p method2s4p_isExplicit r K]
    have hKne : K ≠ 0 := hK.ne'; have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK
    have hK4 : 0 < 24 * K ^ 4 := by positivity
    have hdiv : ∀ {a b : ℝ}, 0 < b → (0 ≤ a / b ↔ 0 ≤ a) := fun hb ↦
      ⟨fun h ↦ by have := mul_nonneg h hb.le; rwa [div_mul_cancel₀ _ hb.ne'] at this,
        fun h ↦ div_nonneg h hb.le⟩
    dsimp [method2s4p, method2s4pPoly]
    have h1 : (0 ≤ 1 - (r * (1 / 2) + r ^ 2 / K ^ 2 * (1 / 8))) ↔
        4 * r * K ^ 2 + r ^ 2 ≤ 8 * K ^ 2 := by
      rw [show 1 - (r * (1 / 2) + r ^ 2 / K ^ 2 * (1 / 8)) =
        (8 * K ^ 2 - (4 * r * K ^ 2 + r ^ 2)) / (8 * K ^ 2) by field_simp; ring,
        hdiv (by positivity), sub_nonneg]
    have h2 : (0 ≤ 1 + (-(r * 1 + r ^ 2 / K ^ 2 * (1 / 6)) +
          (r * 0 + r ^ 2 / K ^ 2 * (1 / 3)) * (r * (1 / 2) + r ^ 2 / K ^ 2 * (1 / 8))) -
        (r * 0 + r ^ 2 / K ^ 2 * (1 / 3))) ↔ 0 ≤ method2s4pPoly K r := by
      rw [show 1 + (-(r * 1 + r ^ 2 / K ^ 2 * (1 / 6)) +
            (r * 0 + r ^ 2 / K ^ 2 * (1 / 3)) * (r * (1 / 2) + r ^ 2 / K ^ 2 * (1 / 8))) -
          (r * 0 + r ^ 2 / K ^ 2 * (1 / 3)) = method2s4pPoly K r / (24 * K ^ 4) by
          dsimp [method2s4pPoly]; field_simp; ring, hdiv hK4]
    have h4 : (0 ≤ r * (1 - (r * 0 + r ^ 2 / K ^ 2 * (1 / 3)) * (1 / 2))) ↔ r ^ 2 ≤ 6 * K ^ 2 := by
      rw [show r * (1 - (r * 0 + r ^ 2 / K ^ 2 * (1 / 3)) * (1 / 2)) =
        r * (6 * K ^ 2 - r ^ 2) / (6 * K ^ 2) by field_simp; ring, hdiv (by positivity)]
      exact ⟨fun h ↦ by nlinarith [nonneg_of_mul_nonneg_right h hr],
        fun h ↦ mul_nonneg hr.le (by linarith)⟩
    have h7 : (0 ≤ r ^ 2 / K ^ 2 * (1 / 6 - (r * 0 + r ^ 2 / K ^ 2 * (1 / 3)) * (1 / 8))) ↔
        r ^ 2 ≤ 4 * K ^ 2 := by
      rw [show r ^ 2 / K ^ 2 * (1 / 6 - (r * 0 + r ^ 2 / K ^ 2 * (1 / 3)) * (1 / 8)) =
        r ^ 2 * (4 * K ^ 2 - r ^ 2) / (24 * K ^ 4) by field_simp; ring, hdiv hK4]
      exact ⟨fun h ↦ by nlinarith [nonneg_of_mul_nonneg_right h (sq_pos_of_pos hr)],
        fun h ↦ mul_nonneg (sq_nonneg r) (by linarith)⟩
    rw [h1, h2, h4, h7]
    exact ⟨fun ⟨_, _, ha, hb, _, _, _, _, hc, _⟩ ↦ ⟨ha, hc, hb⟩,
      fun ⟨ha, hc, hb⟩ ↦ ⟨hr, hK, ha, hb, by positivity, by linarith, by positivity, by positivity,
        hc, by positivity⟩⟩
  have hK_pos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  have hK2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hK4 : (1 / Real.sqrt 2) ^ 4 = (1 / 4 : ℝ) := by
    rw [show (1 / Real.sqrt 2) ^ 4 = ((1 / Real.sqrt 2) ^ 2) ^ 2 by ring, hK2]; norm_num
  refine ⟨hchar, by
      rw [hchar hK_pos (by norm_num)]; dsimp [method2s4pPoly]; rw [hK2, hK4]; norm_num,
    ?_⟩
  let f : ℝ → ℝ := fun r ↦
    r ^ 4 + 4 * (1 / Real.sqrt 2) ^ 2 * r ^ 3 - 12 * (1 / Real.sqrt 2) ^ 2 * r ^ 2 -
      24 * (1 / Real.sqrt 2) ^ 4 * r + 24 * (1 / Real.sqrt 2) ^ 4
  have hf_lo : 0 < f 0.6788 := by dsimp [f]; rw [hK2, hK4]; norm_num
  have hf_hi : f 0.6789 < 0 := by dsimp [f]; rw [hK2, hK4]; norm_num
  obtain ⟨r_opt, hr_mem, hr_zero⟩ := intermediate_value_Icc' (by norm_num : (0.6788 : ℝ) ≤ 0.6789)
    (by dsimp [f]; fun_prop : Continuous f).continuousOn ⟨hf_hi.le, hf_lo.le⟩
  have hr_oo : r_opt ∈ Set.Ioo (0.6788 : ℝ) 0.6789 :=
    ⟨lt_of_le_of_ne hr_mem.1 (fun h ↦ by subst h; linarith),
      lt_of_le_of_ne hr_mem.2 (fun h ↦ by subst h; linarith)⟩
  have hr_poly : method2s4pPoly (1 / Real.sqrt 2) r_opt = 0 := hr_zero
  refine ⟨r_opt, hr_oo, hr_poly, (hchar hK_pos (by linarith [hr_oo.1])).mpr ?_⟩
  rw [hK2, hr_poly]
  exact ⟨by nlinarith [hr_oo.1, hr_oo.2], by nlinarith [hr_oo.1, hr_oo.2], le_rfl⟩

end Method2s4p

end OptimalSDMethods

end Papers.arxiv_2412_15142
