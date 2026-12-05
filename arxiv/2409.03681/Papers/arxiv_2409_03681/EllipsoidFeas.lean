module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.EllipsoidCore
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness of Fixed-Point Khachiyan LP Feasibility

This module proves single-step invariant preservation (`khachiyanInv_step`) and exact soundness
and completeness (`lpFeasible_iff`) of the fixed-point `2^p`-scaled Khachiyan ellipsoid algorithm
defined in `Papers.arxiv_2409_03681.EllipsoidCore`.

## Main results

* `Papers.arxiv_2409_03681.khachiyanInv_step`: single-iteration preservation of `KhachiyanInv`,
  including fixed-point rounding analysis, Loewner sandwich bounds, ellipsoid volume contraction,
  and polynomial bit-length growth.
* `Papers.arxiv_2409_03681.lpFeasible_iff`: exact soundness and completeness of `lpFeasible`
  with respect to `∃ x : Fin P.numCols → ℚ, P.toMatrix.map Int.cast *ᵥ x ≤ fun i ↦ P.toRhs i`.
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix MeasureTheory

section QuadraticHelpers

/-- Symmetry of the real bilinear form `u ⬝ᵥ (M *ᵥ v)` for a Hermitian matrix `M`. -/
private lemma hermitian_dotProduct_mulVec_comm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (u v : Fin n → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  have hMT : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq
  calc u ⬝ᵥ (M *ᵥ v) = (u ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec u M v
    _ = v ⬝ᵥ (u ᵥ* M) := dotProduct_comm _ _
    _ = v ⬝ᵥ (Mᵀ *ᵥ u) := by rw [Matrix.mulVec_transpose]
    _ = v ⬝ᵥ (M *ᵥ u) := by rw [hMT]

/-- Cauchy–Schwarz inequality for a positive definite real quadratic form. -/
private lemma posDef_dotProduct_sq_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (u v : Fin n → ℝ) :
    (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (M *ᵥ u)) * (v ⬝ᵥ (M *ᵥ v)) := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hvv : 0 < v ⬝ᵥ (M *ᵥ v) := by
      simpa [star_trivial] using hM.dotProduct_mulVec_pos hv
    set t : ℝ := (u ⬝ᵥ (M *ᵥ v)) / (v ⬝ᵥ (M *ᵥ v))
    have hnn : 0 ≤ (u - t • v) ⬝ᵥ (M *ᵥ (u - t • v)) := by
      simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (u - t • v)
    have hsym : v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) :=
      (hermitian_dotProduct_mulVec_comm hM.isHermitian u v).symm
    have hexp : (u - t • v) ⬝ᵥ (M *ᵥ (u - t • v)) =
        u ⬝ᵥ (M *ᵥ u) - 2 * t * (u ⬝ᵥ (M *ᵥ v)) + t ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]
      ring
    rw [hexp] at hnn
    have hmul : 0 ≤ (u ⬝ᵥ (M *ᵥ u) - 2 * t * (u ⬝ᵥ (M *ᵥ v)) +
        t ^ 2 * (v ⬝ᵥ (M *ᵥ v))) * (v ⬝ᵥ (M *ᵥ v)) :=
      mul_nonneg hnn hvv.le
    have hsimp : (u ⬝ᵥ (M *ᵥ u) - 2 * t * (u ⬝ᵥ (M *ᵥ v)) +
        t ^ 2 * (v ⬝ᵥ (M *ᵥ v))) * (v ⬝ᵥ (M *ᵥ v)) =
        (u ⬝ᵥ (M *ᵥ u)) * (v ⬝ᵥ (M *ᵥ v)) - (u ⬝ᵥ (M *ᵥ v)) ^ 2 := by
      dsimp only [t]; field_simp; ring
    linarith

/-- Entry bound `|M i j| ≤ u` from `M.PosDef` and `M ⪯ u • 1`. -/
private lemma posDef_entry_abs_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {u : ℝ}
    (hM : M.PosDef) (hu : (u • (1 : Matrix (Fin n) (Fin n) ℝ) - M).PosSemidef)
    (i j : Fin n) : |M i j| ≤ u := by
  have hdiag : ∀ k : Fin n, 0 ≤ M k k ∧ M k k ≤ u := by
    intro k
    have h1 : 0 ≤ (Pi.single k (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single k 1) := by
      simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (Pi.single k 1)
    have h2 : 0 ≤ (Pi.single k (1 : ℝ)) ⬝ᵥ
        ((u • (1 : Matrix (Fin n) (Fin n) ℝ) - M) *ᵥ Pi.single k 1) := by
      simpa [star_trivial] using hu.dotProduct_mulVec_nonneg (Pi.single k 1)
    have hMk : (Pi.single k (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single k 1) = M k k := by
      simp [dotProduct, mulVec, Pi.single_apply]
    have h1k : (Pi.single k (1 : ℝ)) ⬝ᵥ (Pi.single k (1 : ℝ)) = 1 := by
      simp [dotProduct, Pi.single_apply]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hMk, h1k, mul_one] at h1 h2
    exact ⟨h1, by linarith⟩
  have hcs := posDef_dotProduct_sq_le hM (Pi.single i 1) (Pi.single j 1)
  have hMij : (Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := by
    simp [dotProduct, mulVec, Pi.single_apply]
  have hMii : (Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single i 1) = M i i := by
    simp [dotProduct, mulVec, Pi.single_apply]
  have hMjj : (Pi.single j (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single j 1) = M j j := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [hMij, hMii, hMjj] at hcs
  have hu0 : 0 ≤ u := le_trans (hdiag i).1 (hdiag i).2
  have hsq : (M i j) ^ 2 ≤ u ^ 2 := by
    calc (M i j) ^ 2 ≤ M i i * M j j := hcs
      _ ≤ u * u := mul_le_mul (hdiag i).2 (hdiag j).2 (hdiag j).1 hu0
      _ = u ^ 2 := (sq u).symm
  exact abs_le_of_sq_le_sq hsq hu0

/-- Coordinate bound `((M *ᵥ a) j)^2 ≤ u * (a ⬝ᵥ (M *ᵥ a))` from `M.PosDef` and `M ⪯ u • 1`. -/
private lemma posDef_mulVec_entry_sq_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {u : ℝ}
    (hM : M.PosDef) (hu : (u • (1 : Matrix (Fin n) (Fin n) ℝ) - M).PosSemidef)
    (a : Fin n → ℝ) (j : Fin n) :
    ((M *ᵥ a) j) ^ 2 ≤ u * (a ⬝ᵥ (M *ᵥ a)) := by
  have hcs := posDef_dotProduct_sq_le hM (Pi.single j 1) a
  have h1 : (Pi.single j (1 : ℝ)) ⬝ᵥ (M *ᵥ a) = (M *ᵥ a) j := by
    simp [dotProduct, Pi.single_apply]
  have h2 : (Pi.single j (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single j 1) = M j j := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [h1, h2] at hcs
  have hMjj : M j j ≤ u := le_trans (le_abs_self _) (posDef_entry_abs_le hM hu j j)
  have haM : 0 ≤ a ⬝ᵥ (M *ᵥ a) := by
    simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg a
  exact le_trans hcs (mul_le_mul_of_nonneg_right hMjj haM)

/-- Triangle inequality for the `M`-norm squared of `u + d` when `M` is positive definite. -/
private lemma posDef_add_quad_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {u d : Fin n → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u ⬝ᵥ (M *ᵥ u) ≤ a ^ 2) (hd : d ⬝ᵥ (M *ᵥ d) ≤ b ^ 2) :
    (u + d) ⬝ᵥ (M *ᵥ (u + d)) ≤ (a + b) ^ 2 := by
  have hcs := posDef_dotProduct_sq_le hM u d
  have hdd : 0 ≤ d ⬝ᵥ (M *ᵥ d) := by
    simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg d
  have hab_sq : (u ⬝ᵥ (M *ᵥ d)) ^ 2 ≤ (a * b) ^ 2 := by
    calc (u ⬝ᵥ (M *ᵥ d)) ^ 2 ≤ (u ⬝ᵥ (M *ᵥ u)) * (d ⬝ᵥ (M *ᵥ d)) := hcs
      _ ≤ a ^ 2 * b ^ 2 := mul_le_mul hu hd hdd (sq_nonneg a)
      _ = (a * b) ^ 2 := by ring
  have hcross : u ⬝ᵥ (M *ᵥ d) ≤ a * b :=
    le_trans (le_abs_self _) (abs_le_of_sq_le_sq hab_sq (mul_nonneg ha hb))
  have hsym : d ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ d) :=
    (hermitian_dotProduct_mulVec_comm hM.isHermitian u d).symm
  have hexp : (u + d) ⬝ᵥ (M *ᵥ (u + d)) =
      u ⬝ᵥ (M *ᵥ u) + 2 * (u ⬝ᵥ (M *ᵥ d)) + d ⬝ᵥ (M *ᵥ d) := by
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsym]
    ring
  rw [hexp]
  nlinarith

/-- Nonnegative scalar identity matrix `c • 1` is positive semidefinite for `0 ≤ c`. -/
private lemma posSemidef_smul_one_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  by_cases h0 : c = 0
  · subst h0; simp [Matrix.PosSemidef.zero]
  · exact (posDef_smul_one (lt_of_le_of_ne hc (Ne.symm h0))).posSemidef

end QuadraticHelpers

section StepAndCorrectness

private lemma sqrt_int_bounds (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hsq : r ^ 2 = (k : ℝ)) :
    ((k.sqrt : ℤ) : ℝ) ≤ r ∧ r < ((k.sqrt : ℤ) : ℝ) + 1 := by
  have h1 : ((k.sqrt : ℤ) : ℝ) ^ 2 ≤ r ^ 2 := by
    rw [hsq, Int.cast_natCast]
    have hnat : k.sqrt ^ 2 ≤ k := by simpa [sq] using Nat.sqrt_le k
    exact_mod_cast hnat
  have h2 : r ^ 2 < (((k.sqrt : ℤ) : ℝ) + 1) ^ 2 := by
    rw [hsq, Int.cast_natCast]
    have hnat : k < (k.sqrt + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt k
    have hcast : (k : ℝ) < ((k.sqrt + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
    simpa [Nat.cast_add, Nat.cast_one] using hcast
  have hnn : (0 : ℝ) ≤ ((k.sqrt : ℤ) : ℝ) := by positivity
  exact ⟨by nlinarith, by nlinarith⟩

/-- Loewner sandwich and step bounds for a perturbed central-cut ellipsoid matrix `E'`. -/
private lemma khachiyan_step_loewner {n t : ℕ} {E E_exact E' : Matrix (Fin n) (Fin n) ℝ}
    {R Q δ : ℝ} (hQ_pos : 0 < Q) (hR_pos : 0 < R) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8)
    (hE_pd : E.PosDef) (hEex_pd : E_exact.PosDef) (hE'_herm : E'.IsHermitian)
    (hE_hi : ((R ^ 2 * (4 : ℝ) ^ t) • 1 - E).PosSemidef)
    (hEex_lo : (E_exact - ((R ^ 2 / (8 : ℝ) ^ t) / 5) • 1).PosSemidef)
    (hEex_hi : ((4 / 3 : ℝ) • E - E_exact).PosSemidef)
    (hE'_err : ∀ i j : Fin n, |E' i j - ((1 + δ) • E_exact) i j| ≤ 1 / Q)
    (hnQ_le : (n : ℝ) * (1 / Q) ≤ (δ / 4) * ((R ^ 2 / (8 : ℝ) ^ t) / 5)) :
    (E' - (1 + 3 * δ / 4) • E_exact).PosSemidef ∧
    ((1 + 5 * δ / 4) • E_exact - E').PosSemidef ∧
    (E' - (R ^ 2 / (8 : ℝ) ^ (t + 1)) • 1).PosSemidef ∧
    E'.PosDef ∧
    ((R ^ 2 * (4 : ℝ) ^ (t + 1)) • 1 - E').PosSemidef := by
  set l_t : ℝ := R ^ 2 / (8 : ℝ) ^ t
  set u_t : ℝ := R ^ 2 * (4 : ℝ) ^ t
  have hM_herm : (E' - (1 + δ) • E_exact).IsHermitian := by
    refine hE'_herm.sub ?_
    ext i j
    have h := congrFun (congrFun hEex_pd.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply, Matrix.smul_apply] using congrArg ((1 + δ) * ·) h
  have hM_psd := posSemidef_of_entry_abs_le hM_herm (by positivity) hE'_err
  have hnQ_psd : ((δ / 4) • E_exact - ((n : ℝ) * (1 / Q)) • 1).PosSemidef := by
    have hrew : (δ / 4) • E_exact - ((n : ℝ) * (1 / Q)) • 1 =
        (δ / 4) • (E_exact - (l_t / 5) • 1) +
          ((δ / 4) * (l_t / 5) - (n : ℝ) * (1 / Q)) • 1 := by
      rw [smul_sub, sub_smul, smul_smul]; abel
    rw [hrew]
    exact (posSemidef_smul_real (by positivity) hEex_lo).add
      (posSemidef_smul_one_nonneg (sub_nonneg.mpr hnQ_le))
  have hE'_lo_ex : (E' - (1 + 3 * δ / 4) • E_exact).PosSemidef := by
    have hrew : E' - (1 + 3 * δ / 4) • E_exact =
        (E' - (1 + δ) • E_exact + ((n : ℝ) * (1 / Q)) • 1) +
          ((δ / 4) • E_exact - ((n : ℝ) * (1 / Q)) • 1) := by
      have hsc : (1 + δ) • E_exact - (δ / 4) • E_exact = (1 + 3 * δ / 4) • E_exact := by
        rw [← sub_smul]; congr 1; ring
      rw [← hsc]; abel
    rw [hrew]
    exact hM_psd.2.add hnQ_psd
  have hE'_hi_ex : ((1 + 5 * δ / 4) • E_exact - E').PosSemidef := by
    have hrew : (1 + 5 * δ / 4) • E_exact - E' =
        (((n : ℝ) * (1 / Q)) • 1 - (E' - (1 + δ) • E_exact)) +
          ((δ / 4) • E_exact - ((n : ℝ) * (1 / Q)) • 1) := by
      have hsc : (1 + δ) • E_exact + (δ / 4) • E_exact = (1 + 5 * δ / 4) • E_exact := by
        rw [← add_smul]; congr 1; ring
      rw [← hsc]; abel
    rw [hrew]
    exact hM_psd.1.add hnQ_psd
  have hE'_lo_next : (E' - (R ^ 2 / (8 : ℝ) ^ (t + 1)) • 1).PosSemidef := by
    have h1 : (E' - E_exact).PosSemidef := by
      have hrew : E' - E_exact =
          (E' - (1 + 3 * δ / 4) • E_exact) + (3 * δ / 4) • E_exact := by
        have hsc : (1 + 3 * δ / 4) • E_exact = E_exact + (3 * δ / 4) • E_exact := by
          rw [add_smul, one_smul]
        rw [hsc]; abel
      rw [hrew]
      exact hE'_lo_ex.add (posSemidef_smul_real (by positivity) hEex_pd.posSemidef)
    have hrew : E' - (R ^ 2 / (8 : ℝ) ^ (t + 1)) • 1 =
        (E' - E_exact) + (E_exact - (l_t / 5) • 1) +
          (l_t / 5 - R ^ 2 / (8 : ℝ) ^ (t + 1)) • 1 := by
      rw [sub_smul]; abel
    rw [hrew]
    refine (h1.add hEex_lo).add (posSemidef_smul_one_nonneg ?_)
    dsimp only [l_t]
    rw [pow_succ, div_div, sub_nonneg]
    exact div_le_div_of_nonneg_left (sq_nonneg R) (by positivity)
      (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  have hE'_pd : E'.PosDef := posDef_of_lower_smul_one (by positivity) hE'_lo_next
  have hE'_hi_next : ((R ^ 2 * (4 : ℝ) ^ (t + 1)) • 1 - E').PosSemidef := by
    have hfac : (1 + 5 * δ / 4) * (4 / 3 : ℝ) ≤ 4 := by linarith only [hδ_le]
    have hrew : (R ^ 2 * (4 : ℝ) ^ (t + 1)) • 1 - E' =
        ((1 + 5 * δ / 4) • E_exact - E') +
          (1 + 5 * δ / 4) • ((4 / 3 : ℝ) • E - E_exact) +
          (4 - (1 + 5 * δ / 4) * (4 / 3 : ℝ)) • E +
          (4 : ℝ) • (u_t • 1 - E) := by
      have hu_next : R ^ 2 * (4 : ℝ) ^ (t + 1) = 4 * u_t := by
        dsimp only [u_t]; rw [pow_succ]; ring
      rw [hu_next, smul_sub, smul_sub, sub_smul, smul_smul, smul_smul]
      abel
    rw [hrew]
    exact ((hE'_hi_ex.add (posSemidef_smul_real (by positivity) hEex_hi)).add
      (posSemidef_smul_real (sub_nonneg.mpr hfac) hE_pd.posSemidef)).add
      (posSemidef_smul_real (by norm_num) hE_hi)
  exact ⟨hE'_lo_ex, hE'_hi_ex, hE'_lo_next, hE'_pd, hE'_hi_next⟩

/-- Perturbed ellipsoid containment `ellipsoid E_exact c_exact ⊆ ellipsoid E' c'` under center
perturbation and Loewner inflation `(1 + 3δ/4) • E_exact ⪯ E'`. -/
private lemma khachiyan_step_inclusion {n : ℕ} {E_exact E' : Matrix (Fin n) (Fin n) ℝ}
    {c_exact c' : Fin n → ℝ} {l_t η δ : ℝ}
    (hl_pos : 0 < l_t) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 8)
    (hEex_pd : E_exact.PosDef) (hE'_pd : E'.PosDef)
    (hEex_lo : (E_exact - (l_t / 5) • 1).PosSemidef)
    (hE'_lo_ex : (E' - (1 + 3 * δ / 4) • E_exact).PosSemidef)
    (hc'_err : ∀ j : Fin n, |c' j - c_exact j| ≤ η)
    (hη_bound : (5 / l_t) * ((n : ℝ) * η ^ 2) ≤ (δ / 8) ^ 2) :
    Matrix.ellipsoid E_exact c_exact ⊆ Matrix.ellipsoid E' c' := by
  have hEex_inv_le : ((5 / l_t) • (1 : Matrix (Fin n) (Fin n) ℝ) - E_exact⁻¹).PosSemidef := by
    have h := posDef_inv_sub_posSemidef (posDef_smul_one (by positivity : 0 < l_t / 5))
      hEex_pd hEex_lo
    have hinv5 : ((l_t / 5) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (5 / l_t) • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, div_mul_div_comm, mul_comm l_t 5,
        div_self (by positivity), one_smul, Matrix.one_mul]
    rwa [hinv5] at h
  have hE'_inv_le : ((1 + 3 * δ / 4)⁻¹ • E_exact⁻¹ - E'⁻¹).PosSemidef := by
    have hpd_sc : ((1 + 3 * δ / 4) • E_exact).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
      · ext i j
        have h := congrFun (congrFun hEex_pd.isHermitian.eq i) j
        simpa [Matrix.conjTranspose_apply, Matrix.smul_apply] using
          congrArg ((1 + 3 * δ / 4) * ·) h
      · have h := hEex_pd.dotProduct_mulVec_pos hv
        simpa [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
          mul_pos (by positivity : 0 < 1 + 3 * δ / 4) h
    have h := posDef_inv_sub_posSemidef hpd_sc hE'_pd hE'_lo_ex
    have hinv_sc : ((1 + 3 * δ / 4) • E_exact)⁻¹ = (1 + 3 * δ / 4)⁻¹ • E_exact⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, mul_inv_cancel₀ (by positivity), one_smul,
        Matrix.mul_nonsing_inv E_exact
          ((Matrix.isUnit_iff_isUnit_det E_exact).mp hEex_pd.isUnit)]
    rwa [hinv_sc] at h
  set d : Fin n → ℝ := c_exact - c'
  have hd_quad : d ⬝ᵥ (E_exact⁻¹ *ᵥ d) ≤ (δ / 8) ^ 2 := by
    have h1 : d ⬝ᵥ (E_exact⁻¹ *ᵥ d) ≤ (5 / l_t) * (d ⬝ᵥ d) := by
      have hnn := hEex_inv_le.dotProduct_mulVec_nonneg d
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnn
      linarith only [hnn]
    have hdd : d ⬝ᵥ d ≤ (n : ℝ) * η ^ 2 := by
      rw [dotProduct]
      calc ∑ j : Fin n, d j * d j
          ≤ ∑ _j : Fin n, η ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj : |d j| ≤ η := by simpa [d, abs_sub_comm] using hc'_err j
            rw [← sq, ← sq_abs]
            exact sq_le_sq' (by linarith only [abs_nonneg (d j), hj]) hj
        _ = (n : ℝ) * η ^ 2 := by simp
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hdd (by positivity)) hη_bound)
  intro x hx
  have hx_ex := Matrix.mem_ellipsoid.mp hx
  rw [Matrix.mem_ellipsoid]
  have hsplit : x - c' = (x - c_exact) + d := by dsimp only [d]; abel
  have hq1 : (x - c') ⬝ᵥ (E'⁻¹ *ᵥ (x - c')) ≤
      (1 + 3 * δ / 4)⁻¹ * ((x - c') ⬝ᵥ (E_exact⁻¹ *ᵥ (x - c'))) := by
    have hnn := hE'_inv_le.dotProduct_mulVec_nonneg (x - c')
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul] at hnn
    linarith only [hnn]
  have hq2 : (x - c') ⬝ᵥ (E_exact⁻¹ *ᵥ (x - c')) ≤ (1 + δ / 8) ^ 2 := by
    rw [hsplit]
    exact posDef_add_quad_le hEex_pd.inv zero_le_one (by positivity)
      (by simpa using hx_ex) hd_quad
  have hq3 : (1 + δ / 8) ^ 2 ≤ 1 + 3 * δ / 4 := by nlinarith only [hδ_pos, hδ_le]
  calc (x - c') ⬝ᵥ (E'⁻¹ *ᵥ (x - c'))
      ≤ (1 + 3 * δ / 4)⁻¹ * ((x - c') ⬝ᵥ (E_exact⁻¹ *ᵥ (x - c'))) := hq1
    _ ≤ (1 + 3 * δ / 4)⁻¹ * (1 + 3 * δ / 4) :=
        mul_le_mul_of_nonneg_left (le_trans hq2 hq3) (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

/-- One-step volume contraction `vol(E', c') ≤ exp(-1 / (4*(n+1))) * vol(E, c)` for the rounded
central-cut ellipsoid. -/
private lemma khachiyan_step_volume {n : ℕ} (hn : 0 < n) {E E' : Matrix (Fin n) (Fin n) ℝ}
    {c c' av : Fin n → ℝ} (hE_pd : E.PosDef) (hE'_pd : E'.PosDef) (hav_ne : av ≠ 0)
    (hE'_hi_ex : ((1 + 5 * (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) / 4) •
      Matrix.centralCutShape E av - E').PosSemidef) :
    volume (Matrix.ellipsoid E' c') ≤
      ENNReal.ofReal (Real.exp (-1 / (4 * ((n : ℝ) + 1)))) * volume (Matrix.ellipsoid E c) := by
  set E_exact := Matrix.centralCutShape E av
  set c_exact := Matrix.centralCutCenter E c av
  set δ : ℝ := 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hEex_pd : E_exact.PosDef := hE_pd.centralCutShape hav_ne
  have hdet_le : E'.det ≤ (1 + 5 * δ / 4) ^ n * E_exact.det := by
    have hpd_hi : ((1 + 5 * δ / 4) • E_exact).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
      · ext i j
        have h := congrFun (congrFun hEex_pd.isHermitian.eq i) j
        simpa [Matrix.conjTranspose_apply, Matrix.smul_apply] using
          congrArg ((1 + 5 * δ / 4) * ·) h
      · have h := hEex_pd.dotProduct_mulVec_pos hv
        simpa [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
          mul_pos (by positivity : 0 < 1 + 5 * δ / 4) h
    have hd := posDef_det_le_of_posSemidef_sub hE'_pd hpd_hi hE'_hi_ex
    simpa [Matrix.det_smul, Fintype.card_fin] using hd
  have hsqrt_le : √E'.det ≤ Real.exp (1 / (4 * ((n : ℝ) + 1))) * √E_exact.det := by
    have hexp_pow : (1 + 5 * δ / 4) ^ n ≤ Real.exp ((n : ℝ) * (5 * δ / 4)) := by
      calc (1 + 5 * δ / 4) ^ n
          ≤ (Real.exp (5 * δ / 4)) ^ n :=
            pow_le_pow_left₀ (by positivity)
              (by linarith only [Real.add_one_le_exp (5 * δ / 4)]) n
        _ = Real.exp ((n : ℝ) * (5 * δ / 4)) := (Real.exp_nat_mul _ n).symm
    have hexp_bound : (n : ℝ) * (5 * δ / 4) ≤ 2 * (1 / (4 * ((n : ℝ) + 1))) := by
      dsimp only [δ]
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_ne : (n : ℝ) ≠ 0 := by linarith only [hn1_r]
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by linarith only [hn1_r]
      have hrew1 : (n : ℝ) * (5 * (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) / 4) =
          5 / (16 * ((n : ℝ) + 1)) := by
        field_simp [hn_ne, hn1_ne]; ring
      have hrew2 : 2 * (1 / (4 * ((n : ℝ) + 1))) = 8 / (16 * ((n : ℝ) + 1)) := by
        field_simp [hn1_ne]; ring
      rw [hrew1, hrew2]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hsq : E'.det ≤ (Real.exp (1 / (4 * ((n : ℝ) + 1))) * √E_exact.det) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hEex_pd.det_pos.le, ← Real.exp_nat_mul]
      push_cast
      calc E'.det ≤ (1 + 5 * δ / 4) ^ n * E_exact.det := hdet_le
        _ ≤ Real.exp ((n : ℝ) * (5 * δ / 4)) * E_exact.det :=
            mul_le_mul_of_nonneg_right hexp_pow hEex_pd.det_pos.le
        _ ≤ Real.exp (2 * (1 / (4 * ((n : ℝ) + 1)))) * E_exact.det :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_bound) hEex_pd.det_pos.le
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hvol_E' : volume (Matrix.ellipsoid E' c') ≤
      ENNReal.ofReal (Real.exp (1 / (4 * ((n : ℝ) + 1)))) *
        volume (Matrix.ellipsoid E_exact c_exact) := by
    rw [Matrix.volume_ellipsoid hE'_pd c', Matrix.volume_ellipsoid hEex_pd c_exact,
      ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hsqrt_le) le_rfl
  have hvol_cut : volume (Matrix.ellipsoid E_exact c_exact) ≤
      ENNReal.ofReal (Real.exp (-1 / (2 * ((n : ℝ) + 1)))) *
        volume (Matrix.ellipsoid E c) := by
    have hlt := Matrix.volume_ellipsoid_centralCut_lt hE_pd hav_ne c
    rw [Fintype.card_fin] at hlt
    exact hlt.le
  calc volume (Matrix.ellipsoid E' c')
      ≤ ENNReal.ofReal (Real.exp (1 / (4 * ((n : ℝ) + 1)))) *
          volume (Matrix.ellipsoid E_exact c_exact) := hvol_E'
    _ ≤ ENNReal.ofReal (Real.exp (1 / (4 * ((n : ℝ) + 1)))) *
          (ENNReal.ofReal (Real.exp (-1 / (2 * ((n : ℝ) + 1)))) *
            volume (Matrix.ellipsoid E c)) := mul_le_mul' le_rfl hvol_cut
    _ = ENNReal.ofReal (Real.exp (-1 / (4 * ((n : ℝ) + 1)))) *
          volume (Matrix.ellipsoid E c) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 3
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn1_ne]; ring

/-- Coordinate-wise fixed-point rounding error bound `|c' j - c_exact j| ≤ 3 * 8^t / Q`. -/
private lemma khachiyan_step_center_err {n t Q : ℕ} {R s : ℝ} {rInt : ℤ}
    {E : Matrix (Fin n) (Fin n) ℝ} {c av : Fin n → ℝ} {gInt : List ℤ}
    (hn : 0 < n) (hQ_pos : (0 : ℝ) < (Q : ℝ)) (hR_pos : 0 < R)
    (hs_ge_l : R ^ 2 / (8 : ℝ) ^ t ≤ s)
    (hE_pd : E.PosDef) (hE_hi : ((R ^ 2 * (4 : ℝ) ^ t) • 1 - E).PosSemidef)
    (hgInt_eq : ∀ j : Fin n, (gInt.getD j.val 0 : ℝ) = (Q : ℝ) * (E *ᵥ av) j)
    (hrInt_le : (rInt : ℝ) ≤ (Q : ℝ) * √s)
    (hrExact_lt : (Q : ℝ) * √s < (rInt : ℝ) + 1)
    (hrExact_ge2 : (2 : ℝ) ≤ (Q : ℝ) * √s)
    (c' : Fin n → ℝ)
    (hc'_j : ∀ j : Fin n, c' j = c j -
      (((Q : ℤ) * gInt.getD j.val 0 / (((n + 1 : ℕ) : ℤ) * rInt) : ℤ) : ℝ) / (Q : ℝ))
    (hs_eq : s = av ⬝ᵥ (E *ᵥ av)) :
    ∀ j : Fin n, |c' j - Matrix.centralCutCenter E c av j| ≤ 3 * (8 : ℝ) ^ t / (Q : ℝ) := by
  set l_t : ℝ := R ^ 2 / (8 : ℝ) ^ t
  set u_t : ℝ := R ^ 2 * (4 : ℝ) ^ t
  set rExact : ℝ := (Q : ℝ) * √s
  set cDen : ℤ := ((n + 1 : ℕ) : ℤ) * rInt
  have hl_pos : 0 < l_t := by dsimp only [l_t]; positivity
  have hu_pos : 0 < u_t := by dsimp only [u_t]; positivity
  have hs_pos : 0 < s := lt_of_lt_of_le hl_pos hs_ge_l
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrInt_ge_half : rExact / 2 ≤ (rInt : ℝ) := by linarith only [hrExact_lt, hrExact_ge2]
  have hrInt_pos_r : (0 : ℝ) < (rInt : ℝ) := by linarith only [hrInt_ge_half, hrExact_ge2]
  have hrInt_pos : 0 < rInt := by exact_mod_cast hrInt_pos_r
  have hcDen_pos : 0 < cDen := by dsimp only [cDen]; positivity
  intro j
  have hstep_mag : |(E *ᵥ av) j| / √s ≤ √u_t := by
    have hsq := posDef_mulVec_entry_sq_le hE_pd hE_hi av j
    rw [← hs_eq] at hsq
    have hdiv : (|(E *ᵥ av) j| / √s) ^ 2 ≤ (√u_t) ^ 2 := by
      rw [div_pow, sq_abs, Real.sq_sqrt hs_pos.le, Real.sq_sqrt hu_pos.le, div_le_iff₀ hs_pos]
      linarith only [hsq]
    exact le_of_sq_le_sq hdiv (Real.sqrt_nonneg _)
  have hcex_j : Matrix.centralCutCenter E c av j = c j - (E *ᵥ av) j / (((n : ℝ) + 1) * √s) := by
    simp only [Matrix.centralCutCenter, Matrix.centralCutDir, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Fintype.card_fin, ← hs_eq]
    congr 1
    rw [div_eq_inv_mul, mul_inv]
    ring
  have hdiv1 := abs_ediv_sub_div_le_one ((Q : ℤ) * gInt.getD j.val 0) cDen hcDen_pos
  have hQ_g : (((Q : ℤ) * gInt.getD j.val 0 : ℤ) : ℝ) / (cDen : ℝ) / (Q : ℝ) =
      (E *ᵥ av) j * (Q : ℝ) / (((n : ℝ) + 1) * (rInt : ℝ)) := by
    dsimp only [cDen]
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_add,
      Nat.cast_one, hgInt_eq j, div_right_comm, mul_div_cancel_left₀ _ hQ_pos.ne',
      mul_comm (Q : ℝ)]
  have hdiff : c' j - Matrix.centralCutCenter E c av j =
      -((((Q : ℤ) * gInt.getD j.val 0 / cDen : ℤ) : ℝ) -
        (((Q : ℤ) * gInt.getD j.val 0 : ℤ) : ℝ) / (cDen : ℝ)) / (Q : ℝ) +
      ((E *ᵥ av) j / ((n : ℝ) + 1)) * (1 / √s - (Q : ℝ) / (rInt : ℝ)) := by
    rw [hc'_j j, hcex_j]
    have h1 : (((Q : ℤ) * gInt.getD j.val 0 / cDen : ℤ) : ℝ) / (Q : ℝ) =
        ((((Q : ℤ) * gInt.getD j.val 0 / cDen : ℤ) : ℝ) -
          (((Q : ℤ) * gInt.getD j.val 0 : ℤ) : ℝ) / (cDen : ℝ)) / (Q : ℝ) +
        (E *ᵥ av) j * (Q : ℝ) / (((n : ℝ) + 1) * (rInt : ℝ)) := by
      rw [← hQ_g]; ring
    rw [h1, div_mul_eq_div_div, div_mul_eq_div_div]
    ring
  have hterm1 : |-((((Q : ℤ) * gInt.getD j.val 0 / cDen : ℤ) : ℝ) -
      (((Q : ℤ) * gInt.getD j.val 0 : ℤ) : ℝ) / (cDen : ℝ)) / (Q : ℝ)| ≤ 1 / (Q : ℝ) := by
    rw [abs_div, abs_neg, abs_of_pos hQ_pos]
    exact div_le_div_of_nonneg_right hdiv1 hQ_pos.le
  have hterm2 : |((E *ᵥ av) j / ((n : ℝ) + 1)) * (1 / √s - (Q : ℝ) / (rInt : ℝ))| ≤
      2 * (8 : ℝ) ^ t / (Q : ℝ) := by
    have hrew_inv : 1 / √s - (Q : ℝ) / (rInt : ℝ) =
        -((rExact - (rInt : ℝ)) / (√s * (rInt : ℝ))) := by
      dsimp only [rExact]
      have hss : √s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      field_simp [hss, hrInt_pos_r.ne']
      ring
    rw [hrew_inv, abs_mul, abs_neg, abs_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      abs_of_nonneg (sub_nonneg.mpr hrInt_le),
      abs_of_pos (mul_pos (Real.sqrt_pos.mpr hs_pos) hrInt_pos_r)]
    have hdiff1 : rExact - (rInt : ℝ) ≤ 1 := by linarith only [hrExact_lt]
    have hr_ratio : √u_t / √s ≤ (8 : ℝ) ^ t := by
      have hsq_le : (√u_t / √s) ^ 2 ≤ ((8 : ℝ) ^ t) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hu_pos.le, Real.sq_sqrt hs_pos.le, div_le_iff₀ hs_pos]
        have h32 : u_t / l_t = (32 : ℝ) ^ t := by
          dsimp only [u_t, l_t]
          rw [div_div_eq_mul_div, mul_assoc,
            mul_div_cancel_left₀ _ (by positivity : R ^ 2 ≠ 0), ← mul_pow]
          norm_num
        have h32_le : (32 : ℝ) ^ t ≤ ((8 : ℝ) ^ t) ^ 2 := by
          rw [← pow_mul, mul_comm t 2, pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) t
        have : u_t = (32 : ℝ) ^ t * l_t := by rw [← h32, div_mul_cancel₀ _ hl_pos.ne']
        calc u_t = (32 : ℝ) ^ t * l_t := this
          _ ≤ ((8 : ℝ) ^ t) ^ 2 * l_t := mul_le_mul_of_nonneg_right h32_le hl_pos.le
          _ ≤ ((8 : ℝ) ^ t) ^ 2 * s := mul_le_mul_of_nonneg_left hs_ge_l (sq_nonneg _)
      exact le_of_sq_le_sq hsq_le (by positivity)
    have hprod_le : |(E *ᵥ av) j| / ((n : ℝ) + 1) *
        ((rExact - (rInt : ℝ)) / (√s * (rInt : ℝ))) ≤
        |(E *ᵥ av) j| / (√s * (rExact / 2)) := by
      have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [hn1_r]
      have ha1 : |(E *ᵥ av) j| / ((n : ℝ) + 1) ≤ |(E *ᵥ av) j| :=
        div_le_self (abs_nonneg _) hn1_ge1
      have hb1 : (rExact - (rInt : ℝ)) / (√s * (rInt : ℝ)) ≤ 1 / (√s * (rExact / 2)) := by
        have hden_le : √s * (rExact / 2) ≤ √s * (rInt : ℝ) :=
          mul_le_mul_of_nonneg_left hrInt_ge_half (Real.sqrt_nonneg _)
        exact div_le_div₀ zero_le_one hdiff1
          (mul_pos (Real.sqrt_pos.mpr hs_pos) (by linarith only [hrExact_ge2])) hden_le
      calc |(E *ᵥ av) j| / ((n : ℝ) + 1) * ((rExact - (rInt : ℝ)) / (√s * (rInt : ℝ)))
          ≤ |(E *ᵥ av) j| * (1 / (√s * (rExact / 2))) :=
            mul_le_mul ha1 hb1 (by positivity) (abs_nonneg _)
        _ = |(E *ᵥ av) j| / (√s * (rExact / 2)) := by ring
    have hrew2 : |(E *ᵥ av) j| / (√s * (rExact / 2)) =
        2 * ((|(E *ᵥ av) j| / √s) / √s) / (Q : ℝ) := by
      dsimp only [rExact]
      have hss : √s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      field_simp [hss, hQ_pos.ne']
    calc |(E *ᵥ av) j| / ((n : ℝ) + 1) * ((rExact - (rInt : ℝ)) / (√s * (rInt : ℝ)))
        ≤ |(E *ᵥ av) j| / (√s * (rExact / 2)) := hprod_le
      _ = 2 * ((|(E *ᵥ av) j| / √s) / √s) / (Q : ℝ) := hrew2
      _ ≤ 2 * (√u_t / √s) / (Q : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hQ_pos.le
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact div_le_div_of_nonneg_right hstep_mag (Real.sqrt_nonneg _)
      _ ≤ 2 * (8 : ℝ) ^ t / (Q : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hQ_pos.le
          exact mul_le_mul_of_nonneg_left hr_ratio (by norm_num)
  have h1le8 : (1 : ℝ) ≤ (8 : ℝ) ^ t := one_le_pow₀ (by norm_num)
  calc |c' j - Matrix.centralCutCenter E c av j|
      ≤ |-((((Q : ℤ) * gInt.getD j.val 0 / cDen : ℤ) : ℝ) -
          (((Q : ℤ) * gInt.getD j.val 0 : ℤ) : ℝ) / (cDen : ℝ)) / (Q : ℝ)| +
        |((E *ᵥ av) j / ((n : ℝ) + 1)) * (1 / √s - (Q : ℝ) / (rInt : ℝ))| := by
          rw [hdiff]; exact abs_add_le _ _
    _ ≤ 1 / (Q : ℝ) + 2 * (8 : ℝ) ^ t / (Q : ℝ) := add_le_add hterm1 hterm2
    _ ≤ 3 * (8 : ℝ) ^ t / (Q : ℝ) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith only [h1le8]) hQ_pos.le

/-- Numeric inequality justifying center perturbation quadratic form `≤ (δ/8)^2`. -/
private lemma khachiyan_step_center_num {n t rOutBit precBit : ℕ}
    (hn : 0 < n) (hprec : 5 * n + 16 + 9 * t ≤ 2 * precBit) :
    let R : ℝ := ((2 ^ rOutBit : ℕ) : ℝ)
    let Q : ℝ := ((2 ^ precBit : ℕ) : ℝ)
    let δ : ℝ := 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))
    (5 / (R ^ 2 / (8 : ℝ) ^ t)) * ((n : ℝ) * (3 * (8 : ℝ) ^ t / Q) ^ 2) ≤ (δ / 8) ^ 2 := by
  intro R Q δ
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hrew : 5 / (R ^ 2 / (8 : ℝ) ^ t) * ((n : ℝ) * (3 * (8 : ℝ) ^ t / Q) ^ 2) =
      (45 * (n : ℝ) * (512 : ℝ) ^ t) / (R ^ 2 * Q ^ 2) := by
    have h512 : (512 : ℝ) ^ t = (8 : ℝ) ^ t * ((8 : ℝ) ^ t) ^ 2 := by
      rw [← pow_mul, ← pow_add, show (512 : ℝ) = 8 ^ 3 by norm_num, ← pow_mul]
      congr 1; omega
    rw [h512]; field_simp; ring
  have hrhs : (δ / 8) ^ 2 = 1 / ((32 * (n : ℝ) * ((n : ℝ) + 1)) ^ 2) := by
    dsimp only [δ]; field_simp; ring
  rw [hrew, hrhs, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hnat : 45 * n * 512 ^ t * (32 * n * (n + 1)) ^ 2 ≤
      (2 ^ rOutBit) ^ 2 * (2 ^ precBit) ^ 2 := by
    have hn_pow : n + 1 ≤ 2 ^ n := nat_add_one_le_two_pow n
    have hn_pow' : n ≤ 2 ^ n := by omega
    have hpoly : 45 * n * (32 * n * (n + 1)) ^ 2 ≤ 2 ^ (5 * n + 16) := by
      have h1 : 45 * n * (32 * n * (n + 1)) ^ 2 = 46080 * n ^ 3 * (n + 1) ^ 2 := by ring
      rw [h1]
      calc 46080 * n ^ 3 * (n + 1) ^ 2
          ≤ 2 ^ 16 * (2 ^ n) ^ 3 * (2 ^ n) ^ 2 := by
            have ha : 46080 ≤ 2 ^ 16 := by norm_num
            have hb : n ^ 3 ≤ (2 ^ n) ^ 3 := Nat.pow_le_pow_left hn_pow' 3
            have hc : (n + 1) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hn_pow 2
            exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
        _ = 2 ^ (5 * n + 16) := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have htot : 45 * n * 512 ^ t * (32 * n * (n + 1)) ^ 2 ≤ 2 ^ (5 * n + 16 + 9 * t) := by
      calc 45 * n * 512 ^ t * (32 * n * (n + 1)) ^ 2
          = (45 * n * (32 * n * (n + 1)) ^ 2) * 512 ^ t := by ring
        _ ≤ 2 ^ (5 * n + 16) * 512 ^ t := Nat.mul_le_mul_right _ hpoly
        _ = 2 ^ (5 * n + 16 + 9 * t) := by
            rw [show (512 : ℕ) = 2 ^ 9 by norm_num, ← pow_mul, ← pow_add]
    have hQ2 : 2 ^ (5 * n + 16 + 9 * t) ≤ (2 ^ precBit) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans htot (le_trans hQ2 (Nat.le_mul_of_pos_left _ (by positivity)))
  dsimp only [R, Q]; exact_mod_cast hnat

/-- Convert a scaled real bound `|z / 2^p| ≤ (2^r)^2 * 4^k` into an integer `natAbs` bound. -/
private lemma natAbs_le_pow_mat {z : ℤ} {p r k : ℕ}
    (h : |(z : ℝ) / ((2 ^ p : ℕ) : ℝ)| ≤ ((2 ^ r : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ k) :
    z.natAbs ≤ 2 ^ (p + 2 * r + 2 * k) := by
  have hQ_pos : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity
  have h1 : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ) / ((2 ^ p : ℕ) : ℝ)| * ((2 ^ p : ℕ) : ℝ) := by
    rw [abs_div, abs_of_pos hQ_pos, div_mul_cancel₀ _ hQ_pos.ne', ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
  have h2 : ((2 ^ r : ℕ) : ℝ) ^ 2 * (4 : ℝ) ^ k * ((2 ^ p : ℕ) : ℝ) =
      ((2 ^ (p + 2 * r + 2 * k) : ℕ) : ℝ) := by
    have hnat : (2 ^ r) ^ 2 * 4 ^ k * 2 ^ p = 2 ^ (p + 2 * r + 2 * k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1; omega
    exact_mod_cast hnat
  have hcast : ((z.natAbs : ℕ) : ℝ) ≤ ((2 ^ (p + 2 * r + 2 * k) : ℕ) : ℝ) := by
    rw [h1, ← h2]
    exact mul_le_mul_of_nonneg_right h hQ_pos.le
  exact_mod_cast hcast

/-- Convert a scaled real bound `|z / 2^p| ≤ 2^r * 2^k` into an integer `natAbs` bound. -/
private lemma natAbs_le_pow_vec {z : ℤ} {p r k : ℕ}
    (h : |(z : ℝ) / ((2 ^ p : ℕ) : ℝ)| ≤ ((2 ^ r : ℕ) : ℝ) * (2 : ℝ) ^ k) :
    z.natAbs ≤ 2 ^ (p + r + k) := by
  have hQ_pos : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity
  have h1 : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ) / ((2 ^ p : ℕ) : ℝ)| * ((2 ^ p : ℕ) : ℝ) := by
    rw [abs_div, abs_of_pos hQ_pos, div_mul_cancel₀ _ hQ_pos.ne', ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
  have h2 : ((2 ^ r : ℕ) : ℝ) * (2 : ℝ) ^ k * ((2 ^ p : ℕ) : ℝ) =
      ((2 ^ (p + r + k) : ℕ) : ℝ) := by
    have hnat : 2 ^ r * 2 ^ k * 2 ^ p = 2 ^ (p + r + k) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    exact_mod_cast hnat
  have hcast : ((z.natAbs : ℕ) : ℝ) ≤ ((2 ^ (p + r + k) : ℕ) : ℝ) := by
    rw [h1, ← h2]
    exact mul_le_mul_of_nonneg_right h hQ_pos.le
  exact_mod_cast hcast

/-- Convert an integer `natAbs` bound `z.natAbs ≤ 2^(p + r + k)` into `|z / 2^p| ≤ 2^r * 2^k`. -/
private lemma abs_div_le_pow_vec {z : ℤ} {p r k : ℕ}
    (h : z.natAbs ≤ 2 ^ (p + r + k)) :
    |(z : ℝ) / ((2 ^ p : ℕ) : ℝ)| ≤ ((2 ^ r : ℕ) : ℝ) * (2 : ℝ) ^ k := by
  have hQ_pos : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) := by positivity
  rw [abs_div, abs_of_pos hQ_pos, div_le_iff₀ hQ_pos, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast]
  have h2 : ((2 ^ r : ℕ) : ℝ) * (2 : ℝ) ^ k * ((2 ^ p : ℕ) : ℝ) =
      ((2 ^ (p + r + k) : ℕ) : ℝ) := by
    have hnat : 2 ^ r * 2 ^ k * 2 ^ p = 2 ^ (p + r + k) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    exact_mod_cast hnat
  rw [h2]
  exact_mod_cast h

/-- Entrywise fixed-point rounding error bound `|E' i j - ((1 + δ) • E_exact) i j| ≤ 1 / Q`. -/
private lemma khachiyan_step_mat_err {n Q : ℕ} {sInt : ℤ} {st : EllipIntState}
    {av : Fin n → ℝ} {gInt : List ℤ}
    (hn : 0 < n) (hQ_pos : (0 : ℝ) < (Q : ℝ)) (hsInt_pos : 0 < sInt) (hav_ne : av ≠ 0)
    (hE_pd : (stateMat n Q st).PosDef)
    (hgInt_eq : ∀ i : Fin n, (gInt.getD i.val 0 : ℝ) = (Q : ℝ) * (stateMat n Q st *ᵥ av) i)
    (hsInt_eq : (sInt : ℝ) = (Q : ℝ) * (av ⬝ᵥ (stateMat n Q st *ᵥ av)))
    (mNext : List (List ℤ))
    (hmNext_eq : mNext =
      if n = 1 then [[(9 * (st.mat.getD 0 []).getD 0 0) / 32]]
      else
        let nZ : ℤ := (n : ℤ)
        let cNum : ℤ := (4 * nZ * (nZ + 1) + 1) * nZ
        let den : ℤ := 4 * (nZ + 1) * (nZ * nZ - 1) * (nZ + 1) * sInt
        (List.range n).map fun i ↦
          (List.range n).map fun j ↦
            let entry := (st.mat.getD i []).getD j 0
            let numer := cNum * ((nZ + 1) * sInt * entry - 2 * gInt.getD i 0 * gInt.getD j 0)
            numer / den) :
    ∀ i j : Fin n,
      |(((mNext.getD i.val []).getD j.val 0 : ℤ) : ℝ) / (Q : ℝ) -
        ((1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) •
          Matrix.centralCutShape (stateMat n Q st) av) i j| ≤ 1 / (Q : ℝ) := by
  set E := stateMat n Q st
  set s : ℝ := av ⬝ᵥ (E *ᵥ av)
  set δ : ℝ := 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))
  have hs_pos : 0 < s := by simpa [s, star_trivial] using hE_pd.dotProduct_mulVec_pos hav_ne
  intro i j
  rw [hmNext_eq]
  split_ifs with hn1
  · have hi0 : i.val = 0 := by omega
    have hj0 : j.val = 0 := by omega
    have hcard1 : Fintype.card (Fin n) = 1 := by rw [Fintype.card_fin]; exact hn1
    have hEex1 : Matrix.centralCutShape E av = (1 / 4 : ℝ) • E :=
      Matrix.centralCutShape_of_card_eq_one hE_pd hav_ne hcard1
    have hδ1 : (1 + δ) * (1 / 4 : ℝ) = 9 / 32 := by
      dsimp only [δ]; rw [hn1]; norm_num
    have hget : ([[(9 * (st.mat.getD 0 []).getD 0 0) / 32]].getD i.val []).getD j.val 0 =
        (9 * (st.mat.getD i.val []).getD j.val 0) / 32 := by
      rw [hi0, hj0]; rfl
    rw [hget, hEex1, smul_smul, hδ1, Matrix.smul_apply, smul_eq_mul]
    set m0 : ℤ := (st.mat.getD i.val []).getD j.val 0
    have hdiv := abs_ediv_sub_div_le_one (9 * m0) 32 (by norm_num)
    have hrew : (((9 * m0 / 32 : ℤ) : ℝ) / (Q : ℝ)) -
        (9 / 32 : ℝ) * ((m0 : ℝ) / (Q : ℝ)) =
        (((9 * m0 / 32 : ℤ) : ℝ) - ((9 * m0 : ℤ) : ℝ) / (32 : ℝ)) / (Q : ℝ) := by
      push_cast; ring
    dsimp only [E]
    rw [stateMat_apply, hrew, abs_div, abs_of_pos hQ_pos]
    exact div_le_div_of_nonneg_right (by simpa using hdiv) hQ_pos.le
  · have hn2 : 2 ≤ n := by omega
    have hcard2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn2
    have hEex2 := Matrix.centralCutShape_of_two_le_card E av hcard2
    rw [Fintype.card_fin] at hEex2
    have hget : (((List.range n).map fun i' ↦
        (List.range n).map fun j' ↦
          let nZ : ℤ := (n : ℤ)
          let cNum : ℤ := (4 * nZ * (nZ + 1) + 1) * nZ
          let den : ℤ := 4 * (nZ + 1) * (nZ * nZ - 1) * (nZ + 1) * sInt
          let entry := (st.mat.getD i' []).getD j' 0
          let numer := cNum * ((nZ + 1) * sInt * entry - 2 * gInt.getD i' 0 * gInt.getD j' 0)
          numer / den).getD i.val []).getD j.val 0 =
        let nZ : ℤ := (n : ℤ)
        let cNum : ℤ := (4 * nZ * (nZ + 1) + 1) * nZ
        let den : ℤ := 4 * (nZ + 1) * (nZ * nZ - 1) * (nZ + 1) * sInt
        let entry := (st.mat.getD i.val []).getD j.val 0
        let numer := cNum * ((nZ + 1) * sInt * entry - 2 * gInt.getD i.val 0 * gInt.getD j.val 0)
        numer / den := by
      simp [List.getD_eq_getElem?_getD, i.isLt, j.isLt]
    rw [hget]
    set nZ : ℤ := (n : ℤ)
    set cNum : ℤ := (4 * nZ * (nZ + 1) + 1) * nZ
    set den : ℤ := 4 * (nZ + 1) * (nZ * nZ - 1) * (nZ + 1) * sInt
    set entry : ℤ := (st.mat.getD i.val []).getD j.val 0
    set numer : ℤ := cNum * ((nZ + 1) * sInt * entry - 2 * gInt.getD i.val 0 * gInt.getD j.val 0)
    have hden_pos : 0 < den := by
      have hnn2 : (2 : ℤ) ≤ nZ := by dsimp only [nZ]; exact_mod_cast hn2
      have hsq : 0 < nZ * nZ - 1 := by nlinarith only [hnn2]
      have hn1z : 0 < nZ + 1 := by omega
      dsimp only [den]
      positivity
    have hdiv := abs_ediv_sub_div_le_one numer den hden_pos
    have hexact_eq : ((1 + δ) • Matrix.centralCutShape E av) i j =
        ((numer : ℝ) / (den : ℝ)) / (Q : ℝ) := by
      have hdir_i : Matrix.centralCutDir E av i = (E *ᵥ av) i / √s := by
        simp [Matrix.centralCutDir, s, div_eq_inv_mul]
      have hdir_j : Matrix.centralCutDir E av j = (E *ᵥ av) j / √s := by
        simp [Matrix.centralCutDir, s, div_eq_inv_mul]
      have hE_ij : E i j = (entry : ℝ) / (Q : ℝ) := rfl
      have hgi : (E *ᵥ av) i = (gInt.getD i.val 0 : ℝ) / (Q : ℝ) := by
        rw [hgInt_eq i]; field_simp
      have hgj : (E *ᵥ av) j = (gInt.getD j.val 0 : ℝ) / (Q : ℝ) := by
        rw [hgInt_eq j]; field_simp
      have hs_r : s = (sInt : ℝ) / (Q : ℝ) := by
        rw [hsInt_eq]; field_simp
      have hsqrt_sq : √s * √s = s := Real.mul_self_sqrt hs_pos.le
      have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hn2_ne : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith only [hn2_r]
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by linarith only [hn2_r]
      have hn_ne : (n : ℝ) ≠ 0 := by linarith only [hn2_r]
      have hsInt_ne : (sInt : ℝ) ≠ 0 := by exact_mod_cast hsInt_pos.ne'
      have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
      simp only [Matrix.smul_apply, smul_eq_mul, hEex2, Matrix.sub_apply,
        Matrix.vecMulVec_apply, hdir_i, hdir_j, hE_ij, δ]
      have hprod : (E *ᵥ av) i / √s * ((E *ᵥ av) j / √s) = (E *ᵥ av) i * (E *ᵥ av) j / s := by
        rw [div_mul_div_comm, hsqrt_sq]
      rw [hprod, hgi, hgj, hs_r]
      dsimp only [numer, den, cNum, nZ]
      push_cast
      field_simp [hn2_ne, hn1_ne, hn_ne, hsInt_ne, hQ_pos.ne', hden_ne]
    rw [hexact_eq, ← sub_div, abs_div, abs_of_pos hQ_pos]
    exact div_le_div_of_nonneg_right hdiv hQ_pos.le

/-- Single iteration of fixed-point `2^p`-scaled Khachiyan preserves `KhachiyanInv`. -/
theorem khachiyanInv_step (P : IntLPIneq) (hn : 0 < P.numCols) (t : ℕ)
    (ht : t < (mkEllipParams P.numRows P.numCols P.maxAbs).numIters)
    (st : EllipIntState) (hinv : KhachiyanInv P t st) :
    KhachiyanInv P (t + 1) (khachiyanStep (mkKhachiyanCtx P) st) := by
  set n := P.numCols
  set ep := mkEllipParams P.numRows n P.maxAbs
  set Q := 2 ^ ep.precBit
  set R : ℝ := ((2 ^ ep.rOutBit : ℕ) : ℝ)
  set ctx := mkKhachiyanCtx P
  have hctx_p : ctx.prog = P := rfl
  have hQ_eq : ctx.scaleQ = Q := twoPowUnary_eq ep.precBit
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  rcases hinv with ⟨hlen_m, hlen_r, hlen_c, hsym_m, hm_bd, hc_bd, hfound_t, hfound_f⟩
  change ∀ i j : Fin n, ((st.mat.getD i.val []).getD j.val 0).natAbs ≤
    2 ^ (ep.precBit + 2 * ep.rOutBit + 2 * t) at hm_bd
  change ∀ j : Fin n, (st.center.getD j.val 0).natAbs ≤
    2 ^ (ep.precBit + ep.rOutBit + t + 3) at hc_bd
  change (khachiyanStep ctx st).mat.length = n ∧
    (∀ row ∈ (khachiyanStep ctx st).mat, row.length = n) ∧
    (khachiyanStep ctx st).center.length = n ∧
    (∀ i j : Fin n, ((khachiyanStep ctx st).mat.getD i.val []).getD j.val 0 =
      ((khachiyanStep ctx st).mat.getD j.val []).getD i.val 0) ∧
    (∀ i j : Fin n, (((khachiyanStep ctx st).mat.getD i.val []).getD j.val 0).natAbs ≤
      2 ^ (ep.precBit + 2 * ep.rOutBit + 2 * (t + 1))) ∧
    (∀ j : Fin n, ((khachiyanStep ctx st).center.getD j.val 0).natAbs ≤
      2 ^ (ep.precBit + ep.rOutBit + (t + 1) + 3)) ∧
    ((khachiyanStep ctx st).found = true → (perturbedPolytope P.toMatrix P.toRhs ep).Nonempty) ∧
    ((khachiyanStep ctx st).found = false →
      perturbedPolytope P.toMatrix P.toRhs ep ⊆
        Matrix.ellipsoid (stateMat n Q (khachiyanStep ctx st))
          (stateCenter n Q (khachiyanStep ctx st)) ∧
      (stateMat n Q (khachiyanStep ctx st) - (R ^ 2 / (8 : ℝ) ^ (t + 1)) •
        (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      ((R ^ 2 * (4 : ℝ) ^ (t + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ) -
        stateMat n Q (khachiyanStep ctx st)).PosSemidef ∧
      ((perturbedPolytope P.toMatrix P.toRhs ep).Nonempty →
        volume (Matrix.ellipsoid (stateMat n Q (khachiyanStep ctx st))
          (stateCenter n Q (khachiyanStep ctx st))) ≤
          ENNReal.ofReal (Real.exp (-((t + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1)))) *
            volume (Matrix.ellipsoid ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0)))
  cases hf : st.found with
  | true =>
    rw [khachiyanStep_of_found_true hf]
    refine ⟨hlen_m, hlen_r, hlen_c, hsym_m, ?_, ?_, hfound_t, fun h ↦ by simp [hf] at h⟩
    · intro i j
      exact le_trans (hm_bd i j) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · intro j
      exact le_trans (hc_bd j) (Nat.pow_le_pow_right (by norm_num) (by omega))
  | false =>
    have hsep := intSeparate_spec P st
    dsimp only at hsep
    change match intSeparate ctx st.center with
      | none => stateCenter n Q st ∈ perturbedPolytope P.toMatrix P.toRhs ep
      | some a =>
        if a.isEmpty then perturbedPolytope P.toMatrix P.toRhs ep = ∅
        else
          a.length = n ∧
          let av : Fin n → ℝ := fun j ↦ (a.getD j.val 0 : ℝ)
          av ≠ 0 ∧ (∀ j : Fin n, |a.getD j.val 0| ≤ (max P.maxAbs 1 : ℤ)) ∧
          ∀ x ∈ perturbedPolytope P.toMatrix P.toRhs ep,
            av ⬝ᵥ x < av ⬝ᵥ stateCenter n Q st at hsep
    obtain ⟨hP_sub, hE_lo, hE_hi, hVol⟩ := hfound_f hf
    change perturbedPolytope P.toMatrix P.toRhs ep ⊆
      Matrix.ellipsoid (stateMat n Q st) (stateCenter n Q st) at hP_sub
    change (stateMat n Q st - (R ^ 2 / (8 : ℝ) ^ t) •
      (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef at hE_lo
    change ((R ^ 2 * (4 : ℝ) ^ t) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      stateMat n Q st).PosSemidef at hE_hi
    change (perturbedPolytope P.toMatrix P.toRhs ep).Nonempty →
      volume (Matrix.ellipsoid (stateMat n Q st) (stateCenter n Q st)) ≤
        ENNReal.ofReal (Real.exp (-(t : ℝ) / (4 * ((n : ℝ) + 1)))) *
          volume (Matrix.ellipsoid ((R ^ 2) •
            (1 : Matrix (Fin n) (Fin n) ℝ)) 0) at hVol
    cases hsep_eq : intSeparate ctx st.center with
    | none =>
      rw [khachiyanStep_of_sep_none hf hsep_eq]
      rw [hsep_eq] at hsep
      refine ⟨hlen_m, hlen_r, hlen_c, hsym_m, ?_, ?_, fun _ ↦ ⟨_, hsep⟩, fun h ↦ by simp at h⟩
      · intro i j
        exact le_trans (hm_bd i j) (Nat.pow_le_pow_right (by norm_num) (by omega))
      · intro j
        exact le_trans (hc_bd j) (Nat.pow_le_pow_right (by norm_num) (by omega))
    | some a =>
      rw [khachiyanStep_of_sep_some hf hsep_eq]
      simp only [hctx_p, hQ_eq]
      rw [hsep_eq] at hsep
      cases ha_empty : a.isEmpty with
      | true =>
        simp only [ha_empty, ↓reduceIte] at hsep ⊢
        refine ⟨hlen_m, hlen_r, hlen_c, hsym_m, ?_, ?_, fun h ↦ by simp [hf] at h, fun _ ↦ ?_⟩
        · intro i j
          exact le_trans (hm_bd i j) (Nat.pow_le_pow_right (by norm_num) (by omega))
        · intro j
          exact le_trans (hc_bd j) (Nat.pow_le_pow_right (by norm_num) (by omega))
        · refine ⟨by rw [hsep]; exact Set.empty_subset _, ?_, ?_,
            fun hne ↦ absurd hne (by rw [hsep]; exact Set.not_nonempty_empty)⟩
          · have hdiff : (stateMat n Q st - (R ^ 2 / (8 : ℝ) ^ (t + 1)) • 1) =
                (stateMat n Q st - (R ^ 2 / (8 : ℝ) ^ t) • 1) +
                  (R ^ 2 / (8 : ℝ) ^ t - R ^ 2 / (8 : ℝ) ^ (t + 1)) • 1 := by
              rw [sub_smul]; abel
            rw [hdiff]
            refine hE_lo.add (posSemidef_smul_one_nonneg ?_)
            have hle : (8 : ℝ) ^ t ≤ (8 : ℝ) ^ (t + 1) :=
              pow_le_pow_right₀ (by norm_num) (Nat.le_succ t)
            have : R ^ 2 / (8 : ℝ) ^ (t + 1) ≤ R ^ 2 / (8 : ℝ) ^ t :=
              div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) hle
            linarith
          · have hdiff : ((R ^ 2 * (4 : ℝ) ^ (t + 1)) • 1 - stateMat n Q st) =
                ((R ^ 2 * (4 : ℝ) ^ (t + 1) - R ^ 2 * (4 : ℝ) ^ t) • 1) +
                  ((R ^ 2 * (4 : ℝ) ^ t) • 1 - stateMat n Q st) := by
              rw [sub_smul]; abel
            rw [hdiff]
            refine (posSemidef_smul_one_nonneg ?_).add hE_hi
            have hle : (4 : ℝ) ^ t ≤ (4 : ℝ) ^ (t + 1) :=
              pow_le_pow_right₀ (by norm_num) (Nat.le_succ t)
            nlinarith [sq_nonneg R]
      | false =>
        simp only [ha_empty, Bool.false_eq_true, ↓reduceIte] at hsep ⊢
        rcases hsep with ⟨ha_len, hav_ne, _, hsep_cut⟩
        set E := stateMat n Q st
        set c := stateCenter n Q st
        set av : Fin n → ℝ := fun j ↦ (a.getD j.val 0 : ℝ)
        set l_t : ℝ := R ^ 2 / (8 : ℝ) ^ t
        set u_t : ℝ := R ^ 2 * (4 : ℝ) ^ t
        have hl_pos : 0 < l_t := by dsimp only [l_t]; positivity
        have hu_pos : 0 < u_t := by dsimp only [u_t]; positivity
        have hE_pd : E.PosDef := posDef_of_lower_smul_one hl_pos hE_lo
        set gInt := intMatVecList n st.mat a
        set sInt := intDotList n a gInt
        have hgInt_eq : ∀ i : Fin n, (gInt.getD i.val 0 : ℝ) = (Q : ℝ) * (E *ᵥ av) i := by
          intro i
          rw [intMatVecList_getD, intDotList_eq, mulVec, dotProduct, dotProduct]
          simp only [E, stateMat_apply, av, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp
        have hsInt_eq : (sInt : ℝ) = (Q : ℝ) * (av ⬝ᵥ (E *ᵥ av)) := by
          dsimp only [sInt]
          rw [intDotList_eq, dotProduct, dotProduct]
          simp only [av, Int.cast_sum, Int.cast_mul, hgInt_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        have hav_sq_ge1 : (1 : ℝ) ≤ av ⬝ᵥ av := by
          obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hav_ne
          have hj₀_int : a.getD j₀.val 0 ≠ 0 := by
            intro h0
            apply hj₀
            simp only [av, h0, Int.cast_zero, Pi.zero_apply]
          have hj₀_sq : (1 : ℝ) ≤ (av j₀) * (av j₀) := by
            have h1 : (1 : ℤ) ≤ (a.getD j₀.val 0) * (a.getD j₀.val 0) := by
              rcases lt_or_gt_of_ne hj₀_int with hneg | hpos <;> nlinarith
            dsimp only [av]
            exact_mod_cast h1
          rw [dotProduct]
          exact le_trans hj₀_sq (Finset.single_le_sum
            (f := fun j : Fin n ↦ av j * av j) (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ j₀))
        set s : ℝ := av ⬝ᵥ (E *ᵥ av)
        have hs_ge_l : l_t ≤ s := by
          have h1 : 0 ≤ av ⬝ᵥ ((E - l_t • 1) *ᵥ av) := by
            simpa [star_trivial] using hE_lo.dotProduct_mulVec_nonneg av
          simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
            dotProduct_smul, smul_eq_mul] at h1
          have h2 : l_t * 1 ≤ l_t * (av ⬝ᵥ av) := mul_le_mul_of_nonneg_left hav_sq_ge1 hl_pos.le
          linarith
        have hs_pos : 0 < s := lt_of_lt_of_le hl_pos hs_ge_l
        have hprec_eq : ep.precBit = 5 * ep.numIters + 6 * ep.rOutBit + 6 * n + 40 + ep.epsBit :=
          rfl
        clear hctx_p hQ_eq hsep_eq hfound_f
        clear_value ctx ep
        have h8t_le_Q : (4 : ℝ) * (8 : ℝ) ^ t ≤ (Q : ℝ) := by
          have hnat : 4 * 8 ^ t ≤ 2 ^ ep.precBit := by
            have h1 : 4 * 8 ^ t = 2 ^ (3 * t + 2) := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, show (8 : ℕ) = 2 ^ 3 by norm_num,
                ← pow_mul, ← pow_add]
              congr 1; omega
            rw [h1]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast hnat
        have hR_ge1 : (1 : ℝ) ≤ R := by
          dsimp only [R]; exact_mod_cast Nat.one_le_two_pow
        have hsInt_ge4 : (4 : ℝ) ≤ (sInt : ℝ) := by
          rw [hsInt_eq]
          have h1 : (Q : ℝ) * l_t ≤ (Q : ℝ) * s := mul_le_mul_of_nonneg_left hs_ge_l hQ_pos.le
          have h2 : (4 : ℝ) ≤ (Q : ℝ) * l_t := by
            dsimp only [l_t]
            rw [mul_div_assoc', le_div_iff₀ (by positivity)]
            have hR2 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
            nlinarith
          linarith
        have hsInt_pos : 0 < sInt := by
          have : (0 : ℝ) < (sInt : ℝ) := by linarith
          exact_mod_cast this
        set rInt : ℤ := ((sInt.toNat * Q).sqrt : ℤ)
        set rExact : ℝ := (Q : ℝ) * √s
        have hsInt_toNat : (sInt.toNat : ℝ) = (sInt : ℝ) := by
          have hnn : 0 ≤ sInt := hsInt_pos.le
          exact_mod_cast Int.toNat_of_nonneg hnn
        have hrExact_sq : rExact ^ 2 = ((sInt.toNat * Q : ℕ) : ℝ) := by
          dsimp only [rExact]
          rw [mul_pow, Real.sq_sqrt hs_pos.le, Nat.cast_mul, hsInt_toNat, hsInt_eq]
          ring
        have hr_bds :=
          sqrt_int_bounds (sInt.toNat * Q) (by dsimp only [rExact]; positivity) hrExact_sq
        have hrInt_le : (rInt : ℝ) ≤ rExact := hr_bds.1
        have hrExact_lt : rExact < (rInt : ℝ) + 1 := hr_bds.2
        clear_value rInt
        have hrExact_ge2 : (2 : ℝ) ≤ rExact := by
          have h1 : (4 : ℝ) ≤ rExact ^ 2 := by
            rw [hrExact_sq, Nat.cast_mul, hsInt_toNat]
            have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.one_le_two_pow
            calc (4 : ℝ) = 4 * 1 := (mul_one 4).symm
              _ ≤ (sInt : ℝ) * (Q : ℝ) :=
                mul_le_mul hsInt_ge4 hQ1 zero_le_one (by linarith only [hsInt_ge4])
          have hrExact_nn : 0 ≤ rExact := by dsimp only [rExact]; positivity
          nlinarith only [h1, hrExact_nn]
        have hrInt_ge_half : rExact / 2 ≤ (rInt : ℝ) := by linarith only [hrExact_lt, hrExact_ge2]
        have hrInt_pos_r : (0 : ℝ) < (rInt : ℝ) := by linarith only [hrInt_ge_half, hrExact_ge2]
        have hrInt_pos : 0 < rInt := by exact_mod_cast hrInt_pos_r
        have hnot_s : ¬ (sInt ≤ 0) := not_le.mpr hsInt_pos
        have hnot_r : ¬ (rInt ≤ 0) := not_le.mpr hrInt_pos
        simp only [hnot_s, hnot_r, ↓reduceIte]
        set cDen : ℤ := ((n + 1 : ℕ) : ℤ) * rInt
        set cNext : List ℤ := (List.range n).map fun j ↦
          st.center.getD j 0 - ((Q : ℤ) * gInt.getD j 0) / cDen
        set mNext : List (List ℤ) :=
          if n = 1 then
            [[(9 * (st.mat.getD 0 []).getD 0 0) / 32]]
          else
            let nZ : ℤ := (n : ℤ)
            let cNum : ℤ := (4 * nZ * (nZ + 1) + 1) * nZ
            let den : ℤ := 4 * (nZ + 1) * (nZ * nZ - 1) * (nZ + 1) * sInt
            (List.range n).map fun i ↦
              (List.range n).map fun j ↦
                let entry := (st.mat.getD i []).getD j 0
                let numer := cNum * ((nZ + 1) * sInt * entry -
                  2 * gInt.getD i 0 * gInt.getD j 0)
                numer / den
        set st' : EllipIntState := ⟨mNext, cNext, false⟩
        set E' := stateMat n Q st'
        set c' := stateCenter n Q st'
        set E_exact := Matrix.centralCutShape E av
        set c_exact := Matrix.centralCutCenter E c av
        set δ : ℝ := 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))
        have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
        have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hδ_le : δ ≤ 1 / 8 := by
          dsimp only [δ]
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
          nlinarith only [hn1_r]
        have hloewner_exact := centralCutShape_loewner_bounds hl_pos hav_ne hE_lo
        have hEex_lo : (E_exact - (l_t / 5) • 1).PosSemidef := hloewner_exact.1
        have hEex_hi : ((4 / 3 : ℝ) • E - E_exact).PosSemidef := hloewner_exact.2
        have hEex_pd : E_exact.PosDef := hE_pd.centralCutShape hav_ne
        -- Lengths & symmetry of `st'`
        have hmNext_len : mNext.length = n := by
          dsimp only [mNext]
          split_ifs with h1
          · simp [h1]
          · simp
        have hmNext_rows : ∀ row ∈ mNext, row.length = n := by
          intro row hrow
          dsimp only [mNext] at hrow
          split_ifs at hrow with h1
          · simp only [List.mem_singleton] at hrow
            subst hrow; simp [h1]
          · simp only [List.mem_map, List.mem_range] at hrow
            rcases hrow with ⟨_, _, rfl⟩
            simp
        have hcNext_len : cNext.length = n := by simp [cNext]
        have hmNext_symm : ∀ i j : Fin n,
            (mNext.getD i.val []).getD j.val 0 = (mNext.getD j.val []).getD i.val 0 := by
          intro i j
          dsimp only [mNext]
          split_ifs with h1
          · have hi0 : i.val = 0 := by omega
            have hj0 : j.val = 0 := by omega
            rw [hi0, hj0]
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range i.isLt, List.getElem?_range j.isLt,
              Option.map_some, Option.getD_some]
            have hsym_ij := hsym_m i j
            simp only [List.getD_eq_getElem?_getD] at hsym_ij
            rw [hsym_ij]
            congr 1; ring
        have hE'_herm : E'.IsHermitian := by
          ext i j
          simp only [E', stateMat_apply, Matrix.conjTranspose_apply, star_trivial, st']
          rw [hmNext_symm j i]
        -- Entrywise rounding error `|E' i j - ((1 + δ) • E_exact) i j| ≤ 1 / Q`
        have hE'_err : ∀ i j : Fin n, |E' i j - ((1 + δ) • E_exact) i j| ≤ 1 / (Q : ℝ) :=
          khachiyan_step_mat_err hn hQ_pos hsInt_pos hav_ne hE_pd hgInt_eq hsInt_eq mNext rfl
        -- Loewner sandwich `(1 + 3δ/4) • E_exact ⪯ E' ⪯ (1 + 5δ/4) • E_exact`
        have hnQ_le : (n : ℝ) * (1 / (Q : ℝ)) ≤ (δ / 4) * (l_t / 5) := by
          have hrew : (δ / 4) * (l_t / 5) =
              R ^ 2 / (80 * (n : ℝ) * ((n : ℝ) + 1) * (8 : ℝ) ^ t) := by
            dsimp only [δ, l_t]
            rw [div_div, div_div, div_mul_div_comm, one_mul]
            congr 1; ring
          rw [mul_one_div, hrew, div_le_div_iff₀ hQ_pos (by positivity)]
          have hnat : 80 * n ^ 2 * (n + 1) * 8 ^ t ≤ Q * (2 ^ ep.rOutBit) ^ 2 := by
            have hn_pow : n + 1 ≤ 2 ^ n := nat_add_one_le_two_pow n
            have hn_pow' : n ≤ 2 ^ n := by omega
            have h1 : 80 * n ^ 2 * (n + 1) ≤ 128 * (2 ^ n) ^ 3 := by
              calc 80 * n ^ 2 * (n + 1)
                  ≤ 128 * (2 ^ n) ^ 2 * 2 ^ n := by
                    have hsq : n ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hn_pow' 2
                    have h80 : 80 * n ^ 2 ≤ 128 * (2 ^ n) ^ 2 :=
                      Nat.mul_le_mul (by norm_num) hsq
                    exact Nat.mul_le_mul h80 hn_pow
                _ = 128 * (2 ^ n) ^ 3 := by ring
            have h2 : 80 * n ^ 2 * (n + 1) * 8 ^ t ≤ 2 ^ (3 * n + 7 + 3 * t) := by
              calc 80 * n ^ 2 * (n + 1) * 8 ^ t
                  ≤ (128 * (2 ^ n) ^ 3) * 8 ^ t := Nat.mul_le_mul_right _ h1
                _ = 2 ^ (3 * n + 7 + 3 * t) := by
                    rw [show (128 : ℕ) = 2 ^ 7 by norm_num,
                      show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, ← pow_add,
                      ← pow_add]
                    congr 1; omega
            have h3 : 2 ^ (3 * n + 7 + 3 * t) ≤ 2 ^ ep.precBit :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have h4 : Q ≤ Q * (2 ^ ep.rOutBit) ^ 2 :=
              Nat.le_mul_of_pos_right Q (by positivity)
            exact le_trans h2 (le_trans h3 h4)
          have hnat_r : (80 : ℝ) * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * (8 : ℝ) ^ t ≤
              (Q : ℝ) * R ^ 2 := by
            dsimp only [R]; exact_mod_cast hnat
          have hlhs : (n : ℝ) * (80 * (n : ℝ) * ((n : ℝ) + 1) * (8 : ℝ) ^ t) =
              80 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * (8 : ℝ) ^ t := by ring
          have hrhs : R ^ 2 * (Q : ℝ) = (Q : ℝ) * R ^ 2 := mul_comm _ _
          linarith only [hnat_r, hlhs, hrhs]
        obtain ⟨hE'_lo_ex, hE'_hi_ex, hE'_lo_next, hE'_pd, hE'_hi_next⟩ :=
          khachiyan_step_loewner hQ_pos hR_pos hδ_pos hδ_le hE_pd hEex_pd hE'_herm
            hE_hi hEex_lo hEex_hi hE'_err hnQ_le
        -- Center error bound `|c' j - c_exact j| ≤ 3 * 8^t / Q`
        have hstep_mag : ∀ j : Fin n, |(E *ᵥ av) j| / √s ≤ √u_t := by
          intro j
          have hsq := posDef_mulVec_entry_sq_le hE_pd hE_hi av j
          have hdiv : (|(E *ᵥ av) j| / √s) ^ 2 ≤ (√u_t) ^ 2 := by
            rw [div_pow, sq_abs, Real.sq_sqrt hs_pos.le, Real.sq_sqrt hu_pos.le,
              div_le_iff₀ hs_pos]
            linarith only [hsq]
          exact le_of_sq_le_sq hdiv (Real.sqrt_nonneg _)
        have hc'_err : ∀ j : Fin n, |c' j - c_exact j| ≤ 3 * (8 : ℝ) ^ t / (Q : ℝ) :=
          khachiyan_step_center_err hn hQ_pos hR_pos hs_ge_l hE_pd hE_hi hgInt_eq
            hrInt_le hrExact_lt hrExact_ge2 c'
            (fun j ↦ by
              simp only [c', stateCenter_apply, st', cNext, c, cDen, List.getD_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
                Int.cast_sub, sub_div]) rfl
        -- Ellipsoid inclusion `P_ε ⊆ ellipsoid E' c'`
        have hP_sub_next : perturbedPolytope P.toMatrix P.toRhs ep ⊆ Matrix.ellipsoid E' c' := by
          have hsub_ex : perturbedPolytope P.toMatrix P.toRhs ep ⊆
              Matrix.ellipsoid E_exact c_exact := fun x hx ↦
            Matrix.ellipsoid_inter_halfspace_subset hE_pd hav_ne c
              ⟨hP_sub hx, (hsep_cut x hx).le⟩
          have hnum : (5 / l_t) * ((n : ℝ) * (3 * (8 : ℝ) ^ t / (Q : ℝ)) ^ 2) ≤ (δ / 8) ^ 2 :=
            khachiyan_step_center_num (rOutBit := ep.rOutBit) (precBit := ep.precBit) hn (by omega)
          exact Set.Subset.trans hsub_ex (khachiyan_step_inclusion hl_pos hδ_pos hδ_le
            hEex_pd hE'_pd hEex_lo hE'_lo_ex hc'_err hnum)
        -- Volume contraction for `t + 1`
        have hVol_next : (perturbedPolytope P.toMatrix P.toRhs ep).Nonempty →
            volume (Matrix.ellipsoid E' c') ≤
              ENNReal.ofReal (Real.exp (-((t + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1)))) *
                volume (Matrix.ellipsoid ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0) := by
          intro hne
          have hvol_step := khachiyan_step_volume hn hE_pd hE'_pd hav_ne
            (c := c) (c' := c') hE'_hi_ex
          calc volume (Matrix.ellipsoid E' c')
              ≤ ENNReal.ofReal (Real.exp (-1 / (4 * ((n : ℝ) + 1)))) *
                  volume (Matrix.ellipsoid E c) := hvol_step
            _ ≤ ENNReal.ofReal (Real.exp (-1 / (4 * ((n : ℝ) + 1)))) *
                  (ENNReal.ofReal (Real.exp (-(t : ℝ) / (4 * ((n : ℝ) + 1)))) *
                    volume (Matrix.ellipsoid ((R ^ 2) • 1) 0)) :=
                mul_le_mul' le_rfl (hVol hne)
            _ = ENNReal.ofReal (Real.exp (-((t + 1 : ℕ) : ℝ) / (4 * ((n : ℝ) + 1)))) *
                  volume (Matrix.ellipsoid ((R ^ 2) • 1) 0) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
                congr 3; push_cast; ring
        -- Integer bit-size bounds for `mNext` and `cNext`
        have hmNext_bd : ∀ i j : Fin n,
            ((mNext.getD i.val []).getD j.val 0).natAbs ≤
              2 ^ (ep.precBit + 2 * ep.rOutBit + 2 * (t + 1)) := fun i j ↦
          natAbs_le_pow_mat (posDef_entry_abs_le hE'_pd hE'_hi_next i j)
        have hcNext_bd : ∀ j : Fin n,
            (cNext.getD j.val 0).natAbs ≤ 2 ^ (ep.precBit + ep.rOutBit + (t + 1) + 3) := by
          intro j
          have hc_old : |c j| ≤ R * (2 : ℝ) ^ (t + 3) :=
            abs_div_le_pow_vec (p := ep.precBit) (r := ep.rOutBit) (k := t + 3)
              (by simpa [Nat.add_assoc] using hc_bd j)
          have hsqrt_u : √u_t = R * (2 : ℝ) ^ t := by
            dsimp only [u_t]
            have h4 : (4 : ℝ) ^ t = ((2 : ℝ) ^ t) ^ 2 := by
              rw [← pow_mul, mul_comm t 2, pow_mul]; norm_num
            rw [h4, ← mul_pow, Real.sqrt_sq (by positivity)]
          have herr_le1 : 3 * (8 : ℝ) ^ t / (Q : ℝ) ≤ 1 := by
            rw [div_le_one hQ_pos]
            have h8nn : (0 : ℝ) ≤ (8 : ℝ) ^ t := by positivity
            linarith only [h8t_le_Q, h8nn]
          have hcex_diff : |c_exact j - c j| ≤ R * (2 : ℝ) ^ t := by
            have hrew : c_exact j - c j = -((E *ᵥ av) j / √s) / ((n : ℝ) + 1) := by
              simp only [c_exact, Matrix.centralCutCenter, Matrix.centralCutDir, Pi.sub_apply,
                Pi.smul_apply, smul_eq_mul, Fintype.card_fin, s]
              ring
            rw [hrew, abs_div, abs_neg, abs_div, abs_of_pos (Real.sqrt_pos.mpr hs_pos),
              abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
            have h1 : |(E *ᵥ av) j| / √s / ((n : ℝ) + 1) ≤ |(E *ᵥ av) j| / √s :=
              div_le_self (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
                (by linarith only [hn1_r])
            exact le_trans h1 (hsqrt_u ▸ hstep_mag j)
          have hc'_abs : |c' j| ≤ R * (2 : ℝ) ^ ((t + 1) + 3) := by
            have htri : |c' j| ≤ |c' j - c_exact j| + |c_exact j - c j| + |c j| := by
              have hsplit_c : c' j = (c' j - c_exact j) + (c_exact j - c j) + c j := by ring
              calc |c' j| = |(c' j - c_exact j) + (c_exact j - c j) + c j| := congrArg abs hsplit_c
                _ ≤ |(c' j - c_exact j) + (c_exact j - c j)| + |c j| := abs_add_le _ _
                _ ≤ |c' j - c_exact j| + |c_exact j - c j| + |c j| :=
                    add_le_add (abs_add_le _ _) le_rfl
            have h1leR2t : (1 : ℝ) ≤ R * (2 : ℝ) ^ t := by
              have h2t : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
              nlinarith only [hR_ge1, h2t]
            have hpow_step : R * (2 : ℝ) ^ ((t + 1) + 3) = 16 * (R * (2 : ℝ) ^ t) := by
              rw [show (t + 1) + 3 = t + 4 by omega, pow_add]; ring
            have hpow_old : R * (2 : ℝ) ^ (t + 3) = 8 * (R * (2 : ℝ) ^ t) := by
              rw [pow_add]; ring
            linarith only [htri, hc'_err j, herr_le1, hcex_diff, hc_old, h1leR2t, hpow_step,
              hpow_old]
          simpa [Nat.add_assoc] using
            natAbs_le_pow_vec (p := ep.precBit) (r := ep.rOutBit) (k := (t + 1) + 3) hc'_abs
        exact ⟨hmNext_len, hmNext_rows, hcNext_len, hmNext_symm, hmNext_bd, hcNext_bd,
          fun h ↦ by simp at h, fun _ ↦ ⟨hP_sub_next, hE'_lo_next, hE'_hi_next, hVol_next⟩⟩

/-- **Exact soundness and completeness of fixed-point Khachiyan LP feasibility (`lpFeasible`)**. -/
theorem lpFeasible_iff (P : IntLPIneq) :
    lpFeasible P = true ↔
      ∃ x : Fin P.numCols → ℚ,
        P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i ↦ (P.toRhs i : ℚ) := by
  by_cases hn0 : P.numCols = 0
  · rw [lpFeasible_of_numCols_eq_zero hn0]
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨fun j ↦ (Nat.not_lt_zero j.val (hn0 ▸ j.isLt)).elim, fun i ↦ ?_⟩
      have h0 : (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ
          fun j : Fin P.numCols ↦ (Nat.not_lt_zero j.val (hn0 ▸ j.isLt)).elim) i = 0 := by
        rw [mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ ↦ (Nat.not_lt_zero j.val (hn0 ▸ j.isLt)).elim
      rw [h0]; dsimp only; rw [IntLPIneq.toRhs_apply]
      exact_mod_cast h i.val i.isLt
    · rintro ⟨x, hx⟩ i hi
      have hxi := hx ⟨i, hi⟩
      have h0 : (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x) ⟨i, hi⟩ = 0 := by
        rw [mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ ↦ (Nat.not_lt_zero j.val (hn0 ▸ j.isLt)).elim
      rw [h0] at hxi; dsimp only at hxi; rw [IntLPIneq.toRhs_apply] at hxi
      exact_mod_cast hxi
  · have hn : 0 < P.numCols := Nat.pos_of_ne_zero hn0
    rw [lpFeasible_of_numCols_ne_zero hn0]
    set n := P.numCols
    set ep := mkEllipParams P.numRows n P.maxAbs
    set ctx := mkKhachiyanCtx P
    have hinv_iter : ∀ t ≤ ep.numIters,
        KhachiyanInv P t ((khachiyanStep ctx)^[t] (khachiyanInit ctx)) := by
      intro t
      induction t with
      | zero => intro _; exact khachiyanInv_init P
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply']
        have hk_lt : k < (mkEllipParams P.numRows P.numCols P.maxAbs).numIters := by
          dsimp only [ep, n] at hk; omega
        exact khachiyanInv_step P hn k hk_lt _ (ih (by omega))
    have hinv_end := hinv_iter ep.numIters le_rfl
    rcases hinv_end with ⟨_, _, _, _, _, _, hfound_t, hfound_f⟩
    constructor
    · intro hf
      exact (perturbedPolytope_nonempty_iff P.abs_toMatrix_le_maxAbs
        P.abs_toRhs_le_maxAbs).mp (hfound_t hf)
    · intro hfeas
      by_contra hf_ne
      have hf : ((khachiyanStep ctx)^[ep.numIters] (khachiyanInit ctx)).found = false :=
        Bool.eq_false_iff.mpr hf_ne
      obtain ⟨hP_sub, _, _, hVol⟩ := hfound_f hf
      have hballs := perturbedPolytope_balls P.abs_toMatrix_le_maxAbs P.abs_toRhs_le_maxAbs
      obtain ⟨z, hz_sub⟩ := hballs.2 hfeas
      have hne : (perturbedPolytope P.toMatrix P.toRhs ep).Nonempty :=
        ⟨z, hz_sub (Matrix.center_mem_ellipsoid _ z)⟩
      set r : ℝ := (1 : ℝ) / ((2 ^ ep.rInBit : ℕ) : ℝ)
      set R : ℝ := ((2 ^ ep.rOutBit : ℕ) : ℝ)
      have hr_pos : 0 < r := by dsimp only [r]; positivity
      have hR_pos : 0 < R := by dsimp only [R]; positivity
      have hvol_le : volume (Matrix.ellipsoid ((r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) z) ≤
          ENNReal.ofReal (Real.exp (-(ep.numIters : ℝ) / (4 * ((n : ℝ) + 1)))) *
            volume (Matrix.ellipsoid ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0) :=
        le_trans (MeasureTheory.measure_mono (Set.Subset.trans hz_sub hP_sub)) (hVol hne)
      rw [Matrix.volume_ellipsoid_sq_smul_one hr_pos z,
        Matrix.volume_ellipsoid_sq_smul_one hR_pos 0, Fintype.card_fin, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hvol_le
      have hrn_le_enn : ENNReal.ofReal (r ^ n) ≤
          ENNReal.ofReal (Real.exp (-(ep.numIters : ℝ) / (4 * ((n : ℝ) + 1))) * R ^ n) :=
        (ENNReal.mul_le_mul_iff_left Matrix.volume_ellipsoid_one_zero_pos.ne'
          Matrix.volume_ellipsoid_one_zero_lt_top.ne).mp hvol_le
      have hrn_le : r ^ n ≤ Real.exp (-(ep.numIters : ℝ) / (4 * ((n : ℝ) + 1))) * R ^ n :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hrn_le_enn
      have hexp_le : Real.exp ((ep.numIters : ℝ) / (4 * ((n : ℝ) + 1))) ≤ (R / r) ^ n := by
        have h1 : Real.exp ((ep.numIters : ℝ) / (4 * ((n : ℝ) + 1))) * r ^ n ≤ R ^ n := by
          have hmul := mul_le_mul_of_nonneg_left hrn_le
            (Real.exp_pos ((ep.numIters : ℝ) / (4 * ((n : ℝ) + 1)))).le
          rw [← mul_assoc, ← Real.exp_add] at hmul
          have h0 : (ep.numIters : ℝ) / (4 * ((n : ℝ) + 1)) +
              -(ep.numIters : ℝ) / (4 * ((n : ℝ) + 1)) = 0 := by ring
          simpa [h0] using hmul
        rw [div_pow, le_div_iff₀ (pow_pos hr_pos n)]
        exact h1
      have hRr : (R / r) ^ n = (2 : ℝ) ^ (n * (ep.rOutBit + ep.rInBit)) := by
        dsimp only [R, r]
        rw [div_div_eq_mul_div, div_one, ← Nat.cast_mul, ← pow_add, Nat.cast_pow, Nat.cast_ofNat,
          ← pow_mul, mul_comm]
      have hnumIters : (ep.numIters : ℝ) / (4 * ((n : ℝ) + 1)) =
          ((n * (ep.rOutBit + ep.rInBit) : ℕ) : ℝ) + 4 := by
        have hnat : ep.numIters = 4 * (n + 1) * n * (ep.rOutBit + ep.rInBit) + 16 * (n + 1) := rfl
        rw [hnat]
        push_cast
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn1_ne]
        ring
      have hlt : (2 : ℝ) ^ (n * (ep.rOutBit + ep.rInBit)) <
          Real.exp (((n * (ep.rOutBit + ep.rInBit) : ℕ) : ℝ) + 4) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by
          linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ (n * (ep.rOutBit + ep.rInBit))
            ≤ (Real.exp 1) ^ (n * (ep.rOutBit + ep.rInBit)) :=
              pow_le_pow_left₀ (by norm_num) h2e _
          _ = Real.exp (((n * (ep.rOutBit + ep.rInBit) : ℕ) : ℝ) * 1) :=
              (Real.exp_nat_mul 1 _).symm
          _ = Real.exp ((n * (ep.rOutBit + ep.rInBit) : ℕ) : ℝ) := by rw [mul_one]
          _ < Real.exp (((n * (ep.rOutBit + ep.rInBit) : ℕ) : ℝ) + 4) :=
              Real.exp_lt_exp.mpr (by linarith)
      rw [hRr, hnumIters] at hexp_le
      linarith

end StepAndCorrectness

end Papers.arxiv_2409_03681
