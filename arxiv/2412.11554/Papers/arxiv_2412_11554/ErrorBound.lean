module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungdong Lee, Joshua Bang, Youngrae Kim,
   Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won, "Learning Massive-scale Partial Correlation
   Networks in Clinical Multi-omics Studies with HP-ACCORD", arXiv:2412.11554 (v4),
   https://arxiv.org/abs/2412.11554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11554.Defs
public import Papers.arxiv_2412_11554.ProximalSplitting

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Polyhedral Lifting, Quadratic Error Bound, and KL Inequality for ACCORD

This module establishes the polyhedral lifting construction, Hoffman error-bound reduction,
canonical quadratic Lojasiewicz error bound (`accordErrorBoundConst`), and Kurdyka-Lojasiewicz
subgradient inequality (`accord_kl_inequality`) for unique penalized ACCORD estimators, under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_11554

open scoped BigOperators NNReal Matrix MatrixOrder RealInnerProductSpace

section ScalarHelpers
variable {p : ℕ}

private lemma neg_log_strong_convex {R u v : ℝ} (hR : 0 < R) (hu : 0 < u) (huR : u ≤ R)
    (hv : 0 < v) (hvR : v ≤ R) :
    (1 / (4 * R ^ 2)) * (u - v) ^ 2 ≤ -Real.log u + Real.log v + (u - v) / v := by
  let su := Real.sqrt u; let sv := Real.sqrt v
  have hsu : 0 < su := Real.sqrt_pos.mpr hu; have hsv : 0 < sv := Real.sqrt_pos.mpr hv
  have hsu2 : su ^ 2 = u := Real.sq_sqrt hu.le; have hsv2 : sv ^ 2 = v := Real.sq_sqrt hv.le
  have hlog_rt := Real.log_le_sub_one_of_pos (div_pos hsu hsv)
  have hlog_eq : Real.log u - Real.log v = 2 * Real.log (su / sv) := by
    rw [Real.log_div hsu.ne' hsv.ne', ← hsu2, ← hsv2, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    ring
  have hstep1 : (su - sv) ^ 2 / v ≤ -Real.log u + Real.log v + (u - v) / v := by
    have halg : (u - v) / v - 2 * (su / sv - 1) = (su - sv) ^ 2 / v := by
      rw [← hsu2, ← hsv2]; have hsv0 : sv ≠ 0 := hsv.ne'; field_simp; ring
    linarith
  have hsq_sum : (su + sv) ^ 2 ≤ 4 * R :=
    (pow_le_pow_left₀ (by positivity)
      (by linarith [Real.sqrt_le_sqrt huR, Real.sqrt_le_sqrt hvR] : su + sv ≤ 2 * Real.sqrt R)
      2).trans_eq (by rw [mul_pow, Real.sq_sqrt hR.le]; ring)
  have hdiff_sq : (u - v) ^ 2 ≤ 4 * R * (su - sv) ^ 2 := by
    calc (u - v) ^ 2 = (su - sv) ^ 2 * (su + sv) ^ 2 := by rw [← hsu2, ← hsv2]; ring
      _ ≤ (su - sv) ^ 2 * (4 * R) := mul_le_mul_of_nonneg_left hsq_sum (sq_nonneg _)
      _ = 4 * R * (su - sv) ^ 2 := mul_comm _ _
  calc (1 / (4 * R ^ 2)) * (u - v) ^ 2
      ≤ (1 / (4 * R ^ 2)) * (4 * R * (su - sv) ^ 2) :=
        mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
    _ = (su - sv) ^ 2 / R := by have hR0 : R ≠ 0 := hR.ne'; field_simp
    _ ≤ (su - sv) ^ 2 / v := div_le_div_of_nonneg_left (sq_nonneg _) hv hvR
    _ ≤ -Real.log u + Real.log v + (u - v) / v := hstep1

private lemma neg_log_upper_taylor {c v d t : ℝ} (hc : 0 < c) (hv : c ≤ v)
    (hvt : c ≤ v + t * d) :
    -Real.log (v + t * d) + Real.log v + t * d / v ≤ t ^ 2 * d ^ 2 / c ^ 2 := by
  have hv_pos : 0 < v := hc.trans_le hv; have hvt_pos : 0 < v + t * d := hc.trans_le hvt
  have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hvt_pos)
  rw [Real.log_div hv_pos.ne' hvt_pos.ne'] at hlog
  have halg : (v / (v + t * d) - 1) + t * d / v = t ^ 2 * d ^ 2 / (v * (v + t * d)) := by
    have hv0 : v ≠ 0 := hv_pos.ne'; have hvt0 : v + t * d ≠ 0 := hvt_pos.ne'; field_simp; ring
  have hle : t ^ 2 * d ^ 2 / (v * (v + t * d)) ≤ t ^ 2 * d ^ 2 / c ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hc 2)
      (by simpa [sq] using mul_le_mul hv hvt hc.le hv_pos.le)
  linarith

private lemma accordSmoothPart_eq_half_frobNormSq_mul_sqrt {S : Matrix (Fin p) (Fin p) ℝ}
    (hPSD : S.PosSemidef) (Δ : Matrix (Fin p) (Fin p) ℝ) :
    accordSmoothPart S Δ = (1 / 2 : ℝ) * (Δ * CFC.sqrt S).frobNorm ^ 2 := by
  rw [accordSmoothPart_def, frobNorm_sq_eq_trace]; congr 1
  calc (Δᵀ * Δ * S).trace
      = (Δᵀ * Δ * (CFC.sqrt S * (CFC.sqrt S)ᵀ)).trace := by rw [hPSD.sqrt_mul_transpose_sqrt]
    _ = ((CFC.sqrt S)ᵀ * (Δᵀ * Δ * CFC.sqrt S)).trace := by
        rw [← Matrix.mul_assoc]; exact Matrix.trace_mul_comm _ _
    _ = ((Δ * CFC.sqrt S)ᵀ * (Δ * CFC.sqrt S)).trace := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]

end ScalarHelpers

section PolyhedralLifting
variable {p : ℕ}

private abbrev LiftIdx (p : ℕ) := Fin p ⊕ (Fin p × Fin p) ⊕ (Fin p × Fin p)
private abbrev LiftSpace (p : ℕ) := EuclideanSpace ℝ (LiftIdx p)
private abbrev ZIdx (p : ℕ) := Fin p ⊕ (Fin p × Fin p)
private abbrev ZSpace (p : ℕ) := EuclideanSpace ℝ (ZIdx p)
private abbrev FIdx (p : ℕ) := ZIdx p ⊕ Unit
private abbrev FSpace (p : ℕ) := EuclideanSpace ℝ (FIdx p)
private abbrev ConstrIdx (p : ℕ) :=
  Fin p ⊕ (Fin p × Fin p) ⊕ (Fin p × Fin p) ⊕ Fin p ⊕ Fin p ⊕ Unit

private def matOfLift (y : LiftSpace p) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ if i = j then y (Sum.inl i)
    else y (Sum.inr (Sum.inl (i, j))) - y (Sum.inr (Sum.inr (i, j)))

@[simp] private lemma matOfLift_diag (y : LiftSpace p) (i : Fin p) :
    matOfLift y i i = y (Sum.inl i) := by simp [matOfLift]

@[simp] private lemma matOfLift_off (y : LiftSpace p) {i j : Fin p} (hij : i ≠ j) :
    matOfLift y i j = y (Sum.inr (Sum.inl (i, j))) - y (Sum.inr (Sum.inr (i, j))) := by
  simp [matOfLift, hij]

private lemma matOfLift_add (x y : LiftSpace p) :
    matOfLift (x + y) = matOfLift x + matOfLift y := by
  ext a b; by_cases hab : a = b <;> [simp [matOfLift, hab]; (simp [matOfLift, hab]; ring)]

private lemma matOfLift_smul (r : ℝ) (x : LiftSpace p) :
    matOfLift (r • x) = r • matOfLift x := by
  ext a b; by_cases hab : a = b <;> [simp [matOfLift, hab]; (simp [matOfLift, hab]; ring)]

private def liftOfMat (Ω : Matrix (Fin p) (Fin p) ℝ) : LiftSpace p :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl i => Ω i i
    | Sum.inr (Sum.inl (i, j)) => if i = j then 0 else max (Ω i j) 0
    | Sum.inr (Sum.inr (i, j)) => if i = j then 0 else max (-Ω i j) 0

@[simp] private lemma liftOfMat_inl (Ω : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    liftOfMat Ω (Sum.inl i) = Ω i i := rfl

@[simp] private lemma liftOfMat_inr_inl (Ω : Matrix (Fin p) (Fin p) ℝ) (ij : Fin p × Fin p) :
    liftOfMat Ω (Sum.inr (Sum.inl ij)) = if ij.1 = ij.2 then 0 else max (Ω ij.1 ij.2) 0 := rfl

@[simp] private lemma liftOfMat_inr_inr (Ω : Matrix (Fin p) (Fin p) ℝ) (ij : Fin p × Fin p) :
    liftOfMat Ω (Sum.inr (Sum.inr ij)) = if ij.1 = ij.2 then 0 else max (-Ω ij.1 ij.2) 0 := rfl

private lemma frobNormSq_matOfLift_sub_le (y₁ y₂ : LiftSpace p) :
    (matOfLift y₁ - matOfLift y₂).frobNorm ^ 2 ≤ 2 * ‖y₁ - y₂‖ ^ 2 := by
  let d := y₁ - y₂
  have hd_norm : ‖d‖ ^ 2 = (∑ i : Fin p, (d (Sum.inl i)) ^ 2) +
      (∑ ij : Fin p × Fin p, (d (Sum.inr (Sum.inl ij))) ^ 2) +
      (∑ ij : Fin p × Fin p, (d (Sum.inr (Sum.inr ij))) ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
    simp only [Real.norm_eq_abs, sq_abs]
  have hdiag : (∑ ij : Fin p × Fin p,
      if ij.1 = ij.2 then (d (Sum.inl ij.1)) ^ 2 else 0) = ∑ i : Fin p, (d (Sum.inl i)) ^ 2 := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp
  have hterm : ∀ ij : Fin p × Fin p,
      ((matOfLift y₁ - matOfLift y₂) ij.1 ij.2) ^ 2 ≤
        2 * (if ij.1 = ij.2 then (d (Sum.inl ij.1)) ^ 2 else 0) +
          2 * (d (Sum.inr (Sum.inl ij))) ^ 2 + 2 * (d (Sum.inr (Sum.inr ij))) ^ 2 := by
    rintro ⟨i, j⟩; by_cases hij : i = j
    · subst hij
      rw [show (matOfLift y₁ - matOfLift y₂) i i = d (Sum.inl i) by simp [matOfLift_diag, d]]
      simp only [↓reduceIte]; nlinarith [sq_nonneg (d (Sum.inl i)),
        sq_nonneg (d (Sum.inr (Sum.inl (i, i)))), sq_nonneg (d (Sum.inr (Sum.inr (i, i))))]
    · rw [show (matOfLift y₁ - matOfLift y₂) i j =
          d (Sum.inr (Sum.inl (i, j))) - d (Sum.inr (Sum.inr (i, j))) by
        simp [matOfLift_off _ hij, d]; ring]
      simp only [hij, ↓reduceIte, mul_zero, zero_add]
      nlinarith [sq_nonneg (d (Sum.inr (Sum.inl (i, j))) + d (Sum.inr (Sum.inr (i, j))))]
  have hsum := Finset.sum_le_sum fun ij (_ : ij ∈ Finset.univ) ↦ hterm ij
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hdiag] at hsum
  have hmat : (matOfLift y₁ - matOfLift y₂).frobNorm ^ 2 =
      ∑ ij : Fin p × Fin p, ((matOfLift y₁ - matOfLift y₂) ij.1 ij.2) ^ 2 := by
    rw [Matrix.frobNorm_sq_eq_sum_sq, Fintype.sum_prod_type]
  rw [hmat]; linarith

private def liftSingleY (target : LiftIdx p) (s : ℝ) : LiftSpace p :=
  WithLp.toLp 2 fun idx ↦ if idx = target then s else 0

private lemma inner_liftSingleY (target : LiftIdx p) (s : ℝ) (y : LiftSpace p) :
    ⟪liftSingleY target s, y⟫ = s * y target := by
  rw [PiLp.inner_apply, Finset.sum_eq_single target (fun _ _ hne ↦ by simp [liftSingleY, hne])
    (by simp)]; simp [liftSingleY, mul_comm]

private def liftOnesY (p : ℕ) : LiftSpace p := WithLp.toLp 2 fun _ ↦ (1 : ℝ)

private lemma inner_liftOnesY (y : LiftSpace p) :
    ⟪liftOnesY p, y⟫ = ∑ idx : LiftIdx p, y idx := by rw [PiLp.inner_apply]; simp [liftOnesY]

private def liftAVec (p : ℕ) : ConstrIdx p → LiftSpace p
  | Sum.inl i => liftSingleY (Sum.inl i) (-1)
  | Sum.inr (Sum.inl ij) => liftSingleY (Sum.inr (Sum.inl ij)) (-1)
  | Sum.inr (Sum.inr (Sum.inl ij)) => liftSingleY (Sum.inr (Sum.inr ij)) (-1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => liftSingleY (Sum.inr (Sum.inl (i, i))) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) =>
      liftSingleY (Sum.inr (Sum.inr (i, i))) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) => liftOnesY p

private def liftBRhs (c_min R : ℝ) : ConstrIdx p → ℝ
  | Sum.inl _ => -c_min
  | Sum.inr (Sum.inl _) | Sum.inr (Sum.inr (Sum.inl _))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) => R

private def liftPoly (p : ℕ) (c_min R : ℝ) : Set (LiftSpace p) :=
  {y | ∀ k : ConstrIdx p, ⟪liftAVec p k, y⟫ ≤ liftBRhs c_min R k}

private lemma isConvexPolyhedron_liftPoly (p : ℕ) (c_min R : ℝ) :
    TauCeti.IsConvexPolyhedron (liftPoly p c_min R) :=
  TauCeti.isConvexPolyhedron_halfspaceInter (liftAVec p) (liftBRhs c_min R)

private lemma lift_poly_props {c_min R : ℝ} {y : LiftSpace p} (hy : y ∈ liftPoly p c_min R) :
    (∀ i : Fin p, c_min ≤ y (Sum.inl i)) ∧
      (∀ ij : Fin p × Fin p, 0 ≤ y (Sum.inr (Sum.inl ij))) ∧
      (∀ ij : Fin p × Fin p, 0 ≤ y (Sum.inr (Sum.inr ij))) ∧
      (∀ i : Fin p, y (Sum.inr (Sum.inl (i, i))) = 0) ∧
      (∀ i : Fin p, y (Sum.inr (Sum.inr (i, i))) = 0) ∧ (∑ idx : LiftIdx p, y idx) ≤ R := by
  have h2 : ∀ ij, 0 ≤ y (Sum.inr (Sum.inl ij)) := fun ij ↦ by
    have h := hy (Sum.inr (Sum.inl ij))
    simp only [liftAVec, liftBRhs, inner_liftSingleY] at h; linarith
  have h3 : ∀ ij, 0 ≤ y (Sum.inr (Sum.inr ij)) := fun ij ↦ by
    have h := hy (Sum.inr (Sum.inr (Sum.inl ij)))
    simp only [liftAVec, liftBRhs, inner_liftSingleY] at h; linarith
  refine ⟨fun i ↦ by
    have h := hy (Sum.inl i); simp only [liftAVec, liftBRhs, inner_liftSingleY] at h; linarith,
    h2, h3, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · have h := hy (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
    simp only [liftAVec, liftBRhs, inner_liftSingleY, one_mul] at h; exact le_antisymm h (h2 _)
  · have h := hy (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    simp only [liftAVec, liftBRhs, inner_liftSingleY, one_mul] at h; exact le_antisymm h (h3 _)
  · simpa only [liftAVec, liftBRhs, inner_liftOnesY] using
      hy (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))

private lemma lift_poly_coord_bounds {c_min R : ℝ} (hc : 0 < c_min) {y : LiftSpace p}
    (hy : y ∈ liftPoly p c_min R) (idx : LiftIdx p) : 0 ≤ y idx ∧ y idx ≤ R := by
  obtain ⟨h1, h2, h3, _, _, h6⟩ := lift_poly_props hy
  have hnn : ∀ k : LiftIdx p, 0 ≤ y k := fun k ↦ by
    rcases k with i | (ij | ij); exacts [hc.le.trans (h1 i), h2 ij, h3 ij]
  exact ⟨hnn idx, (Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ idx)).trans h6⟩

private lemma lift_sum_split {c_min R : ℝ} {y : LiftSpace p} (hy : y ∈ liftPoly p c_min R) :
    (∑ idx : LiftIdx p, y idx) =
      ∑ ij : Fin p × Fin p, (if ij.1 = ij.2 then y (Sum.inl ij.1)
        else y (Sum.inr (Sum.inl ij)) + y (Sum.inr (Sum.inr ij))) := by
  obtain ⟨_, _, _, h4, h5, _⟩ := lift_poly_props hy
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hdiag : (∑ i : Fin p, y (Sum.inl i)) =
      ∑ ij : Fin p × Fin p, if ij.1 = ij.2 then y (Sum.inl ij.1) else 0 := by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp
  have hoff : (∑ ij : Fin p × Fin p, y (Sum.inr (Sum.inl ij))) +
      (∑ ij : Fin p × Fin p, y (Sum.inr (Sum.inr ij))) =
      ∑ ij : Fin p × Fin p,
        if ij.1 = ij.2 then 0 else y (Sum.inr (Sum.inl ij)) + y (Sum.inr (Sum.inr ij)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    by_cases hij : i = j <;> simp [hij]; subst hij; simp [h4 i, h5 i]
  rw [hdiag, hoff, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ by by_cases hij : i = j <;> simp [hij]

private lemma lift_entryL1Norm_term_le {c_min R : ℝ} (hc : 0 < c_min) {y : LiftSpace p}
    (hy : y ∈ liftPoly p c_min R) (ij : Fin p × Fin p) :
    |matOfLift y ij.1 ij.2| ≤
      if ij.1 = ij.2 then y (Sum.inl ij.1)
      else y (Sum.inr (Sum.inl ij)) + y (Sum.inr (Sum.inr ij)) := by
  obtain ⟨h1, h2, h3, _, _, _⟩ := lift_poly_props hy
  rcases ij with ⟨i, j⟩; by_cases hij : i = j
  · subst hij; simp [abs_of_pos (hc.trans_le (h1 i))]
  · simp only [matOfLift_off _ hij, hij, ↓reduceIte]
    calc |y (Sum.inr (Sum.inl (i, j))) - y (Sum.inr (Sum.inr (i, j)))|
        ≤ |y (Sum.inr (Sum.inl (i, j)))| + |y (Sum.inr (Sum.inr (i, j)))| := abs_sub _ _
      _ = y (Sum.inr (Sum.inl (i, j))) + y (Sum.inr (Sum.inr (i, j))) := by
          rw [abs_of_nonneg (h2 (i, j)), abs_of_nonneg (h3 (i, j))]

private lemma lift_entryL1Norm_le {c_min R : ℝ} (hc : 0 < c_min) {y : LiftSpace p}
    (hy : y ∈ liftPoly p c_min R) :
    (matOfLift y).entryL1Norm ≤ ∑ idx : LiftIdx p, y idx := by
  rw [Matrix.entryL1Norm_def, lift_sum_split hy, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    lift_entryL1Norm_term_le hc hy (i, j)

private lemma lift_hlift_mem {S : Matrix (Fin p) (Fin p) ℝ} (hPSD : S.PosSemidef)
    {lam M : ℝ} (hlam : 0 < lam) {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω ∈ accordDom p)
    (hle : accordObj S lam Ω ≤ M) :
    liftOfMat Ω ∈ liftPoly p (sublevelDiagMin p lam M) (sublevelRadius p lam M) ∧
      matOfLift (liftOfMat Ω) = Ω ∧
      (∑ idx : LiftIdx p, (liftOfMat Ω) idx) = Ω.entryL1Norm := by
  obtain ⟨_, _, _, hsub⟩ := sublevel_bounds hPSD hlam M
  obtain ⟨hl1, hdiag⟩ := hsub Ω hΩ hle
  have hsum_eq : (∑ idx : LiftIdx p, (liftOfMat Ω) idx) = Ω.entryL1Norm := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hoff : (∑ ij : Fin p × Fin p, ((liftOfMat Ω) (Sum.inr (Sum.inl ij)) +
        (liftOfMat Ω) (Sum.inr (Sum.inr ij)))) =
        ∑ ij : Fin p × Fin p, if ij.1 = ij.2 then 0 else |Ω ij.1 ij.2| := by
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [liftOfMat_inr_inl, liftOfMat_inr_inr, hij, ↓reduceIte]
        rcases le_total 0 (Ω i j) with h0 | h0
        · rw [max_eq_left h0, max_eq_right (by linarith), abs_of_nonneg h0, add_zero]
        · rw [max_eq_right h0, max_eq_left (by linarith), abs_of_nonpos h0, zero_add]
    have hdiag_sum : (∑ i : Fin p, (liftOfMat Ω) (Sum.inl i)) =
        ∑ ij : Fin p × Fin p, if ij.1 = ij.2 then |Ω ij.1 ij.2| else 0 := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
      simp [abs_of_pos (mem_accordDom_iff.mp hΩ i)]
    rw [hdiag_sum, hoff, ← Finset.sum_add_distrib, Matrix.entryL1Norm_def,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hij : i = j <;> simp [hij]
  refine ⟨fun k ↦ ?_, ?_, hsum_eq⟩
  · rcases k with i | (⟨i, j⟩ | (⟨i, j⟩ | (i | (i | ⟨⟩))))
    · simp only [liftAVec, liftBRhs, inner_liftSingleY, liftOfMat_inl]; linarith [hdiag i]
    · by_cases hij : i = j <;> simp [liftAVec, liftBRhs, inner_liftSingleY, hij]
    · by_cases hij : i = j <;> simp [liftAVec, liftBRhs, inner_liftSingleY, hij]
    · simp [liftAVec, liftBRhs, inner_liftSingleY]
    · simp [liftAVec, liftBRhs, inner_liftSingleY]
    · simp only [liftAVec, liftBRhs, inner_liftOnesY, hsum_eq]; exact hl1
  · ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp only [matOfLift_off _ hij, liftOfMat_inr_inl, liftOfMat_inr_inr, hij, ↓reduceIte]
      rcases le_total 0 (Ω i j) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring

private noncomputable def liftEMap (S : Matrix (Fin p) (Fin p) ℝ) :
    LiftSpace p →L[ℝ] ZSpace p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 fun zidx ↦ match zidx with
        | Sum.inl i => y (Sum.inl i)
        | Sum.inr ij => (matOfLift y * CFC.sqrt S) ij.1 ij.2
      map_add' := fun x y ↦ by
        ext zidx; rcases zidx with i | ⟨i, j⟩
        · rfl
        · change (matOfLift (x + y) * CFC.sqrt S) i j =
            (matOfLift x * CFC.sqrt S) i j + (matOfLift y * CFC.sqrt S) i j
          rw [matOfLift_add, Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun r x ↦ by
        ext zidx; rcases zidx with i | ⟨i, j⟩
        · rfl
        · change (matOfLift (r • x) * CFC.sqrt S) i j = r * (matOfLift x * CFC.sqrt S) i j
          rw [matOfLift_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] }

@[simp] private lemma liftEMap_inl (S : Matrix (Fin p) (Fin p) ℝ) (y : LiftSpace p) (i : Fin p) :
    liftEMap S y (Sum.inl i) = y (Sum.inl i) := rfl

@[simp] private lemma liftEMap_inr (S : Matrix (Fin p) (Fin p) ℝ) (y : LiftSpace p)
    (ij : Fin p × Fin p) :
    liftEMap S y (Sum.inr ij) = (matOfLift y * CFC.sqrt S) ij.1 ij.2 := rfl

private def liftBVec (p : ℕ) (lam : ℝ) : LiftSpace p := WithLp.toLp 2 fun _ ↦ lam

private lemma inner_liftBVec (lam : ℝ) (y : LiftSpace p) :
    ⟪liftBVec p lam, y⟫ = lam * ∑ idx : LiftIdx p, y idx := by
  rw [PiLp.inner_apply]; simp [liftBVec, mul_comm, ← Finset.mul_sum]

private noncomputable def liftAAff (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) :
    LiftSpace p →L[ℝ] FSpace p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 fun fidx ↦ match fidx with
        | Sum.inl zidx => liftEMap S y zidx
        | Sum.inr () => ⟪liftBVec p lam, y⟫
      map_add' := fun x y ↦ by
        ext fidx; rcases fidx with zidx | ⟨⟩
        · change liftEMap S (x + y) zidx = liftEMap S x zidx + liftEMap S y zidx
          rw [map_add]; rfl
        · exact inner_add_right _ _ _
      map_smul' := fun r x ↦ by
        ext fidx; rcases fidx with zidx | ⟨⟩
        · change liftEMap S (r • x) zidx = r * liftEMap S x zidx; rw [map_smul]; rfl
        · exact inner_smul_right _ _ _ }

private noncomputable def liftGBar (p : ℕ) (z : ZSpace p) : ℝ :=
  -(∑ i : Fin p, Real.log (z (Sum.inl i))) +
    (1 / 2 : ℝ) * ∑ ij : Fin p × Fin p, (z (Sum.inr ij)) ^ 2

private lemma liftGBar_def (z : ZSpace p) :
    liftGBar p z = -(∑ i : Fin p, Real.log (z (Sum.inl i))) +
      (1 / 2 : ℝ) * ∑ ij : Fin p × Fin p, (z (Sum.inr ij)) ^ 2 := rfl

private noncomputable def liftF (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (y : LiftSpace p) :
    ℝ :=
  liftGBar p (liftEMap S y) + ⟪liftBVec p lam, y⟫

private lemma liftF_def (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) (y : LiftSpace p) :
    liftF S lam y = liftGBar p (liftEMap S y) + ⟪liftBVec p lam, y⟫ := rfl

private noncomputable def liftGradG (p : ℕ) (z : ZSpace p) : ZSpace p :=
  WithLp.toLp 2 fun zidx ↦ match zidx with
    | Sum.inl i => -(z (Sum.inl i))⁻¹
    | Sum.inr ij => z (Sum.inr ij)

@[simp] private lemma liftGradG_inl (z : ZSpace p) (i : Fin p) :
    liftGradG p z (Sum.inl i) = -(z (Sum.inl i))⁻¹ := rfl

@[simp] private lemma liftGradG_inr (z : ZSpace p) (ij : Fin p × Fin p) :
    liftGradG p z (Sum.inr ij) = z (Sum.inr ij) := rfl

private lemma liftGBar_eval {S : Matrix (Fin p) (Fin p) ℝ} (hPSD : S.PosSemidef)
    (y : LiftSpace p) : liftGBar p (liftEMap S y) = accordRisk S (matOfLift y) := by
  have hq : (∑ ij : Fin p × Fin p, (liftEMap S y (Sum.inr ij)) ^ 2) =
      (matOfLift y * CFC.sqrt S).frobNorm ^ 2 := by
    simp only [liftEMap_inr]
    rw [Matrix.frobNorm_sq_eq_sum_sq, ← Finset.univ_product_univ, Finset.sum_product]
  have hsm := accordSmoothPart_eq_half_frobNormSq_mul_sqrt hPSD (matOfLift y)
  have hdiag_y : (∑ i : Fin p, Real.log (liftEMap S y (Sum.inl i))) =
      ∑ i : Fin p, Real.log (matOfLift y i i) := Finset.sum_congr rfl fun i _ ↦ by simp
  rw [liftGBar_def, hq, ← hsm, accordSmoothPart_def, accordRisk_def, hdiag_y]

private lemma lift_hP_F_ge {S : Matrix (Fin p) (Fin p) ℝ} (hPSD : S.PosSemidef)
    {lam c_min R : ℝ} (hc : 0 < c_min) (hlam : 0 < lam) {y : LiftSpace p}
    (hy : y ∈ liftPoly p c_min R) :
    matOfLift y ∈ accordDom p ∧ (matOfLift y).entryL1Norm ≤ ∑ idx : LiftIdx p, y idx ∧
      accordObj S lam (matOfLift y) ≤ liftF S lam y ∧
      (accordObj S lam (matOfLift y) = liftF S lam y → y = liftOfMat (matOfLift y)) := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := lift_poly_props hy
  have hdom : matOfLift y ∈ accordDom p :=
    mem_accordDom_iff.mpr fun i ↦ hc.trans_le (by simpa using h1 i)
  have hl1_le := lift_entryL1Norm_le hc hy
  have hF_val : liftF S lam y = accordRisk S (matOfLift y) + lam * ∑ idx : LiftIdx p, y idx := by
    rw [liftF_def, liftGBar_eval hPSD y, inner_liftBVec]
  have hobj_le : accordObj S lam (matOfLift y) ≤ liftF S lam y := by
    rw [accordObj_def, hF_val]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hl1_le hlam.le) _
  refine ⟨hdom, hl1_le, hobj_le, fun heq ↦ ?_⟩
  rw [accordObj_def, hF_val] at heq
  have hl1_eq : (matOfLift y).entryL1Norm = ∑ idx : LiftIdx p, y idx :=
    mul_left_cancel₀ hlam.ne' (by linarith)
  have hl1_sum :
      (matOfLift y).entryL1Norm = ∑ ij : Fin p × Fin p, |matOfLift y ij.1 ij.2| := by
    rw [Matrix.entryL1Norm_def, Fintype.sum_prod_type]
  have hall_eq := (Finset.sum_eq_sum_iff_of_le
    fun ij (_ : ij ∈ Finset.univ) ↦ lift_entryL1Norm_term_le hc hy ij).mp
    (by rwa [← hl1_sum, ← lift_sum_split hy])
  have hprod0 : ∀ {i j : Fin p}, i ≠ j →
      y (Sum.inr (Sum.inl (i, j))) * y (Sum.inr (Sum.inr (i, j))) = 0 := fun {i j} hij ↦ by
    have heq_ij := hall_eq (i, j) (Finset.mem_univ _)
    simp only [matOfLift_off _ hij, hij, ↓reduceIte] at heq_ij
    have hsq := congrArg (fun t ↦ t ^ 2) heq_ij; rw [sq_abs] at hsq; nlinarith
  ext idx; rcases idx with i | (⟨i, j⟩ | ⟨i, j⟩)
  · simp
  · by_cases hij : i = j <;> [ (subst hij; simp [h4 i]);
      (simp only [liftOfMat_inr_inl, matOfLift_off _ hij, hij, ↓reduceIte];
       rcases mul_eq_zero.mp (hprod0 hij) with hu0 | hv0 <;>
       [ rw [hu0, zero_sub, max_eq_right (neg_nonpos.mpr (h3 (i, j)))];
         rw [hv0, sub_zero, max_eq_left (h2 (i, j))] ]) ]
  · by_cases hij : i = j <;> [ (subst hij; simp [h5 i]);
      (simp only [liftOfMat_inr_inr, matOfLift_off _ hij, hij, ↓reduceIte];
       rcases mul_eq_zero.mp (hprod0 hij) with hu0 | hv0 <;>
       [ rw [hu0, zero_sub, neg_neg, max_eq_left (h3 (i, j))];
         rw [hv0, sub_zero, max_eq_right (neg_nonpos.mpr (h2 (i, j)))] ]) ]

private lemma inner_liftGradG (z₁ z₂ : ZSpace p) :
    ⟪liftGradG p z₂, z₁ - z₂⟫ =
      (∑ i : Fin p, -(z₂ (Sum.inl i))⁻¹ * (z₁ (Sum.inl i) - z₂ (Sum.inl i))) +
        ∑ ij : Fin p × Fin p, z₂ (Sum.inr ij) * (z₁ (Sum.inr ij) - z₂ (Sum.inr ij)) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.inner_apply, PiLp.sub_apply, liftGradG_inl, mul_comm]
  · exact Finset.sum_congr rfl fun ij _ ↦ by
      rw [Real.inner_apply, PiLp.sub_apply, liftGradG_inr, mul_comm]

private lemma lift_strong_convex {S : Matrix (Fin p) (Fin p) ℝ} {c_min R : ℝ}
    (hR : 0 < R) (hc : 0 < c_min) {y₁ y₂ : LiftSpace p}
    (hy₁ : y₁ ∈ liftPoly p c_min R) (hy₂ : y₂ ∈ liftPoly p c_min R) :
    (min (1 / (2 * R ^ 2)) 1 / 2) * ‖liftEMap S y₁ - liftEMap S y₂‖ ^ 2 ≤
      liftGBar p (liftEMap S y₁) - liftGBar p (liftEMap S y₂) -
        ⟪liftGradG p (liftEMap S y₂), liftEMap S y₁ - liftEMap S y₂⟫ := by
  let z₁ := liftEMap S y₁; let z₂ := liftEMap S y₂; let ν := min (1 / (2 * R ^ 2)) 1
  have hnorm : ‖z₁ - z₂‖ ^ 2 = (∑ i : Fin p, (z₁ (Sum.inl i) - z₂ (Sum.inl i)) ^ 2) +
      ∑ ij : Fin p × Fin p, (z₁ (Sum.inr ij) - z₂ (Sum.inr ij)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hlog_sc : (1 / (4 * R ^ 2)) * (∑ i : Fin p, (z₁ (Sum.inl i) - z₂ (Sum.inl i)) ^ 2) ≤
      -(∑ i : Fin p, Real.log (z₁ (Sum.inl i))) + (∑ i : Fin p, Real.log (z₂ (Sum.inl i))) -
        ∑ i : Fin p, -(z₂ (Sum.inl i))⁻¹ * (z₁ (Sum.inl i) - z₂ (Sum.inl i)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hu_pos : 0 < z₁ (Sum.inl i) := hc.trans_le ((lift_poly_props hy₁).1 i)
    have hv_pos : 0 < z₂ (Sum.inl i) := hc.trans_le ((lift_poly_props hy₂).1 i)
    have hsc := neg_log_strong_convex hR hu_pos (lift_poly_coord_bounds hc hy₁ (Sum.inl i)).2
      hv_pos (lift_poly_coord_bounds hc hy₂ (Sum.inl i)).2
    have hsub_term : (1 / (4 * R ^ 2)) * (z₁ (Sum.inl i) - z₂ (Sum.inl i)) ^ 2 ≤
        -Real.log (z₁ (Sum.inl i)) + Real.log (z₂ (Sum.inl i)) +
          (z₂ (Sum.inl i))⁻¹ * (z₁ (Sum.inl i) - z₂ (Sum.inl i)) := by
      simpa [div_eq_inv_mul] using hsc
    linarith
  have hquad_sc : (1 / 2 : ℝ) * (∑ ij : Fin p × Fin p, (z₁ (Sum.inr ij) - z₂ (Sum.inr ij)) ^ 2) =
      (1 / 2 : ℝ) * (∑ ij : Fin p × Fin p, (z₁ (Sum.inr ij)) ^ 2) -
        (1 / 2 : ℝ) * (∑ ij : Fin p × Fin p, (z₂ (Sum.inr ij)) ^ 2) -
        ∑ ij : Fin p × Fin p, z₂ (Sum.inr ij) * (z₁ (Sum.inr ij) - z₂ (Sum.inr ij)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  have hν1 : ν / 2 ≤ 1 / (4 * R ^ 2) :=
    (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two).trans_eq (by ring)
  have hν2 : ν / 2 ≤ 1 / 2 := by linarith [min_le_right (1 / (2 * R ^ 2)) 1]
  have hm1 := mul_le_mul_of_nonneg_right hν1 (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
    sq_nonneg (z₁ (Sum.inl i) - z₂ (Sum.inl i)))
  have hm2 := mul_le_mul_of_nonneg_right hν2 (Finset.sum_nonneg (s := Finset.univ) fun ij _ ↦
    sq_nonneg (z₁ (Sum.inr ij) - z₂ (Sum.inr ij)))
  rw [liftGBar_def, liftGBar_def, inner_liftGradG, hnorm]; linarith

private lemma lift_opt_vi {S : Matrix (Fin p) (Fin p) ℝ} {lam c_min R : ℝ}
    (hc : 0 < c_min) {yHat : LiftSpace p} (hyHat : yHat ∈ liftPoly p c_min R)
    (hF_min : ∀ y ∈ liftPoly p c_min R, liftF S lam yHat ≤ liftF S lam y)
    {y : LiftSpace p} (hyP : y ∈ liftPoly p c_min R) :
    0 ≤ ⟪liftGradG p (liftEMap S yHat), liftEMap S y - liftEMap S yHat⟫ +
      ⟪liftBVec p lam, y - yHat⟫ := by
  let S_lin := ⟪liftGradG p (liftEMap S yHat), liftEMap S y - liftEMap S yHat⟫ +
    ⟪liftBVec p lam, y - yHat⟫
  let z := liftEMap S y; let zHat := liftEMap S yHat
  let C_quad : ℝ := (∑ i : Fin p, (z (Sum.inl i) - zHat (Sum.inl i)) ^ 2 / c_min ^ 2) +
    (1 / 2 : ℝ) * ∑ ij : Fin p × Fin p, (z (Sum.inr ij) - zHat (Sum.inr ij)) ^ 2
  have hC_nn : 0 ≤ C_quad := add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have ht_ineq : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ S_lin + t * C_quad := fun t ht0 ht1 ↦ by
    let yt := (1 - t) • yHat + t • y
    have hyt_P : yt ∈ liftPoly p c_min R :=
      (isConvexPolyhedron_liftPoly p c_min R).convex hyHat hyP (by linarith) ht0.le (by ring)
    have hF_diff : 0 ≤ liftF S lam yt - liftF S lam yHat := sub_nonneg.mpr (hF_min yt hyt_P)
    have hE_yt : liftEMap S yt = zHat + t • (z - zHat) := by
      simp only [yt, map_add, map_smul, z, zHat]; module
    have hb_yt : ⟪liftBVec p lam, yt⟫ - ⟪liftBVec p lam, yHat⟫ =
        t * ⟪liftBVec p lam, y - yHat⟫ := by
      rw [← inner_sub_right, show yt - yHat = t • (y - yHat) by simp [yt]; module,
        inner_smul_right]
    have hlog_ub : -(∑ i : Fin p, Real.log (liftEMap S yt (Sum.inl i))) +
        (∑ i : Fin p, Real.log (zHat (Sum.inl i))) ≤
        t * (∑ i : Fin p, -(zHat (Sum.inl i))⁻¹ * (z (Sum.inl i) - zHat (Sum.inl i))) +
          t ^ 2 * ∑ i : Fin p, (z (Sum.inl i) - zHat (Sum.inl i)) ^ 2 / c_min ^ 2 := by
      rw [hE_yt, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hv : c_min ≤ zHat (Sum.inl i) := (lift_poly_props hyHat).1 i
      have hcoord : (zHat + t • (z - zHat)) (Sum.inl i) =
          zHat (Sum.inl i) + t * (z (Sum.inl i) - zHat (Sum.inl i)) := by
        simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      have hvt : c_min ≤ zHat (Sum.inl i) + t * (z (Sum.inl i) - zHat (Sum.inl i)) := by
        simpa [← hcoord, ← hE_yt] using (lift_poly_props hyt_P).1 i
      have hub := neg_log_upper_taylor hc hv hvt
      have hdiv_eq : t * (z (Sum.inl i) - zHat (Sum.inl i)) / zHat (Sum.inl i) =
          -(t * (-(zHat (Sum.inl i))⁻¹ * (z (Sum.inl i) - zHat (Sum.inl i)))) := by ring
      have hsq_eq : t ^ 2 * (z (Sum.inl i) - zHat (Sum.inl i)) ^ 2 / c_min ^ 2 =
          t ^ 2 * ((z (Sum.inl i) - zHat (Sum.inl i)) ^ 2 / c_min ^ 2) := by ring
      rw [hcoord]; linarith
    have hquad_eq : (1 / 2 : ℝ) * (∑ ij : Fin p × Fin p, (liftEMap S yt (Sum.inr ij)) ^ 2) -
        (1 / 2 : ℝ) * (∑ ij : Fin p × Fin p, (zHat (Sum.inr ij)) ^ 2) =
        t * (∑ ij : Fin p × Fin p, zHat (Sum.inr ij) * (z (Sum.inr ij) - zHat (Sum.inr ij))) +
          t ^ 2 * ((1 / 2 : ℝ) *
            ∑ ij : Fin p × Fin p, (z (Sum.inr ij) - zHat (Sum.inr ij)) ^ 2) := by
      rw [hE_yt]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ij _ ↦ by ring
    have hgb_diff : liftGBar p (liftEMap S yt) - liftGBar p zHat ≤
        t * ⟪liftGradG p zHat, z - zHat⟫ + t ^ 2 * C_quad := by
      rw [liftGBar_def, liftGBar_def, inner_liftGradG z zHat]
      have hcomb := add_le_add hlog_ub hquad_eq.le
      calc (-(∑ i : Fin p, Real.log (liftEMap S yt (Sum.inl i))) +
              (1 / 2 : ℝ) * ∑ ij, (liftEMap S yt (Sum.inr ij)) ^ 2) -
            (-(∑ i : Fin p, Real.log (zHat (Sum.inl i))) +
              (1 / 2 : ℝ) * ∑ ij, (zHat (Sum.inr ij)) ^ 2)
          = (-(∑ i : Fin p, Real.log (liftEMap S yt (Sum.inl i))) +
              ∑ i : Fin p, Real.log (zHat (Sum.inl i))) +
            ((1 / 2 : ℝ) * (∑ ij, (liftEMap S yt (Sum.inr ij)) ^ 2) -
              (1 / 2 : ℝ) * (∑ ij, (zHat (Sum.inr ij)) ^ 2)) := by ring
        _ ≤ _ := hcomb.trans_eq (by dsimp [C_quad]; ring)
    have hF_ub : liftF S lam yt - liftF S lam yHat ≤ t * S_lin + t ^ 2 * C_quad := by
      have hzHat : liftEMap S yHat = zHat := rfl
      rw [liftF_def, liftF_def, hzHat]; dsimp [S_lin, z, zHat] at hgb_diff ⊢; linarith
    have hmul_eq : t * (S_lin + t * C_quad) = t * S_lin + t ^ 2 * C_quad := by ring
    exact nonneg_of_mul_nonneg_right (by linarith) ht0
  by_contra hneg; push Not at hneg
  let t₀ := min (1 / 2 : ℝ) ((-S_lin) / (2 * (C_quad + 1)))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have ht₀_le : t₀ * C_quad ≤ (-S_lin) / 2 := by
    have h1 : t₀ * C_quad ≤ ((-S_lin) / (2 * (C_quad + 1))) * (C_quad + 1) :=
      mul_le_mul (min_le_right _ _) (by linarith) hC_nn (div_nonneg (by linarith) (by positivity))
    have hne : C_quad + 1 ≠ 0 := by positivity
    linarith [show ((-S_lin) / (2 * (C_quad + 1))) * (C_quad + 1) = (-S_lin) / 2 by field_simp]
  linarith [ht_ineq t₀ ht₀_pos ((min_le_left _ _).trans_lt (by norm_num))]

private lemma lift_grad_norm_le {S : Matrix (Fin p) (Fin p) ℝ} (hPSD : S.PosSemidef)
    {c_min R : ℝ} (hc : 0 < c_min) {y : LiftSpace p} (hyP : y ∈ liftPoly p c_min R) :
    ‖liftGradG p (liftEMap S y)‖ ≤
      Real.sqrt ((p : ℝ) * c_min⁻¹ ^ 2 + Matrix.spectralNorm S * R ^ 2 + 1) := by
  have hprod_nn : 0 ≤ Matrix.spectralNorm S * R ^ 2 :=
    mul_nonneg (Matrix.spectralNorm_nonneg S) (sq_nonneg R)
  refine (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr ?_
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  have h1 : (∑ i : Fin p, ‖liftGradG p (liftEMap S y) (Sum.inl i)‖ ^ 2) ≤
      (p : ℝ) * c_min⁻¹ ^ 2 := by
    calc (∑ i : Fin p, ‖liftGradG p (liftEMap S y) (Sum.inl i)‖ ^ 2)
        ≤ ∑ _ : Fin p, c_min⁻¹ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simp only [liftGradG_inl, liftEMap_inl, Real.norm_eq_abs, abs_neg]
          have hyi : c_min ≤ y (Sum.inl i) := (lift_poly_props hyP).1 i
          rw [abs_of_pos (inv_pos.mpr (hc.trans_le hyi))]
          exact pow_le_pow_left₀ (inv_nonneg.mpr (hc.trans_le hyi).le) (inv_anti₀ hc hyi) 2
      _ = (p : ℝ) * c_min⁻¹ ^ 2 := by simp
  have h2 : (∑ ij : Fin p × Fin p, ‖liftGradG p (liftEMap S y) (Sum.inr ij)‖ ^ 2) ≤
      Matrix.spectralNorm S * R ^ 2 := by
    have hq : (∑ ij : Fin p × Fin p, ‖liftGradG p (liftEMap S y) (Sum.inr ij)‖ ^ 2) =
        (matOfLift y * CFC.sqrt S).frobNorm ^ 2 := by
      simp only [liftGradG_inr, liftEMap_inr, Real.norm_eq_abs, sq_abs]
      rw [Matrix.frobNorm_sq_eq_sum_sq, ← Finset.univ_product_univ, Finset.sum_product]
    have hsm := accordSmoothPart_eq_half_frobNormSq_mul_sqrt hPSD (matOfLift y)
    have hub := accordSmoothPart_le_spectralNorm_div_two S (matOfLift y)
    have hfrob_le : (matOfLift y).frobNorm ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (Matrix.frobNorm_nonneg _)
        ((frobNorm_le_entryL1Norm _).trans
          ((lift_entryL1Norm_le hc hyP).trans (lift_poly_props hyP).2.2.2.2.2)) 2
    have hmul_le := mul_le_mul_of_nonneg_left hfrob_le
      (div_nonneg (Matrix.spectralNorm_nonneg S) zero_le_two)
    rw [hq]; linarith
  linarith

private lemma lift_F_diff_le {S : Matrix (Fin p) (Fin p) ℝ} (hPSD : S.PosSemidef)
    {lam c_min R : ℝ} (hlam : 0 < lam) (hc : 0 < c_min)
    {yHat y : LiftSpace p} (hyHat : yHat ∈ liftPoly p c_min R) (hyP : y ∈ liftPoly p c_min R) :
    liftF S lam y - liftF S lam yHat ≤
      (p : ℝ) * (-Real.log c_min + Real.log R) + (Matrix.spectralNorm S / 2) * R ^ 2 +
        lam * R + 1 := by
  have hlog_y : -(∑ i : Fin p, Real.log (y (Sum.inl i))) ≤ (p : ℝ) * (-Real.log c_min) := by
    rw [← Finset.sum_neg_distrib]
    exact (Finset.sum_le_sum fun i _ ↦ neg_le_neg (Real.log_le_log hc
      ((lift_poly_props hyP).1 i))).trans_eq (by simp)
  have hsm_y : accordSmoothPart S (matOfLift y) ≤ (Matrix.spectralNorm S / 2) * R ^ 2 := by
    have hfrob_le : (matOfLift y).frobNorm ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (Matrix.frobNorm_nonneg _)
        ((frobNorm_le_entryL1Norm _).trans
          ((lift_hP_F_ge hPSD hc hlam hyP).2.1.trans (lift_poly_props hyP).2.2.2.2.2)) 2
    exact (accordSmoothPart_le_spectralNorm_div_two S (matOfLift y)).trans
      (mul_le_mul_of_nonneg_left hfrob_le
        (div_nonneg (Matrix.spectralNorm_nonneg S) zero_le_two))
  have hb_y : ⟪liftBVec p lam, y⟫ ≤ lam * R := by
    rw [inner_liftBVec]; exact mul_le_mul_of_nonneg_left (lift_poly_props hyP).2.2.2.2.2 hlam.le
  have hFy_ub : liftF S lam y ≤
      (p : ℝ) * (-Real.log c_min) + (Matrix.spectralNorm S / 2) * R ^ 2 + lam * R := by
    rw [liftF_def, liftGBar_eval hPSD y, accordRisk_def, ← accordSmoothPart_def]
    simp only [matOfLift_diag]; linarith
  have hFyHat_lb : -(p : ℝ) * Real.log R ≤ liftF S lam yHat := by
    have hlog_hat : (∑ i : Fin p, Real.log (yHat (Sum.inl i))) ≤ (p : ℝ) * Real.log R :=
      (Finset.sum_le_sum fun i _ ↦ Real.log_le_log (hc.trans_le ((lift_poly_props hyHat).1 i))
        (lift_poly_coord_bounds hc hyHat (Sum.inl i)).2).trans_eq (by simp)
    have hb_hat : 0 ≤ ⟪liftBVec p lam, yHat⟫ := by
      rw [inner_liftBVec]
      exact mul_nonneg hlam.le (Finset.sum_nonneg fun idx _ ↦
        (lift_poly_coord_bounds hc hyHat idx).1)
    rw [liftF_def, liftGBar_eval hPSD yHat, accordRisk_def, ← accordSmoothPart_def]
    simp only [matOfLift_diag]; linarith [accordSmoothPart_nonneg hPSD (matOfLift yHat)]
  linarith [show (p : ℝ) * (-Real.log c_min + Real.log R) =
    (p : ℝ) * (-Real.log c_min) + (p : ℝ) * Real.log R by ring]

private lemma lift_gBar_lip {S : Matrix (Fin p) (Fin p) ℝ} {c_min R L_g : ℝ}
    (hR : 0 < R) (hc : 0 < c_min)
    (hgrad : ∀ w ∈ liftPoly p c_min R, ‖liftGradG p (liftEMap S w)‖ ≤ L_g)
    {y yHat : LiftSpace p} (hyP : y ∈ liftPoly p c_min R) (hyHat : yHat ∈ liftPoly p c_min R) :
    |liftGBar p (liftEMap S y) - liftGBar p (liftEMap S yHat)| ≤
      L_g * ‖liftEMap S y - liftEMap S yHat‖ := by
  apply abs_le.mpr; constructor
  · have hsc := lift_strong_convex (S := S) hR hc hyP hyHat
    have hcs := (neg_le_abs _).trans <| (abs_real_inner_le_norm (liftGradG p (liftEMap S yHat))
      (liftEMap S y - liftEMap S yHat)).trans <|
      mul_le_mul_of_nonneg_right (hgrad yHat hyHat) (norm_nonneg _)
    linarith [(by positivity :
      0 ≤ (min (1 / (2 * R ^ 2)) 1 / 2) * ‖liftEMap S y - liftEMap S yHat‖ ^ 2)]
  · have hsc := lift_strong_convex (S := S) hR hc hyHat hyP
    have hinner_neg : ⟪liftGradG p (liftEMap S y), liftEMap S yHat - liftEMap S y⟫ =
        -⟪liftGradG p (liftEMap S y), liftEMap S y - liftEMap S yHat⟫ := by
      rw [← inner_neg_right, neg_sub]
    have hcs := (real_inner_le_norm (liftGradG p (liftEMap S y))
      (liftEMap S y - liftEMap S yHat)).trans
      (mul_le_mul_of_nonneg_right (hgrad y hyP) (norm_nonneg _))
    linarith [(by positivity :
      0 ≤ (min (1 / (2 * R ^ 2)) 1 / 2) * ‖liftEMap S yHat - liftEMap S y‖ ^ 2)]

private lemma lift_slice_eq {S : Matrix (Fin p) (Fin p) ℝ} (hPSD : S.PosSemidef)
    {lam c_min R : ℝ} (hc : 0 < c_min) (hlam : 0 < lam)
    {ΩHat : Matrix (Fin p) (Fin p) ℝ} (hUniq : ∀ Ω ∈ accordDom p,
      accordObj S lam Ω ≤ accordObj S lam ΩHat → Ω = ΩHat)
    (hyHat_P : liftOfMat ΩHat ∈ liftPoly p c_min R)
    (hFyHat : liftF S lam (liftOfMat ΩHat) = accordObj S lam ΩHat) :
    {y ∈ liftPoly p c_min R |
        liftAAff S lam y = liftAAff S lam (liftOfMat ΩHat)} = {liftOfMat ΩHat} := by
  let yHat := liftOfMat ΩHat; ext y; refine ⟨fun ⟨hyP, hAy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · have hEy : liftEMap S y = liftEMap S yHat := by
      ext zidx; exact congrArg (fun w : FSpace p ↦ w (Sum.inl zidx)) hAy
    have hby : ⟪liftBVec p lam, y⟫ = ⟪liftBVec p lam, yHat⟫ :=
      congrArg (fun w : FSpace p ↦ w (Sum.inr ())) hAy
    have hmat_le : accordObj S lam (matOfLift y) ≤ accordObj S lam ΩHat := by
      have hFy_eq : liftF S lam y = liftF S lam yHat := by rw [liftF_def, liftF_def, hEy, hby]
      linarith [(lift_hP_F_ge hPSD hc hlam hyP).2.2.1, hFyHat]
    have hmat_eq := hUniq (matOfLift y) (lift_hP_F_ge hPSD hc hlam hyP).1 hmat_le
    have hobj_eq : accordObj S lam (matOfLift y) = liftF S lam y := by
      rw [hmat_eq, ← hFyHat, liftF_def, liftF_def, hEy, hby]
    rw [Set.mem_singleton_iff, (lift_hP_F_ge hPSD hc hlam hyP).2.2.2 hobj_eq, hmat_eq]
  · rw [Set.mem_singleton_iff.mp hy]; exact ⟨hyHat_P, rfl⟩

private lemma lift_eb_step {S : Matrix (Fin p) (Fin p) ℝ} (hPSD : S.PosSemidef)
    {lam c_min R : ℝ} (hlam : 0 < lam) (hc : 0 < c_min) (hR : 0 < R)
    {yHat y : LiftSpace p} (hyHat : yHat ∈ liftPoly p c_min R) (hyP : y ∈ liftPoly p c_min R)
    (hF_min : ∀ w ∈ liftPoly p c_min R, liftF S lam yHat ≤ liftF S lam w) :
    let ν := min (1 / (2 * R ^ 2)) 1
    let L_g := Real.sqrt ((p : ℝ) * c_min⁻¹ ^ 2 + Matrix.spectralNorm S * R ^ 2 + 1)
    let M_F := (p : ℝ) * (-Real.log c_min + Real.log R) +
      (Matrix.spectralNorm S / 2) * R ^ 2 + lam * R + 1
    ‖liftAAff S lam y - liftAAff S lam yHat‖ ^ 2 ≤
      (2 / ν + 2 * M_F + 4 * L_g ^ 2 / ν) * (liftF S lam y - liftF S lam yHat) := by
  intro ν L_g M_F
  have hν_pos : 0 < ν := lt_min (by positivity) zero_lt_one
  have hΔF_nn : 0 ≤ liftF S lam y - liftF S lam yHat := sub_nonneg.mpr (hF_min y hyP)
  have hE_bound : ‖liftEMap S y - liftEMap S yHat‖ ^ 2 ≤
      (2 / ν) * (liftF S lam y - liftF S lam yHat) := by
    have hsc := lift_strong_convex (S := S) hR hc hyP hyHat
    have hvi := lift_opt_vi hc hyHat hF_min hyP
    have hsum_F : liftF S lam y - liftF S lam yHat =
        (liftGBar p (liftEMap S y) - liftGBar p (liftEMap S yHat) -
          ⟪liftGradG p (liftEMap S yHat), liftEMap S y - liftEMap S yHat⟫) +
          (⟪liftGradG p (liftEMap S yHat), liftEMap S y - liftEMap S yHat⟫ +
            ⟪liftBVec p lam, y - yHat⟫) := by
      rw [liftF_def, liftF_def, inner_sub_right (liftBVec p lam)]; ring
    have hmul : (ν / 2) * ‖liftEMap S y - liftEMap S yHat‖ ^ 2 ≤
        liftF S lam y - liftF S lam yHat := by dsimp [ν]; linarith
    have : ν ≠ 0 := hν_pos.ne'
    rw [show ‖liftEMap S y - liftEMap S yHat‖ ^ 2 =
        (2 / ν) * ((ν / 2) * ‖liftEMap S y - liftEMap S yHat‖ ^ 2) by field_simp]
    exact mul_le_mul_of_nonneg_left hmul (by positivity)
  have hb_bound : (⟪liftBVec p lam, y⟫ - ⟪liftBVec p lam, yHat⟫) ^ 2 ≤
      (2 * M_F + 4 * L_g ^ 2 / ν) * (liftF S lam y - liftF S lam yHat) := by
    have hb_eq : ⟪liftBVec p lam, y⟫ - ⟪liftBVec p lam, yHat⟫ =
        (liftF S lam y - liftF S lam yHat) -
          (liftGBar p (liftEMap S y) - liftGBar p (liftEMap S yHat)) := by
      rw [liftF_def, liftF_def]; ring
    have hsq2 : (⟪liftBVec p lam, y⟫ - ⟪liftBVec p lam, yHat⟫) ^ 2 ≤
        2 * (liftF S lam y - liftF S lam yHat) ^ 2 +
          2 * (liftGBar p (liftEMap S y) - liftGBar p (liftEMap S yHat)) ^ 2 := by
      rw [hb_eq]; linarith [sq_nonneg ((liftF S lam y - liftF S lam yHat) +
        (liftGBar p (liftEMap S y) - liftGBar p (liftEMap S yHat)))]
    have hF_sq : (liftF S lam y - liftF S lam yHat) ^ 2 ≤
        M_F * (liftF S lam y - liftF S lam yHat) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (lift_F_diff_le hPSD hlam hc hyHat hyP) hΔF_nn
    have hg_sq : (liftGBar p (liftEMap S y) - liftGBar p (liftEMap S yHat)) ^ 2 ≤
        L_g ^ 2 * ‖liftEMap S y - liftEMap S yHat‖ ^ 2 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (lift_gBar_lip hR hc
        (fun w hw ↦ lift_grad_norm_le hPSD hc hw) hyP hyHat) 2).trans_eq (mul_pow _ _ _)
    have hg_F : 2 * (liftGBar p (liftEMap S y) - liftGBar p (liftEMap S yHat)) ^ 2 ≤
        (4 * L_g ^ 2 / ν) * (liftF S lam y - liftF S lam yHat) := by
      calc 2 * (liftGBar p (liftEMap S y) - liftGBar p (liftEMap S yHat)) ^ 2
          ≤ 2 * (L_g ^ 2 * ‖liftEMap S y - liftEMap S yHat‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hg_sq zero_le_two
        _ ≤ 2 * L_g ^ 2 * ((2 / ν) * (liftF S lam y - liftF S lam yHat)) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hE_bound (by positivity)
        _ = (4 * L_g ^ 2 / ν) * (liftF S lam y - liftF S lam yHat) := by ring
    linarith
  have hA_sq : ‖liftAAff S lam y - liftAAff S lam yHat‖ ^ 2 =
      ‖liftEMap S y - liftEMap S yHat‖ ^ 2 +
        (⟪liftBVec p lam, y⟫ - ⟪liftBVec p lam, yHat⟫) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, PiLp.norm_sq_eq_of_L2]
    simp only [Fintype.sum_unique]; congr 1
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; rfl
  linarith

private theorem exists_error_bound_of_unique_min {S : Matrix (Fin p) (Fin p) ℝ}
    (_hSymm : S.IsSymm) (hPSD : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    {ΩHat : Matrix (Fin p) (Fin p) ℝ} (hOpt : IsAccordEstimator S lam ΩHat)
    (hUniq : ∀ Ω ∈ accordDom p, accordObj S lam Ω ≤ accordObj S lam ΩHat → Ω = ΩHat) :
    ∃ κ > 0, ∀ Ω ∈ accordDom p, accordObj S lam Ω ≤ accordObj S lam 1 →
      (Ω - ΩHat).frobNorm ^ 2 ≤ 2 * κ * (accordObj S lam Ω - accordObj S lam ΩHat) := by
  let M := accordObj S lam 1
  obtain ⟨hR1, hc_pos, hc_le, _⟩ := sublevel_bounds hPSD hlam M
  let R := sublevelRadius p lam M; let c_min := sublevelDiagMin p lam M
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  let P := liftPoly p c_min R
  have hP_poly := isConvexPolyhedron_liftPoly p c_min R
  obtain ⟨hΩHat_dom, hΩHat_min⟩ := isAccordEstimator_iff.mp hOpt
  obtain ⟨hyHat_P, hyHat_mat, hyHat_sum⟩ :=
    lift_hlift_mem hPSD hlam hΩHat_dom (hΩHat_min 1 (one_mem_accordDom p))
  let yHat := liftOfMat ΩHat
  have hFyHat : liftF S lam yHat = accordObj S lam ΩHat := by
    rw [liftF_def, liftGBar_eval hPSD, inner_liftBVec, hyHat_mat, hyHat_sum, ← accordObj_def]
  have hF_min : ∀ y ∈ P, liftF S lam yHat ≤ liftF S lam y := fun y hy ↦ by
    rw [hFyHat]; exact (hΩHat_min _ (lift_hP_F_ge hPSD hc_pos hlam hy).1).trans
      (lift_hP_F_ge hPSD hc_pos hlam hy).2.2.1
  have hslice_eq := lift_slice_eq hPSD hc_pos hlam hUniq hyHat_P hFyHat
  have hslice_ne : ({y ∈ P | liftAAff S lam y = liftAAff S lam yHat}).Nonempty :=
    ⟨yHat, hyHat_P, rfl⟩
  obtain ⟨θ, hθ_pos, hhoff⟩ := TauCeti.exists_hoffman_bound_inter_affine hP_poly
    (liftAAff S lam) (liftAAff S lam yHat) hslice_ne
  have hdist_hoff : ∀ y ∈ P, ‖y - yHat‖ ≤ θ * ‖liftAAff S lam y - liftAAff S lam yHat‖ :=
    fun y hyP ↦ by
      have hhy := hhoff y hyP
      let hpoly_int := TauCeti.isConvexPolyhedron_inter_affine hP_poly (liftAAff S lam)
        (liftAAff S lam yHat)
      have hproj_eq : GameTheory.hilbertProjection _ hslice_ne
          hpoly_int.isClosed.isComplete hpoly_int.convex y = yHat := by
        rw [← Set.mem_singleton_iff, ← hslice_eq]
        exact GameTheory.hilbertProjection_mem _ hslice_ne hpoly_int.isClosed.isComplete
          hpoly_int.convex y
      rwa [hproj_eq] at hhy
  let ν := min (1 / (2 * R ^ 2)) 1
  let L_g := Real.sqrt ((p : ℝ) * c_min⁻¹ ^ 2 + Matrix.spectralNorm S * R ^ 2 + 1)
  let M_F := (p : ℝ) * (-Real.log c_min + Real.log R) + (Matrix.spectralNorm S / 2) * R ^ 2 +
    lam * R + 1
  have hMF_pos : 0 < M_F := by
    have hlogc : Real.log c_min ≤ 0 := Real.log_nonpos hc_pos.le (hc_le.trans (by norm_num))
    have h1 : 0 ≤ (p : ℝ) * (-Real.log c_min + Real.log R) :=
      mul_nonneg (Nat.cast_nonneg p) (by linarith [Real.log_nonneg hR1])
    have := Matrix.spectralNorm_nonneg S; dsimp [M_F]; positivity
  have hν_pos : 0 < ν := lt_min (by positivity) zero_lt_one
  let κ : ℝ := θ ^ 2 * (2 / ν + 2 * M_F + 4 * L_g ^ 2 / ν)
  refine ⟨κ, mul_pos (pow_pos hθ_pos 2) (by positivity), fun Ω hΩ hΩ_le ↦ ?_⟩
  obtain ⟨hyP, hy_mat, hy_sum⟩ := lift_hlift_mem hPSD hlam hΩ hΩ_le
  let y := liftOfMat Ω
  have hFy : liftF S lam y = accordObj S lam Ω := by
    rw [liftF_def, liftGBar_eval hPSD, inner_liftBVec, hy_mat, hy_sum, ← accordObj_def]
  have hy_sq : ‖y - yHat‖ ^ 2 ≤ κ * (liftF S lam y - liftF S lam yHat) :=
    ((pow_le_pow_left₀ (norm_nonneg _) (hdist_hoff y hyP) 2).trans_eq (mul_pow _ _ _)).trans
      ((mul_le_mul_of_nonneg_left (lift_eb_step hPSD hlam hc_pos hR_pos hyHat_P hyP hF_min)
        (sq_nonneg θ)).trans_eq (by ring))
  calc (Ω - ΩHat).frobNorm ^ 2 = (matOfLift y - matOfLift yHat).frobNorm ^ 2 := by
        rw [hy_mat, hyHat_mat]
    _ ≤ 2 * ‖y - yHat‖ ^ 2 := frobNormSq_matOfLift_sub_le y yHat
    _ ≤ 2 * (κ * (liftF S lam y - liftF S lam yHat)) :=
        mul_le_mul_of_nonneg_left hy_sq zero_le_two
    _ = 2 * κ * (accordObj S lam Ω - accordObj S lam ΩHat) := by
        rw [hFy, hFyHat]; dsimp [κ]; ring

end PolyhedralLifting

section PublicErrorBound
variable {p : ℕ}

private lemma exists_accord_error_bound_const (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ (S.IsSymm → S.PosSemidef → 0 < lam →
      ∀ ΩHat : Matrix (Fin p) (Fin p) ℝ, IsAccordEstimator S lam ΩHat →
        (∀ Ω ∈ accordDom p, accordObj S lam Ω ≤ accordObj S lam ΩHat → Ω = ΩHat) →
        ∀ Ω ∈ accordDom p, accordObj S lam Ω ≤ accordObj S lam 1 →
          (Ω - ΩHat).frobNorm ^ 2 ≤ 2 * κ * (accordObj S lam Ω - accordObj S lam ΩHat)) := by
  classical
  by_cases h : S.IsSymm ∧ S.PosSemidef ∧ 0 < lam ∧
      ∃ ΩHat : Matrix (Fin p) (Fin p) ℝ, IsAccordEstimator S lam ΩHat ∧
        ∀ Ω ∈ accordDom p, accordObj S lam Ω ≤ accordObj S lam ΩHat → Ω = ΩHat
  · obtain ⟨hSymm, hPSD, hlam, Ω₀, hOpt₀, hUniq₀⟩ := h
    obtain ⟨κ, hκ_pos, hκ⟩ := exists_error_bound_of_unique_min hSymm hPSD hlam hOpt₀ hUniq₀
    refine ⟨κ, hκ_pos, fun _ _ _ ΩHat hOpt _ Ω hΩ hle ↦ ?_⟩
    rw [hUniq₀ ΩHat (isAccordEstimator_iff.mp hOpt).1
      ((isAccordEstimator_iff.mp hOpt).2 Ω₀ (isAccordEstimator_iff.mp hOpt₀).1)]
    exact hκ Ω hΩ hle
  · exact ⟨1, zero_lt_one, fun hSymm hPSD hlam ΩHat hOpt hUniq _ _ _ ↦
      absurd ⟨hSymm, hPSD, hlam, ΩHat, hOpt, hUniq⟩ h⟩

/-- Global polyhedral Lojasiewicz error-bound constant `κ > 0` depending only on `(S, lam)`. -/
noncomputable def accordErrorBoundConst (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) : ℝ :=
  (exists_accord_error_bound_const S lam).choose

/-- Positivity of `accordErrorBoundConst S lam`. -/
theorem accordErrorBoundConst_pos (S : Matrix (Fin p) (Fin p) ℝ) (lam : ℝ) :
    0 < accordErrorBoundConst S lam :=
  (exists_accord_error_bound_const S lam).choose_spec.1

/-- Quadratic Lojasiewicz error bound on the canonical sublevel set
`{Ω ∈ accordDom p | accordObj S lam Ω ≤ accordObj S lam 1}` for any unique ACCORD minimizer. -/
theorem exists_accord_quadratic_error_bound {S : Matrix (Fin p) (Fin p) ℝ}
    (hSymm : S.IsSymm) (hPSD : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    {ΩHat : Matrix (Fin p) (Fin p) ℝ} (hOpt : IsAccordEstimator S lam ΩHat)
    (hUniq : ∀ Ω ∈ accordDom p, accordObj S lam Ω ≤ accordObj S lam ΩHat → Ω = ΩHat) :
    0 < accordErrorBoundConst S lam ∧
      ∀ Ω ∈ accordDom p, accordObj S lam Ω ≤ accordObj S lam 1 →
        (Ω - ΩHat).frobNorm ^ 2 ≤
          2 * accordErrorBoundConst S lam * (accordObj S lam Ω - accordObj S lam ΩHat) :=
  ⟨accordErrorBoundConst_pos S lam,
    (exists_accord_error_bound_const S lam).choose_spec.2 hSymm hPSD hlam ΩHat hOpt hUniq⟩

/-- Kurdyka-Lojasiewicz subgradient inequality with desingularizing function
`φ(s) = 2 √(2 κ s)` on the sublevel set `{accordObj S lam Ω ≤ accordObj S lam 1}`. -/
theorem accord_kl_inequality {S : Matrix (Fin p) (Fin p) ℝ} (hSymm : S.IsSymm)
    (hPSD : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) {ΩHat : Matrix (Fin p) (Fin p) ℝ}
    (hOpt : IsAccordEstimator S lam ΩHat)
    (hUniq : ∀ Ω ∈ accordDom p, accordObj S lam Ω ≤ accordObj S lam ΩHat → Ω = ΩHat)
    {Ω W : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω ∈ accordDom p)
    (hSub : accordObj S lam Ω ≤ accordObj S lam 1)
    (hStrict : accordObj S lam ΩHat < accordObj S lam Ω)
    (hW : MemAccordObjSubdiff S lam Ω W) :
    1 ≤ (Real.sqrt (2 * accordErrorBoundConst S lam) /
        Real.sqrt (accordObj S lam Ω - accordObj S lam ΩHat)) * W.frobNorm := by
  let κ := accordErrorBoundConst S lam; have hκ_pos : 0 < κ := accordErrorBoundConst_pos S lam
  let r := accordObj S lam Ω - accordObj S lam ΩHat
  have hr_pos : 0 < r := sub_pos.mpr hStrict
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hconv := hW.subgrad_ineq hSymm hPSD hlam.le (isAccordEstimator_iff.mp hOpt).1
  have hinner_neg : Matrix.frobInner W (ΩHat - Ω) = -Matrix.frobInner W (Ω - ΩHat) := by
    rw [show ΩHat - Ω = (-1 : ℝ) • (Ω - ΩHat) by ext i j; simp, Matrix.frobInner_smul_right]
    ring
  have hr_le_cs : r ≤ W.frobNorm * (Ω - ΩHat).frobNorm :=
    (by dsimp [r]; linarith : r ≤ Matrix.frobInner W (Ω - ΩHat)).trans
      ((le_abs_self _).trans (abs_frobInner_le_frobNorm_mul W (Ω - ΩHat)))
  have heb := (exists_accord_quadratic_error_bound hSymm hPSD hlam hOpt hUniq).2 Ω hΩ hSub
  have hnorm_eb : (Ω - ΩHat).frobNorm ≤ Real.sqrt (2 * κ) * Real.sqrt r := by
    rw [← Real.sqrt_sq (Matrix.frobNorm_nonneg _), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt heb
  have hprod : Real.sqrt r * Real.sqrt r ≤ Real.sqrt r * (Real.sqrt (2 * κ) * W.frobNorm) :=
    calc Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr_pos.le
      _ ≤ W.frobNorm * (Real.sqrt (2 * κ) * Real.sqrt r) :=
          hr_le_cs.trans (mul_le_mul_of_nonneg_left hnorm_eb (Matrix.frobNorm_nonneg W))
      _ = Real.sqrt r * (Real.sqrt (2 * κ) * W.frobNorm) := by ring
  rw [div_mul_eq_mul_div, one_le_div hsr_pos]
  exact le_of_mul_le_mul_left hprod hsr_pos

end PublicErrorBound

end Papers.arxiv_2412_11554
