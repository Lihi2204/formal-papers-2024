module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. R. Olimov, U. A. Rozikov, "Dynamical
   systems of an infinite-dimensional non-linear operator", arXiv:2402.15479,
   https://arxiv.org/abs/2402.15479v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15479.Defs
public import Papers.arxiv_2402_15479.SymmetricFixedPoints

/-!
# Fixed Points of the Symmetric Operators $W$ and $F$

Formalization of Section 3.1 (`arXiv:2402.15479v1`, lines 293–386) of U. R. Olimov and
U. A. Rozikov, *Dynamical systems of an infinite-dimensional non-linear operator*:
asymmetric fixed points $p_1, p_2, p_3, p_4$, complete classification of $\mathrm{Fix}(W)$
(Lemma 3), and complete classification of $\mathrm{Fix}(F)$
(Theorem 2).
-/

public section

namespace Papers.arxiv_2402_15479

open Filter Topology Set Function Complex

/-! ### Closed Forms for Asymmetric Fixed Points (Lines 330 and 360–363) -/
section AsymmetricFixedPoints
/-- Asymmetric fixed-point coordinate `t₁` (Section 3.1, line 360). -/
noncomputable def asymFixedPtT1 (θ L : ℝ) : ℝ :=
  (1 / 16 : ℝ) * (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1)) +
    Real.sqrt (2 * L - 4 * θ - 12 + 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L))) ^ 2
/-- Asymmetric fixed-point coordinate `t₂` (Section 3.1, line 361). -/
noncomputable def asymFixedPtT2 (θ L : ℝ) : ℝ :=
  (1 / 16 : ℝ) * (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1)) -
    Real.sqrt (2 * L - 4 * θ - 12 + 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L))) ^ 2
/-- Asymmetric fixed-point coordinate `t₃` (Section 3.1, line 362). -/
noncomputable def asymFixedPtT3 (θ L : ℝ) : ℝ :=
  (1 / 16 : ℝ) * (Real.sqrt L - Real.sqrt (L - 4 * (θ - 1)) +
    Real.sqrt (2 * L - 4 * θ - 12 - 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L))) ^ 2
/-- Asymmetric fixed-point coordinate `t₄` (Section 3.1, line 363). -/
noncomputable def asymFixedPtT4 (θ L : ℝ) : ℝ :=
  (1 / 16 : ℝ) * (Real.sqrt L - Real.sqrt (L - 4 * (θ - 1)) -
    Real.sqrt (2 * L - 4 * θ - 12 - 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L))) ^ 2
/-- First asymmetric fixed point `p₁ = (t₁, t₂)` (line 330). -/
@[expose] noncomputable def asymFixedPt1 (θ L : ℝ) : ℝ × ℝ := (asymFixedPtT1 θ L, asymFixedPtT2 θ L)
/-- Second asymmetric fixed point `p₂ = (t₂, t₁)` (line 330). -/
@[expose] noncomputable def asymFixedPt2 (θ L : ℝ) : ℝ × ℝ := (asymFixedPtT2 θ L, asymFixedPtT1 θ L)
/-- Third asymmetric fixed point `p₃ = (t₃, t₄)` (line 330). -/
@[expose] noncomputable def asymFixedPt3 (θ L : ℝ) : ℝ × ℝ := (asymFixedPtT3 θ L, asymFixedPtT4 θ L)
/-- Fourth asymmetric fixed point `p₄ = (t₄, t₃)` (line 330). -/
@[expose] noncomputable def asymFixedPt4 (θ L : ℝ) : ℝ × ℝ := (asymFixedPtT4 θ L, asymFixedPtT3 θ L)
lemma asymFixedPt1_def (θ L : ℝ) : asymFixedPt1 θ L = (asymFixedPtT1 θ L, asymFixedPtT2 θ L) := rfl
lemma asymFixedPt2_def (θ L : ℝ) : asymFixedPt2 θ L = (asymFixedPtT2 θ L, asymFixedPtT1 θ L) := rfl
lemma asymFixedPt3_def (θ L : ℝ) : asymFixedPt3 θ L = (asymFixedPtT3 θ L, asymFixedPtT4 θ L) := rfl
lemma asymFixedPt4_def (θ L : ℝ) : asymFixedPt4 θ L = (asymFixedPtT4 θ L, asymFixedPtT3 θ L) := rfl
lemma asymFixedPtT1_def (θ L : ℝ) :
    asymFixedPtT1 θ L = (1 / 16 : ℝ) * (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1)) +
      Real.sqrt (2 * L - 4 * θ - 12 + 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L))) ^ 2 := by
  rfl
lemma asymFixedPtT2_def (θ L : ℝ) :
    asymFixedPtT2 θ L = (1 / 16 : ℝ) * (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1)) -
      Real.sqrt (2 * L - 4 * θ - 12 + 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L))) ^ 2 := by
  rfl
lemma asymFixedPtT3_def (θ L : ℝ) :
    asymFixedPtT3 θ L = (1 / 16 : ℝ) * (Real.sqrt L - Real.sqrt (L - 4 * (θ - 1)) +
      Real.sqrt (2 * L - 4 * θ - 12 - 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L))) ^ 2 := by
  rfl
lemma asymFixedPtT4_def (θ L : ℝ) :
    asymFixedPtT4 θ L = (1 / 16 : ℝ) * (Real.sqrt L - Real.sqrt (L - 4 * (θ - 1)) -
      Real.sqrt (2 * L - 4 * θ - 12 - 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L))) ^ 2 := by
  rfl
private lemma isFixedPt_opWSym_of_uv {θ L a b : ℝ} (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = 1) (hq : (a + b) ^ 2 - Real.sqrt L * (a + b) + (θ - 1) = 0) :
    IsFixedPt (opWSym θ L) (a ^ 2, b ^ 2) := by
  have hsL := Real.sqrt_pos.mpr hL; have hsL2 := Real.sq_sqrt hL.le
  have h1 : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 := by linear_combination 2 * hab
  have hden : 1 + θ + a ^ 2 + b ^ 2 = Real.sqrt L * (a + b) := by linarith
  have hab_ne : a + b ≠ 0 := by linarith
  have hstep : ∀ x y : ℝ, x * y = 1 → x + y = a + b →
      L * ((1 + x ^ 2) / (1 + θ + a ^ 2 + b ^ 2)) ^ 2 = x ^ 2 := fun x y hxy hsum ↦ by
    rw [hden]; have hx : 1 + x ^ 2 = x * (a + b) := by linear_combination -hxy + x * hsum
    calc L * ((1 + x ^ 2) / (Real.sqrt L * (a + b))) ^ 2 =
          Real.sqrt L ^ 2 * ((x * (a + b)) / (Real.sqrt L * (a + b))) ^ 2 := by rw [hsL2, hx]
      _ = x ^ 2 := by field_simp [hsL.ne', hab_ne]
  exact Prod.ext (by simp only [opWSym_fst]; exact hstep a b hab rfl)
    (by simp only [opWSym_snd]; exact hstep b a (mul_comm a b ▸ hab) (add_comm b a))
private lemma asym_xi1_gt2 {θ L : ℝ} (hL : 0 < L)
    (hΔ : 4 * (θ - 1) ≤ L) (hgt : 5 < θ ∨ (θ + 3) ^ 2 / 4 < L) :
    4 < Real.sqrt L + Real.sqrt (L - 4 * (θ - 1)) := by
  have hsL := Real.sqrt_pos.mpr hL; have hsD : 0 ≤ Real.sqrt (L - 4 * (θ - 1)) := Real.sqrt_nonneg _
  have hsL2 := Real.sq_sqrt hL.le; have hsD2 := Real.sq_sqrt (by linarith : 0 ≤ L - 4 * (θ - 1))
  by_cases hθ5 : 5 < θ
  · have : 16 < L := by linarith
    have : 4 < Real.sqrt L := by nlinarith
    linarith
  · push Not at hθ5; have hsq : (θ + 3) ^ 2 / 4 < L := hgt.resolve_left (not_lt.mpr hθ5)
    by_cases hθm3 : θ < -3
    · have : 16 < L - 4 * (θ - 1) := by linarith
      have : 4 < Real.sqrt (L - 4 * (θ - 1)) := by nlinarith
      linarith
    · push Not at hθm3; have h3 : θ + 3 < 2 * Real.sqrt L := by nlinarith
      have h5D : 5 - θ < 2 * Real.sqrt (L - 4 * (θ - 1)) := by
        have : (5 - θ) ^ 2 < (2 * Real.sqrt (L - 4 * (θ - 1))) ^ 2 := by
          nlinarith [sq_nonneg (θ - 5)]
        nlinarith
      have hprod : (θ + 3) * (5 - θ) < 4 * Real.sqrt L * Real.sqrt (L - 4 * (θ - 1)) := by nlinarith
      have hsq_sum : 16 < (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) ^ 2 := by
        nlinarith [sq_nonneg (θ - 1)]
      nlinarith
private lemma uv_quad_branch_props {θ L ξ rad : ℝ} (hL : 0 < L) (hξ2 : 2 < ξ)
    (hξ_eq : ξ ^ 2 - Real.sqrt L * ξ + (θ - 1) = 0) (hrad : rad = 4 * (ξ ^ 2 - 4)) :
    let tPlus := (1 / 16 : ℝ) * (2 * ξ + Real.sqrt rad) ^ 2
    let tMinus := (1 / 16 : ℝ) * (2 * ξ - Real.sqrt rad) ^ 2
    (∃ a b : ℝ, a * b = 1 ∧ a + b = ξ ∧ tPlus = a ^ 2 ∧ tMinus = b ^ 2) ∧
    0 < tMinus ∧ tMinus < 1 ∧ 1 < tPlus ∧ tPlus * tMinus = 1 ∧ tPlus + tMinus = ξ ^ 2 - 2 ∧
      IsFixedPt (opWSym θ L) (tPlus, tMinus) ∧ IsFixedPt (opWSym θ L) (tMinus, tPlus) := by
  have hξ_sq : 0 < ξ ^ 2 - 4 := by nlinarith
  have hsq_in : Real.sqrt (ξ ^ 2 - 4) ^ 2 = ξ ^ 2 - 4 := Real.sq_sqrt hξ_sq.le
  have hr : Real.sqrt rad = 2 * Real.sqrt (ξ ^ 2 - 4) := by
    rw [hrad, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  obtain ⟨u, hu_def⟩ : ∃ u, u = (ξ + Real.sqrt (ξ ^ 2 - 4)) / 2 := ⟨_, rfl⟩
  obtain ⟨v, hv_def⟩ : ∃ v, v = (ξ - Real.sqrt (ξ ^ 2 - 4)) / 2 := ⟨_, rfl⟩
  have huv : u * v = 1 := by rw [hu_def, hv_def]; linear_combination -(1 / 4 : ℝ) * hsq_in
  have hu_gt1 : 1 < u := by
    rw [hu_def]; have : 0 < Real.sqrt (ξ ^ 2 - 4) := Real.sqrt_pos.mpr hξ_sq; linarith
  have hv_pos : 0 < v := by nlinarith
  have hv_lt1 : v < 1 := by nlinarith
  have htP : (1 / 16 : ℝ) * (2 * ξ + Real.sqrt rad) ^ 2 = u ^ 2 := by rw [hr, hu_def]; ring
  have htM : (1 / 16 : ℝ) * (2 * ξ - Real.sqrt rad) ^ 2 = v ^ 2 := by rw [hr, hv_def]; ring
  have huv_sum : u + v = ξ := by rw [hu_def, hv_def]; ring
  dsimp only; rw [htP, htM]
  refine ⟨⟨u, v, huv, huv_sum, rfl, rfl⟩, sq_pos_of_pos hv_pos, by nlinarith, by nlinarith,
    by linear_combination (u * v + 1) * huv,
    by rw [hu_def, hv_def]; linear_combination (1 / 2 : ℝ) * hsq_in,
    isFixedPt_opWSym_of_uv hL (by linarith) hv_pos huv (by rwa [huv_sum]),
    isFixedPt_opWSym_of_uv hL hv_pos (by linarith) (by linarith) (by rwa [add_comm v u, huv_sum])⟩
private lemma xi_pm_identities {θ L : ℝ} (hL : 0 < L) (hΔ : 4 * (θ - 1) ≤ L) (s : ℝ)
    (hs : s = Real.sqrt (L - 4 * (θ - 1)) ∨ s = -Real.sqrt (L - 4 * (θ - 1))) :
    let ξ := (Real.sqrt L + s) / 2
    ξ ^ 2 - Real.sqrt L * ξ + (θ - 1) = 0 ∧
      2 * L - 4 * θ - 12 + 2 * Real.sqrt L * s = 4 * (ξ ^ 2 - 4) := by
  have hsL2 := Real.sq_sqrt hL.le; have hsD2 := Real.sq_sqrt (by linarith : 0 ≤ L - 4 * (θ - 1))
  have hs2 : s ^ 2 = L - 4 * (θ - 1) := by rcases hs with rfl | rfl <;> [exact hsD2; linarith]
  dsimp only
  exact ⟨by linear_combination (1 / 4 : ℝ) * hs2 - (1 / 4 : ℝ) * hsL2,
    by linear_combination -hsL2 - hs2⟩
/-- Order, reciprocal, sum, and fixed-point properties of `asymFixedPt1` and `asymFixedPt2`. -/
lemma asym_pair12_props {θ L : ℝ} (hL : 0 < L)
    (hΔ : 4 * (θ - 1) ≤ L) (hgt : 5 < θ ∨ (θ + 3) ^ 2 / 4 < L) :
    0 < asymFixedPtT2 θ L ∧ asymFixedPtT2 θ L < 1 ∧ 1 < asymFixedPtT1 θ L ∧
    asymFixedPtT1 θ L * asymFixedPtT2 θ L = 1 ∧
    asymFixedPtT1 θ L + asymFixedPtT2 θ L =
      ((Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) / 2) ^ 2 - 2 ∧
    IsFixedPt (opWSym θ L) (asymFixedPt1 θ L) ∧
    IsFixedPt (opWSym θ L) (asymFixedPt2 θ L) := by
  have hsLD : Real.sqrt (L ^ 2 - 4 * (θ - 1) * L) = Real.sqrt L * Real.sqrt (L - 4 * (θ - 1)) := by
    rw [show L ^ 2 - 4 * (θ - 1) * L = L * (L - 4 * (θ - 1)) by ring, Real.sqrt_mul hL.le]
  obtain ⟨ξ1, hξ1_def⟩ : ∃ ξ1, ξ1 = (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) / 2 := ⟨_, rfl⟩
  have hξ1 : 2 < ξ1 := by rw [hξ1_def]; linarith [asym_xi1_gt2 hL hΔ hgt]
  obtain ⟨hξ1_eq, hrad1⟩ := xi_pm_identities hL hΔ _ (Or.inl rfl); rw [← hξ1_def] at hξ1_eq hrad1
  have hrad : 2 * L - 4 * θ - 12 + 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L) = 4 * (ξ1 ^ 2 - 4) := by
    rw [hsLD]; linear_combination hrad1
  have h2ξ : 2 * ξ1 = Real.sqrt L + Real.sqrt (L - 4 * (θ - 1)) := by rw [hξ1_def]; ring
  have h := (uv_quad_branch_props hL hξ1 hξ1_eq hrad).2; rw [h2ξ, hξ1_def] at h; exact h
/-- Order, reciprocal, comparison with `t₁, t₂`, and fixed-point properties of `asymFixedPt3`
and `asymFixedPt4`. -/
lemma asym_pair34_props {θ L : ℝ} (hθ : 5 < θ)
    (hL1 : 4 * (θ - 1) < L) (hL2 : L < (θ + 3) ^ 2 / 4) :
    0 < asymFixedPtT4 θ L ∧ asymFixedPtT4 θ L < 1 ∧ 1 < asymFixedPtT3 θ L ∧
    asymFixedPtT3 θ L < asymFixedPtT1 θ L ∧ asymFixedPtT2 θ L < asymFixedPtT4 θ L ∧
    asymFixedPtT3 θ L * asymFixedPtT4 θ L = 1 ∧
    IsFixedPt (opWSym θ L) (asymFixedPt3 θ L) ∧
    IsFixedPt (opWSym θ L) (asymFixedPt4 θ L) := by
  have hL : 0 < L := by linarith
  have hsL := Real.sqrt_pos.mpr hL
  have hsD := Real.sqrt_pos.mpr (by linarith : 0 < L - 4 * (θ - 1))
  have hsL2 := Real.sq_sqrt hL.le; have hsD2 := Real.sq_sqrt (by linarith : 0 ≤ L - 4 * (θ - 1))
  have hsLD : Real.sqrt (L ^ 2 - 4 * (θ - 1) * L) = Real.sqrt L * Real.sqrt (L - 4 * (θ - 1)) := by
    rw [show L ^ 2 - 4 * (θ - 1) * L = L * (L - 4 * (θ - 1)) by ring, Real.sqrt_mul hL.le]
  obtain ⟨ξ2, hξ2_def⟩ : ∃ ξ2, ξ2 = (Real.sqrt L - Real.sqrt (L - 4 * (θ - 1))) / 2 := ⟨_, rfl⟩
  have hξ2 : 2 < ξ2 := by
    have : 4 < Real.sqrt L := by nlinarith
    have : 2 * Real.sqrt L < θ + 3 := by nlinarith
    have : Real.sqrt (L - 4 * (θ - 1)) < Real.sqrt L - 4 := by nlinarith
    rw [hξ2_def]; linarith
  obtain ⟨hξ2_eq, hrad2⟩ := xi_pm_identities hL hL1.le _ (Or.inr rfl)
  rw [show (Real.sqrt L + -Real.sqrt (L - 4 * (θ - 1))) / 2 = ξ2 by
    rw [hξ2_def]; ring] at hξ2_eq hrad2
  have hrad : 2 * L - 4 * θ - 12 - 2 * Real.sqrt (L ^ 2 - 4 * (θ - 1) * L) = 4 * (ξ2 ^ 2 - 4) := by
    rw [hsLD]; linear_combination hrad2
  have h2ξ : 2 * ξ2 = Real.sqrt L - Real.sqrt (L - 4 * (θ - 1)) := by rw [hξ2_def]; ring
  have h : 0 < asymFixedPtT4 θ L ∧ asymFixedPtT4 θ L < 1 ∧ 1 < asymFixedPtT3 θ L ∧
      asymFixedPtT3 θ L * asymFixedPtT4 θ L = 1 ∧
      asymFixedPtT3 θ L + asymFixedPtT4 θ L = ξ2 ^ 2 - 2 ∧
      IsFixedPt (opWSym θ L) (asymFixedPt3 θ L) ∧ IsFixedPt (opWSym θ L) (asymFixedPt4 θ L) := by
    have h0 := (uv_quad_branch_props hL hξ2 hξ2_eq hrad).2; rw [h2ξ] at h0; exact h0
  obtain ⟨ht4, ht4_1, ht3_1, h34, hsum34, hf3, hf4⟩ := h
  obtain ⟨ht2, _, ht1_1, h12, hsum12, _, _⟩ := asym_pair12_props hL hL1.le (Or.inl hθ)
  generalize asymFixedPtT1 θ L = t1 at *; generalize asymFixedPtT2 θ L = t2 at *
  generalize asymFixedPtT3 θ L = t3 at *; generalize asymFixedPtT4 θ L = t4 at *
  have hsum_lt : t3 + t4 < t1 + t2 := by
    have : ξ2 ^ 2 + Real.sqrt L * Real.sqrt (L - 4 * (θ - 1)) =
        ((Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) / 2) ^ 2 := by rw [hξ2_def]; ring
    nlinarith only [hsum12, hsum34, this, mul_pos hsL hsD]
  have hid : (t1 - t3) * (t1 * t3 - 1) = t1 * t3 * ((t1 + t2) - (t3 + t4)) := by
    linear_combination -t3 * h12 + t1 * h34
  have ht3_lt_t1 : t3 < t1 := by
    have hprod : 0 < (t1 - t3) * (t1 * t3 - 1) := by
      rw [hid]; exact mul_pos (mul_pos (by linarith only [ht1_1]) (by linarith only [ht3_1]))
        (by linarith only [hsum_lt])
    linarith only [pos_of_mul_pos_left hprod (by nlinarith only [ht1_1, ht3_1])]
  have ht2_lt_t4 : t2 < t4 := by
    have hprod : 0 < (t4 - t2) * t1 := by
      rw [show (t4 - t2) * t1 = t4 * (t1 - t3) + (t3 * t4 - t1 * t2) by ring, h34, h12, sub_self,
        add_zero]
      exact mul_pos ht4 (by linarith only [ht3_lt_t1])
    linarith only [pos_of_mul_pos_left hprod (by linarith only [ht1_1])]
  exact ⟨ht4, ht4_1, ht3_1, ht3_lt_t1, ht2_lt_t4, h34, hf3, hf4⟩
end AsymmetricFixedPoints
/-! ### Fixed-Point Classification for `W` (Lemma 3) and `F` (Theorem 2) -/
section Classification
private lemma cross_mul_of_sq_eq {u c L : ℝ} (hu : 0 < u) (hL : 0 < L) (hc : 0 < c)
    (hsq : u ^ 2 = L * ((1 + u ^ 2) / c) ^ 2) : u * c = Real.sqrt L * (1 + u ^ 2) := by
  have hsL := Real.sqrt_pos.mpr hL; have hsL2 := Real.sq_sqrt hL.le
  have h1 : (u * c) ^ 2 = (Real.sqrt L * (1 + u ^ 2)) ^ 2 := by
    calc (u * c) ^ 2 = L * ((1 + u ^ 2) / c) ^ 2 * c ^ 2 := by rw [← hsq]; ring
      _ = Real.sqrt L ^ 2 * (1 + u ^ 2) ^ 2 := by rw [hsL2]; field_simp [hc.ne']
      _ = (Real.sqrt L * (1 + u ^ 2)) ^ 2 := by ring
  nlinarith [mul_pos hu hc, mul_pos hsL (by positivity : 0 < 1 + u ^ 2)]
/-- Fundamental decomposition of positive fixed points of `opWSym θ L` into the symmetric
branch `z.1 = z.2` (`2 u³ - √L u² + (1 + θ) u - √L = 0`) and the asymmetric branch `z.1 ≠ z.2`
(`ξ² - √L ξ + (θ - 1) = 0` with `ξ > 2`). -/
theorem isFixedPt_opWSym_mem_r2Pos_iff {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (z : ℝ × ℝ) :
    (z ∈ R2Pos ∧ IsFixedPt (opWSym θ L) z) ↔
      (∃ u : ℝ, 0 < u ∧ z = (u ^ 2, u ^ 2) ∧
        2 * u ^ 3 - Real.sqrt L * u ^ 2 + (1 + θ) * u - Real.sqrt L = 0) ∨
      (∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u ≠ v ∧ u * v = 1 ∧ z = (u ^ 2, v ^ 2) ∧
        (u + v) ^ 2 - Real.sqrt L * (u + v) + (θ - 1) = 0) := by
  have hsL := Real.sqrt_pos.mpr hL; have hsL2 := Real.sq_sqrt hL.le
  constructor
  · rintro ⟨hzpos, hfix⟩
    rw [mem_r2Pos_iff] at hzpos; obtain ⟨hx, hy⟩ := hzpos
    set u := Real.sqrt z.1; set v := Real.sqrt z.2
    have hu := Real.sqrt_pos.mpr hx; have hv := Real.sqrt_pos.mpr hy
    have hu2 : u ^ 2 = z.1 := Real.sq_sqrt hx.le; have hv2 : v ^ 2 = z.2 := Real.sq_sqrt hy.le
    have hz : z = (u ^ 2, v ^ 2) := Prod.ext hu2.symm hv2.symm
    have hden : 0 < 1 + θ + u ^ 2 + v ^ 2 := by positivity
    have h1 : u ^ 2 = L * ((1 + u ^ 2) / (1 + θ + u ^ 2 + v ^ 2)) ^ 2 := by
      have := congr_arg Prod.fst hfix; simp only [opWSym_fst] at this
      rw [← hu2, ← hv2] at this; exact this.symm
    have h2 : v ^ 2 = L * ((1 + v ^ 2) / (1 + θ + u ^ 2 + v ^ 2)) ^ 2 := by
      have := congr_arg Prod.snd hfix; simp only [opWSym_snd] at this
      rw [← hu2, ← hv2] at this; exact this.symm
    have heq1 := cross_mul_of_sq_eq hu hL hden h1; have heq2 := cross_mul_of_sq_eq hv hL hden h2
    rcases eq_or_ne u v with huv_eq | huv_ne
    · left; refine ⟨u, hu, by rw [hz, ← huv_eq], ?_⟩; rw [← huv_eq] at heq1; linear_combination heq1
    · right
      have hdiff : (u - v) * (1 + θ + u ^ 2 + v ^ 2 - Real.sqrt L * (u + v)) = 0 := by
        linear_combination heq1 - heq2
      have hsum_eq : 1 + θ + u ^ 2 + v ^ 2 = Real.sqrt L * (u + v) := by
        have := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr huv_ne); linarith
      have huv1 : u * v = 1 := by
        have : Real.sqrt L * (u * v - 1) = 0 := by linear_combination heq1 - u * hsum_eq
        have := (mul_eq_zero.mp this).resolve_left hsL.ne'; linarith
      exact ⟨u, v, hu, hv, huv_ne, huv1, hz, by linear_combination hsum_eq + 2 * huv1⟩
  · rintro (⟨u, hu, rfl, hpoly⟩ | ⟨u, v, hu, hv, _, huv1, rfl, hquad⟩)
    · have hden : 1 + θ + u ^ 2 + u ^ 2 = Real.sqrt L * (1 + u ^ 2) / u := by
        field_simp [hu.ne']; linear_combination hpoly
      have h1 : 1 + u ^ 2 ≠ 0 := by positivity
      have hcomp : L * ((1 + u ^ 2) / (1 + θ + u ^ 2 + u ^ 2)) ^ 2 = u ^ 2 := by
        rw [hden]; field_simp [hsL.ne', h1, hu.ne']; rw [hsL2]
      exact ⟨(mem_r2Pos_iff _).mpr ⟨sq_pos_of_pos hu, sq_pos_of_pos hu⟩,
        Prod.ext (by simp only [opWSym_fst]; exact hcomp) (by simp only [opWSym_snd]; exact hcomp)⟩
    · exact ⟨(mem_r2Pos_iff _).mpr ⟨sq_pos_of_pos hu, sq_pos_of_pos hv⟩,
        isFixedPt_opWSym_of_uv hL hu hv huv1 hquad⟩
private lemma no_asym_of_regionA10 {θ L : ℝ} (hL : 0 < L)
    (hp : (θ, L) ∈ regionA10) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv_ne : u ≠ v) (huv1 : u * v = 1) :
    (u + v) ^ 2 - Real.sqrt L * (u + v) + (θ - 1) ≠ 0 := by
  intro hq; have hsL := Real.sqrt_pos.mpr hL; have hsL2 := Real.sq_sqrt hL.le
  have hdiff2 : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv_ne)
  have hξ_gt2 : 2 < u + v := by nlinarith
  rw [mem_regionA10_iff] at hp; dsimp only at hp
  rcases hp with ⟨hLsq, _, _⟩ | ⟨hL4, _⟩
  · have hsL_le : 2 * Real.sqrt L ≤ θ + 3 := by nlinarith
    nlinarith [sq_nonneg (u + v - 2)]
  · have hdisc : L * (u + v) ^ 2 = ((u + v) ^ 2 + (θ - 1)) ^ 2 := by
      have : Real.sqrt L * (u + v) = (u + v) ^ 2 + (θ - 1) := by linarith
      rw [← hsL2, ← mul_pow, this]
    have hle1 : 4 * (θ - 1) * (u + v) ^ 2 ≤ ((u + v) ^ 2 + (θ - 1)) ^ 2 := by
      nlinarith [sq_nonneg ((u + v) ^ 2 - (θ - 1))]
    linarith [mul_lt_mul_of_pos_right hL4 (by positivity : 0 < (u + v) ^ 2)]
private lemma asym_branch_of_signed_sqrt {θ L u v s tP tM : ℝ} (hL : 0 < L)
    (hΔ : 4 * (θ - 1) ≤ L) (huv1 : u * v = 1)
    (hs : s = Real.sqrt (L - 4 * (θ - 1)) ∨ s = -Real.sqrt (L - 4 * (θ - 1)))
    (hsum0 : 2 * (u + v) - Real.sqrt L - s = 0) (hξ2 : 2 < (Real.sqrt L + s) / 2)
    (htP : tP = (1 / 16 : ℝ) * (Real.sqrt L + s +
      Real.sqrt (2 * L - 4 * θ - 12 + 2 * Real.sqrt L * s)) ^ 2)
    (htM : tM = (1 / 16 : ℝ) * (Real.sqrt L + s -
      Real.sqrt (2 * L - 4 * θ - 12 + 2 * Real.sqrt L * s)) ^ 2) :
    (u ^ 2, v ^ 2) = (tP, tM) ∨ (u ^ 2, v ^ 2) = (tM, tP) := by
  obtain ⟨ξ, hξ_def⟩ : ∃ ξ, ξ = (Real.sqrt L + s) / 2 := ⟨_, rfl⟩
  obtain ⟨hξ_eq, hrad⟩ := xi_pm_identities hL hΔ s hs; rw [← hξ_def] at hξ_eq hrad hξ2
  have h2ξ : 2 * ξ = Real.sqrt L + s := by rw [hξ_def]; ring
  obtain ⟨a, b, hab, hab_sum, ha2, hb2⟩ := (uv_quad_branch_props hL hξ2 hξ_eq hrad).1
  rw [htP, htM, ← h2ξ]; have hsum : u + v = ξ := by rw [hξ_def]; linarith
  have hfac : (u - a) * (u - b) = 0 := by linear_combination -u * hab_sum + hab + u * hsum - huv1
  rcases mul_eq_zero.mp hfac with hua | hub
  · left; rw [sub_eq_zero.mp hua, (by nlinarith [sub_eq_zero.mp hua] : v = b), ha2, hb2]
  · right; rw [sub_eq_zero.mp hub, (by nlinarith [sub_eq_zero.mp hub] : v = a), ha2, hb2]
private lemma asym_two_or_four {θ L : ℝ} (hL : 0 < L)
    (hΔ : 4 * (θ - 1) ≤ L) (hgt : 5 < θ ∨ (θ + 3) ^ 2 / 4 < L)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv_ne : u ≠ v) (huv1 : u * v = 1)
    (hq : (u + v) ^ 2 - Real.sqrt L * (u + v) + (θ - 1) = 0) :
    ((u ^ 2, v ^ 2) = asymFixedPt1 θ L ∨ (u ^ 2, v ^ 2) = asymFixedPt2 θ L) ∨
    (5 < θ ∧ 4 * (θ - 1) < L ∧ L < (θ + 3) ^ 2 / 4 ∧
      ((u ^ 2, v ^ 2) = asymFixedPt3 θ L ∨ (u ^ 2, v ^ 2) = asymFixedPt4 θ L)) := by
  have hsL2 := Real.sq_sqrt hL.le; have hsD := Real.sqrt_nonneg (L - 4 * (θ - 1))
  have hsD2 := Real.sq_sqrt (by linarith : 0 ≤ L - 4 * (θ - 1))
  have hsLD : Real.sqrt (L ^ 2 - 4 * (θ - 1) * L) = Real.sqrt L * Real.sqrt (L - 4 * (θ - 1)) := by
    rw [show L ^ 2 - 4 * (θ - 1) * L = L * (L - 4 * (θ - 1)) by ring, Real.sqrt_mul hL.le]
  have hfac : (2 * (u + v) - Real.sqrt L - Real.sqrt (L - 4 * (θ - 1))) *
      (2 * (u + v) - Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) = 0 := by
    linear_combination 4 * hq + hsL2 - hsD2
  have hplus_case : 2 * (u + v) - Real.sqrt L - Real.sqrt (L - 4 * (θ - 1)) = 0 →
      (u ^ 2, v ^ 2) = asymFixedPt1 θ L ∨ (u ^ 2, v ^ 2) = asymFixedPt2 θ L := fun hplus ↦
    asym_branch_of_signed_sqrt hL hΔ huv1 (Or.inl rfl) hplus (by linarith [asym_xi1_gt2 hL hΔ hgt])
      (by dsimp [asymFixedPtT1]; rw [hsLD]; ring_nf) (by dsimp [asymFixedPtT2]; rw [hsLD]; ring_nf)
  rcases mul_eq_zero.mp hfac with hplus | hminus
  · exact Or.inl (hplus_case hplus)
  · by_cases hL4_eq : L = 4 * (θ - 1)
    · have h0 : Real.sqrt (L - 4 * (θ - 1)) = 0 := by rw [hL4_eq]; simp
      exact Or.inl (hplus_case (by linarith))
    · right; have h4L : 4 * (θ - 1) < L := lt_of_le_of_ne hΔ (Ne.symm hL4_eq)
      have hξ2 : 2 < (Real.sqrt L + -Real.sqrt (L - 4 * (θ - 1))) / 2 := by
        have : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv_ne); nlinarith
      have hLsq : L < (θ + 3) ^ 2 / 4 := by
        have : 4 < Real.sqrt L := by linarith
        have : L - 4 * (θ - 1) < (Real.sqrt L - 4) ^ 2 := by nlinarith
        nlinarith [show 2 * Real.sqrt L < θ + 3 by nlinarith]
      have hθ5 : 5 < θ := by
        by_contra hle; push Not at hle; rcases hgt with h5 | hsq <;> nlinarith [sq_nonneg (θ - 5)]
      refine ⟨hθ5, h4L, hLsq, asym_branch_of_signed_sqrt hL h4L.le huv1 (Or.inr rfl)
        (by linarith) hξ2 (by dsimp [asymFixedPtT3]; rw [hsLD]; ring_nf)
        (by dsimp [asymFixedPtT4]; rw [hsLD]; ring_nf)⟩
private lemma sym_unique_of_single_sym {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hp : (θ, L) ∈ regionA10 ∪ regionA12 ∪ regionA14) (hne : ¬(17 < θ ∧ L = 6 + 6 * θ)) :
    (cardanoU1 θ L).im = 0 ∧ (cardanoU1 θ L ^ 2).im = 0 ∧ 0 < fixedPtX1 θ L ∧
    2 * (cardanoU1 θ L).re ^ 3 - Real.sqrt L * (cardanoU1 θ L).re ^ 2 +
      (1 + θ) * (cardanoU1 θ L).re - Real.sqrt L = 0 ∧
    (∀ u : ℝ, 2 * u ^ 3 - Real.sqrt L * u ^ 2 + (1 + θ) * u - Real.sqrt L = 0 →
      u = (cardanoU1 θ L).re) := by
  by_cases htriple : θ = 17 ∧ L = 108
  · obtain ⟨rfl, rfl⟩ := htriple; exact cardanoU1_triple_root_seventeen
  · refine cardanoU1_real_of_disc_pos hθ hL ?_ hne
    rcases lt_trichotomy θ 17 with h17 | rfl | h17'
    · exact cardanoDisc_pos_of_lt_seventeen hθ h17 hL
    · rw [cardanoDisc_factor_of_seventeen_le le_rfl, LHat1_at_seventeen, LHat2_at_seventeen]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h ↦ htriple ⟨rfl, h⟩ : L ≠ 108))]
    · rw [cardanoDisc_factor_of_seventeen_le h17'.le]
      have h12 := LHat1_lt_LHat2 h17'; have h41 := four_mul_sub_one_lt_LHat1 h17'
      rcases hp with (hp10 | hp12) | hp14
      · rw [mem_regionA10_iff] at hp10; rcases hp10 with ⟨_, _, _⟩ | ⟨_, _⟩ <;> nlinarith
      · rw [mem_regionA12_iff] at hp12
        rcases hp12 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
      · rw [mem_regionA14_iff] at hp14; rcases hp14 with ⟨_, hLsq, _, h9⟩ | ⟨_, _, _⟩
        · rcases eq_or_lt_of_le h9 with rfl | h9lt
          · have : L < LHat1 (9 + 8 * Real.sqrt 2) := LHat1_at_nine_add_eight_sqrt_two ▸ hLsq
            nlinarith
          · have : L < LHat1 θ := hLsq.trans (sq_add_three_div_four_lt_LHat1 h17'.le h9lt)
            nlinarith
        · nlinarith
private abbrev SymRootCond (θ L : ℝ) (u : ℂ) : Prop :=
  u.im = 0 ∧ 2 * u.re ^ 3 - Real.sqrt L * u.re ^ 2 + (1 + θ) * u.re - Real.sqrt L = 0
private abbrev SymBranch (θ L : ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ u : ℝ, 0 < u ∧ z = (u ^ 2, u ^ 2) ∧
    2 * u ^ 3 - Real.sqrt L * u ^ 2 + (1 + θ) * u - Real.sqrt L = 0
private abbrev AsymBranch (θ L : ℝ) (z : ℝ × ℝ) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u ≠ v ∧ u * v = 1 ∧ z = (u ^ 2, v ^ 2) ∧
    (u + v) ^ 2 - Real.sqrt L * (u + v) + (θ - 1) = 0
private lemma symPt_eq_of_re (u : ℂ) (him : u.im = 0) {r : ℝ} (hr : r = u.re) :
    (r ^ 2, r ^ 2) = ((u ^ 2).re, (u ^ 2).re) := by
  rw [show (u ^ 2).re = u.re ^ 2 by rw [sq, mul_re, him]; ring, hr]
private lemma sym_branch_mem {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (us : List ℂ) (hall : ∀ u ∈ us, SymRootCond θ L u)
    (huniq : ∀ u : ℝ, 2 * u ^ 3 - Real.sqrt L * u ^ 2 + (1 + θ) * u - Real.sqrt L = 0 →
      ∃ w ∈ us, u = w.re) (z : ℝ × ℝ) :
    SymBranch θ L z ↔ ∃ w ∈ us, z = ((w ^ 2).re, (w ^ 2).re) := by
  refine ⟨fun ⟨u, _, hzu, hp⟩ ↦ ?_, fun ⟨w, hw, hzw⟩ ↦ ?_⟩
  · obtain ⟨w, hw, huw⟩ := huniq u hp; exact ⟨w, hw, hzu.trans (symPt_eq_of_re w (hall w hw).1 huw)⟩
  · have hu_pos : 0 < w.re := by
      by_contra hle; push Not at hle; linarith [poly_pos_of_nonpos hθ hL hle, (hall w hw).2]
    exact ⟨w.re, hu_pos, hzw.trans (symPt_eq_of_re w (hall w hw).1 rfl).symm, (hall w hw).2⟩
private lemma sym_branch_one {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hc1 : SymRootCond θ L (cardanoU1 θ L)) (huniq : ∀ u : ℝ,
      2 * u ^ 3 - Real.sqrt L * u ^ 2 + (1 + θ) * u - Real.sqrt L = 0 → u = (cardanoU1 θ L).re)
    (z : ℝ × ℝ) : SymBranch θ L z ↔ z ∈ ({symFixedPt1 θ L} : Set (ℝ × ℝ)) := by
  rw [sym_branch_mem hθ hL [cardanoU1 θ L] (by simpa using hc1) (fun u h ↦ ⟨_, by simp, huniq u h⟩)]
  simp [symFixedPt1_def, fixedPtX1_apply]
private lemma sym_branch_two {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hc1 : SymRootCond θ L (cardanoU1 θ L)) (hc2 : SymRootCond θ L (cardanoU2 θ L))
    (huniq : ∀ u : ℝ, 2 * u ^ 3 - Real.sqrt L * u ^ 2 + (1 + θ) * u - Real.sqrt L = 0 →
      u = (cardanoU1 θ L).re ∨ u = (cardanoU2 θ L).re) (z : ℝ × ℝ) :
    SymBranch θ L z ↔ z ∈ ({symFixedPt1 θ L, symFixedPt2 θ L} : Set (ℝ × ℝ)) := by
  rw [sym_branch_mem hθ hL [cardanoU1 θ L, cardanoU2 θ L]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro w (rfl | rfl) <;>
      first | exact hc1 | exact hc2)
    (fun u h ↦ by rcases huniq u h with h | h <;> [exact ⟨_, by simp, h⟩; exact ⟨_, by simp, h⟩])]
  simp [symFixedPt1_def, symFixedPt2_def, fixedPtX1_apply, fixedPtX2_apply]
private lemma sym_branch_three {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hc1 : SymRootCond θ L (cardanoU1 θ L)) (hc2 : SymRootCond θ L (cardanoU2 θ L))
    (hc3 : SymRootCond θ L (cardanoU3 θ L))
    (huniq : ∀ u : ℝ, 2 * u ^ 3 - Real.sqrt L * u ^ 2 + (1 + θ) * u - Real.sqrt L = 0 →
      u = (cardanoU1 θ L).re ∨ u = (cardanoU2 θ L).re ∨ u = (cardanoU3 θ L).re) (z : ℝ × ℝ) :
    SymBranch θ L z ↔ z ∈ ({symFixedPt1 θ L, symFixedPt2 θ L, symFixedPt3 θ L} : Set (ℝ × ℝ)) := by
  rw [sym_branch_mem hθ hL [cardanoU1 θ L, cardanoU2 θ L, cardanoU3 θ L]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro w (rfl | rfl | rfl) <;>
      first | exact hc1 | exact hc2 | exact hc3)
    (fun u h ↦ by rcases huniq u h with h | h | h <;>
      [exact ⟨_, by simp, h⟩; exact ⟨_, by simp, h⟩; exact ⟨_, by simp, h⟩])]
  simp [symFixedPt1_def, symFixedPt2_def, symFixedPt3_def,
    fixedPtX1_apply, fixedPtX2_apply, fixedPtX3_apply]
private lemma asymPt_witness {θ L t1 t2 : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (ht1 : 0 < t1) (ht2 : 0 < t2) (hne : t1 ≠ t2) (hf : IsFixedPt (opWSym θ L) (t1, t2)) :
    AsymBranch θ L (t1, t2) := by
  rcases (isFixedPt_opWSym_mem_r2Pos_iff hθ hL (t1, t2)).mp
    ⟨(mem_r2Pos_iff _).mpr ⟨ht1, ht2⟩, hf⟩ with ⟨u, _, heq, _⟩ | h
  · exact False.elim (hne ((congr_arg Prod.fst heq).trans (congr_arg Prod.snd heq).symm))
  · exact h
private lemma asym_branch_two {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hΔ : 4 * (θ - 1) ≤ L) (hgt : 5 < θ ∨ (θ + 3) ^ 2 / 4 < L)
    (hno4 : ¬(5 < θ ∧ 4 * (θ - 1) < L ∧ L < (θ + 3) ^ 2 / 4)) :
    (∀ z : ℝ × ℝ, AsymBranch θ L z ↔ z ∈ ({asymFixedPt1 θ L, asymFixedPt2 θ L} : Set (ℝ × ℝ))) ∧
      asymFixedPt1 θ L ≠ asymFixedPt2 θ L := by
  obtain ⟨ht2, _, ht1, _, _, hf1, hf2⟩ := asym_pair12_props hL hΔ hgt
  refine ⟨fun z ↦ ?_, fun h ↦ by
    dsimp [asymFixedPt1, asymFixedPt2] at h; linarith [congr_arg Prod.fst h]⟩
  simp only [mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨u, v, hu, hv, huv_ne, huv1, hzu, hq⟩ ↦ ?_, fun hz ↦ ?_⟩
  · subst hzu; rcases asym_two_or_four hL hΔ hgt hu hv huv_ne huv1 hq with h12 | h4
    · exact h12
    · exact False.elim (hno4 ⟨h4.1, h4.2.1, h4.2.2.1⟩)
  · rcases hz with rfl | rfl <;> [exact asymPt_witness hθ hL (by linarith) ht2 (by linarith) hf1;
      exact asymPt_witness hθ hL ht2 (by linarith) (by linarith) hf2]
private lemma asym_branch_four {θ L : ℝ} (hθ : 5 < θ)
    (h4L : 4 * (θ - 1) < L) (hLsq : L < (θ + 3) ^ 2 / 4) :
    (∀ z : ℝ × ℝ, AsymBranch θ L z ↔ z ∈
      ({asymFixedPt1 θ L, asymFixedPt2 θ L, asymFixedPt3 θ L, asymFixedPt4 θ L} : Set (ℝ × ℝ))) ∧
      [asymFixedPt1 θ L, asymFixedPt2 θ L, asymFixedPt3 θ L, asymFixedPt4 θ L].Nodup := by
  have hθ0 : 0 < θ := by linarith
  have hL : 0 < L := by linarith
  obtain ⟨ht2, _, ht1, _, _, hf1, hf2⟩ := asym_pair12_props hL h4L.le (Or.inl hθ)
  obtain ⟨ht4, ht4_1, ht3_1, ht31, ht24, _, hf3, hf4⟩ := asym_pair34_props hθ h4L hLsq
  refine ⟨fun z ↦ ?_, ?_⟩
  · simp only [mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨u, v, hu, hv, huv_ne, huv1, hzu, hq⟩ ↦ ?_, fun hz ↦ ?_⟩
    · subst hzu; rcases asym_two_or_four hL h4L.le (Or.inl hθ) hu hv huv_ne huv1 hq with
        (h1 | h2) | ⟨_, _, _, h34⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h34)
    · rcases hz with rfl | rfl | rfl | rfl <;>
        [exact asymPt_witness hθ0 hL (by linarith) ht2 (by linarith) hf1;
         exact asymPt_witness hθ0 hL ht2 (by linarith) (by linarith) hf2;
         exact asymPt_witness hθ0 hL (by linarith) ht4 (by linarith) hf3;
         exact asymPt_witness hθ0 hL ht4 (by linarith) (by linarith) hf4]
  · have hne : ∀ {p q : ℝ × ℝ}, p.1 ≠ q.1 → p ≠ q := fun h e ↦ h (congr_arg Prod.fst e)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, not_or, asymFixedPt1_def, asymFixedPt2_def,
      asymFixedPt3_def, asymFixedPt4_def]
    refine ⟨⟨hne ?_, hne ?_, hne ?_⟩, ⟨hne ?_, hne ?_⟩, hne ?_⟩ <;> · simp; linarith
private lemma fixedPoints_opWSym_of_branches {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (S_sym S_asym : Set (ℝ × ℝ)) (hsym : ∀ z : ℝ × ℝ, SymBranch θ L z ↔ z ∈ S_sym)
    (hasym : ∀ z : ℝ × ℝ, AsymBranch θ L z ↔ z ∈ S_asym) :
    {z ∈ R2Pos | IsFixedPt (opWSym θ L) z} = S_sym ∪ S_asym := by
  ext z; change (z ∈ R2Pos ∧ IsFixedPt (opWSym θ L) z) ↔ z ∈ S_sym ∨ z ∈ S_asym
  rw [isFixedPt_opWSym_mem_r2Pos_iff hθ hL]; exact or_congr (hsym z) (hasym z)
private lemma mem_r2Pos_of_eq_fixed {θ L : ℝ} {S : Set (ℝ × ℝ)}
    (hset : {z ∈ R2Pos | IsFixedPt (opWSym θ L) z} = S) : ∀ z ∈ S, z ∈ R2Pos :=
  fun z hz ↦ (show z ∈ {w ∈ R2Pos | IsFixedPt (opWSym θ L) w} by rw [hset]; exact hz).1
private lemma sym_ne_asym_of_diag {x a b : ℝ} (hab : a ≠ b) : (x, x) ≠ (a, b) :=
  fun h ↦ hab ((congr_arg Prod.fst h).symm.trans (congr_arg Prod.snd h))
private lemma nodup_sym_append_asym {xs : List ℝ} {ps : List (ℝ × ℝ)}
    (hxs : xs.Nodup) (hps_ne : ∀ p ∈ ps, p.1 ≠ p.2) (hps : ps.Nodup) :
    (xs.map (fun x ↦ (x, x)) ++ ps).Nodup := by
  rw [List.nodup_append]
  refine ⟨hxs.map fun _ _ h ↦ congr_arg Prod.fst h, hps, ?_⟩
  rintro _ h1 _ h2 rfl; obtain ⟨x, _, hxx⟩ := List.mem_map.mp h1
  exact sym_ne_asym_of_diag (hps_ne _ h2) hxx
private lemma asym2_coords_ne {θ L : ℝ} (hL : 0 < L)
    (hΔ : 4 * (θ - 1) ≤ L) (hgt : 5 < θ ∨ (θ + 3) ^ 2 / 4 < L) :
    ∀ p ∈ [asymFixedPt1 θ L, asymFixedPt2 θ L], p.1 ≠ p.2 := by
  obtain ⟨ht2, _, ht1, _, _, _, _⟩ := asym_pair12_props hL hΔ hgt
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    asymFixedPt1, asymFixedPt2]
  exact ⟨by linarith, by linarith⟩
private lemma asym4_coords_ne {θ L : ℝ} (hθ : 5 < θ) (h4L : 4 * (θ - 1) < L)
    (hLsq : L < (θ + 3) ^ 2 / 4) :
    ∀ p ∈ [asymFixedPt1 θ L, asymFixedPt2 θ L, asymFixedPt3 θ L, asymFixedPt4 θ L], p.1 ≠ p.2 := by
  have hL : 0 < L := by linarith
  obtain ⟨ht2, _, ht1, _, _, _, _⟩ := asym_pair12_props hL h4L.le (Or.inl hθ)
  obtain ⟨ht4, ht4_1, ht3_1, _, _, _, _, _⟩ := asym_pair34_props hθ h4L hLsq
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    asymFixedPt1, asymFixedPt2, asymFixedPt3, asymFixedPt4]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
/-- Lemma 3 (lines 313–364): complete classification of
`{z ∈ R2Pos | IsFixedPt (opWSym θ L) z}` across all seven regions `A_{1,0}` through `A_{3,4}`,
including positivity (`∈ R2Pos`) and pairwise distinctness (`List.Nodup`) of all listed points. -/
theorem fixedPoints_opWSym {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hne : ¬(17 < θ ∧ L = 6 + 6 * θ)) :
    ((θ, L) ∈ regionA10 → {z ∈ R2Pos | IsFixedPt (opWSym θ L) z} = {symFixedPt1 θ L} ∧
      symFixedPt1 θ L ∈ R2Pos) ∧
    ((θ, L) ∈ regionA12 → {z ∈ R2Pos | IsFixedPt (opWSym θ L) z} =
      {symFixedPt1 θ L, asymFixedPt1 θ L, asymFixedPt2 θ L} ∧
      (∀ z ∈ ({symFixedPt1 θ L, asymFixedPt1 θ L, asymFixedPt2 θ L} : Set (ℝ × ℝ)), z ∈ R2Pos) ∧
      [symFixedPt1 θ L, asymFixedPt1 θ L, asymFixedPt2 θ L].Nodup) ∧
    ((θ, L) ∈ regionA22 → {z ∈ R2Pos | IsFixedPt (opWSym θ L) z} =
      {symFixedPt1 θ L, symFixedPt2 θ L, asymFixedPt1 θ L, asymFixedPt2 θ L} ∧
      (∀ z ∈ ({symFixedPt1 θ L, symFixedPt2 θ L, asymFixedPt1 θ L, asymFixedPt2 θ L} :
        Set (ℝ × ℝ)), z ∈ R2Pos) ∧
      [symFixedPt1 θ L, symFixedPt2 θ L, asymFixedPt1 θ L, asymFixedPt2 θ L].Nodup) ∧
    ((θ, L) ∈ regionA14 → {z ∈ R2Pos | IsFixedPt (opWSym θ L) z} =
      {symFixedPt1 θ L, asymFixedPt1 θ L, asymFixedPt2 θ L, asymFixedPt3 θ L, asymFixedPt4 θ L} ∧
      (∀ z ∈ ({symFixedPt1 θ L, asymFixedPt1 θ L, asymFixedPt2 θ L, asymFixedPt3 θ L,
        asymFixedPt4 θ L} : Set (ℝ × ℝ)), z ∈ R2Pos) ∧
      [symFixedPt1 θ L, asymFixedPt1 θ L, asymFixedPt2 θ L, asymFixedPt3 θ L,
        asymFixedPt4 θ L].Nodup) ∧
    ((θ, L) ∈ regionA32 → {z ∈ R2Pos | IsFixedPt (opWSym θ L) z} =
      {symFixedPt1 θ L, symFixedPt2 θ L, symFixedPt3 θ L, asymFixedPt1 θ L, asymFixedPt2 θ L} ∧
      (∀ z ∈ ({symFixedPt1 θ L, symFixedPt2 θ L, symFixedPt3 θ L, asymFixedPt1 θ L,
        asymFixedPt2 θ L} : Set (ℝ × ℝ)), z ∈ R2Pos) ∧
      [symFixedPt1 θ L, symFixedPt2 θ L, symFixedPt3 θ L, asymFixedPt1 θ L,
        asymFixedPt2 θ L].Nodup) ∧
    ((θ, L) ∈ regionA24 → {z ∈ R2Pos | IsFixedPt (opWSym θ L) z} =
      {symFixedPt1 θ L, symFixedPt2 θ L,
       asymFixedPt1 θ L, asymFixedPt2 θ L, asymFixedPt3 θ L, asymFixedPt4 θ L} ∧
      (∀ z ∈ ({symFixedPt1 θ L, symFixedPt2 θ L,
        asymFixedPt1 θ L, asymFixedPt2 θ L, asymFixedPt3 θ L, asymFixedPt4 θ L} : Set (ℝ × ℝ)),
        z ∈ R2Pos) ∧
      [symFixedPt1 θ L, symFixedPt2 θ L,
       asymFixedPt1 θ L, asymFixedPt2 θ L, asymFixedPt3 θ L, asymFixedPt4 θ L].Nodup) ∧
    ((θ, L) ∈ regionA34 → {z ∈ R2Pos | IsFixedPt (opWSym θ L) z} =
      {symFixedPt1 θ L, symFixedPt2 θ L, symFixedPt3 θ L,
       asymFixedPt1 θ L, asymFixedPt2 θ L, asymFixedPt3 θ L, asymFixedPt4 θ L} ∧
      (∀ z ∈ ({symFixedPt1 θ L, symFixedPt2 θ L, symFixedPt3 θ L,
        asymFixedPt1 θ L, asymFixedPt2 θ L, asymFixedPt3 θ L, asymFixedPt4 θ L} : Set (ℝ × ℝ)),
        z ∈ R2Pos) ∧
      [symFixedPt1 θ L, symFixedPt2 θ L, symFixedPt3 θ L,
       asymFixedPt1 θ L, asymFixedPt2 θ L, asymFixedPt3 θ L, asymFixedPt4 θ L].Nodup) := by
  have h17_9 := seventeen_lt_nine_add_eight_sqrt_two; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    obtain ⟨him1, _, _, hp1, huniq⟩ := sym_unique_of_single_sym hθ hL (Or.inl (Or.inl hp)) hne
    have hset := fixedPoints_opWSym_of_branches hθ hL _ ∅ (sym_branch_one hθ hL ⟨him1, hp1⟩ huniq)
      (fun _ ↦ ⟨fun ⟨u, v, hu, hv, huv_ne, huv1, _, hq⟩ ↦
        False.elim (no_asym_of_regionA10 hL hp hu hv huv_ne huv1 hq), False.elim⟩)
    rw [union_empty] at hset
    exact ⟨hset, mem_r2Pos_of_eq_fixed hset _ rfl⟩
  · intro hp; have hp' := hp; rw [mem_regionA12_iff] at hp'; dsimp only at hp'
    have hΔ : 4 * (θ - 1) ≤ L ∧ (5 < θ ∨ (θ + 3) ^ 2 / 4 < L) := by
      rcases hp' with ⟨hsq, _, _⟩ | ⟨hsq, h5, _⟩ | ⟨hsq, _, h17, _⟩ | ⟨_, h17⟩ | ⟨rfl, h5⟩
      · exact ⟨by nlinarith [sq_nonneg (θ - 5)], Or.inr hsq⟩
      · exact ⟨by nlinarith [sq_nonneg (θ - 5)], Or.inl h5⟩
      · exact ⟨by nlinarith [sq_nonneg (θ - 5)], Or.inl (by linarith)⟩
      · have := four_mul_sub_one_lt_LHat1 h17; have := LHat1_lt_LHat2 h17
        exact ⟨by linarith, Or.inl (by linarith)⟩
      · exact ⟨le_rfl, Or.inl h5⟩
    have hno4 : ¬(5 < θ ∧ 4 * (θ - 1) < L ∧ L < (θ + 3) ^ 2 / 4) := by
      rintro ⟨_, _, hLsq⟩; rcases hp' with h | h | h | ⟨_, h17⟩ | h
      all_goals first | linarith | linarith [sq_add_three_div_four_lt_LHat2 h17.le]
    obtain ⟨him1, _, _, hp1, huniq⟩ := sym_unique_of_single_sym hθ hL (Or.inl (Or.inr hp)) hne
    obtain ⟨hasym, hne12⟩ := asym_branch_two hθ hL hΔ.1 hΔ.2 hno4
    have hset := fixedPoints_opWSym_of_branches hθ hL _ _ (sym_branch_one hθ hL ⟨him1, hp1⟩ huniq)
      hasym
    rw [singleton_union] at hset
    exact ⟨hset, mem_r2Pos_of_eq_fixed hset, nodup_sym_append_asym (xs := [fixedPtX1 θ L])
      (List.nodup_singleton _) (asym2_coords_ne hL hΔ.1 hΔ.2) (by simp [hne12])⟩
  · intro hp; rw [mem_regionA22_iff] at hp; dsimp only at hp
    have h17 : 17 < θ := by rcases hp with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
    have hL_cases : L = LHat1 θ ∨ L = LHat2 θ := by
      rcases hp with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hLsq : (θ + 3) ^ 2 / 4 < L := by
      rcases hp with ⟨rfl, _⟩ | ⟨rfl, _, h9⟩
      · exact sq_add_three_div_four_lt_LHat2 h17.le
      · exact sq_add_three_div_four_lt_LHat1 h17.le h9
    obtain ⟨him1, him2, _, _, _, _, hx12, hp1, hp2, huniq⟩ :=
      cardanoU1_U2_real_of_disc_zero h17 hL_cases
    have hΔ : 4 * (θ - 1) ≤ L := by nlinarith [sq_nonneg (θ - 5)]
    obtain ⟨hasym, hne12⟩ := asym_branch_two hθ hL hΔ (Or.inr hLsq) (fun h ↦ by linarith)
    have hset := fixedPoints_opWSym_of_branches hθ hL _ _
      (sym_branch_two hθ hL ⟨him1, hp1⟩ ⟨him2, hp2⟩ huniq) hasym
    rw [insert_union, singleton_union] at hset
    exact ⟨hset, mem_r2Pos_of_eq_fixed hset, nodup_sym_append_asym (xs := [fixedPtX1 θ L,
      fixedPtX2 θ L]) (by simp [hx12]) (asym2_coords_ne hL hΔ (Or.inr hLsq)) (by simp [hne12])⟩
  · intro hp; have hp' := hp; rw [mem_regionA14_iff] at hp'; dsimp only at hp'
    have hθ5 : 5 < θ := by rcases hp' with ⟨_, _, h, _⟩ | ⟨_, _, h⟩ <;> linarith
    have h4L : 4 * (θ - 1) < L := by rcases hp' with ⟨h, _, _, _⟩ | ⟨h, _, _⟩ <;> exact h
    have hLsq : L < (θ + 3) ^ 2 / 4 := by
      rcases hp' with ⟨_, h, _, _⟩ | ⟨_, h, h9⟩
      · exact h
      · exact h.trans (LHat1_lt_sq_add_three_div_four h9)
    obtain ⟨him1, _, _, hp1, huniq⟩ := sym_unique_of_single_sym hθ hL (Or.inr hp) hne
    obtain ⟨hasym, hnodup4⟩ := asym_branch_four hθ5 h4L hLsq
    have hset := fixedPoints_opWSym_of_branches hθ hL _ _ (sym_branch_one hθ hL ⟨him1, hp1⟩ huniq)
      hasym
    rw [singleton_union] at hset
    exact ⟨hset, mem_r2Pos_of_eq_fixed hset, nodup_sym_append_asym (xs := [fixedPtX1 θ L])
      (List.nodup_singleton _) (asym4_coords_ne hθ5 h4L hLsq) hnodup4⟩
  · intro hp; rw [mem_regionA32_iff] at hp; dsimp only at hp
    have h17 : 17 < θ := by rcases hp with ⟨_, _, h, _⟩ | ⟨_, _, h9⟩ <;> linarith
    have hL1 : LHat1 θ < L := by
      rcases hp with ⟨h, _, _, _⟩ | ⟨hsq, _, h9⟩
      · exact h
      · exact (LHat1_lt_sq_add_three_div_four h9).trans_le hsq
    have hL2 : L < LHat2 θ := by rcases hp with ⟨_, h, _, _⟩ | ⟨_, h, _⟩ <;> exact h
    have hno4 : ¬(5 < θ ∧ 4 * (θ - 1) < L ∧ L < (θ + 3) ^ 2 / 4) := by
      rintro ⟨_, _, hLsq⟩; rcases hp with ⟨_, _, _, h9⟩ | ⟨_, _, _⟩
      · rcases eq_or_lt_of_le h9 with rfl | h9lt
        · rw [LHat1_at_nine_add_eight_sqrt_two] at hL1; linarith
        · linarith [sq_add_three_div_four_lt_LHat1 h17.le h9lt]
      · linarith
    obtain ⟨him1, him2, him3, _, _, _, _, hx23, hx31, hp1, hp2, hp3, huniq⟩ :=
      cardanoU1_U2_U3_real_of_disc_neg h17 hL1 hL2
    have hΔ : 4 * (θ - 1) ≤ L := ((four_mul_sub_one_lt_LHat1 h17).trans hL1).le
    obtain ⟨hasym, hne12⟩ := asym_branch_two hθ hL hΔ (Or.inl (by linarith)) hno4
    have hset := fixedPoints_opWSym_of_branches hθ hL _ _
      (sym_branch_three hθ hL ⟨him1, hp1⟩ ⟨him2, hp2⟩ ⟨him3, hp3⟩ huniq) hasym
    rw [insert_union, insert_union, singleton_union] at hset
    exact ⟨hset, mem_r2Pos_of_eq_fixed hset, nodup_sym_append_asym
      (xs := [fixedPtX1 θ L, fixedPtX2 θ L, fixedPtX3 θ L])
      (by simp [hx23.ne, hx31.ne', (hx23.trans hx31).ne'])
      (asym2_coords_ne hL hΔ (Or.inl (by linarith))) (by simp [hne12])⟩
  · intro hp; rw [mem_regionA24_iff] at hp; dsimp only at hp; obtain ⟨hLeq, h9⟩ := hp
    have h17 : 17 < θ := h17_9.trans h9
    have h4L : 4 * (θ - 1) < L := hLeq ▸ four_mul_sub_one_lt_LHat1 h17
    have hLsq : L < (θ + 3) ^ 2 / 4 := hLeq ▸ LHat1_lt_sq_add_three_div_four h9
    obtain ⟨him1, him2, _, _, _, _, hx12, hp1, hp2, huniq⟩ :=
      cardanoU1_U2_real_of_disc_zero h17 (Or.inl hLeq)
    obtain ⟨hasym, hnodup4⟩ := asym_branch_four (by linarith) h4L hLsq
    have hset := fixedPoints_opWSym_of_branches hθ hL _ _
      (sym_branch_two hθ hL ⟨him1, hp1⟩ ⟨him2, hp2⟩ huniq) hasym
    rw [insert_union, singleton_union] at hset
    exact ⟨hset, mem_r2Pos_of_eq_fixed hset, nodup_sym_append_asym
      (xs := [fixedPtX1 θ L, fixedPtX2 θ L]) (by simp [hx12])
      (asym4_coords_ne (by linarith) h4L hLsq) hnodup4⟩
  · intro hp; rw [mem_regionA34_iff] at hp; dsimp only at hp; obtain ⟨hL1, hLsq, h9⟩ := hp
    have h17 : 17 < θ := h17_9.trans h9
    have h4L : 4 * (θ - 1) < L := (four_mul_sub_one_lt_LHat1 h17).trans hL1
    obtain ⟨him1, him2, him3, _, _, _, _, hx23, hx31, hp1, hp2, hp3, huniq⟩ :=
      cardanoU1_U2_U3_real_of_disc_neg h17 hL1 (hLsq.trans (sq_add_three_div_four_lt_LHat2 h17.le))
    obtain ⟨hasym, hnodup4⟩ := asym_branch_four (by linarith) h4L hLsq
    have hset := fixedPoints_opWSym_of_branches hθ hL _ _
      (sym_branch_three hθ hL ⟨him1, hp1⟩ ⟨him2, hp2⟩ ⟨him3, hp3⟩ huniq) hasym
    rw [insert_union, insert_union, singleton_union] at hset
    exact ⟨hset, mem_r2Pos_of_eq_fixed hset, nodup_sym_append_asym
      (xs := [fixedPtX1 θ L, fixedPtX2 θ L, fixedPtX3 θ L])
      (by simp [hx23.ne, hx31.ne', (hx23.trans hx31).ne'])
      (asym4_coords_ne (by linarith) h4L hLsq) hnodup4⟩
/-- Strict ordering of symmetric and asymmetric fixed-point coordinates in `regionA34`
(where all seven fixed points coexist): `0 < x₂ < x₃ < x₁` and `0 < t₂ < t₄ < 1 < t₃ < t₁`. -/
lemma fixedPt_ordering_regionA34 {θ L : ℝ} (hp : (θ, L) ∈ regionA34) :
    0 < fixedPtX2 θ L ∧ fixedPtX2 θ L < fixedPtX3 θ L ∧ fixedPtX3 θ L < fixedPtX1 θ L ∧
    0 < asymFixedPtT2 θ L ∧ asymFixedPtT2 θ L < asymFixedPtT4 θ L ∧
    asymFixedPtT4 θ L < 1 ∧ 1 < asymFixedPtT3 θ L ∧ asymFixedPtT3 θ L < asymFixedPtT1 θ L := by
  rw [mem_regionA34_iff] at hp; obtain ⟨hL1, hLsq, h9⟩ := hp
  have h17 : 17 < θ := seventeen_lt_nine_add_eight_sqrt_two.trans h9
  have hL : 0 < L := (LHat1_pos_of_seventeen_le h17.le).trans hL1
  obtain ⟨_, _, _, _, _, _, hx2, hx23, hx31, _, _, _, _⟩ :=
    cardanoU1_U2_U3_real_of_disc_neg h17 hL1 (hLsq.trans (sq_add_three_div_four_lt_LHat2 h17.le))
  have h4L : 4 * (θ - 1) < L := (four_mul_sub_one_lt_LHat1 h17).trans hL1
  obtain ⟨ht4, ht4_1, ht3_1, ht31, ht24, _, _, _⟩ := asym_pair34_props (by linarith) h4L hLsq
  exact ⟨hx2, hx23, hx31, (asym_pair12_props hL h4L.le (Or.inl (by linarith))).1,
    ht24, ht4_1, ht3_1, ht31⟩
/-- Theorem 2 (lines 368–386): complete characterization of fixed points of the
infinite-dimensional operator `opF hθ lam` on `l1Pos` in the symmetric regime
`oddSum lam.1 = L` and `evenSum lam.1 = L`. -/
theorem fixedPoints_opF {θ L : ℝ} (hθ : 0 < θ) (lam : l1Pos)
    (hodd : oddSum lam.1 = L) (heven : evenSum lam.1 = L) :
    {x : l1Pos | IsFixedPt (opF hθ lam) x} =
      {x : l1Pos | ∃ (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
        (a, b) ∈ {z ∈ R2Pos | IsFixedPt (opWSym θ L) z} ∧ x = liftToL1Pos lam ha hb} := by
  ext x; change IsFixedPt (opF hθ lam) x ↔ _
  rw [isFixedPt_opF_iff hθ lam x, hodd, heven]
  exact ⟨fun ⟨a, b, ha, hb, hfix, hx⟩ ↦ ⟨a, b, ha, hb, ⟨(mem_r2Pos_iff _).mpr ⟨ha, hb⟩, hfix⟩, hx⟩,
    fun ⟨a, b, ha, hb, ⟨_, hfix⟩, hx⟩ ↦ ⟨a, b, ha, hb, hfix, hx⟩⟩
/-- Injectivity of `liftToL1Pos lam` on positive pairs `(a, b) ∈ ℝ²₊`, ensuring that distinct
2D fixed points in Lemma 3 lift to distinct infinite-dimensional fixed points `P₁, ..., P₇` in
Theorem 2. -/
lemma liftToL1Pos_injective (lam : l1Pos) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (heq : liftToL1Pos lam ha₁ hb₁ = liftToL1Pos lam ha₂ hb₂) :
    a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨by simpa only [oddSum_liftToL1Pos] using congr_arg (fun x : l1Pos ↦ oddSum x.1) heq,
   by simpa only [evenSum_liftToL1Pos] using congr_arg (fun x : l1Pos ↦ evenSum x.1) heq⟩
private lemma fixedPoints_opF_lift_set {θ L : ℝ} (hθ : 0 < θ) (lam : l1Pos)
    (hodd : oddSum lam.1 = L) (heven : evenSum lam.1 = L)
    (S : Set (ℝ × ℝ)) (hfixS : {z ∈ R2Pos | IsFixedPt (opWSym θ L) z} = S) :
    {x : l1Pos | IsFixedPt (opF hθ lam) x} =
      {x : l1Pos | ∃ z ∈ S, ∃ (ha : 0 < z.1) (hb : 0 < z.2), x = liftToL1Pos lam ha hb} := by
  rw [fixedPoints_opF hθ lam hodd heven, hfixS]
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ha, hb, hz, rfl⟩
    exact ⟨(a, b), hz, ha, hb, rfl⟩
  · rintro ⟨⟨a, b⟩, hz, ha, hb, rfl⟩
    exact ⟨a, b, ha, hb, hz, rfl⟩

/-- Theorem 2 (lines 368–386): explicit region-by-region enumeration of
`{x : l1Pos | IsFixedPt (opF hθ lam) x}` across `A_{1,0}` through `A_{3,4}` as lifted fixed
points `P₁, ..., P₇` with pairwise distinctness (`List.Nodup`). -/
theorem fixedPoints_opF_regions {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hne : ¬(17 < θ ∧ L = 6 + 6 * θ)) (lam : l1Pos)
    (hodd : oddSum lam.1 = L) (heven : evenSum lam.1 = L) :
    ((θ, L) ∈ regionA10 →
      ∃ h1 : symFixedPt1 θ L ∈ R2Pos,
        let P₁ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h1).1 ((mem_r2Pos_iff _).mp h1).2
        {x : l1Pos | IsFixedPt (opF hθ lam) x} = {P₁}) ∧
    ((θ, L) ∈ regionA12 →
      ∃ (h1 : symFixedPt1 θ L ∈ R2Pos) (h4 : asymFixedPt1 θ L ∈ R2Pos)
        (h5 : asymFixedPt2 θ L ∈ R2Pos),
        let P₁ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h1).1 ((mem_r2Pos_iff _).mp h1).2
        let P₄ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h4).1 ((mem_r2Pos_iff _).mp h4).2
        let P₅ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h5).1 ((mem_r2Pos_iff _).mp h5).2
        {x : l1Pos | IsFixedPt (opF hθ lam) x} = {P₁, P₄, P₅} ∧ [P₁, P₄, P₅].Nodup) ∧
    ((θ, L) ∈ regionA22 →
      ∃ (h1 : symFixedPt1 θ L ∈ R2Pos) (h2 : symFixedPt2 θ L ∈ R2Pos)
        (h4 : asymFixedPt1 θ L ∈ R2Pos) (h5 : asymFixedPt2 θ L ∈ R2Pos),
        let P₁ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h1).1 ((mem_r2Pos_iff _).mp h1).2
        let P₂ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h2).1 ((mem_r2Pos_iff _).mp h2).2
        let P₄ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h4).1 ((mem_r2Pos_iff _).mp h4).2
        let P₅ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h5).1 ((mem_r2Pos_iff _).mp h5).2
        {x : l1Pos | IsFixedPt (opF hθ lam) x} = {P₁, P₂, P₄, P₅} ∧ [P₁, P₂, P₄, P₅].Nodup) ∧
    ((θ, L) ∈ regionA14 →
      ∃ (h1 : symFixedPt1 θ L ∈ R2Pos) (h4 : asymFixedPt1 θ L ∈ R2Pos)
        (h5 : asymFixedPt2 θ L ∈ R2Pos) (h6 : asymFixedPt3 θ L ∈ R2Pos)
        (h7 : asymFixedPt4 θ L ∈ R2Pos),
        let P₁ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h1).1 ((mem_r2Pos_iff _).mp h1).2
        let P₄ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h4).1 ((mem_r2Pos_iff _).mp h4).2
        let P₅ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h5).1 ((mem_r2Pos_iff _).mp h5).2
        let P₆ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h6).1 ((mem_r2Pos_iff _).mp h6).2
        let P₇ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h7).1 ((mem_r2Pos_iff _).mp h7).2
        {x : l1Pos | IsFixedPt (opF hθ lam) x} = {P₁, P₄, P₅, P₆, P₇} ∧
          [P₁, P₄, P₅, P₆, P₇].Nodup) ∧
    ((θ, L) ∈ regionA32 →
      ∃ (h1 : symFixedPt1 θ L ∈ R2Pos) (h2 : symFixedPt2 θ L ∈ R2Pos)
        (h3 : symFixedPt3 θ L ∈ R2Pos) (h4 : asymFixedPt1 θ L ∈ R2Pos)
        (h5 : asymFixedPt2 θ L ∈ R2Pos),
        let P₁ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h1).1 ((mem_r2Pos_iff _).mp h1).2
        let P₂ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h2).1 ((mem_r2Pos_iff _).mp h2).2
        let P₃ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h3).1 ((mem_r2Pos_iff _).mp h3).2
        let P₄ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h4).1 ((mem_r2Pos_iff _).mp h4).2
        let P₅ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h5).1 ((mem_r2Pos_iff _).mp h5).2
        {x : l1Pos | IsFixedPt (opF hθ lam) x} = {P₁, P₂, P₃, P₄, P₅} ∧
          [P₁, P₂, P₃, P₄, P₅].Nodup) ∧
    ((θ, L) ∈ regionA24 →
      ∃ (h1 : symFixedPt1 θ L ∈ R2Pos) (h2 : symFixedPt2 θ L ∈ R2Pos)
        (h4 : asymFixedPt1 θ L ∈ R2Pos) (h5 : asymFixedPt2 θ L ∈ R2Pos)
        (h6 : asymFixedPt3 θ L ∈ R2Pos) (h7 : asymFixedPt4 θ L ∈ R2Pos),
        let P₁ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h1).1 ((mem_r2Pos_iff _).mp h1).2
        let P₂ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h2).1 ((mem_r2Pos_iff _).mp h2).2
        let P₄ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h4).1 ((mem_r2Pos_iff _).mp h4).2
        let P₅ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h5).1 ((mem_r2Pos_iff _).mp h5).2
        let P₆ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h6).1 ((mem_r2Pos_iff _).mp h6).2
        let P₇ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h7).1 ((mem_r2Pos_iff _).mp h7).2
        {x : l1Pos | IsFixedPt (opF hθ lam) x} = {P₁, P₂, P₄, P₅, P₆, P₇} ∧
          [P₁, P₂, P₄, P₅, P₆, P₇].Nodup) ∧
    ((θ, L) ∈ regionA34 →
      ∃ (h1 : symFixedPt1 θ L ∈ R2Pos) (h2 : symFixedPt2 θ L ∈ R2Pos)
        (h3 : symFixedPt3 θ L ∈ R2Pos) (h4 : asymFixedPt1 θ L ∈ R2Pos)
        (h5 : asymFixedPt2 θ L ∈ R2Pos) (h6 : asymFixedPt3 θ L ∈ R2Pos)
        (h7 : asymFixedPt4 θ L ∈ R2Pos),
        let P₁ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h1).1 ((mem_r2Pos_iff _).mp h1).2
        let P₂ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h2).1 ((mem_r2Pos_iff _).mp h2).2
        let P₃ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h3).1 ((mem_r2Pos_iff _).mp h3).2
        let P₄ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h4).1 ((mem_r2Pos_iff _).mp h4).2
        let P₅ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h5).1 ((mem_r2Pos_iff _).mp h5).2
        let P₆ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h6).1 ((mem_r2Pos_iff _).mp h6).2
        let P₇ := liftToL1Pos lam ((mem_r2Pos_iff _).mp h7).1 ((mem_r2Pos_iff _).mp h7).2
        {x : l1Pos | IsFixedPt (opF hθ lam) x} = {P₁, P₂, P₃, P₄, P₅, P₆, P₇} ∧
          [P₁, P₂, P₃, P₄, P₅, P₆, P₇].Nodup) := by
  have hW := fixedPoints_opWSym hθ hL hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    obtain ⟨hfix, h1⟩ := hW.1 hp
    refine ⟨h1, ?_⟩
    rw [fixedPoints_opF_lift_set hθ lam hodd heven _ hfix]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl, ha, hb, rfl⟩; rfl
    · rintro rfl; exact ⟨_, rfl, _, _, rfl⟩
  · intro hp
    obtain ⟨hfix, hpos, hnd⟩ := hW.2.1 hp
    refine ⟨hpos _ (by simp), hpos _ (by simp), hpos _ (by simp), ?_, ?_⟩
    · rw [fixedPoints_opF_lift_set hθ lam hodd heven _ hfix]
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, ha, hb, rfl⟩
        rcases hz with rfl | rfl | rfl <;> simp only [true_or, or_true]
      · rintro (rfl | rfl | rfl) <;> refine ⟨_, ?_, _, _, rfl⟩ <;> simp
    · exact List.Nodup.of_map (fun x : l1Pos ↦ (oddSum x.1, evenSum x.1)) (by
        simpa only [List.map_cons, List.map_nil, oddSum_liftToL1Pos, evenSum_liftToL1Pos,
          Prod.mk.eta] using hnd)
  · intro hp
    obtain ⟨hfix, hpos, hnd⟩ := hW.2.2.1 hp
    refine ⟨hpos _ (by simp), hpos _ (by simp), hpos _ (by simp), hpos _ (by simp), ?_, ?_⟩
    · rw [fixedPoints_opF_lift_set hθ lam hodd heven _ hfix]
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, ha, hb, rfl⟩
        rcases hz with rfl | rfl | rfl | rfl <;> simp only [true_or, or_true]
      · rintro (rfl | rfl | rfl | rfl) <;> refine ⟨_, ?_, _, _, rfl⟩ <;> simp
    · exact List.Nodup.of_map (fun x : l1Pos ↦ (oddSum x.1, evenSum x.1)) (by
        simpa only [List.map_cons, List.map_nil, oddSum_liftToL1Pos, evenSum_liftToL1Pos,
          Prod.mk.eta] using hnd)
  · intro hp
    obtain ⟨hfix, hpos, hnd⟩ := hW.2.2.2.1 hp
    refine ⟨hpos _ (by simp), hpos _ (by simp), hpos _ (by simp), hpos _ (by simp),
      hpos _ (by simp), ?_, ?_⟩
    · rw [fixedPoints_opF_lift_set hθ lam hodd heven _ hfix]
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, ha, hb, rfl⟩
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp only [true_or, or_true]
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> refine ⟨_, ?_, _, _, rfl⟩ <;> simp
    · exact List.Nodup.of_map (fun x : l1Pos ↦ (oddSum x.1, evenSum x.1)) (by
        simpa only [List.map_cons, List.map_nil, oddSum_liftToL1Pos, evenSum_liftToL1Pos,
          Prod.mk.eta] using hnd)
  · intro hp
    obtain ⟨hfix, hpos, hnd⟩ := hW.2.2.2.2.1 hp
    refine ⟨hpos _ (by simp), hpos _ (by simp), hpos _ (by simp), hpos _ (by simp),
      hpos _ (by simp), ?_, ?_⟩
    · rw [fixedPoints_opF_lift_set hθ lam hodd heven _ hfix]
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, ha, hb, rfl⟩
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp only [true_or, or_true]
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> refine ⟨_, ?_, _, _, rfl⟩ <;> simp
    · exact List.Nodup.of_map (fun x : l1Pos ↦ (oddSum x.1, evenSum x.1)) (by
        simpa only [List.map_cons, List.map_nil, oddSum_liftToL1Pos, evenSum_liftToL1Pos,
          Prod.mk.eta] using hnd)
  · intro hp
    obtain ⟨hfix, hpos, hnd⟩ := hW.2.2.2.2.2.1 hp
    refine ⟨hpos _ (by simp), hpos _ (by simp), hpos _ (by simp), hpos _ (by simp),
      hpos _ (by simp), hpos _ (by simp), ?_, ?_⟩
    · rw [fixedPoints_opF_lift_set hθ lam hodd heven _ hfix]
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, ha, hb, rfl⟩
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [true_or, or_true]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> refine ⟨_, ?_, _, _, rfl⟩ <;> simp
    · exact List.Nodup.of_map (fun x : l1Pos ↦ (oddSum x.1, evenSum x.1)) (by
        simpa only [List.map_cons, List.map_nil, oddSum_liftToL1Pos, evenSum_liftToL1Pos,
          Prod.mk.eta] using hnd)
  · intro hp
    obtain ⟨hfix, hpos, hnd⟩ := hW.2.2.2.2.2.2 hp
    refine ⟨hpos _ (by simp), hpos _ (by simp), hpos _ (by simp), hpos _ (by simp),
      hpos _ (by simp), hpos _ (by simp), hpos _ (by simp), ?_, ?_⟩
    · rw [fixedPoints_opF_lift_set hθ lam hodd heven _ hfix]
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, ha, hb, rfl⟩
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [true_or, or_true]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> refine ⟨_, ?_, _, _, rfl⟩ <;> simp
    · exact List.Nodup.of_map (fun x : l1Pos ↦ (oddSum x.1, evenSum x.1)) (by
        simpa only [List.map_cons, List.map_nil, oddSum_liftToL1Pos, evenSum_liftToL1Pos,
          Prod.mk.eta] using hnd)
end Classification
end Papers.arxiv_2402_15479
