module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v2),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2405_20264.Defs
public import Papers.arxiv_2405_20264.BranchingThreshold

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Two Species and One Pathogen (`arXiv:2405.20264v2`, Sections 3.1–3.2)

This module formalizes Sections 3.1–3.2 (`main.tex:513-805`) of Clotilde Djuikem & Julien Arino,
"Transmission of multiple pathogens across species", specializing the multi-species multi-pathogen
SLIR model to two host species (`σ = Fin 2`) and one pathogen (`ν = Fin 1`):

1. **Section 3.1 (Basic analysis)**: Explicit `2 × 2` reproduction formula `R_0` (`eq:R0-2P1V`),
   matching both `perronRoot (GMatrix p * WInvMatrix p)` and `R0v p 0`, plus the DFE verification.
2. **Section 3.2 (IHN, `P₁ ↔ P₂`)**: Exact characterization `ihn_fixedPt_iff` of fixed points of
   `bpaPGF p` via coupled quadratics, extinction and outbreak threshold `ihn_extinction_outbreak`
   (`eq:pro-inf12`), and `literal_ihn_eq_counterexample` refuting the literal `main.tex:771-772`
   equations.

See `WildToFarmVHS` (Sections 3.3–3.4) and `IntroductionModel` (Section 3.5) for the remaining
two-species one-pathogen regimes. All declarations live in `namespace Papers.arxiv_2405_20264`
under standard Lean axioms only.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open PaperLib

/-! ### 1. Section 3.1: Basic Analysis for P = 2, V = 1 -/

public section

section BasicAnalysis2P1V

/-- Combined progression factor `κ_q = ε_{q,0} / ((ε_{q,0} + d_q)(γ_{q,0} + d_q))`. -/
def kappa (p : ModelParams (Fin 2) (Fin 1)) (q : Fin 2) : ℝ :=
  p.ε q 0 / ((p.ε q 0 + p.d q) * (p.γ q 0 + p.d q))

lemma kappa_def (p : ModelParams (Fin 2) (Fin 1)) (q : Fin 2) :
    kappa p q = p.ε q 0 / ((p.ε q 0 + p.d q) * (p.γ q 0 + p.d q)) := by
  rfl

@[simp] lemma kappa_apply (p : ModelParams (Fin 2) (Fin 1)) (q : Fin 2) :
    kappa p q = p.ε q 0 / ((p.ε q 0 + p.d q) * (p.γ q 0 + p.d q)) := by
  rfl

lemma kappa_pos (p : ModelParams (Fin 2) (Fin 1)) (q : Fin 2) : 0 < kappa p q :=
  div_pos (p.hε q 0) (mul_pos (add_pos (p.hε q 0) (p.hd q)) (add_pos (p.hγ q 0) (p.hd q)))

/-- The `2 × 2` pathogen next-generation matrix `B_0` for two species and one pathogen. -/
def B21 (p : ModelParams (Fin 2) (Fin 1)) : Matrix (Fin 2) (Fin 2) ℝ :=
  BvMatrix p 0

lemma B21_def (p : ModelParams (Fin 2) (Fin 1)) : B21 p = BvMatrix p 0 := by rfl

@[simp] lemma B21_apply (p : ModelParams (Fin 2) (Fin 1)) (q r : Fin 2) :
    B21 p q r = p.β q r 0 * kappa p r * S0 p q := by
  rw [B21_def, BvMatrix_apply, kappa_apply]; ring

lemma B21_nonneg (p : ModelParams (Fin 2) (Fin 1)) (q r : Fin 2) : 0 ≤ B21 p q r := by
  rw [B21_apply]
  exact mul_nonneg (mul_nonneg (p.hβ q r 0) (kappa_pos p r).le) (S0_pos p q).le

/-- The disease-free equilibrium `dfeState p` (`eq:DFE-2P1V`) is an equilibrium of `slirVecField p`.
-/
theorem slirVecField_dfeState_twoSpeciesOnePathogen (p : ModelParams (Fin 2) (Fin 1)) :
    slirVecField p (dfeState p) = 0 := by
  ext c
  cases c with
  | S q =>
      simp only [slirVecField_S, dfeState_I, mul_zero, Finset.sum_const_zero, zero_add,
        dfeState_S, S0_apply, Pi.zero_apply]
      have hd : p.d q ≠ 0 := (p.hd q).ne'
      field_simp [hd]; ring
  | L q v => simp [slirVecField_L]
  | I q v => simp [slirVecField_I]
  | R q => simp [slirVecField_R]

/-- Closed-form Perron root formula for an entrywise nonnegative `2 × 2` matrix. -/
def twoByTwoPerronFormula (B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ((B 0 0 + B 1 1) + Real.sqrt ((B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0)) / 2

lemma twoByTwoPerronFormula_def (B : Matrix (Fin 2) (Fin 2) ℝ) :
    twoByTwoPerronFormula B =
      ((B 0 0 + B 1 1) + Real.sqrt ((B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0)) / 2 := by rfl

@[simp] lemma twoByTwoPerronFormula_apply (B : Matrix (Fin 2) (Fin 2) ℝ) :
    twoByTwoPerronFormula B =
      ((B 0 0 + B 1 1) + Real.sqrt ((B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0)) / 2 := by rfl

private lemma diag_le_twoByTwoPerronFormula {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) :
    B 0 0 ≤ twoByTwoPerronFormula B ∧ B 1 1 ≤ twoByTwoPerronFormula B := by
  have hdisc : (B 0 0 - B 1 1) ^ 2 ≤ (B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0 := by
    nlinarith [hB 0 1, hB 1 0]
  have habs : |B 0 0 - B 1 1| ≤ Real.sqrt ((B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0) :=
    Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hdisc)
  have h1 := (le_abs_self (B 0 0 - B 1 1)).trans habs
  have h2 := (neg_le_abs (B 0 0 - B 1 1)).trans habs
  rw [twoByTwoPerronFormula_apply]
  constructor <;> linarith

private lemma twoByTwoPerronFormula_nonneg {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) : 0 ≤ twoByTwoPerronFormula B :=
  (hB 0 0).trans (diag_le_twoByTwoPerronFormula hB).1

private lemma twoByTwoPerronFormula_charpoly {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) :
    (twoByTwoPerronFormula B - B 0 0) * (twoByTwoPerronFormula B - B 1 1) = B 0 1 * B 1 0 := by
  have hnn : 0 ≤ (B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0 := by
    have := hB 0 1; have := hB 1 0; positivity
  have hs2 := Real.sq_sqrt hnn
  rw [twoByTwoPerronFormula_apply]; nlinarith

private lemma le_twoByTwoPerronFormula_of_eig {B : Matrix (Fin 2) (Fin 2) ℝ}
    {r v₀ v₁ : ℝ} (hne : v₀ ≠ 0 ∨ v₁ ≠ 0)
    (h0 : B 0 0 * v₀ + B 0 1 * v₁ = r * v₀) (h1 : B 1 0 * v₀ + B 1 1 * v₁ = r * v₁) :
    r ≤ twoByTwoPerronFormula B := by
  have a0 : (r - B 0 0) * v₀ = B 0 1 * v₁ := by linarith
  have a1 : (r - B 1 1) * v₁ = B 1 0 * v₀ := by linarith
  have hchar : (r - B 0 0) * (r - B 1 1) = B 0 1 * B 1 0 := by
    rcases hne with hv₀ | hv₁
    · exact mul_right_cancel₀ hv₀ (by
        linear_combination (r - B 1 1) * a0 + B 0 1 * a1)
    · exact mul_right_cancel₀ hv₁ (by
        linear_combination (r - B 0 0) * a1 + B 1 0 * a0)
  have hsq : (2 * r - (B 0 0 + B 1 1)) ^ 2 ≤ (B 0 0 - B 1 1) ^ 2 + 4 * B 0 1 * B 1 0 := by
    nlinarith
  have hsqrt := Real.le_sqrt_of_sq_le hsq
  rw [twoByTwoPerronFormula_apply]; linarith

private lemma exists_subeigenvector_twoByTwo {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) :
    ∃ y : Fin 2 → ℝ, (∀ i, 0 ≤ y i) ∧ (y 0 ≠ 0 ∨ y 1 ≠ 0) ∧
      twoByTwoPerronFormula B * y 0 ≤ B 0 0 * y 0 + B 0 1 * y 1 ∧
      twoByTwoPerronFormula B * y 1 ≤ B 1 0 * y 0 + B 1 1 * y 1 := by
  by_cases h01 : 0 < B 0 1
  · refine ⟨![B 0 1, twoByTwoPerronFormula B - B 0 0],
      fun i ↦ by fin_cases i <;> [exact h01.le;
        exact sub_nonneg.mpr (diag_le_twoByTwoPerronFormula hB).1],
      Or.inl h01.ne', ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [twoByTwoPerronFormula_charpoly hB]
  · have h01_eq : B 0 1 = 0 := le_antisymm (not_lt.mp h01) (hB 0 1)
    have hlam : twoByTwoPerronFormula B = max (B 0 0) (B 1 1) := by
      rw [twoByTwoPerronFormula_apply, h01_eq, mul_zero, zero_mul, add_zero, Real.sqrt_sq_eq_abs]
      rcases le_total (B 0 0) (B 1 1) with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right hle]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left hle]; ring
    by_cases hcmp : B 1 1 ≤ B 0 0
    · refine ⟨![1, 0], fun i ↦ by fin_cases i <;> simp, Or.inl one_ne_zero, ?_, ?_⟩
      · rw [hlam, max_eq_left hcmp]; simp
      · simp [hB 1 0]
    · refine ⟨![0, 1], fun i ↦ by fin_cases i <;> simp, Or.inr one_ne_zero, ?_, ?_⟩
      · simp [h01_eq]
      · rw [hlam, max_eq_right (not_le.mp hcmp).le]; simp

private lemma perronRoot_eq_of_eig_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {t : ℝ}
    (hle : ∀ r v, 0 ≤ r → 0 ≤ v → v ≠ 0 → A.mulVec v = r • v → r ≤ t)
    (hge : ∃ y : ι → ℝ, 0 ≤ y ∧ y ≠ 0 ∧ t • y ≤ A.mulVec y) :
    Matrix.perronRoot A = t := by
  obtain ⟨r, hr, hspec, v, hv0, hvne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hpr : Matrix.perronRoot A = r := by
    have heq : ENNReal.ofReal (Matrix.perronRoot A) = ENNReal.ofReal r := by
      rw [Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot, hspec]
    exact (ENNReal.ofReal_eq_ofReal_iff (Matrix.perronRoot_nonneg A) hr).mp heq
  have h1 : Matrix.perronRoot A ≤ t := hpr ▸ hle r v hr hv0 hvne hAv
  obtain ⟨y, hy0, hyne, hy⟩ := hge
  have h2_enn := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hA hy0 hyne hy
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at h2_enn
  exact le_antisymm h1 ((ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)).mp h2_enn)

private lemma perronRoot_fin_two_eq {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : ∀ i j, 0 ≤ B i j) :
    Matrix.perronRoot B = twoByTwoPerronFormula B := by
  refine perronRoot_eq_of_eig_bound hB (fun r v _ _ hvne hBv ↦ ?_) ?_
  · have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hvne (funext fun i ↦ by fin_cases i <;> [exact hcon.1; exact hcon.2])
    exact le_twoByTwoPerronFormula_of_eig hv_ne
      (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hBv 0)
      (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hBv 1)
  · obtain ⟨y, hy0, hyne, hyrow0, hyrow1⟩ := exists_subeigenvector_twoByTwo hB
    refine ⟨y, hy0, fun hyz ↦ hyne.elim (fun h ↦ h (by simp [hyz])) (fun h ↦ h (by simp [hyz])),
      fun i ↦ ?_⟩
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hyrow0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hyrow1

private lemma ngm_nonneg (p : ModelParams (Fin 2) (Fin 1)) (i j : InfIdx (Fin 2) (Fin 1)) :
    0 ≤ (GMatrix p * WInvMatrix p) i j := by
  have hG : ∀ a b, 0 ≤ GMatrix p a b := fun a b ↦ by
    rcases a with ⟨q, v⟩ | ⟨q, v⟩ <;> rcases b with ⟨r, w⟩ | ⟨r, w⟩ <;>
      simp only [GMatrix_inl_inl, GMatrix_inl_inr, GMatrix_inr_inl, GMatrix_inr_inr, le_refl,
        G12Matrix_apply]
    split_ifs <;> [exact mul_nonneg (S0_pos p q).le (p.hβ q r v); exact le_rfl]
  have hW : ∀ a b, 0 ≤ WInvMatrix p a b := fun a b ↦ by
    rcases a with ⟨q, v⟩ | ⟨q, v⟩ <;> rcases b with ⟨r, w⟩ | ⟨r, w⟩ <;>
      simp only [WInvMatrix_inl_inl, WInvMatrix_inl_inr, WInvMatrix_inr_inl, WInvMatrix_inr_inr,
        le_refl]
    · split_ifs <;> [exact inv_nonneg.mpr (add_pos (p.hε q v) (p.hd q)).le; exact le_rfl]
    · split_ifs
      · exact div_nonneg (p.hε q v).le
          (mul_pos (add_pos (p.hε q v) (p.hd q)) (add_pos (p.hγ q v) (p.hd q))).le
      · exact le_rfl
    · split_ifs <;> [exact inv_nonneg.mpr (add_pos (p.hγ q v) (p.hd q)).le; exact le_rfl]
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hG i k) (hW k j)

private lemma ngm_apply_inr (p : ModelParams (Fin 2) (Fin 1))
    (a : Fin 2 × Fin 1) (j : InfIdx (Fin 2) (Fin 1)) :
    (GMatrix p * WInvMatrix p) (Sum.inr a) j = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by rcases k with k | k <;> simp

private lemma ngm_apply_inl_inl (p : ModelParams (Fin 2) (Fin 1)) (q r : Fin 2) :
    (GMatrix p * WInvMatrix p) (Sum.inl (q, 0)) (Sum.inl (r, 0)) = B21 p q r := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hleft : ∑ a : Fin 2 × Fin 1,
      GMatrix p (Sum.inl (q, 0)) (Sum.inl a) * WInvMatrix p (Sum.inl a) (Sum.inl (r, 0)) = 0 := by
    simp
  rw [hleft, zero_add, Finset.sum_eq_single (r, (0 : Fin 1))]
  · simp only [GMatrix_inl_inr, G12Matrix_apply, ↓reduceIte, WInvMatrix_inr_inl, B21_apply,
      kappa_apply]; ring
  · intro b _ hb; simp [WInvMatrix_inr_inl, hb]
  · simp

private lemma ngm_mulVec_inl_of_inr_zero (p : ModelParams (Fin 2) (Fin 1))
    {v : InfIdx (Fin 2) (Fin 1) → ℝ}
    (hv0 : v (Sum.inr (0, 0)) = 0) (hv1 : v (Sum.inr (1, 0)) = 0) (q : Fin 2) :
    (GMatrix p * WInvMatrix p).mulVec v (Sum.inl (q, 0)) =
      B21 p q 0 * v (Sum.inl (0, 0)) + B21 p q 1 * v (Sum.inl (1, 0)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h1 : ∑ a : Fin 2 × Fin 1,
      (GMatrix p * WInvMatrix p) (Sum.inl (q, 0)) (Sum.inl a) * v (Sum.inl a) =
      B21 p q 0 * v (Sum.inl (0, 0)) + B21 p q 1 * v (Sum.inl (1, 0)) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_one, Fin.isValue, ngm_apply_inl_inl]
  have h2 : ∑ a : Fin 2 × Fin 1,
      (GMatrix p * WInvMatrix p) (Sum.inl (q, 0)) (Sum.inr a) * v (Sum.inr a) = 0 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]; simp [hv0, hv1]
  rw [h1, h2, add_zero]

/-- Pointwise universal quantifier over `InfIdx (Fin 2) (Fin 1)`. -/
lemma infIdx_forall_2p1v {P : InfIdx (Fin 2) (Fin 1) → Prop}
    (h0 : P (Sum.inl (0, 0))) (h1 : P (Sum.inl (1, 0)))
    (h2 : P (Sum.inr (0, 0))) (h3 : P (Sum.inr (1, 0))) : ∀ idx, P idx := by
  rintro (⟨q, v⟩ | ⟨q, v⟩) <;> obtain rfl : v = 0 := Subsingleton.elim _ _ <;>
    fin_cases q <;> assumption

/-- Explicit closed-form formula for the single-pathogen reproduction number `R_0^0 = ρ(B_0)`
when `P = 2` and `V = 1`. -/
theorem R0v_twoSpeciesOnePathogen_eq (p : ModelParams (Fin 2) (Fin 1)) :
    R0v p 0 =
      ((B21 p 0 0 + B21 p 1 1) +
        Real.sqrt ((B21 p 0 0 - B21 p 1 1) ^ 2 + 4 * B21 p 0 1 * B21 p 1 0)) / 2 := by
  rw [R0v_def, ← B21_def]
  exact perronRoot_fin_two_eq (B21_nonneg p)

/-- Explicit closed-form formula for the full basic reproduction number `R_0 = ρ(G W⁻¹)`
when `P = 2` and `V = 1` (`eq:R0-2P1V`, `main.tex:645`). -/
theorem R0_twoSpeciesOnePathogen_eq (p : ModelParams (Fin 2) (Fin 1)) :
    R0 p =
      ((B21 p 0 0 + B21 p 1 1) +
        Real.sqrt ((B21 p 0 0 - B21 p 1 1) ^ 2 + 4 * B21 p 0 1 * B21 p 1 0)) / 2 := by
  rw [R0_def]
  change Matrix.perronRoot (GMatrix p * WInvMatrix p) = twoByTwoPerronFormula (B21 p)
  refine perronRoot_eq_of_eig_bound (ngm_nonneg p) (fun r v hr _ hvne hMv ↦ ?_) ?_
  · rcases eq_or_lt_of_le hr with rfl | hrpos
    · exact twoByTwoPerronFormula_nonneg (B21_nonneg p)
    · have hvinr (a : Fin 2 × Fin 1) : v (Sum.inr a) = 0 := by
        have hrow := congr_fun hMv (Sum.inr a)
        have hzero : (GMatrix p * WInvMatrix p).mulVec v (Sum.inr a) = 0 := by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun k _ ↦ by rw [ngm_apply_inr, zero_mul]
        rw [hzero, Pi.smul_apply, smul_eq_mul] at hrow
        exact (mul_eq_zero.mp hrow.symm).resolve_left hrpos.ne'
      have hv_ne : v (Sum.inl (0, 0)) ≠ 0 ∨ v (Sum.inl (1, 0)) ≠ 0 := by
        by_contra hcon; push Not at hcon
        exact hvne (funext <| infIdx_forall_2p1v hcon.1 hcon.2 (hvinr _) (hvinr _))
      have hr0 : B21 p 0 0 * v (Sum.inl (0, 0)) + B21 p 0 1 * v (Sum.inl (1, 0)) =
          r * v (Sum.inl (0, 0)) := by
        have := congr_fun hMv (Sum.inl (0, 0))
        rwa [ngm_mulVec_inl_of_inr_zero p (hvinr _) (hvinr _) 0] at this
      have hr1 : B21 p 1 0 * v (Sum.inl (0, 0)) + B21 p 1 1 * v (Sum.inl (1, 0)) =
          r * v (Sum.inl (1, 0)) := by
        have := congr_fun hMv (Sum.inl (1, 0))
        rwa [ngm_mulVec_inl_of_inr_zero p (hvinr _) (hvinr _) 1] at this
      exact le_twoByTwoPerronFormula_of_eig hv_ne hr0 hr1
  · obtain ⟨y2, hy2_0, hy2_ne, hyrow0, hyrow1⟩ := exists_subeigenvector_twoByTwo (B21_nonneg p)
    let y : InfIdx (Fin 2) (Fin 1) → ℝ := fun
      | Sum.inl (q, _) => y2 q
      | Sum.inr _ => 0
    have hy0 : 0 ≤ y := infIdx_forall_2p1v (hy2_0 0) (hy2_0 1) le_rfl le_rfl
    have hy_ne : y ≠ 0 := fun hyz ↦
      hy2_ne.elim (fun h ↦ h (congr_fun hyz (Sum.inl (0, 0))))
        (fun h ↦ h (congr_fun hyz (Sum.inl (1, 0))))
    refine ⟨y, hy0, hy_ne, fun idx ↦ ?_⟩
    rcases idx with ⟨q, u⟩ | ⟨q, u⟩ <;> obtain rfl : u = 0 := Subsingleton.elim _ _
    · rw [Pi.smul_apply, smul_eq_mul,
        ngm_mulVec_inl_of_inr_zero p (rfl : y (Sum.inr (0, 0)) = 0)
          (rfl : y (Sum.inr (1, 0)) = 0) q]
      fin_cases q
      · exact hyrow0
      · exact hyrow1
    · rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      have hz : ∑ k, (GMatrix p * WInvMatrix p) (Sum.inr (q, 0)) k * y k = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [ngm_apply_inr, zero_mul]
      simp [y, hz]

/-- Equivalence `R_0 = R_0^0` for two species and one pathogen. -/
theorem R0_eq_R0v_twoSpeciesOnePathogen (p : ModelParams (Fin 2) (Fin 1)) :
    R0 p = R0v p 0 :=
  (R0_twoSpeciesOnePathogen_eq p).trans (R0v_twoSpeciesOnePathogen_eq p).symm

/-- Expanded form of `eq:R0-2P1V` (`main.tex:645`) written directly in terms of `β`, `κ`, `S_0`. -/
theorem R0_twoSpeciesOnePathogen_expanded (p : ModelParams (Fin 2) (Fin 1)) :
    R0 p =
      ((p.β 0 0 0 * kappa p 0 * S0 p 0 + p.β 1 1 0 * kappa p 1 * S0 p 1) +
        Real.sqrt ((p.β 0 0 0 * kappa p 0 * S0 p 0 - p.β 1 1 0 * kappa p 1 * S0 p 1) ^ 2 +
          4 * p.β 0 1 0 * p.β 1 0 0 * kappa p 0 * kappa p 1 * S0 p 0 * S0 p 1)) / 2 := by
  rw [R0_twoSpeciesOnePathogen_eq]; simp only [B21_apply]; ring_nf

end BasicAnalysis2P1V

/-! ### 2. Section 3.2: IHN Fixed-Point Equations (`P₁ ↔ P₂`) -/

section IHN

/-- Extinction probability `z₁^{l₁} z₂^{l₂} z₃^{i₁} z₄^{i₂}` (`main.tex:780,950,1059`)
for initial latent counts `(l₁, l₂)` and infectious counts `(i₁, i₂)`. -/
def extProb (u : InfIdx (Fin 2) (Fin 1) → ℝ) (l₁ l₂ i₁ i₂ : ℕ) : ℝ :=
  u (Sum.inl (0, 0)) ^ l₁ * u (Sum.inl (1, 0)) ^ l₂ *
    u (Sum.inr (0, 0)) ^ i₁ * u (Sum.inr (1, 0)) ^ i₂

lemma extProb_def (u : InfIdx (Fin 2) (Fin 1) → ℝ) (l₁ l₂ i₁ i₂ : ℕ) :
    extProb u l₁ l₂ i₁ i₂ =
      u (Sum.inl (0, 0)) ^ l₁ * u (Sum.inl (1, 0)) ^ l₂ *
        u (Sum.inr (0, 0)) ^ i₁ * u (Sum.inr (1, 0)) ^ i₂ := by rfl

@[simp] lemma extProb_apply (u : InfIdx (Fin 2) (Fin 1) → ℝ) (l₁ l₂ i₁ i₂ : ℕ) :
    extProb u l₁ l₂ i₁ i₂ =
      u (Sum.inl (0, 0)) ^ l₁ * u (Sum.inl (1, 0)) ^ l₂ *
        u (Sum.inr (0, 0)) ^ i₁ * u (Sum.inr (1, 0)) ^ i₂ := by rfl

/-- Exact characterization of fixed points `bpaPGF p u = u` for `P = 2, V = 1` via `z₁, z₂` and
the repaired coupled quadratics for `z₃ = u (inr (0,0))` and `z₄ = u (inr (1,0))`
(Section 3.2, repairing `main.tex:771-772` by replacing `β₁₁, β₂₂` with `β₂₁, β₁₂` and
retaining the incubation survival factors `ε₂/(ε₂+d₂)`, `ε₁/(ε₁+d₁)`). -/
theorem ihn_fixedPt_iff (p : ModelParams (Fin 2) (Fin 1)) (u : InfIdx (Fin 2) (Fin 1) → ℝ) :
    bpaPGF p u = u ↔
      u (Sum.inl (0, 0)) = (p.ε 0 0 * u (Sum.inr (0, 0)) + p.d 0) / (p.ε 0 0 + p.d 0) ∧
      u (Sum.inl (1, 0)) = (p.ε 1 0 * u (Sum.inr (1, 0)) + p.d 1) / (p.ε 1 0 + p.d 1) ∧
      R0pv p 0 0 * u (Sum.inr (0, 0)) ^ 2 -
        (R0pv p 0 0 +
          (p.β 1 0 0 * p.ε 1 0 * S0 p 1 / ((p.ε 1 0 + p.d 1) * (p.γ 0 0 + p.d 0))) *
            (1 - u (Sum.inr (1, 0))) + 1) * u (Sum.inr (0, 0)) + 1 = 0 ∧
      R0pv p 1 0 * u (Sum.inr (1, 0)) ^ 2 -
        (R0pv p 1 0 +
          (p.β 0 1 0 * p.ε 0 0 * S0 p 0 / ((p.ε 0 0 + p.d 0) * (p.γ 1 0 + p.d 1))) *
            (1 - u (Sum.inr (0, 0))) + 1) * u (Sum.inr (1, 0)) + 1 = 0 := by
  have he0 : p.ε 0 0 + p.d 0 ≠ 0 := (add_pos (p.hε 0 0) (p.hd 0)).ne'
  have he1 : p.ε 1 0 + p.d 1 ≠ 0 := (add_pos (p.hε 1 0) (p.hd 1)).ne'
  have hg0 : p.γ 0 0 + p.d 0 ≠ 0 := (add_pos (p.hγ 0 0) (p.hd 0)).ne'
  have hg1 : p.γ 1 0 + p.d 1 ≠ 0 := (add_pos (p.hγ 1 0) (p.hd 1)).ne'
  have hlam0 := (trueLambda_pos p 0 0).ne'
  have hlam1 := (trueLambda_pos p 1 0).ne'
  have hcoord : bpaPGF p u = u ↔
      bpaPGF p u (Sum.inl (0, 0)) = u (Sum.inl (0, 0)) ∧
      bpaPGF p u (Sum.inl (1, 0)) = u (Sum.inl (1, 0)) ∧
      bpaPGF p u (Sum.inr (0, 0)) = u (Sum.inr (0, 0)) ∧
      bpaPGF p u (Sum.inr (1, 0)) = u (Sum.inr (1, 0)) :=
    ⟨fun h ↦ ⟨congr_fun h _, congr_fun h _, congr_fun h _, congr_fun h _⟩,
     fun ⟨h1, h2, h3, h4⟩ ↦ funext <| infIdx_forall_2p1v h1 h2 h3 h4⟩
  rw [hcoord]
  simp only [bpaPGF_apply_inl, bpaPGF_apply_inr, Fin.sum_univ_two, Fin.isValue]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1.symm, h2.symm, ?_, ?_⟩
    · rw [← h1, ← h2] at h3
      have h3' := (div_eq_iff hlam0).mp h3
      rw [trueLambda_apply, Fin.sum_univ_two] at h3'
      rw [R0pv_def]; field_simp [he0, he1, hg0] at h3' ⊢; linarith
    · rw [← h1, ← h2] at h4
      have h4' := (div_eq_iff hlam1).mp h4
      rw [trueLambda_apply, Fin.sum_univ_two] at h4'
      rw [R0pv_def]; field_simp [he0, he1, hg1] at h4' ⊢; linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1.symm, h2.symm, ?_, ?_⟩
    · rw [R0pv_def] at h3; rw [h1, h2]
      refine (div_eq_iff hlam0).mpr ?_
      rw [trueLambda_apply, Fin.sum_univ_two]; field_simp [he0, he1, hg0] at h3 ⊢; linarith
    · rw [R0pv_def] at h4; rw [h1, h2]
      refine (div_eq_iff hlam1).mpr ?_
      rw [trueLambda_apply, Fin.sum_univ_two]; field_simp [he0, he1, hg1] at h4 ⊢; linarith

/-- Shared `P = 2, V = 1` witness parameter bundle for Section 3 counterexamples. -/
def witnessParams2P1V (bval : ℝ) (hbval : 0 < bval) (β00 β01 β10 β11 : ℝ)
    (h00 : 0 ≤ β00) (h01 : 0 ≤ β01) (h10 : 0 ≤ β10) (h11 : 0 ≤ β11) :
    ModelParams (Fin 2) (Fin 1) where
  b := fun _ ↦ bval
  d := fun _ ↦ 1
  ε := fun _ _ ↦ 1
  γ := fun _ _ ↦ 1
  β := fun q r _ ↦
    if q = 0 ∧ r = 0 then β00 else if q = 0 ∧ r = 1 then β01
    else if q = 1 ∧ r = 0 then β10 else β11
  hb := fun _ ↦ hbval
  hd := fun _ ↦ zero_lt_one
  hε := fun _ _ ↦ zero_lt_one
  hγ := fun _ _ ↦ zero_lt_one
  hβ := fun q r _ ↦ by split_ifs <;> assumption

@[simp] lemma witnessParams2P1V_b (bval : ℝ) (hbval : 0 < bval) (β00 β01 β10 β11 : ℝ)
    (h00 : 0 ≤ β00) (h01 : 0 ≤ β01) (h10 : 0 ≤ β10) (h11 : 0 ≤ β11) (q : Fin 2) :
    (witnessParams2P1V bval hbval β00 β01 β10 β11 h00 h01 h10 h11).b q = bval := by rfl

@[simp] lemma witnessParams2P1V_d (bval : ℝ) (hbval : 0 < bval) (β00 β01 β10 β11 : ℝ)
    (h00 : 0 ≤ β00) (h01 : 0 ≤ β01) (h10 : 0 ≤ β10) (h11 : 0 ≤ β11) (q : Fin 2) :
    (witnessParams2P1V bval hbval β00 β01 β10 β11 h00 h01 h10 h11).d q = 1 := by rfl

@[simp] lemma witnessParams2P1V_ε (bval : ℝ) (hbval : 0 < bval) (β00 β01 β10 β11 : ℝ)
    (h00 : 0 ≤ β00) (h01 : 0 ≤ β01) (h10 : 0 ≤ β10) (h11 : 0 ≤ β11) (q : Fin 2) (v : Fin 1) :
    (witnessParams2P1V bval hbval β00 β01 β10 β11 h00 h01 h10 h11).ε q v = 1 := by rfl

@[simp] lemma witnessParams2P1V_γ (bval : ℝ) (hbval : 0 < bval) (β00 β01 β10 β11 : ℝ)
    (h00 : 0 ≤ β00) (h01 : 0 ≤ β01) (h10 : 0 ≤ β10) (h11 : 0 ≤ β11) (q : Fin 2) (v : Fin 1) :
    (witnessParams2P1V bval hbval β00 β01 β10 β11 h00 h01 h10 h11).γ q v = 1 := by rfl

@[simp] lemma witnessParams2P1V_β (bval : ℝ) (hbval : 0 < bval) (β00 β01 β10 β11 : ℝ)
    (h00 : 0 ≤ β00) (h01 : 0 ≤ β01) (h10 : 0 ≤ β10) (h11 : 0 ≤ β11) (q r : Fin 2) (v : Fin 1) :
    (witnessParams2P1V bval hbval β00 β01 β10 β11 h00 h01 h10 h11).β q r v =
      if q = 0 ∧ r = 0 then β00 else if q = 0 ∧ r = 1 then β01
      else if q = 1 ∧ r = 0 then β10 else β11 := by rfl

/-- Concrete counterexample refuting the literal Section 3.2 equations (`main.tex:771-772`),
where `β₁₁ S₂⁰` and `β₂₂ S₁⁰` replaced `β₂₁ S₂⁰` and `β₁₂ S₁⁰` and the factors
`ε₂/(ε₂+d₂)` and `ε₁/(ε₁+d₁)` were omitted. -/
theorem literal_ihn_eq_counterexample :
    ∃ (p : ModelParams (Fin 2) (Fin 1)) (u : InfIdx (Fin 2) (Fin 1) → ℝ),
      u ∈ Set.Icc (0 : InfIdx (Fin 2) (Fin 1) → ℝ) 1 ∧ u < 1 ∧ bpaPGF p u = u ∧
      (let z₃ := u (Sum.inr (0, 0))
       let z₄ := u (Sum.inr (1, 0))
       R0pv p 0 0 * z₃ ^ 2 -
         (R0pv p 0 0 + (p.β 0 0 0 * S0 p 1 / (p.γ 0 0 + p.d 0)) * (1 - z₄) + 1) * z₃ + 1 ≠ 0 ∧
       R0pv p 1 0 * z₄ ^ 2 -
         (R0pv p 1 0 + (p.β 1 1 0 * S0 p 0 / (p.γ 1 0 + p.d 1)) * (1 - z₃) + 1) * z₄ + 1 ≠ 0 ∧
       R0pv p 0 0 * z₃ ^ 2 -
         (R0pv p 0 0 + (p.β 1 0 0 * S0 p 1 / (p.γ 0 0 + p.d 0)) * (1 - z₄) + 1) * z₃ + 1 ≠ 0 ∧
       R0pv p 1 0 * z₄ ^ 2 -
         (R0pv p 1 0 + (p.β 0 1 0 * S0 p 0 / (p.γ 1 0 + p.d 1)) * (1 - z₃) + 1) * z₄ + 1 ≠ 0) := by
  let p := witnessParams2P1V 2 (by norm_num) 1 3 3 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  let u : InfIdx (Fin 2) (Fin 1) → ℝ := fun | Sum.inl _ => 3 / 4 | Sum.inr _ => 1 / 2
  refine ⟨p, u, ⟨fun idx ↦ by rcases idx with _ | _ <;> norm_num [u],
    fun idx ↦ by rcases idx with _ | _ <;> norm_num [u]⟩,
    ⟨fun idx ↦ by rcases idx with _ | _ <;> norm_num [u], fun hle ↦ by
      have := hle (Sum.inr (0, 0)); norm_num [u] at this⟩, ?_, ?_⟩
  · rw [ihn_fixedPt_iff]; norm_num [p, u, R0pv_def, S0_apply]
  · norm_num [p, u, R0pv_def, S0_apply]

/-- Extinction and outbreak probability threshold theorem for IHN (`eq:pro-inf12`,
`main.tex:778-786`), covering `R0 p ≤ 1` and `1 < R0 p` via the minimal fixed point
`(z₁, z₂, z₃, z₄) = extinctionFixedPt (bpaOffspringLaw p)`. -/
theorem ihn_extinction_outbreak (p : ModelParams (Fin 2) (Fin 1))
    (α₀ : InfIdx (Fin 2) (Fin 1) → ℕ) :
    let _ : MeasurableSpace (OffspringEvent (Fin 2)) := ⊤
    let z := ProbabilityTheory.extinctionFixedPt (bpaOffspringLaw p)
    let P_ext := (ProbabilityTheory.canonicalSubstMeasure (bpaEventPMF p)).real
      {ω | ∃ t : ℕ, ProbabilityTheory.canonicalSubstProcess bpaOffspring α₀ t ω = 0}
    let l₁ := α₀ (Sum.inl (0, 0))
    let l₂ := α₀ (Sum.inl (1, 0))
    let i₁ := α₀ (Sum.inr (0, 0))
    let i₂ := α₀ (Sum.inr (1, 0))
    (P_ext = extProb z l₁ l₂ i₁ i₂ ∧
      P_ext = ((p.ε 0 0 * z (Sum.inr (0, 0)) + p.d 0) / (p.ε 0 0 + p.d 0)) ^ l₁ *
        ((p.ε 1 0 * z (Sum.inr (1, 0)) + p.d 1) / (p.ε 1 0 + p.d 1)) ^ l₂ *
        z (Sum.inr (0, 0)) ^ i₁ * z (Sum.inr (1, 0)) ^ i₂ ∧
      1 - P_ext = 1 - extProb z l₁ l₂ i₁ i₂) ∧
    (R0 p ≤ 1 → P_ext = 1 ∧ 1 - P_ext = 0) ∧
    (1 < R0 p →
      z ≠ 1 ∧
      (∃ r : Fin 2, z (Sum.inl (r, 0)) < 1 ∧ z (Sum.inr (r, 0)) < 1) ∧
      ((∀ idx, 0 < α₀ idx) → P_ext < 1 ∧ 0 < 1 - P_ext) ∧
      ((BvMatrix p 0).IsIrreducible →
        (∀ idx, 0 < z idx ∧ z idx < 1) ∧ (α₀ ≠ 0 → P_ext < 1 ∧ 0 < 1 - P_ext))) := by
  intro m z P_ext l₁ l₂ i₁ i₂
  have hm : @MeasurableSingletonClass (OffspringEvent (Fin 2)) m := ⟨fun _ ↦ trivial⟩
  have hlaw : (fun j : InfIdx (Fin 2) (Fin 1) ↦ (bpaEventPMF p j).map (bpaOffspring j)) =
      bpaOffspringLaw p := funext fun j ↦ (bpaOffspringLaw_def p j).symm
  have hext : P_ext = extProb z l₁ l₂ i₁ i₂ := by
    dsimp only [P_ext, z, l₁, l₂, i₁, i₂]
    rw [canonicalSubstProcess_extinction_prob_eq, hlaw, Fintype.prod_sum_type,
      Fintype.prod_prod_type, Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two,
      extProb_apply]
    simp only [Fin.prod_univ_one]; ring
  have hfix : bpaPGF p z = z := by
    dsimp only [z]; rw [bpaPGF_def]
    exact ProbabilityTheory.extinctionFixedPt_fixed (bpaOffspringLaw p)
  have hinl (q : Fin 2) :
      z (Sum.inl (q, 0)) = (p.ε q 0 * z (Sum.inr (q, 0)) + p.d q) / (p.ε q 0 + p.d q) :=
    ((ihn_fixedPt_iff p z).mp hfix).1 |> fun h0 ↦
      ((ihn_fixedPt_iff p z).mp hfix).2.1 |> fun h1 ↦ by fin_cases q <;> assumption
  have hexp : P_ext =
      ((p.ε 0 0 * z (Sum.inr (0, 0)) + p.d 0) / (p.ε 0 0 + p.d 0)) ^ l₁ *
        ((p.ε 1 0 * z (Sum.inr (1, 0)) + p.d 1) / (p.ε 1 0 + p.d 1)) ^ l₂ *
        z (Sum.inr (0, 0)) ^ i₁ * z (Sum.inr (1, 0)) ^ i₂ := by
    rw [hext, extProb_apply, hinl 0, hinl 1]
  refine ⟨⟨hext, hexp, congrArg (1 - ·) hext⟩, ?_, ?_⟩
  · intro hle
    have h1 : P_ext = 1 := (bpa_extinction_eq_one_of_R0_le_one p hle).2.2 α₀
    exact ⟨h1, by rw [h1, sub_self]⟩
  · intro hgt
    obtain ⟨_, _, hne, _, _, hblock⟩ := bpa_extinction_lt_one_of_one_lt_R0 p hgt
    refine ⟨hne, hblock 0 (by rwa [← R0_eq_R0v_twoSpeciesOnePathogen]), fun hα ↦ ?_,
      fun hirred ↦ ?_⟩
    · have hlt := bpa_extinction_prob_lt_one_of_pos_init p hgt hα
      exact ⟨hlt, sub_pos.mpr hlt⟩
    · have hsup : ∀ v : Fin 1, 1 < R0v p v ∧ (BvMatrix p v).IsIrreducible := fun v ↦ by
        obtain rfl : v = 0 := Subsingleton.elim _ _
        exact ⟨by rwa [← R0_eq_R0v_twoSpeciesOnePathogen], hirred⟩
      obtain ⟨hbounds, _, _⟩ := bpa_unique_fixedPt_of_forall_supercritical_isIrreducible p hsup
      refine ⟨hbounds, fun hαne ↦ ?_⟩
      obtain ⟨idx₀, hidx₀⟩ := Function.ne_iff.mp hαne
      have hpos₀ : 0 < α₀ idx₀ := Nat.pos_of_ne_zero hidx₀
      have hlt_prod : ∏ idx : InfIdx (Fin 2) (Fin 1), z idx ^ α₀ idx < 1 := by
        rw [← Finset.mul_prod_erase Finset.univ (fun idx ↦ z idx ^ α₀ idx) (Finset.mem_univ idx₀)]
        have hle1 : ∏ idx ∈ Finset.univ.erase idx₀, z idx ^ α₀ idx ≤ 1 :=
          Finset.prod_le_one₀ (fun idx _ ↦ pow_nonneg (hbounds idx).1.le _)
            (fun idx _ ↦ pow_le_one₀ (hbounds idx).1.le (hbounds idx).2.le)
        have hlt1 : z idx₀ ^ α₀ idx₀ < 1 :=
          pow_lt_one₀ (hbounds idx₀).1.le (hbounds idx₀).2 hpos₀.ne'
        nlinarith [pow_nonneg (hbounds idx₀).1.le (α₀ idx₀)]
      have hpe : P_ext < 1 := by
        rw [hext, extProb_apply]
        have hpe_eq : z (Sum.inl (0, 0)) ^ l₁ * z (Sum.inl (1, 0)) ^ l₂ *
            z (Sum.inr (0, 0)) ^ i₁ * z (Sum.inr (1, 0)) ^ i₂ =
            ∏ idx : InfIdx (Fin 2) (Fin 1), z idx ^ α₀ idx := by
          rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type,
            Fin.prod_univ_two, Fin.prod_univ_two]
          simp only [Fin.prod_univ_one, l₁, l₂, i₁, i₂]; ring
        rwa [hpe_eq]
      exact ⟨hpe, sub_pos.mpr hpe⟩

end IHN

end

end Papers.arxiv_2405_20264
