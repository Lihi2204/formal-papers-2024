module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_13053.SafetyMargins

/-!
# Continuous-Time Scaling Matrix `Q(y, s)` and Real Algebraic Representability

This module supplies the algebraic and matrix-analytic foundations for the separating-invariant
construction in Section 5 of Karimov (`arXiv:2410.13053`):

1. `exists_representsRealAlg_of_isAlgebraic` and `exists_representsMatrix_of_isRealAlgMatrix`:
   parameter-free `langOR` representability of real algebraic numbers and matrices.
2. `scalingParamMat` (`Q(y, s)`), primary spectral projection uniqueness (`primaryProj_unique`),
   the step identity `C * Q(y, s) = Q(ρ * y, s + 1)` (`mul_scalingParamMat`), integer evaluation
   `Q(ρ^n, n) = C^n` (`scalingParamMat_pow_eq`), and commutation (`scalingParamMat_comm_of_comm_C`).
3. `mul_mem_rotClosure`: left-multiplication invariance of `rotClosure D`.
4. `addSubgroup_fin_int_fg`: elementary finite generation of additive subgroups of `ℤ^m`.

## Main definitions

* `Papers.arxiv_2410_13053.fallFactR`: falling factorial `s (s - 1) ⋯ (s - r + 1)`.
* `Papers.arxiv_2410_13053.binomR`: real binomial coefficient `fallFactR s r / r!`.
* `Papers.arxiv_2410_13053.scalingParamMat`: continuous-time scaling matrix `Q(y, s)`.

## Main results

* `Papers.arxiv_2410_13053.exists_representsRealAlg_of_isAlgebraic`: algebraic representability.
* `Papers.arxiv_2410_13053.mul_scalingParamMat`: `C * Q(y, s) = Q(ρ * y, s + 1)`.
* `Papers.arxiv_2410_13053.scalingParamMat_pow_eq`: `Q(ρ^n, n) = C^n` for `n ≥ d`.
-/

namespace Papers.arxiv_2410_13053

open FirstOrder FirstOrder.Language Polynomial
open scoped Matrix

public section

/-! ### Real algebraic representability from `IsAlgebraic ℚ` -/

/-- Every real algebraic number `a` admits a parameter-free `langOR` formula representing `{a}`. -/
theorem exists_representsRealAlg_of_isAlgebraic {a : ℝ} (ha : IsAlgebraic ℚ a) :
    ∃ φ : langOR.Formula (Fin 1), RepresentsRealAlg φ a := by
  classical
  obtain ⟨q, hq_ne, hq_eval⟩ := ha
  let D : ℕ := ∏ i ∈ q.support, (q.coeff i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (q.coeff i).pos
  let p : Polynomial ℤ := ∑ i ∈ q.support,
    Polynomial.C (q.coeff i * (D : ℚ)).num * Polynomial.X ^ i
  have hcoeff_int : ∀ i ∈ q.support, ((q.coeff i * (D : ℚ)).num : ℚ) = q.coeff i * (D : ℚ) := by
    intro i hi
    have hdvd : (q.coeff i).den ∣ D := Finset.dvd_prod_of_mem (fun k ↦ (q.coeff k).den) hi
    obtain ⟨c, hc⟩ := hdvd
    have hmul : q.coeff i * (D : ℚ) = ((q.coeff i).num * (c : ℤ) : ℤ) := by
      rw [hc, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
      push_cast; ring
    rw [hmul, Rat.num_intCast]
  have hp_eval : ∀ x : ℝ, Polynomial.aeval x p = (D : ℝ) * Polynomial.aeval x q := by
    intro x
    have hq_sum : q = ∑ i ∈ q.support, Polynomial.C (q.coeff i) * Polynomial.X ^ i :=
      q.as_sum_support_C_mul_X_pow
    conv_rhs => rw [hq_sum]
    simp only [p, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hci : ((q.coeff i * (D : ℚ)).num : ℝ) = (D : ℝ) * (q.coeff i : ℝ) := by
      have h1 := congrArg ((↑) : ℚ → ℝ) (hcoeff_int i hi)
      push_cast at h1 ⊢
      linarith
    change ((q.coeff i * (D : ℚ)).num : ℝ) * x ^ i = (D : ℝ) * ((q.coeff i : ℝ) * x ^ i)
    rw [hci]; ring
  let qR : Polynomial ℝ := q.map (algebraMap ℚ ℝ)
  have hqR_eval : ∀ x : ℝ, qR.eval x = Polynomial.aeval x q := fun x ↦ by
    rw [Polynomial.aeval_def, Polynomial.eval_map]
  let others : Finset ℝ := qR.roots.toFinset.erase a
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ others, δ ≤ |r - a| := by
    by_cases hne : others.Nonempty
    · refine ⟨others.inf' hne fun r ↦ |r - a|, ?_, fun r hr ↦ Finset.inf'_le _ hr⟩
      rw [Finset.lt_inf'_iff]
      intro r hr
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hr))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, by simp [hne]⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ
  obtain ⟨lo, hlo1, hlo2⟩ := exists_rat_btwn (show a - δ < a by linarith)
  obtain ⟨hi, hhi1, hhi2⟩ := exists_rat_btwn (show a < a + δ by linarith)
  let polyTerm : langOR.Term (Fin 1 ⊕ Fin 0) :=
    orFinSumTerm (p.natDegree + 1) fun k ↦
      orMul (orIntCast (p.coeff k.val)) (orPow (orFreeVar 0) k.val)
  have hpolyTerm : ∀ x : ℝ,
      RealizeTermOR polyTerm (Sum.elim ![x] default) = Polynomial.aeval x p := fun x ↦ by
    simp only [polyTerm, realizeTermOR_orFinSumTerm, realizeTermOR_orMul, realizeTermOR_orIntCast,
      realizeTermOR_orPow, realizeTermOR_orFreeVar, Matrix.cons_val_zero]
    rw [Polynomial.aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  let loTerm : langOR.Term (Fin 1 ⊕ Fin 0) :=
    orSub (orMul (orNatCast lo.den) (orFreeVar 0)) (orIntCast lo.num)
  let hiTerm : langOR.Term (Fin 1 ⊕ Fin 0) :=
    orSub (orIntCast hi.num) (orMul (orNatCast hi.den) (orFreeVar 0))
  let φgood : langOR.Formula (Fin 1) :=
    orAnd (orEq polyTerm orZero) (orAnd (orLt orZero loTerm) (orLt orZero hiTerm))
  refine ⟨φgood, fun v ↦ ?_⟩
  have hv_eq : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv_eq]
  simp only [φgood, loTerm, hiTerm, realizeOR_orAnd, realizeOR_orEq, realizeOR_orLt,
    realizeTermOR_orZero, realizeTermOR_orSub, realizeTermOR_orMul, realizeTermOR_orNatCast,
    realizeTermOR_orIntCast, realizeTermOR_orFreeVar, Matrix.cons_val_zero, hpolyTerm, hp_eval]
  have hlo_iff : 0 < (lo.den : ℝ) * v 0 - (lo.num : ℝ) ↔ (lo : ℝ) < v 0 := by
    rw [sub_pos, Rat.cast_def, div_lt_iff₀ (Nat.cast_pos.mpr lo.pos), mul_comm]
  have hhi_iff : 0 < (hi.num : ℝ) - (hi.den : ℝ) * v 0 ↔ v 0 < (hi : ℝ) := by
    rw [sub_pos, Rat.cast_def, lt_div_iff₀ (Nat.cast_pos.mpr hi.pos), mul_comm]
  rw [hlo_iff, hhi_iff]
  have hD_neR : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hqR_ne : qR ≠ 0 := Polynomial.map_ne_zero hq_ne
  constructor
  · rintro ⟨hp0, hgt, hlt⟩
    have hq0 : Polynomial.aeval (v 0) q = 0 := (mul_eq_zero.mp hp0).resolve_left hD_neR
    by_contra hne
    have hmem : v 0 ∈ others := by
      refine Finset.mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr ?_⟩
      rw [Polynomial.mem_roots hqR_ne, Polynomial.IsRoot, hqR_eval]
      exact hq0
    have hge := hδ_le (v 0) hmem
    have habs : |v 0 - a| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  · intro hv
    rw [hv]
    exact ⟨by rw [hq_eval, mul_zero], hlo2, hhi1⟩

/-- Every real algebraic matrix admits a parameter-free `langOR` matrix representation. -/
theorem exists_representsMatrix_of_isRealAlgMatrix {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : IsRealAlgMatrix M) :
    ∃ φM : Fin d → Fin d → langOR.Formula (Fin 1), RepresentsMatrix φM M := by
  have hall : ∀ i j : Fin d, ∃ φ : langOR.Formula (Fin 1), RepresentsRealAlg φ (M i j) :=
    fun i j ↦ exists_representsRealAlg_of_isAlgebraic (hM i j)
  choose φM hφM using hall
  exact ⟨φM, hφM⟩

/-! ### Continuous-time polynomial-exponential matrix `Q(y, s)` and primary projection lemmas -/

/-- `langOR` term for the falling factorial `s (s - 1) ⋯ (s - r + 1)` over arbitrary `s : ℝ`. -/
def orFallFactR {α : Type*} (sVar : langOR.Term α) : ℕ → langOR.Term α
  | 0 => orOne
  | r + 1 => orMul (orFallFactR sVar r) (orSub sVar (orNatCast r))

/-- Falling factorial `s (s - 1) ⋯ (s - r + 1)` as a polynomial function of `s : ℝ`. -/
@[expose] def fallFactR (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => fallFactR s r * (s - (r : ℝ))

theorem realizeTermOR_orFallFact_real {α : Type*} (sVar : langOR.Term α) (r : ℕ)
    (v : α → ℝ) :
    RealizeTermOR (orFallFactR sVar r) v = fallFactR (RealizeTermOR sVar v) r := by
  induction r with
  | zero => simp [orFallFactR, fallFactR]
  | succ r ih =>
    simp only [orFallFactR, fallFactR, realizeTermOR_orMul, realizeTermOR_orSub,
      realizeTermOR_orNatCast, ih]

private theorem fallFactR_add_one (s : ℝ) (r : ℕ) :
    fallFactR (s + 1) (r + 1) = fallFactR s (r + 1) + ((r + 1 : ℕ) : ℝ) * fallFactR s r := by
  induction r with
  | zero => simp [fallFactR]
  | succ r ih =>
    change fallFactR (s + 1) (r + 1) * (s + 1 - ((r + 1 : ℕ) : ℝ)) =
      fallFactR s (r + 1) * (s - ((r + 1 : ℕ) : ℝ)) + ((r + 2 : ℕ) : ℝ) * fallFactR s (r + 1)
    rw [ih]
    have h1 : fallFactR s (r + 1) = fallFactR s r * (s - (r : ℝ)) := rfl
    rw [h1]
    push_cast
    ring

/-- Real binomial coefficient `fallFactR s r / r!` as a polynomial function of `s : ℝ`. -/
noncomputable def binomR (s : ℝ) (r : ℕ) : ℝ :=
  fallFactR s r / (Nat.factorial r : ℝ)

theorem binomR_mul_factorial (s : ℝ) (r : ℕ) :
    binomR s r * (Nat.factorial r : ℝ) = fallFactR s r := by
  rw [binomR, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))]

private theorem binomR_zero (s : ℝ) : binomR s 0 = 1 := by
  simp [binomR, fallFactR]

private theorem binomR_add_one (s : ℝ) (r : ℕ) :
    binomR (s + 1) (r + 1) = binomR s (r + 1) + binomR s r := by
  simp only [binomR, fallFactR_add_one, Nat.factorial_succ, Nat.cast_mul]
  have hf : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  field_simp [hf, hr]

private theorem fallFactR_natCast {n r : ℕ} (hr : r ≤ n) :
    fallFactR (n : ℝ) r = (Nat.descFactorial n r : ℝ) := by
  induction r with
  | zero => simp [fallFactR]
  | succ r ih =>
    simp only [fallFactR, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul]
    rw [Nat.cast_sub (by omega)]
    ring

private theorem binomR_natCast {n r : ℕ} (hr : r ≤ n) :
    binomR (n : ℝ) r = (Nat.descFactorial n r : ℝ) / (Nat.factorial r : ℝ) := by
  simp only [binomR, fallFactR_natCast hr]

/-- Cross-annihilation for two primary spectral decompositions (and a commuting matrix `B`). -/
private theorem primaryProj_cross_zero {d m : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    {ρ : Fin m → ℝ} {E E' : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hρ_st : StrictMono ρ) (hρ_pos : ∀ j, 0 < ρ j)
    (hidem : ∀ i, E i * E i = E i) (hcomm : ∀ i, C * E i = E i * C)
    (hnilp0 : (C * E 0) ^ d = 0)
    (hnilp : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E j.succ) ^ d = 0)
    (hidem' : ∀ i, E' i * E' i = E' i) (hcomm' : ∀ i, C * E' i = E' i * C)
    (hnilp0' : (C * E' 0) ^ d = 0)
    (hnilp' : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E' j.succ) ^ d = 0)
    {B : Matrix (Fin d) (Fin d) ℝ} (hBC : B * C = C * B) :
    ∀ i j : Fin (m + 1), i ≠ j → E i * B * E' j = 0 := by
  let lam : Fin (m + 1) → ℝ := Fin.cons 0 ρ
  have hlam_inj : Function.Injective lam := by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => rfl
      | succ b' => simp only [lam, Fin.cons_zero, Fin.cons_succ] at hab; linarith [hρ_pos b']
    | succ a' =>
      cases b using Fin.cases with
      | zero => simp only [lam, Fin.cons_zero, Fin.cons_succ] at hab; linarith [hρ_pos a']
      | succ b' =>
        simp only [lam, Fin.cons_succ] at hab
        exact congrArg Fin.succ (hρ_st.injective hab)
  have hkill : ∀ (F : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ),
      (∀ i, F i * F i = F i) → (∀ i, C * F i = F i * C) →
      (C * F 0) ^ d = 0 →
      (∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * F j.succ) ^ d = 0) →
      ∀ i : Fin (m + 1),
        (C - lam i • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ d * F i = 0 := by
    intro F hF_idem hF_comm hF0 hFj i
    cases d with
    | zero => exact Subsingleton.elim _ _
    | succ d' =>
      have hFp : ∀ k : ℕ, F i ^ (k + 1) = F i := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, ih, hF_idem i]
      have hFc : Commute (C - lam i • (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ)) (F i) := by
        unfold Commute SemiconjBy
        simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, hF_comm i]
      have hFn : ((C - lam i • (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ)) * F i) ^ (d' + 1) =
          0 := by
        cases i using Fin.cases with
        | zero => simpa [lam] using hF0
        | succ j => simpa [lam] using hFj j
      rw [hFc.mul_pow, hFp d'] at hFn
      exact hFn
  have hEi_kill := hkill E hidem hcomm hnilp0 hnilp
  have hEj_kill := hkill E' hidem' hcomm' hnilp0' hnilp'
  have hcomm_aeval : ∀ (p : ℝ[X]) (M : Matrix (Fin d) (Fin d) ℝ),
      M * C = C * M → M * Polynomial.aeval C p = Polynomial.aeval C p * M := fun p M hM ↦ by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp only [map_add, mul_add, add_mul, ih₁, ih₂]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.one_mul]
      congr 1
      exact (Commute.pow_right hM n)
  intro i j hij
  have hne : lam i ≠ lam j := fun h ↦ hij (hlam_inj h)
  have hlin : IsCoprime (X - Polynomial.C (lam i)) (X - Polynomial.C (lam j)) := by
    refine ⟨Polynomial.C ((lam j - lam i)⁻¹), Polynomial.C (-(lam j - lam i)⁻¹), ?_⟩
    have hsub : lam j - lam i ≠ 0 := sub_ne_zero.mpr hne.symm
    calc Polynomial.C (lam j - lam i)⁻¹ * (X - Polynomial.C (lam i)) +
          Polynomial.C (-(lam j - lam i)⁻¹) * (X - Polynomial.C (lam j))
        = Polynomial.C ((lam j - lam i)⁻¹ * (lam j - lam i)) := by
          simp only [map_neg, map_mul, map_sub]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]
  obtain ⟨u, v, huv⟩ := hlin.pow (m := d) (n := d)
  have hev := congrArg (Polynomial.aeval C) huv
  simp only [map_add, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, map_one] at hev
  have hEB_comm : (E i * B) * C = C * (E i * B) := by
    calc E i * B * C = E i * (B * C) := by rw [Matrix.mul_assoc]
      _ = E i * (C * B) := by rw [hBC]
      _ = (E i * C) * B := by rw [Matrix.mul_assoc]
      _ = (C * E i) * B := by rw [hcomm i]
      _ = C * (E i * B) := by rw [Matrix.mul_assoc]
  have hterm1 : Polynomial.aeval C u * (C - lam i • 1) ^ d * (E i * B * E' j) = 0 := by
    calc Polynomial.aeval C u * (C - lam i • 1) ^ d * (E i * B * E' j)
        = Polynomial.aeval C u * ((C - lam i • 1) ^ d * E i) * (B * E' j) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hEi_kill i, Matrix.mul_zero, Matrix.zero_mul]
  have hterm2 : Polynomial.aeval C v * (C - lam j • 1) ^ d * (E i * B * E' j) = 0 := by
    have hpoly_comm := hcomm_aeval ((X - Polynomial.C (lam j)) ^ d) (E i * B) hEB_comm
    simp only [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at hpoly_comm
    calc Polynomial.aeval C v * (C - lam j • 1) ^ d * (E i * B * E' j)
        = Polynomial.aeval C v * (((C - lam j • 1) ^ d * (E i * B)) * E' j) := by
          simp only [Matrix.mul_assoc]
      _ = Polynomial.aeval C v * (((E i * B) * (C - lam j • 1) ^ d) * E' j) := by
          rw [← hpoly_comm]
      _ = Polynomial.aeval C v * ((E i * B) * ((C - lam j • 1) ^ d * E' j)) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hEj_kill j, Matrix.mul_zero, Matrix.mul_zero]
  calc E i * B * E' j = 1 * (E i * B * E' j) := (Matrix.one_mul _).symm
    _ = (Polynomial.aeval C u * (C - lam i • 1) ^ d +
          Polynomial.aeval C v * (C - lam j • 1) ^ d) * (E i * B * E' j) := by rw [hev]
    _ = 0 := by rw [add_mul, hterm1, hterm2, add_zero]

/-- Any matrix `B` commuting with `C` commutes with every primary spectral projection `E i`. -/
private theorem primaryProj_comm_of_comm_C {d m : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    {ρ : Fin m → ℝ} {E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hρ_st : StrictMono ρ) (hρ_pos : ∀ j, 0 < ρ j)
    (hsum : (∑ i : Fin (m + 1), E i) = 1) (hidem : ∀ i, E i * E i = E i)
    (hcomm : ∀ i, C * E i = E i * C) (hnilp0 : (C * E 0) ^ d = 0)
    (hnilp : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E j.succ) ^ d = 0)
    {B : Matrix (Fin d) (Fin d) ℝ} (hBC : B * C = C * B) :
    ∀ i : Fin (m + 1), E i * B = B * E i := by
  have hcross := primaryProj_cross_zero hρ_st hρ_pos hidem hcomm hnilp0 hnilp
    hidem hcomm hnilp0 hnilp hBC
  intro i
  calc E i * B = E i * B * (∑ j : Fin (m + 1), E j) := by rw [hsum, Matrix.mul_one]
    _ = ∑ j : Fin (m + 1), E i * B * E j := by rw [Finset.mul_sum]
    _ = E i * B * E i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          Finset.sum_eq_zero fun j hj ↦ hcross i j (Finset.ne_of_mem_erase hj).symm, add_zero]
    _ = ∑ j : Fin (m + 1), E j * B * E i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          Finset.sum_eq_zero fun j hj ↦ hcross j i (Finset.ne_of_mem_erase hj), add_zero]
    _ = (∑ j : Fin (m + 1), E j) * B * E i := by simp only [Finset.sum_mul]
    _ = B * E i := by rw [hsum, Matrix.one_mul]

/-- Uniqueness of primary spectral projections `E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ`. -/
theorem primaryProj_unique {d m : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    {ρ : Fin m → ℝ} {E E' : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hρ_st : StrictMono ρ) (hρ_pos : ∀ j, 0 < ρ j)
    (hsum : (∑ i : Fin (m + 1), E i) = 1) (hidem : ∀ i, E i * E i = E i)
    (hcomm : ∀ i, C * E i = E i * C) (hnilp0 : (C * E 0) ^ d = 0)
    (hnilp : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E j.succ) ^ d = 0)
    (hsum' : (∑ i : Fin (m + 1), E' i) = 1) (hidem' : ∀ i, E' i * E' i = E' i)
    (hcomm' : ∀ i, C * E' i = E' i * C) (hnilp0' : (C * E' 0) ^ d = 0)
    (hnilp' : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E' j.succ) ^ d = 0) :
    E = E' := by
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) * C = C * 1 := by simp
  have hcross1 := primaryProj_cross_zero hρ_st hρ_pos hidem hcomm hnilp0 hnilp
    hidem' hcomm' hnilp0' hnilp' h1
  funext i
  have hE1 : E i = E i * E' i := by
    calc E i = E i * (∑ j : Fin (m + 1), E' j) := by rw [hsum', Matrix.mul_one]
      _ = ∑ j : Fin (m + 1), E i * E' j := by rw [Finset.mul_sum]
      _ = E i * E' i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            Finset.sum_eq_zero fun j hj ↦ by
              simpa using hcross1 i j (Finset.ne_of_mem_erase hj).symm, add_zero]
  have hE2 : E' i = E i * E' i := by
    calc E' i = (∑ j : Fin (m + 1), E j) * E' i := by rw [hsum, Matrix.one_mul]
      _ = ∑ j : Fin (m + 1), E j * E' i := by rw [Finset.sum_mul]
      _ = E i * E' i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            Finset.sum_eq_zero fun j hj ↦ by
              simpa using hcross1 j i (Finset.ne_of_mem_erase hj), add_zero]
  exact hE1.trans hE2.symm

/-- Continuous-time polynomial matrix `P_j(s)` for the `j`-th positive spectral block of `C`. -/
noncomputable def scalingBlockPolyMat {d m : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (ρ : Fin m → ℝ) (E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) (j : Fin m) (s : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ r : Fin d, (binomR s r.val * (ρ j)⁻¹ ^ r.val) •
    ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ r.val * E j.succ)

/-- Continuous-time polynomial-exponential matrix `Q(y, s) = ∑_j y_j • P_j(s)`. -/
noncomputable def scalingParamMat {d m : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (ρ : Fin m → ℝ) (E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) (y : Fin m → ℝ) (s : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ j : Fin m, y j • scalingBlockPolyMat C ρ E j s

/-- Explicit double-sum expansion of `Q(y, s)`. -/
theorem scalingParamMat_eq_sum {d m : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    (ρ : Fin m → ℝ) (E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ) (y : Fin m → ℝ) (s : ℝ) :
    scalingParamMat C ρ E y s =
      ∑ j : Fin m, y j • ∑ r : Fin d, (binomR s r.val * (ρ j)⁻¹ ^ r.val) •
        ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ r.val * E j.succ) := by
  rfl

/-- Step identity `C * P_j(s) = ρ_j • P_j(s + 1)` for all `s : ℝ` via Pascal's identity. -/
private theorem mul_scalingBlockPolyMat {d m : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    {ρ : Fin m → ℝ} {E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hρ_pos : ∀ j, 0 < ρ j) (hidem : ∀ i, E i * E i = E i) (hcomm : ∀ i, C * E i = E i * C)
    (hnilp : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E j.succ) ^ d = 0)
    (j : Fin m) (s : ℝ) :
    C * scalingBlockPolyMat C ρ E j s = ρ j • scalingBlockPolyMat C ρ E j (s + 1) := by
  cases d with
  | zero => exact Subsingleton.elim _ _
  | succ d' =>
    let N : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ :=
      C - ρ j • (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ)
    have hC_split : C = ρ j • (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ) + N := by
      simp [N]
    have hEp : ∀ k : ℕ, E j.succ ^ (k + 1) = E j.succ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, hidem j.succ]
    have hNc : Commute N (E j.succ) := by
      unfold Commute SemiconjBy
      simp only [N, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hcomm j.succ]
    have hNd_zero : N ^ (d' + 1) * E j.succ = 0 := by
      have h := hnilp j
      rw [hNc.mul_pow, hEp d'] at h
      exact h
    have hterm_shift : ∀ r : ℕ, N * (N ^ r * E j.succ) = N ^ (r + 1) * E j.succ := fun r ↦ by
      rw [← Matrix.mul_assoc, ← pow_succ']
    have hsum1 : C * scalingBlockPolyMat C ρ E j s =
        (∑ r ∈ Finset.range (d' + 1),
          (ρ j * (binomR s r * (ρ j)⁻¹ ^ r)) • (N ^ r * E j.succ)) +
        (∑ r ∈ Finset.range (d' + 1),
          (binomR s r * (ρ j)⁻¹ ^ r) • (N ^ (r + 1) * E j.succ)) := by
      unfold scalingBlockPolyMat
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ (binomR s r * (ρ j)⁻¹ ^ r) •
        ((C - ρ j • (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ)) ^ r * E j.succ)),
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change C * ((binomR s r * (ρ j)⁻¹ ^ r) • (N ^ r * E j.succ)) = _
      rw [Matrix.mul_smul, hC_split, add_mul, Matrix.smul_mul, Matrix.one_mul, hterm_shift r,
        smul_add, smul_smul]
      congr 2; ring
    have hsum2 : (∑ r ∈ Finset.range (d' + 1),
        (binomR s r * (ρ j)⁻¹ ^ r) • (N ^ (r + 1) * E j.succ)) =
        ∑ r ∈ Finset.range d', (binomR s r * (ρ j)⁻¹ ^ r) • (N ^ (r + 1) * E j.succ) := by
      rw [Finset.sum_range_succ, hNd_zero, smul_zero, add_zero]
    rw [hsum1, hsum2, scalingBlockPolyMat,
      Fin.sum_univ_eq_sum_range (fun r ↦ (binomR (s + 1) r * (ρ j)⁻¹ ^ r) •
        ((C - ρ j • (1 : Matrix (Fin (d' + 1)) (Fin (d' + 1)) ℝ)) ^ r * E j.succ)),
      Finset.smul_sum]
    rw [Finset.sum_range_succ' (f := fun r ↦ (ρ j * (binomR s r * (ρ j)⁻¹ ^ r)) •
      (N ^ r * E j.succ)),
      Finset.sum_range_succ' (f := fun r ↦ ρ j • ((binomR (s + 1) r * (ρ j)⁻¹ ^ r) •
        (N ^ r * E j.succ)))]
    have hzero : (ρ j * (binomR s 0 * (ρ j)⁻¹ ^ 0)) • (N ^ 0 * E j.succ) =
        ρ j • ((binomR (s + 1) 0 * (ρ j)⁻¹ ^ 0) • (N ^ 0 * E j.succ)) := by
      simp [binomR_zero]
    rw [add_right_comm, hzero]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul, smul_smul]
    congr 1
    rw [binomR_add_one, pow_succ]
    have hne : ρ j ≠ 0 := (hρ_pos j).ne'
    field_simp [hne]

/-- Global step identity `C * Q(y, s) = Q(ρ * y, s + 1)` for all `(y, s)`. -/
theorem mul_scalingParamMat {d m : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    {ρ : Fin m → ℝ} {E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hρ_pos : ∀ j, 0 < ρ j) (hidem : ∀ i, E i * E i = E i) (hcomm : ∀ i, C * E i = E i * C)
    (hnilp : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E j.succ) ^ d = 0)
    (y : Fin m → ℝ) (s : ℝ) :
    C * scalingParamMat C ρ E y s = scalingParamMat C ρ E (fun j ↦ ρ j * y j) (s + 1) := by
  simp only [scalingParamMat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, mul_scalingBlockPolyMat hρ_pos hidem hcomm hnilp j s, smul_smul, mul_comm]

/-- `Q(ρ^n, n) = C^n` for all `n ≥ d`. -/
theorem scalingParamMat_pow_eq {d m : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    {ρ : Fin m → ℝ} {E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hρ_pos : ∀ j, 0 < ρ j) (hsum : (∑ i : Fin (m + 1), E i) = 1)
    (hidem : ∀ i, E i * E i = E i) (horth : ∀ i j, i ≠ j → E i * E j = 0)
    (hcomm : ∀ i, C * E i = E i * C) (hnilp0 : (C * E 0) ^ d = 0)
    (hnilp : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E j.succ) ^ d = 0)
    {n : ℕ} (hn : d ≤ n) :
    scalingParamMat C ρ E (fun j ↦ ρ j ^ n) (n : ℝ) = C ^ n := by
  rw [scaling_pow_formula hρ_pos hsum hidem horth hcomm hnilp0 hnilp hn]
  unfold scalingParamMat scalingBlockPolyMat
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ (binomR (n : ℝ) r * (ρ j)⁻¹ ^ r) •
    ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ r * E j.succ))]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := le_trans (Finset.mem_range.mp hr).le hn
  rw [binomR_natCast hrn]

/-- Any matrix `B` commuting with `C` commutes with `scalingParamMat C ρ E y s`. -/
theorem scalingParamMat_comm_of_comm_C {d m : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    {ρ : Fin m → ℝ} {E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ}
    (hρ_st : StrictMono ρ) (hρ_pos : ∀ j, 0 < ρ j)
    (hsum : (∑ i : Fin (m + 1), E i) = 1) (hidem : ∀ i, E i * E i = E i)
    (hcomm : ∀ i, C * E i = E i * C) (hnilp0 : (C * E 0) ^ d = 0)
    (hnilp : ∀ j : Fin m, ((C - ρ j • (1 : Matrix (Fin d) (Fin d) ℝ)) * E j.succ) ^ d = 0)
    {B : Matrix (Fin d) (Fin d) ℝ} (hBC : B * C = C * B) (y : Fin m → ℝ) (s : ℝ) :
    B * scalingParamMat C ρ E y s = scalingParamMat C ρ E y s * B := by
  have hBE := primaryProj_comm_of_comm_C hρ_st hρ_pos hsum hidem hcomm hnilp0 hnilp hBC
  have hBsub : ∀ r : ℝ, Commute B (C - r • (1 : Matrix (Fin d) (Fin d) ℝ)) := fun r ↦ by
    unfold Commute SemiconjBy
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      hBC]
  simp only [scalingParamMat, scalingBlockPolyMat, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1
  calc B * ((C - ρ j • 1) ^ r.val * E j.succ)
      = (B * (C - ρ j • 1) ^ r.val) * E j.succ := by rw [Matrix.mul_assoc]
    _ = ((C - ρ j • 1) ^ r.val * B) * E j.succ := by rw [Commute.pow_right (hBsub _) r.val]
    _ = (C - ρ j • 1) ^ r.val * (B * E j.succ) := by rw [Matrix.mul_assoc]
    _ = (C - ρ j • 1) ^ r.val * (E j.succ * B) := by rw [← hBE j.succ]
    _ = ((C - ρ j • 1) ^ r.val * E j.succ) * B := by rw [Matrix.mul_assoc]

/-- `rotClosure D` is closed under left multiplication by `D`. -/
theorem mul_mem_rotClosure {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ∈ rotClosure D) :
    D * A ∈ rotClosure D := by
  have hcont : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ ↦ D * X) :=
    continuous_const.mul continuous_id
  have hmem : D * A ∈ (fun X ↦ D * X) '' closure (Set.range fun n : ℕ ↦ D ^ n) :=
    ⟨A, hA, rfl⟩
  have hsub := image_closure_subset_closure_image hcont hmem
  refine closure_mono ?_ hsub
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨n + 1, by dsimp only; rw [pow_succ']⟩

/-! ### Elementary finite generation of additive subgroups of `ℤ^m` -/

theorem addSubgroup_fin_int_fg :
    ∀ (m : ℕ) (G : AddSubgroup (Fin m → ℤ)),
      ∃ B : List (Fin m → ℤ), (∀ g ∈ B, g ∈ G) ∧
        ∀ x ∈ G, x ∈ AddSubgroup.closure ({g | g ∈ B} : Set (Fin m → ℤ))
  | 0, G => by
    refine ⟨[], by simp, fun x _ ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx]; exact AddSubgroup.zero_mem _
  | m + 1, G => by
    classical
    let cons0 : (Fin m → ℤ) → (Fin (m + 1) → ℤ) := fun y ↦ Fin.cons (α := fun _ ↦ ℤ) 0 y
    let K : AddSubgroup (Fin m → ℤ) :=
      { carrier := { y | cons0 y ∈ G }
        zero_mem' := by
          change cons0 0 ∈ G
          have : cons0 0 = 0 := by ext i; cases i using Fin.cases <;> simp [cons0]
          rw [this]; exact G.zero_mem
        add_mem' := fun {a b} ha hb ↦ by
          change cons0 (a + b) ∈ G
          have : cons0 (a + b) = cons0 a + cons0 b := by
            ext i; cases i using Fin.cases <;> simp [cons0]
          rw [this]; exact G.add_mem ha hb
        neg_mem' := fun {a} ha ↦ by
          change cons0 (-a) ∈ G
          have : cons0 (-a) = -(cons0 a) := by
            ext i; cases i using Fin.cases <;> simp [cons0]
          rw [this]; exact G.neg_mem ha }
    obtain ⟨BK, hBK_mem, hBK_gen⟩ := addSubgroup_fin_int_fg m K
    let liftHom : (Fin m → ℤ) →+ (Fin (m + 1) → ℤ) :=
      { toFun := cons0
        map_zero' := by ext i; cases i using Fin.cases <;> simp [cons0]
        map_add' := fun a b ↦ by ext i; cases i using Fin.cases <;> simp [cons0] }
    have hlift_gen : ∀ y ∈ K, cons0 y ∈
        AddSubgroup.closure ({g | g ∈ BK.map cons0} : Set (Fin (m + 1) → ℤ)) := by
      intro y hy
      have h1 : y ∈ AddSubgroup.closure ({g | g ∈ BK} : Set (Fin m → ℤ)) := hBK_gen y hy
      have h2 : liftHom y ∈ AddSubgroup.map liftHom
          (AddSubgroup.closure ({g | g ∈ BK} : Set (Fin m → ℤ))) :=
        AddSubgroup.mem_map.mpr ⟨y, h1, rfl⟩
      rw [AddMonoidHom.map_closure] at h2
      refine AddSubgroup.closure_mono ?_ h2
      rintro _ ⟨g, hg, rfl⟩
      exact List.mem_map.mpr ⟨g, hg, rfl⟩
    by_cases hnz : ∃ g ∈ G, g 0 ≠ 0
    · have hex : ∃ d : ℕ, 0 < d ∧ ∃ g ∈ G, g 0 = (d : ℤ) := by
        obtain ⟨g, hg, hg0⟩ := hnz
        rcases lt_or_gt_of_ne hg0 with hneg | hpos
        · refine ⟨(-g 0).toNat, by omega, -g, G.neg_mem hg, ?_⟩
          simp only [Pi.neg_apply]; omega
        · refine ⟨(g 0).toNat, by omega, g, hg, by omega⟩
      let d := Nat.find hex
      have hd_spec := Nat.find_spec hex
      have hd_pos : 0 < d := hd_spec.1
      obtain ⟨g₀, hg₀_mem, hg₀_val⟩ := hd_spec.2
      refine ⟨g₀ :: BK.map cons0, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | htl
        · exact hg₀_mem
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp htl
          exact hBK_mem y hy
      · intro x hx
        let q : ℤ := x 0 / (d : ℤ)
        let r : Fin (m + 1) → ℤ := x - q • g₀
        have hr_mem : r ∈ G := G.sub_mem hx (G.zsmul_mem hg₀_mem q)
        have hr0_eq : r 0 = x 0 % (d : ℤ) := by
          change x 0 - (x 0 / (d : ℤ)) * g₀ 0 = x 0 % (d : ℤ)
          rw [hg₀_val]
          have hdm := Int.mul_ediv_add_emod (x 0) (d : ℤ)
          linarith
        have hr0_nn : 0 ≤ r 0 := by rw [hr0_eq]; exact Int.emod_nonneg _ (by omega)
        have hr0_lt : r 0 < (d : ℤ) := by rw [hr0_eq]; exact Int.emod_lt_of_pos _ (by omega)
        have hr0_zero : r 0 = 0 := by
          by_contra hr_ne
          have hlt : (r 0).toNat < d := by omega
          have hnot := Nat.find_min hex hlt
          exact hnot ⟨by omega, r, hr_mem, by omega⟩
        have hr_eq : r = cons0 (Fin.tail r) := by
          ext i
          cases i using Fin.cases with
          | zero => simpa [cons0] using hr0_zero
          | succ j => simp [cons0, Fin.tail]
        have htail_mem : Fin.tail r ∈ K := by
          change cons0 (Fin.tail r) ∈ G
          rwa [← hr_eq]
        have hr_cl : r ∈ AddSubgroup.closure
            ({g | g ∈ g₀ :: BK.map cons0} : Set (Fin (m + 1) → ℤ)) := by
          rw [hr_eq]
          refine AddSubgroup.closure_mono ?_ (hlift_gen (Fin.tail r) htail_mem)
          intro g hg; exact List.mem_cons_of_mem g₀ hg
        have hg₀_cl : g₀ ∈ AddSubgroup.closure
            ({g | g ∈ g₀ :: BK.map cons0} : Set (Fin (m + 1) → ℤ)) :=
          AddSubgroup.subset_closure (List.mem_cons_self ..)
        have hx_eq : x = q • g₀ + r := by simp [r]
        rw [hx_eq]
        exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hg₀_cl q) hr_cl
    · push Not at hnz
      refine ⟨BK.map cons0, ?_, ?_⟩
      · intro g hg
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
        exact hBK_mem y hy
      · intro x hx
        have hx0 : x 0 = 0 := hnz x hx
        have hx_eq : x = cons0 (Fin.tail x) := by
          ext i
          cases i using Fin.cases with
          | zero => simpa [cons0] using hx0
          | succ j => simp [cons0, Fin.tail]
        have htail_mem : Fin.tail x ∈ K := by
          change cons0 (Fin.tail x) ∈ G
          rwa [← hx_eq]
        rw [hx_eq]
        exact hlift_gen (Fin.tail x) htail_mem


end

end Papers.arxiv_2410_13053
