module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andy Wathen, "A note on indefinite matrix
   splitting and preconditioning", arXiv:2412.01554, https://arxiv.org/abs/2412.01554. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01554.SplittingInertia

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Real Eigenvalue Counting via Homotopy Pencils and Counterexamples to Proof Claims

This module formalizes the real eigenvalue counting proposition and corollary from the
"Avoidance of crossing" section of `arXiv:2412.01554`, together with concrete `2 × 2`
counterexamples illustrating the proof gap in the paper's argument.

## Main declarations

* `Papers.«arxiv-2412.01554».negRealEigenvalueCount`,
  `Papers.«arxiv-2412.01554».posRealEigenvalueCount`: counts of strictly negative and strictly
  positive real eigenvalues of a real square matrix, weighted by algebraic multiplicity.
* `Papers.«arxiv-2412.01554».nullity_sub_smul_le_rootMultiplicity_charpoly`: geometric
  multiplicity of an eigenvalue is at most its algebraic multiplicity.
* `Papers.«arxiv-2412.01554».det_sign_of_isHermitian`: sign `(-1) ^ negInertia` of `A.det`.
* `Papers.«arxiv-2412.01554».negRealEigenvalueCount_of_inertia`: unconditional proposition
  giving `negRealEigenvalueCount (M⁻¹ * A) = |r| + 2 * s` (`s ≤ (p + n - |r|) / 2`).
* `Papers.«arxiv-2412.01554».posRealEigenvalueCount_of_inertia`: unconditional corollary
  giving `posRealEigenvalueCount (M⁻¹ * A) = |p + r - n| + 2 * t`.
* `Papers.«arxiv-2412.01554».proposition_proof_avoidance_counterexample`: `2 × 2` witness
  (`A = 1`, `M = -1`) refuting the proof claim of `|r|` distinct singular `θ_j ∈ (0, 1)`.
* `Papers.«arxiv-2412.01554».proposition_proof_tangency_counterexample`: `2 × 2` witness
  (`A = !![0, -1; -1, 1]`, `M = !![0, 1; 1, 0]`) refuting evenness of extra crossings via a
  single tangential intersection at `θ = 1 / 2`.

## Source correspondence

Corresponds to `indefsplit_revised.tex` (`arXiv:2412.01554`):
* Proposition (lines 384–388): `negRealEigenvalueCount_of_inertia`.
* Proof gap (lines 390–399):
  `proposition_proof_avoidance_counterexample`, `proposition_proof_tangency_counterexample`.
* Corollary (lines 449–465): `posRealEigenvalueCount_of_inertia`.

## Formalization Notes

See `README.md#formalization-notes`: counting real eigenvalues with algebraic multiplicity makes
the Proposition and Corollary unconditionally true without relying on eigenvalue avoidance or
evenness of tangential crossings.
-/

public section

namespace Papers.arxiv_2412_01554

open Filter Matrix Polynomial
open scoped BigOperators Finset

/-! ### 1. Eigenvalue Counting Definitions and Algebraic Multiplicity -/

section CountingDefs

/-- The number of strictly negative real eigenvalues of a real square matrix `B`, counted with
algebraic multiplicity as negative roots of `B.charpoly`. -/
noncomputable def negRealEigenvalueCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) : ℕ :=
  (B.charpoly.roots.filter (· < 0)).card

/-- Defining formula for `negRealEigenvalueCount`. -/
theorem negRealEigenvalueCount_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) :
    negRealEigenvalueCount B = (B.charpoly.roots.filter (· < 0)).card := by rfl

/-- The number of strictly positive real eigenvalues of a real square matrix `B`, counted with
algebraic multiplicity as positive roots of `B.charpoly`. -/
noncomputable def posRealEigenvalueCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) : ℕ :=
  (B.charpoly.roots.filter (0 < ·)).card

/-- Defining formula for `posRealEigenvalueCount`. -/
theorem posRealEigenvalueCount_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) :
    posRealEigenvalueCount B = (B.charpoly.roots.filter (0 < ·)).card := by rfl

/-- The geometric multiplicity `(B - μ • 1).nullity` of any scalar `μ` is at most its algebraic
multiplicity `B.charpoly.rootMultiplicity μ`. -/
theorem nullity_sub_smul_le_rootMultiplicity_charpoly {ι K : Type*}
    [Fintype ι] [DecidableEq ι] [Field K] (B : Matrix ι ι K) (μ : K) :
    (B - μ • 1).nullity ≤ B.charpoly.rootMultiplicity μ := by
  rw [Matrix.nullity_def]
  have hlin : (B - μ • (1 : Matrix ι ι K)).mulVecLin =
      B.mulVecLin - μ • (1 : Module.End K (ι → K)) := by ext v i; simp
  rw [hlin, ← Module.End.eigenspace_def, ← B.charpoly_mulVecLin]
  exact LinearMap.finrank_eigenspace_le B.mulVecLin μ

private lemma dvd_comp_neg_X_iff {K : Type*} [Field K] (p : K[X]) (a : K) (m : ℕ) :
    (X - C a) ^ m ∣ p.comp (-X) ↔ (X - C (-a)) ^ m ∣ p := by
  have hsub : ∀ b : K, (X - C b).comp (-X) = -(X - C (-b)) := fun b ↦ by
    simp only [Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp, map_neg]; ring
  constructor <;> rintro ⟨q, hq⟩ <;> have hc := congrArg (fun r : K[X] ↦ r.comp (-X)) hq
  · have hp : (p.comp (-X)).comp (-X) = p := by
      rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]
    rw [hp, Polynomial.mul_comp, Polynomial.pow_comp, hsub a,
      neg_eq_neg_one_mul (X - C (-a)), mul_pow] at hc
    exact ⟨(-1 : K[X]) ^ m * q.comp (-X), by rw [hc]; ring⟩
  · rw [Polynomial.mul_comp, Polynomial.pow_comp, hsub (-a), neg_neg,
      neg_eq_neg_one_mul (X - C a), mul_pow] at hc
    exact ⟨(-1 : K[X]) ^ m * q.comp (-X), by rw [hc]; ring⟩

private lemma rootMultiplicity_comp_neg_X {K : Type*} [Field K] (p : K[X]) (a : K) :
    (p.comp (-X)).rootMultiplicity a = p.rootMultiplicity (-a) := by
  by_cases hp : p = 0
  · subst hp; simp
  have hp' : p.comp (-X) ≠ 0 := fun h0 ↦ hp <| by
    simpa [Polynomial.comp_assoc] using congrArg (fun r : K[X] ↦ r.comp (-X)) h0
  refine le_antisymm ?_ ?_ <;> by_contra hgt <;> rw [not_le] at hgt
  · exact Polynomial.pow_rootMultiplicity_not_dvd hp (-a) ((dvd_comp_neg_X_iff p a _).mp
      ((pow_dvd_pow (X - C a) hgt).trans (Polynomial.pow_rootMultiplicity_dvd _ a)))
  · exact Polynomial.pow_rootMultiplicity_not_dvd hp' a ((dvd_comp_neg_X_iff p a _).mpr
      ((pow_dvd_pow (X - C (-a)) hgt).trans (Polynomial.pow_rootMultiplicity_dvd p (-a))))

/-- The roots of `(-B).charpoly` are the negations of the roots of `B.charpoly`, with
multiplicity. -/
theorem charpoly_neg_roots {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (B : Matrix ι ι K) :
    (-B).charpoly.roots = B.charpoly.roots.map (- ·) := by
  classical
  ext a
  have hc : ((-1 : K) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by simp)
  have hneg : (-B).charpoly = C ((-1 : K) ^ Fintype.card ι) * B.charpoly.comp (-X) := by
    rw [Matrix.charpoly_neg]; simp
  rw [hneg, Polynomial.roots_C_mul _ hc, Polynomial.count_roots, rootMultiplicity_comp_neg_X,
    ← Polynomial.count_roots]
  simpa using (Multiset.count_map_eq_count' (- ·) B.charpoly.roots neg_injective (-a)).symm

/-- The positive real eigenvalue count of `B` equals the negative real eigenvalue count of
`-B`. -/
theorem posRealEigenvalueCount_eq_negRealEigenvalueCount_neg {ι : Type*}
    [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    posRealEigenvalueCount B = negRealEigenvalueCount (-B) := by
  rw [posRealEigenvalueCount_def, negRealEigenvalueCount_def, charpoly_neg_roots,
    Multiset.filter_map, Multiset.card_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun x _ ↦ by simp [Function.comp_apply])

end CountingDefs

/-! ### 2. Determinant Sign, Polynomial Parity, and Homotopy Fiberwise Counting -/

section Helpers

/-- For an invertible real symmetric matrix `A`, `(-1) ^ hA.negInertia * A.det > 0`. -/
theorem det_sign_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hAu : IsUnit A) :
    0 < (-1 : ℝ) ^ hA.negInertia * A.det := by
  classical
  have hdet0 : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hAu).ne_zero
  rw [hA.det_eq_prod_eigenvalues] at hdet0 ⊢
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet0 ⊢
  have hne : ∀ i : ι, hA.eigenvalues i ≠ 0 := fun i hi ↦
    hdet0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  let N : Finset ι := Finset.univ.filter fun i ↦ hA.eigenvalues i < 0
  have hN_eq : Finset.univ.filter (fun i ↦ ¬ (0 < hA.eigenvalues i)) = N :=
    Finset.filter_congr fun i _ ↦
      ⟨fun h ↦ lt_of_le_of_ne (not_lt.mp h) (hne i), fun h ↦ not_lt.mpr h.le⟩
  have hprod := (Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i ↦ 0 < hA.eigenvalues i) hA.eigenvalues).symm
  rw [hN_eq] at hprod
  have hPpos : 0 < ∏ i ∈ Finset.univ.filter (fun i ↦ 0 < hA.eigenvalues i), hA.eigenvalues i :=
    Finset.prod_pos fun i hi ↦ (Finset.mem_filter.mp hi).2
  have hNpos : 0 < (-1 : ℝ) ^ N.card * ∏ i ∈ N, hA.eigenvalues i := by
    have hneg : 0 < ∏ i ∈ N, (-hA.eigenvalues i) :=
      Finset.prod_pos fun i hi ↦ neg_pos.mpr (Finset.mem_filter.mp hi).2
    rwa [Finset.prod_neg] at hneg
  rw [hprod, hA.negInertia_def, ← mul_left_comm]
  exact mul_pos hPpos hNpos

private lemma monic_no_roots_pos_and_even_natDegree {R : ℝ[X]} (hRmon : R.Monic)
    (hRroots : R.roots = 0) :
    0 < R.eval 0 ∧ Even R.natDegree := by
  have hRne : ∀ x : ℝ, R.eval x ≠ 0 := fun x hx ↦ by
    simpa [hRroots] using (Polynomial.mem_roots hRmon.ne_zero).mpr hx
  by_cases hdeg0 : R.natDegree = 0
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hRmon hdeg0]; simp
  have hdeg_pos : 0 < R.natDegree := Nat.pos_of_ne_zero hdeg0
  have hdeg_pos' : 0 < R.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_pos
  have htend_top : Tendsto (fun x : ℝ ↦ R.eval x) atTop atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg_pos'
      (by rw [hRmon.leadingCoeff]; norm_num)
  obtain ⟨b, hb0, hRb⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (htend_top.eventually (eventually_gt_atTop 0))).exists
  have hR0_pos : 0 < R.eval 0 := by
    by_contra hle
    obtain ⟨c, _, hc⟩ := intermediate_value_Ioo hb0.le R.continuous.continuousOn
      ⟨lt_of_le_of_ne (not_lt.mp hle) (hRne 0), hRb⟩
    exact hRne c hc
  refine ⟨hR0_pos, ?_⟩
  by_contra hnot_even
  let Rneg : ℝ[X] := R.comp (-X)
  have hRneg_deg : 0 < Rneg.degree := Polynomial.natDegree_pos_iff_degree_pos.mp
    (by simp [Rneg, Polynomial.natDegree_comp, hdeg_pos])
  have hRneg_lead : Rneg.leadingCoeff ≤ 0 := by
    rw [Polynomial.comp_neg_X_leadingCoeff_eq, hRmon.leadingCoeff, mul_one,
      Odd.neg_one_pow (Nat.not_even_iff_odd.mp hnot_even)]
    norm_num
  have htend_bot : Tendsto (fun x : ℝ ↦ Rneg.eval x) atTop atBot :=
    Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hRneg_deg hRneg_lead
  obtain ⟨a, ha0, hRa⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (tendsto_atBot.mp htend_bot (-1))).exists
  have hR_neg_a : R.eval (-a) < 0 := by
    have hle : Rneg.eval a ≤ -1 := hRa
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] at hle; linarith
  obtain ⟨c, _, hc⟩ := intermediate_value_Ioo (neg_lt_zero.mpr ha0).le
    R.continuous.continuousOn ⟨hR_neg_a, hR0_pos⟩
  exact hRne c hc

private lemma even_add_of_pow_neg_one_mul_pos {k₁ k₂ : ℕ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (heq : (-1 : ℝ) ^ k₁ * c₁ = (-1 : ℝ) ^ k₂ * c₂) :
    Even (k₁ + k₂) := by
  by_contra hnot
  have hsq : (-1 : ℝ) ^ k₂ * (-1 : ℝ) ^ k₂ = 1 := by rw [← mul_pow]; norm_num
  have hmul : (-1 : ℝ) ^ (k₁ + k₂) * c₁ = c₂ := by
    calc (-1 : ℝ) ^ (k₁ + k₂) * c₁ = (-1 : ℝ) ^ k₂ * ((-1 : ℝ) ^ k₁ * c₁) := by rw [pow_add]; ring
      _ = (-1 : ℝ) ^ k₂ * ((-1 : ℝ) ^ k₂ * c₂) := by rw [heq]
      _ = c₂ := by rw [← mul_assoc, hsq, one_mul]
  rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp hnot)] at hmul; linarith

private lemma multiset_prod_neg_pos {m : Multiset ℝ} (hm : ∀ a ∈ m, a < 0) :
    0 < (m.map (fun a ↦ -a)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_pos (neg_pos.mpr (hm a (Multiset.mem_cons_self a m)))
      (ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb))

private lemma multiset_prod_neg_of_pos {m : Multiset ℝ} (hm : ∀ a ∈ m, 0 < a) :
    ∃ c : ℝ, 0 < c ∧ (m.map (fun a ↦ -a)).prod = (-1 : ℝ) ^ m.card * c := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @cons a m ih =>
    obtain ⟨c, hc0, hcm⟩ := ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb)
    refine ⟨a * c, mul_pos (hm a (Multiset.mem_cons_self a m)) hc0, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, hcm, Multiset.card_cons, pow_succ']; ring

private lemma card_pos_eigenvalues₀_eq_posInertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    #{i : Fin (Fintype.card ι) | 0 < hA.eigenvalues₀ i} = hA.posInertia := by
  rw [hA.posInertia_def, hA.card_eigenvalues_eq_card_eigenvalues₀ (fun x ↦ 0 < x)]

private lemma eigenvalues₀_pos_of_lt_posInertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {i : Fin (Fintype.card ι)}
    (hi : (i : ℕ) < hA.posInertia) :
    0 < hA.eigenvalues₀ i := by
  by_contra hle; rw [not_lt] at hle
  have hsub : (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ 0 < hA.eigenvalues₀ j) ⊆
      Finset.Iio i := fun j hj ↦ by
    rw [Finset.mem_filter] at hj; rw [Finset.mem_Iio]
    by_contra hge; linarith [hj.2, hA.eigenvalues₀_antitone (not_lt.mp hge)]
  have hcard := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio i)
  rw [card_pos_eigenvalues₀_eq_posInertia] at hcard; omega

private lemma eigenvalues₀_neg_of_posInertia_le_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (hAu : IsUnit A) {i : Fin (Fintype.card ι)}
    (hi : hA.posInertia ≤ (i : ℕ)) :
    hA.eigenvalues₀ i < 0 := by
  have hdet0 : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hAu).ne_zero
  have hne0 : ∀ j : Fin (Fintype.card ι), hA.eigenvalues₀ j ≠ 0 := fun j hj ↦ by
    have heigj : hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) j) = 0 := by
      rw [hA.eigenvalues_apply_equivOfCardEq, hj]
    rw [hA.det_eq_prod_eigenvalues] at hdet0
    exact hdet0 (Finset.prod_eq_zero (Finset.mem_univ _) (by rw [heigj, RCLike.ofReal_zero]))
  by_contra hge
  have hpos_i : 0 < hA.eigenvalues₀ i := lt_of_le_of_ne (not_lt.mp hge) (hne0 i).symm
  have hsub : Finset.Iic i ⊆
      Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ 0 < hA.eigenvalues₀ j := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hpos_i.trans_le (hA.eigenvalues₀_antitone (Finset.mem_Iic.mp hj))⟩
  have hcard := (Fin.card_Iic i).symm.trans_le (Finset.card_le_card hsub)
  rw [card_pos_eigenvalues₀_eq_posInertia] at hcard; omega

private lemma exists_pencil_eigenvalues₀_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} (hA : A.IsHermitian) (hM : M.IsHermitian)
    {k : Fin (Fintype.card ι)}
    (hsign : (hA.eigenvalues₀ k < 0 ∧ 0 < hM.eigenvalues₀ k) ∨
      (0 < hA.eigenvalues₀ k ∧ hM.eigenvalues₀ k < 0)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, (hA.add_real_smul (hM.sub hA) θ).eigenvalues₀ k = 0 := by
  let hF : (M - A).IsHermitian := hM.sub hA
  have h0 : (hA.add_real_smul hF 0).eigenvalues₀ k = hA.eigenvalues₀ k :=
    hA.add_real_smul_zero_eigenvalues₀ hF k
  have h1 : (hA.add_real_smul hF 1).eigenvalues₀ k = hM.eigenvalues₀ k := by
    rw [hA.add_real_smul_one_eigenvalues₀ hF k]
    exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr (by simp [add_sub_cancel])
      (isSymmetric_toEuclideanLin_iff.mpr (hA.add hF))
      (isSymmetric_toEuclideanLin_iff.mpr hM) finrank_euclideanSpace) k
  have hcont : ContinuousOn (fun θ : ℝ ↦ (hA.add_real_smul hF θ).eigenvalues₀ k)
      (Set.Icc 0 1) := (hA.continuous_pencil_eigenvalues₀ hF k).continuousOn
  rcases hsign with ⟨hkA, hkM⟩ | ⟨hkA, hkM⟩
  · exact intermediate_value_Ioo zero_le_one hcont ⟨h0.symm ▸ hkA, h1.symm ▸ hkM⟩
  · exact intermediate_value_Ioo' zero_le_one hcont ⟨h1.symm ▸ hkM, h0.symm ▸ hkA⟩

private lemma card_le_negRealEigenvalueCount_of_eigenvalues₀_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A M : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hM : M.IsHermitian) (hMu : IsUnit M)
    (Sidx : Finset (Fin (Fintype.card ι))) (θf : Fin (Fintype.card ι) → ℝ)
    (hθf : ∀ k ∈ Sidx, θf k ∈ Set.Ioo (0 : ℝ) 1 ∧
      (hA.add_real_smul (hM.sub hA) (θf k)).eigenvalues₀ k = 0) :
    Sidx.card ≤ negRealEigenvalueCount (M⁻¹ * A) := by
  classical
  let hF : (M - A).IsHermitian := hM.sub hA
  let Sθ : Finset ℝ := Sidx.image θf
  have hcard_sum : Sidx.card = ∑ θ ∈ Sθ, #{k ∈ Sidx | θf k = θ} :=
    Finset.card_eq_sum_card_fiberwise fun k hk ↦ Finset.mem_image_of_mem θf hk
  let B : Matrix ι ι ℝ := M⁻¹ * A
  let f : ℝ → ℝ := fun θ ↦ θ / (θ - 1)
  have hθ_props : ∀ θ ∈ Sθ, θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 ≤ #{k ∈ Sidx | θf k = θ} ∧ #{k ∈ Sidx | θf k = θ} ≤ B.charpoly.roots.count (f θ) := by
    intro θ hθ
    obtain ⟨k0, hk0_mem, hk0_eq⟩ := Finset.mem_image.mp hθ
    have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := hk0_eq ▸ (hθf k0 hk0_mem).1
    have h1_le : 1 ≤ #{k ∈ Sidx | θf k = θ} :=
      Finset.card_pos.mpr ⟨k0, Finset.mem_filter.mpr ⟨hk0_mem, hk0_eq⟩⟩
    let hTθ : (A + θ • (M - A)).IsHermitian := hA.add_real_smul hF θ
    have hsub : (Sidx.filter fun k ↦ θf k = θ) ⊆
        Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ hTθ.eigenvalues₀ k = 0 := fun k hk ↦ by
      rw [Finset.mem_filter] at hk ⊢; exact ⟨Finset.mem_univ k, hk.2 ▸ (hθf k hk.1).2⟩
    have hpencil_eq : homotopyPencil A M θ = A + θ • (M - A) := by
      simpa [RCLike.ofReal_real_eq_id, id_eq] using homotopyPencil_eq_add_smul A M θ
    have hcard_le : #{k ∈ Sidx | θf k = θ} ≤ (homotopyPencil A M θ).nullity := by
      calc #{k ∈ Sidx | θf k = θ}
          ≤ #{k : Fin (Fintype.card ι) | hTθ.eigenvalues₀ k = 0} := Finset.card_le_card hsub
        _ = (A + θ • (M - A)).nullity := by
            rw [← hTθ.card_eigenvalues_eq_card_eigenvalues₀ (fun x ↦ x = 0),
              hTθ.card_eigenvalues_eq_zero]
        _ = (homotopyPencil A M θ).nullity := by rw [hpencil_eq]
    have hθ_ne : θ ≠ 1 := hθ_mem.2.ne
    have hfac : homotopyPencil A M θ = ((1 - θ) • M) * (B - f θ • 1) := by
      simpa [B, f, Matrix.smul_mul] using homotopyPencil_eq_smul_mul_sub_one hMu hθ_ne
    have hdetP : IsUnit ((1 - θ) • M).det := by
      rw [Matrix.det_smul]
      exact (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hθ_ne.symm))
        ((Matrix.isUnit_iff_isUnit_det M).mp hMu).ne_zero).isUnit
    have hnull_eq : (homotopyPencil A M θ).nullity = (B - f θ • 1).nullity := by
      rw [hfac]; exact Matrix.nullity_mul_of_isUnit_det_left hdetP (B - f θ • 1)
    have hle_root : (B - f θ • 1).nullity ≤ B.charpoly.roots.count (f θ) := by
      rw [Polynomial.count_roots]; exact nullity_sub_smul_le_rootMultiplicity_charpoly B (f θ)
    exact ⟨hθ_mem, h1_le, hcard_le.trans (hnull_eq ▸ hle_root)⟩
  have hinj : Set.InjOn f Sθ := fun a ha b hb hab ↦ by
    have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr (hθ_props a ha).1.2.ne
    have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr (hθ_props b hb).1.2.ne
    have h0 : a / (a - 1) = b / (b - 1) := hab
    field_simp [ha1, hb1] at h0; linarith
  have hsum_le := Finset.sum_le_sum fun θ hθ ↦ (hθ_props θ hθ).2.2
  have hsum_img : (∑ θ ∈ Sθ, B.charpoly.roots.count (f θ)) =
      ∑ μ ∈ Sθ.image f, B.charpoly.roots.count μ :=
    (Finset.sum_image (f := fun μ ↦ B.charpoly.roots.count μ)
      (fun a ha b hb ↦ hinj ha hb)).symm
  have hcount_eq : (∑ μ ∈ Sθ.image f, B.charpoly.roots.count μ) =
      ∑ μ ∈ Sθ.image f, (B.charpoly.roots.filter (· < 0)).count μ :=
    Finset.sum_congr rfl fun μ hμ ↦ by
      obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hμ
      have hmem := (hθ_props θ hθ).1
      rw [Multiset.count_filter]
      exact (ite_eq_left_iff.mpr fun h ↦
        absurd (div_neg_of_pos_of_neg hmem.1 (sub_neg.mpr hmem.2)) h).symm
  have hsub_roots : Sθ.image f ⊆ (B.charpoly.roots.filter (· < 0)).toFinset := fun μ hμ ↦ by
    obtain ⟨θ, hθ, rfl⟩ := Finset.mem_image.mp hμ
    have hp := hθ_props θ hθ
    have hpos : 0 < B.charpoly.roots.count (f θ) :=
      lt_of_lt_of_le Nat.zero_lt_one (hp.2.1.trans hp.2.2)
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨Multiset.count_pos.mp hpos,
      div_neg_of_pos_of_neg hp.1.1 (sub_neg.mpr hp.1.2)⟩)
  rw [negRealEigenvalueCount_def, hcard_sum]
  calc (∑ θ ∈ Sθ, #{k ∈ Sidx | θf k = θ})
      ≤ ∑ μ ∈ Sθ.image f, (B.charpoly.roots.filter (· < 0)).count μ :=
        hsum_le.trans (hsum_img.trans hcount_eq).le
    _ ≤ ∑ μ ∈ (B.charpoly.roots.filter (· < 0)).toFinset,
          (B.charpoly.roots.filter (· < 0)).count μ := Finset.sum_le_sum_of_subset hsub_roots
    _ = (B.charpoly.roots.filter (· < 0)).card := Multiset.toFinset_sum_count_eq _

end Helpers

/-! ### 3. Unconditional Eigenvalue Counting Proposition and Corollary -/

section MainCounting

/-- **Unconditional Eigenvalue Counting Proposition** (`indefsplit_revised.tex`, lines 384–388):
if invertible real symmetric matrices `A` and `M` have inertias `(p, 0, n)` and
`(p + r, 0, n - r)`, then `M⁻¹ * A` has `|r| + 2 * s` strictly negative real eigenvalues counted
with algebraic multiplicity, for some `s ≤ (p + n - |r|) / 2 ≤ (p + n - r) / 2`. -/
theorem negRealEigenvalueCount_of_inertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} (hA : A.IsHermitian) (hM : M.IsHermitian)
    (hAu : IsUnit A) (hMu : IsUnit M) :
    let p : ℕ := hA.posInertia
    let n : ℕ := hA.negInertia
    let r : ℤ := (hM.posInertia : ℤ) - p
    ∃ s : ℕ,
      s ≤ (p + n - r.natAbs) / 2 ∧
      (s : ℤ) ≤ ((p : ℤ) + n - r) / 2 ∧
      negRealEigenvalueCount (M⁻¹ * A) = r.natAbs + 2 * s := by
  classical
  intro p n r
  have hsumA : p + n = Fintype.card ι := posInertia_add_negInertia_eq_card_of_isUnit hA hAu
  have hsumM : hM.posInertia + hM.negInertia = Fintype.card ι :=
    posInertia_add_negInertia_eq_card_of_isUnit hM hMu
  let B : Matrix ι ι ℝ := M⁻¹ * A
  let P : ℝ[X] := B.charpoly
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMu
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAu
  have hdetB0 : B.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]
    exact mul_ne_zero hdetM.ringInverse.ne_zero hdetA.ne_zero
  have hPmon : P.Monic := Matrix.charpoly_monic B
  have hPdeg : P.natDegree = Fintype.card ι := Matrix.charpoly_natDegree_eq_dim B
  have hPeval0_eq : P.eval 0 = (-1 : ℝ) ^ Fintype.card ι * B.det := by
    rw [Matrix.eval_charpoly B 0, map_zero, zero_sub, Matrix.det_neg]
  have hzero_not_mem : (0 : ℝ) ∉ P.roots := fun hmem ↦ by
    have hroot : P.eval 0 = 0 := (Polynomial.mem_roots hPmon.ne_zero).mp hmem
    rw [hPeval0_eq] at hroot
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdetB0 hroot
  obtain ⟨R, hPR, hdeg_sum, hRroots⟩ := Polynomial.exists_prod_multiset_X_sub_C_mul P
  have hRmon : R.Monic := by
    have hlead := congrArg Polynomial.leadingCoeff hPR
    rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_multisetProd_X_sub_C P.roots).leadingCoeff,
      hPmon.leadingCoeff, one_mul] at hlead
    exact hlead
  obtain ⟨hR0_pos, hReven⟩ := monic_no_roots_pos_and_even_natDegree hRmon hRroots
  let mNeg : Multiset ℝ := P.roots.filter (· < 0)
  let mPos : Multiset ℝ := P.roots.filter (0 < ·)
  have hmPart : mPos + mNeg = P.roots := by
    have hpart := Multiset.filter_add_not (0 < ·) P.roots
    have hcongr : P.roots.filter (fun a : ℝ ↦ ¬ (0 < a)) = mNeg :=
      Multiset.filter_congr fun a ha ↦
        ⟨fun hle ↦ lt_of_le_of_ne (not_lt.mp hle) (fun h0 ↦ hzero_not_mem (h0 ▸ ha)),
          fun hlt ↦ not_lt.mpr hlt.le⟩
    rwa [hcongr] at hpart
  have hroots_card : P.roots.card = mPos.card + mNeg.card := by rw [← hmPart, Multiset.card_add]
  obtain ⟨cPos, hcPos, hpos_prod⟩ :=
    multiset_prod_neg_of_pos (fun a ha ↦ (Multiset.mem_filter.mp ha).2)
  have heval_pos_eq : (mPos.map fun a : ℝ ↦ X - C a).prod.eval 0 = (-1 : ℝ) ^ mPos.card * cPos := by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simpa [Function.comp_apply] using hpos_prod
  have heval_neg_roots : 0 < (mNeg.map fun a : ℝ ↦ X - C a).prod.eval 0 := by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simpa [Function.comp_apply] using
      multiset_prod_neg_pos (fun a ha ↦ (Multiset.mem_filter.mp ha).2)
  obtain ⟨c1, hc1, hc1_eq⟩ : ∃ c1 : ℝ, 0 < c1 ∧ P.eval 0 = (-1 : ℝ) ^ mPos.card * c1 := by
    have hP_eval := congrArg (Polynomial.eval (0 : ℝ)) hPR
    rw [← hmPart, Multiset.map_add, Multiset.prod_add, Polynomial.eval_mul, Polynomial.eval_mul,
      heval_pos_eq] at hP_eval
    exact ⟨cPos * (mNeg.map fun a : ℝ ↦ X - C a).prod.eval 0 * R.eval 0,
      mul_pos (mul_pos hcPos heval_neg_roots) hR0_pos, by rw [← hP_eval]; ring⟩
  have hdetB_sign : 0 < (-1 : ℝ) ^ (hM.negInertia + hA.negInertia) * B.det := by
    have hBdet : B.det = M.det⁻¹ * A.det := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    have hinv := inv_pos.mpr (det_sign_of_isHermitian hM hMu)
    have hsq : ((-1 : ℝ) ^ hM.negInertia)⁻¹ = (-1 : ℝ) ^ hM.negInertia :=
      inv_eq_of_mul_eq_one_left (by rw [← mul_pow]; norm_num)
    rw [mul_inv, hsq] at hinv
    calc (-1 : ℝ) ^ (hM.negInertia + hA.negInertia) * B.det
        = ((-1 : ℝ) ^ hM.negInertia * M.det⁻¹) * ((-1 : ℝ) ^ hA.negInertia * A.det) := by
          rw [hBdet, pow_add]; ring
      _ > 0 := mul_pos hinv (det_sign_of_isHermitian hA hAu)
  have hparity_pos : Even (mPos.card + (Fintype.card ι + hM.negInertia + hA.negInertia)) := by
    let c2 : ℝ := (-1 : ℝ) ^ (hM.negInertia + hA.negInertia) * B.det
    have hsq : (-1 : ℝ) ^ (hM.negInertia + hA.negInertia) *
        (-1 : ℝ) ^ (hM.negInertia + hA.negInertia) = 1 := by rw [← mul_pow]; norm_num
    have hc2_eq : P.eval 0 = (-1 : ℝ) ^ (Fintype.card ι + hM.negInertia + hA.negInertia) * c2 := by
      rw [hPeval0_eq]
      calc (-1 : ℝ) ^ Fintype.card ι * B.det
          = (-1 : ℝ) ^ Fintype.card ι *
              (((-1 : ℝ) ^ (hM.negInertia + hA.negInertia) *
                (-1 : ℝ) ^ (hM.negInertia + hA.negInertia)) * B.det) := by rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ (Fintype.card ι + hM.negInertia + hA.negInertia) * c2 := by
              rw [pow_add, pow_add]; ring
    exact even_add_of_pow_neg_one_mul_pos hc1 hdetB_sign (hc1_eq.symm.trans hc2_eq)
  have hlower : r.natAbs ≤ mNeg.card := by
    let Sidx : Finset (Fin (Fintype.card ι)) := Finset.univ.filter fun k : Fin (Fintype.card ι) ↦
      min p hM.posInertia ≤ (k : ℕ) ∧ (k : ℕ) < max p hM.posInertia
    have hSidx_card : Sidx.card = r.natAbs := by
      have hmap : Sidx.image Fin.val = Finset.Ico (min p hM.posInertia) (max p hM.posInertia) := by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico, Sidx]
        exact ⟨fun ⟨_, hk, he⟩ ↦ he ▸ hk, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hmap, Nat.card_Ico]; omega
    have hex : ∀ k : Fin (Fintype.card ι), k ∈ Sidx → ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        (hA.add_real_smul (hM.sub hA) θ).eigenvalues₀ k = 0 := fun k hk ↦ by
      rw [Finset.mem_filter] at hk
      refine exists_pencil_eigenvalues₀_zero hA hM ?_
      rcases le_or_gt p hM.posInertia with _ | _
      · left; exact ⟨eigenvalues₀_neg_of_posInertia_le_of_isUnit hA hAu (by omega),
          eigenvalues₀_pos_of_lt_posInertia hM (by omega)⟩
      · right; exact ⟨eigenvalues₀_pos_of_lt_posInertia hA (by omega),
          eigenvalues₀_neg_of_posInertia_le_of_isUnit hM hMu (by omega)⟩
    let θf : Fin (Fintype.card ι) → ℝ := fun k ↦
      if hk : k ∈ Sidx then Classical.choose (hex k hk) else 0
    have hθf : ∀ k ∈ Sidx, θf k ∈ Set.Ioo (0 : ℝ) 1 ∧
        (hA.add_real_smul (hM.sub hA) (θf k)).eigenvalues₀ k = 0 := fun k hk ↦ by
      dsimp [θf]; split_ifs; exact Classical.choose_spec (hex k hk)
    have hle := card_le_negRealEigenvalueCount_of_eigenvalues₀_zero hA hM hMu Sidx θf hθf
    rwa [hSidx_card, negRealEigenvalueCount_def] at hle
  obtain ⟨kR, hkR⟩ := hReven
  obtain ⟨kP, hkP⟩ := hparity_pos
  obtain ⟨s, hs_eq⟩ : Even (mNeg.card - r.natAbs) := ⟨(mNeg.card - r.natAbs) / 2, by omega⟩
  refine ⟨s, by omega, by omega, ?_⟩
  rw [negRealEigenvalueCount_def]; change mNeg.card = r.natAbs + 2 * s; omega

/-- **Unconditional Eigenvalue Counting Corollary** (`indefsplit_revised.tex`, lines 449–465):
applying the Proposition to `S(θ) = (1 - θ) A + θ (-M)` yields
`posRealEigenvalueCount (M⁻¹ * A) = |p + r - n| + 2 * t` for some
`t ≤ (p + n - |p + r - n|) / 2 = min ((2 * p + r) / 2) ((2 * n - r) / 2)`. -/
theorem posRealEigenvalueCount_of_inertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M : Matrix ι ι ℝ} (hA : A.IsHermitian) (hM : M.IsHermitian)
    (hAu : IsUnit A) (hMu : IsUnit M) :
    let p : ℕ := hA.posInertia
    let n : ℕ := hA.negInertia
    let r : ℤ := (hM.posInertia : ℤ) - p
    ∃ t : ℕ,
      t ≤ (p + n - (p + r - n).natAbs) / 2 ∧
      (t : ℤ) ≤ min ((2 * (p : ℤ) + r) / 2) ((2 * (n : ℤ) - r) / 2) ∧
      posRealEigenvalueCount (M⁻¹ * A) = (p + r - n).natAbs + 2 * t := by
  intro p n r
  obtain ⟨t, ht1, _, hcnt⟩ := negRealEigenvalueCount_of_inertia hA hM.neg hAu hMu.neg
  have hsumA := posInertia_add_negInertia_eq_card_of_isUnit hA hAu
  have hsumM := posInertia_add_negInertia_eq_card_of_isUnit hM hMu
  have hr' : ((hM.neg.posInertia : ℤ) - p).natAbs = (p + r - n).natAbs := by
    rw [hM.posInertia_neg, show (hM.negInertia : ℤ) - p = -(p + r - n) by omega, Int.natAbs_neg]
  have hinv_neg : (-M)⁻¹ * A = -(M⁻¹ * A) := by
    have hMinv : (-M)⁻¹ = -(M⁻¹) :=
      Matrix.inv_eq_right_inv (by rw [neg_mul_neg, Matrix.mul_nonsing_inv M
        ((Matrix.isUnit_iff_isUnit_det M).mp hMu)])
    rw [hMinv, neg_mul]
  rw [hr'] at ht1 hcnt
  rw [hinv_neg, ← posRealEigenvalueCount_eq_negRealEigenvalueCount_neg] at hcnt
  exact ⟨t, ht1, by omega, hcnt⟩

end MainCounting

/-! ### 4. Counterexamples to Proof Claims in "Avoidance of crossing" -/

section ProofGapCounterexamples

private lemma inertia_fin_two_of_det_eq_neg_one {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : H.IsHermitian) (hdet : H.det = -1) :
    IsUnit H ∧ (hH.posInertia, H.nullity, hH.negInertia) = (1, 0, 1) := by
  have hHu : IsUnit H := (Matrix.isUnit_iff_isUnit_det H).mpr (by simp [hdet])
  have hnull : H.nullity = 0 := (Matrix.nullity_eq_zero_iff_det_ne_zero H).mpr (by simp [hdet])
  have hsum := posInertia_add_negInertia_eq_card_of_isUnit hH hHu
  simp only [Fintype.card_fin] at hsum
  have hsign := det_sign_of_isHermitian hH hHu
  rw [hdet] at hsign
  have hodd : Odd hH.negInertia := by
    by_contra hnot
    rw [Even.neg_one_pow (Nat.not_odd_iff_even.mp hnot)] at hsign; linarith
  have hneg1 : hH.negInertia = 1 := by obtain ⟨k, hk⟩ := hodd; omega
  have hpos1 : hH.posInertia = 1 := by omega
  exact ⟨hHu, by rw [hpos1, hnull, hneg1]⟩

private lemma spectral_data_of_charpoly_eq_X_add_one_sq {B : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : B.trace = -2) (hdet : B.det = 1) :
    B.charpoly.rootMultiplicity (-1) = 2 ∧
      (∀ μ : ℝ, B.charpoly.IsRoot μ ↔ μ = -1) ∧
      negRealEigenvalueCount B = 2 ∧
      posRealEigenvalueCount B = 0 := by
  have hchar : B.charpoly = (X - C (-1 : ℝ)) ^ 2 := by
    rw [Matrix.charpoly_fin_two, htr, hdet]; simp only [C_1, map_neg, map_ofNat]; ring
  have hroots : B.charpoly.roots = 2 • {(-1 : ℝ)} := by
    rw [hchar, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  have hmult : B.charpoly.rootMultiplicity (-1) = 2 := by
    rw [← Polynomial.count_roots, hroots]; simp
  have hroot_iff : ∀ μ : ℝ, B.charpoly.IsRoot μ ↔ μ = -1 := fun μ ↦ by
    rw [hchar, Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sq_eq_zero_iff, sub_eq_zero]
  have hneg_cnt : negRealEigenvalueCount B = 2 := by
    rw [negRealEigenvalueCount_def, hroots]
    have hflt : Multiset.filter (· < 0) (2 • {(-1 : ℝ)}) = 2 • {(-1 : ℝ)} :=
      Multiset.filter_eq_self.mpr fun x hx ↦ by
        simp only [Multiset.mem_nsmul, Multiset.mem_singleton] at hx; rw [hx.2]; norm_num
    rw [hflt]; simp
  have hpos_cnt : posRealEigenvalueCount B = 0 := by
    rw [posRealEigenvalueCount_def, hroots]
    have hflt : Multiset.filter (0 < ·) (2 • {(-1 : ℝ)}) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx ↦ by
        simp only [Multiset.mem_nsmul, Multiset.mem_singleton] at hx; rw [hx.2]; norm_num
    rw [hflt, Multiset.card_zero]
  exact ⟨hmult, hroot_iff, hneg_cnt, hpos_cnt⟩

/-- **Counterexample to proof claim (a) (eigenvalue avoidance / `|r|` distinct `θ_j`)**:
for `A = 1` and `M = -1` on `Fin 2`, we have inertia `(2, 0, 0)` for `A`, `(0, 0, 2)` for `M`,
and `r = -2` (`|r| = 2`), yet `homotopyPencil A M θ = (1 - 2 θ) • 1` has coinciding eigenvalues at
`θ = 1 / 2`, only **one** singular value `θ ∈ (0, 1)` (not `|r| = 2` distinct values), and
`M⁻¹ * A = -1` has only **one** distinct negative eigenvalue `-1` (with algebraic multiplicity
`2`). -/
theorem proposition_proof_avoidance_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := -1
    ∃ (hA : A.IsHermitian) (hM : M.IsHermitian),
      IsUnit A ∧ IsUnit M ∧
      (hA.posInertia, A.nullity, hA.negInertia) = (2, 0, 0) ∧
      (hM.posInertia, M.nullity, hM.negInertia) = (0, 0, 2) ∧
      homotopyPencil A M (1 / 2) = 0 ∧
      (∀ θ : ℝ, (homotopyPencil A M θ).det = 0 ↔ θ = 1 / 2) ∧
      (¬ ∃ θ₁ θ₂ : ℝ, θ₁ ≠ θ₂ ∧
        (homotopyPencil A M θ₁).det = 0 ∧ (homotopyPencil A M θ₂).det = 0) ∧
      M⁻¹ * A = -1 ∧
      (∀ μ : ℝ, (M⁻¹ * A).charpoly.IsRoot μ ↔ μ = -1) ∧
      negRealEigenvalueCount (M⁻¹ * A) = 2 ∧
      posRealEigenvalueCount (M⁻¹ * A) = 0 := by
  intro A M
  have hA : A.IsHermitian := Matrix.isHermitian_one
  have hM : M.IsHermitian := hA.neg
  have hAu : IsUnit A := isUnit_one
  have hMu : IsUnit M := hAu.neg
  have hpd := (posDef_iff_inertia_eq hA).mp Matrix.PosDef.one
  simp only [Fintype.card_fin] at hpd
  have hinerA : (hA.posInertia, A.nullity, hA.negInertia) = (2, 0, 0) :=
    Prod.ext hpd.1 (Prod.ext hpd.2.1 hpd.2.2)
  have hinerM : (hM.posInertia, M.nullity, hM.negInertia) = (0, 0, 2) := by
    rw [hA.posInertia_neg, Matrix.nullity_neg, hA.negInertia_neg, hpd.1, hpd.2.1, hpd.2.2]
  have hpencil : ∀ θ : ℝ,
      homotopyPencil A M θ = (1 - 2 * θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun θ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [homotopyPencil_def, A, M] <;> ring
  have hpencil_half : homotopyPencil A M (1 / 2) = 0 := by rw [hpencil]; norm_num
  have hdet_iff : ∀ θ : ℝ, (homotopyPencil A M θ).det = 0 ↔ θ = 1 / 2 := fun θ ↦ by
    rw [hpencil, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, sq_eq_zero_iff]
    constructor <;> intro h <;> linarith
  have hno_two : ¬ ∃ θ₁ θ₂ : ℝ, θ₁ ≠ θ₂ ∧
      (homotopyPencil A M θ₁).det = 0 ∧ (homotopyPencil A M θ₂).det = 0 := by
    rintro ⟨θ₁, θ₂, hne, h1, h2⟩; rw [hdet_iff] at h1 h2; exact hne (h1.trans h2.symm)
  have hMA : M⁻¹ * A = -1 := by
    rw [Matrix.inv_eq_right_inv (by simp [M] : M * M = 1)]; simp [M, A]
  have hspec := spectral_data_of_charpoly_eq_X_add_one_sq (B := M⁻¹ * A)
    (by rw [hMA]; norm_num [Matrix.trace]) (by rw [hMA, Matrix.det_neg, Matrix.det_one]; norm_num)
  exact ⟨hA, hM, hAu, hMu, hinerA, hinerM, hpencil_half, hdet_iff, hno_two,
    hMA, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩

/-- **Counterexample to proof claim (b) (even number of extra `λ = 0` intersections)**:
for `A = !![0, -1; -1, 1]` and `M = !![0, 1; 1, 0]` on `Fin 2`, both `A` and `M` have inertia
`(1, 0, 1)` (`r = 0`), yet `det (homotopyPencil A M θ) = -(2 * θ - 1) ^ 2`, which vanishes at a
**single** (odd!) parameter `θ = 1 / 2 ∈ (0, 1)` (`nullity = 1`) where the lower eigenvalue curve
touches `λ = 0` tangentially from below without crossing (`(hT θ).eigenvalues₀ 1 ≤ 0` for all `θ`),
and `M⁻¹ * A = !![-1, 1; 0, -1]` has only one distinct eigenvalue `-1` (geometric multiplicity `1`,
algebraic multiplicity `2`, `negRealEigenvalueCount = 2`, `posRealEigenvalueCount = 0`). -/
theorem proposition_proof_tangency_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; -1, 1]
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    ∃ (hA : A.IsHermitian) (hM : M.IsHermitian),
      IsUnit A ∧ IsUnit M ∧
      (hA.posInertia, A.nullity, hA.negInertia) = (1, 0, 1) ∧
      (hM.posInertia, M.nullity, hM.negInertia) = (1, 0, 1) ∧
      (∀ θ : ℝ, (homotopyPencil A M θ).det = -(2 * θ - 1) ^ 2) ∧
      (∀ θ : ℝ, (homotopyPencil A M θ).det = 0 ↔ θ = 1 / 2) ∧
      (homotopyPencil A M (1 / 2)).nullity = 1 ∧
      (∀ θ : ℝ, let hT := isHermitian_homotopyPencil hA hM θ
        0 < hT.eigenvalues₀ 0 ∧ hT.eigenvalues₀ 1 ≤ 0 ∧ (hT.eigenvalues₀ 1 = 0 ↔ θ = 1 / 2)) ∧
      M⁻¹ * A = !![-1, 1; 0, -1] ∧
      (M⁻¹ * A - (-1 : ℝ) • 1).nullity = 1 ∧
      (M⁻¹ * A).charpoly.rootMultiplicity (-1) = 2 ∧
      (∀ μ : ℝ, (M⁻¹ * A).charpoly.IsRoot μ ↔ μ = -1) ∧
      negRealEigenvalueCount (M⁻¹ * A) = 2 ∧
      posRealEigenvalueCount (M⁻¹ * A) = 0 := by
  intro A M
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hM : M.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  obtain ⟨hAu, hinerA⟩ := inertia_fin_two_of_det_eq_neg_one hA
    (by rw [Matrix.det_fin_two]; norm_num [A])
  obtain ⟨hMu, hinerM⟩ := inertia_fin_two_of_det_eq_neg_one hM
    (by rw [Matrix.det_fin_two]; norm_num [M])
  have hpencil_det : ∀ θ : ℝ, (homotopyPencil A M θ).det = -(2 * θ - 1) ^ 2 := fun θ ↦ by
    rw [Matrix.det_fin_two]
    simp only [homotopyPencil_def, A, M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      RCLike.ofReal_real_eq_id, id_eq, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hpencil_det_iff : ∀ θ : ℝ, (homotopyPencil A M θ).det = 0 ↔ θ = 1 / 2 := fun θ ↦ by
    rw [hpencil_det θ, neg_eq_zero, sq_eq_zero_iff]; constructor <;> intro h <;> linarith
  have hpencil_half_eq : homotopyPencil A M (1 / 2) = Matrix.diagonal ![0, (1 / 2 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [homotopyPencil_def, A, M] <;> norm_num
  have hpencil_half_null : (homotopyPencil A M (1 / 2)).nullity = 1 := by
    rw [hpencil_half_eq, Matrix.nullity_diagonal]
    exact Finset.card_eq_one.mpr ⟨0, by ext i; fin_cases i <;> simp⟩
  have hcurve : ∀ θ : ℝ, let hT := isHermitian_homotopyPencil hA hM θ
      0 < hT.eigenvalues₀ 0 ∧ hT.eigenvalues₀ 1 ≤ 0 ∧ (hT.eigenvalues₀ 1 = 0 ↔ θ = 1 / 2) := by
    intro θ hT
    have hdet_eig : (homotopyPencil A M θ).det = hT.eigenvalues₀ 0 * hT.eigenvalues₀ 1 := by
      rw [hT.det_eq_prod_eigenvalues]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      have hprod := Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _))
        (fun j ↦ hT.eigenvalues₀ j) (fun i ↦ hT.eigenvalues i)
        (fun j ↦ (hT.eigenvalues_apply_equivOfCardEq j).symm)
      have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = {0, 1} := by decide
      rw [← hprod, huniv, Finset.prod_pair (by decide)]
    have hanti : hT.eigenvalues₀ 1 ≤ hT.eigenvalues₀ 0 := hT.eigenvalues₀_antitone (by decide)
    by_cases hhalf : θ = 1 / 2
    · subst hhalf
      let d : Fin 2 → ℝ := ![0, (1 / 2 : ℝ)]
      let hdiag := Matrix.isHermitian_diagonal_of_self_adjoint d (by ext i; simp)
      have heig_0 : hT.eigenvalues₀ 0 = hdiag.eigenvalues₀ 0 := congrFun
        (LinearMap.IsSymmetric.eigenvalues_congr (congrArg Matrix.toEuclideanLin hpencil_half_eq)
          (isSymmetric_toEuclideanLin_iff.mpr hT)
          (isSymmetric_toEuclideanLin_iff.mpr hdiag) finrank_euclideanSpace) 0
      have hpos_diag : hdiag.posInertia = 1 := by
        rw [Matrix.IsHermitian.posInertia_diagonal]
        exact Finset.card_eq_one.mpr ⟨1, by ext i; fin_cases i <;> simp⟩
      have h0_pos : 0 < hT.eigenvalues₀ 0 := by
        rw [heig_0]; exact eigenvalues₀_pos_of_lt_posInertia hdiag (by rw [hpos_diag]; decide)
      rw [(hpencil_det_iff (1 / 2)).mpr rfl] at hdet_eig
      have h1_zero : hT.eigenvalues₀ 1 = 0 :=
        (mul_eq_zero.mp hdet_eig.symm).resolve_left h0_pos.ne'
      exact ⟨h0_pos, h1_zero.le, ⟨fun _ ↦ rfl, fun _ ↦ h1_zero⟩⟩
    · have hdet_neg : hT.eigenvalues₀ 0 * hT.eigenvalues₀ 1 < 0 := by
        rw [← hdet_eig, hpencil_det θ]
        exact neg_lt_zero.mpr (sq_pos_of_ne_zero fun h ↦ hhalf (by linarith))
      have h0_pos : 0 < hT.eigenvalues₀ 0 := by
        by_contra hle
        exact absurd (mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hle)
          (hanti.trans (not_lt.mp hle))) hdet_neg.not_ge
      have h1_neg : hT.eigenvalues₀ 1 < 0 := by
        by_contra hge
        exact absurd (mul_nonneg h0_pos.le (not_lt.mp hge)) hdet_neg.not_ge
      exact ⟨h0_pos, h1_neg.le, ⟨fun h0 ↦ absurd h0 h1_neg.ne, fun h ↦ absurd h hhalf⟩⟩
  have hM2 : M * M = 1 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.mul_apply]
  have hMA : M⁻¹ * A = !![-1, 1; 0, -1] := by
    rw [Matrix.inv_eq_right_inv hM2]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, A, Matrix.mul_apply]
  have hnull_ge : (M⁻¹ * A - (-1 : ℝ) • 1).nullity = 1 := by
    let B : Matrix (Fin 2) (Fin 2) ℝ := M⁻¹ * A - (-1 : ℝ) • 1
    have hB_eq : B = !![0, 1; 0, 0] := by
      dsimp [B]; rw [hMA]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
    have hpos : 0 < B.nullity :=
      (Matrix.nullity_pos_iff_det_eq_zero B).mpr (by rw [hB_eq, Matrix.det_fin_two]; norm_num)
    have hle : B.nullity ≤ 2 := by simpa only [Fintype.card_fin] using Matrix.nullity_le_card B
    have hne2 : B.nullity ≠ 2 := fun h2 ↦ by
      rw [Matrix.nullity_def] at h2
      have htop : LinearMap.ker B.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq
        (h2.trans (by simp : (2 : ℕ) = Module.finrank ℝ (Fin 2 → ℝ)))
      have hv : (![0, 1] : Fin 2 → ℝ) ∈ LinearMap.ker B.mulVecLin := htop ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hv
      have h0 := congrFun hv 0
      change (B *ᵥ ![0, 1]) 0 = 0 at h0
      rw [hB_eq] at h0; norm_num [Matrix.mulVec, dotProduct] at h0
    change B.nullity = 1; omega
  have hspec := spectral_data_of_charpoly_eq_X_add_one_sq (B := M⁻¹ * A)
    (by rw [hMA]; norm_num [Matrix.trace]) (by rw [hMA, Matrix.det_fin_two]; norm_num)
  exact ⟨hA, hM, hAu, hMu, hinerA, hinerM, hpencil_det, hpencil_det_iff, hpencil_half_null,
    hcurve, hMA, hnull_ge, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2⟩

end ProofGapCounterexamples

end Papers.arxiv_2412_01554
