module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siki Wang, Helen Wong, "Fast Algorithm for
   Multiplication on the Skein Algebra of One-hole Torus", arXiv:2405.20159v2,
   https://arxiv.org/abs/2405.20159, DOI: https://doi.org/10.1080/10586458.2025.2483946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20159.AlgorithmSpec

import Mathlib.Data.Finsupp.SMul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slope-Grouped $R[\eta]$-Coordinate Representation and Fast DP Execution

This module implements the slope-grouped coordinate representation `SlopeCoords R := HalfPlane →₀
R[X]` (with `Polynomial.X` representing the central boundary parameter $\eta$, matching Section 5,
L1005 and L1108--1118 of `arXiv:2405.20159v2`) so that each active half-plane slope $s \in H$
stores a single polynomial coefficient $c_s(\eta) \in R[\eta]$ instead of unpacking separate
$(\eta^k, s)$ pairs during the dynamic programming loops.

## Main declarations

* `Papers.arxiv_2405_20159.SlopeCoords`, `Papers.arxiv_2405_20159.evalSlope`,
  `Papers.arxiv_2405_20159.slopeToMTCoords`, `Papers.arxiv_2405_20159.mtToSlopeCoords`:
  slope-grouped $R[\eta]$-coordinate representation, skein evaluation, and exact bidirectional
  conversions with `MTCoords R`.
* `Papers.arxiv_2405_20159.slopeOfCurve`, `Papers.arxiv_2405_20159.slopeMulEta`,
  `Papers.arxiv_2405_20159.slopeSL2`, `Papers.arxiv_2405_20159.slopeTwPow`,
  `Papers.arxiv_2405_20159.slopeRev`, `Papers.arxiv_2405_20159.slopeOpp`,
  `Papers.arxiv_2405_20159.slopeRefl`:
  slope-grouped curve embedding, $\eta$-multiplication (`Polynomial.X * ·`), and mapping-class
  symmetries whose support cardinalities never expand.
* `Papers.arxiv_2405_20159.BoundedSlopeCoords`,
  `Papers.arxiv_2405_20159.card_support_boundedSlopeCoords_le`:
  slope-grouped coordinate support bound (`≤ (P + 1) * (2 * Q + 1)` distinct slopes).
* `Papers.arxiv_2405_20159.slopeMulLeft10`, `Papers.arxiv_2405_20159.slopeMulRight01Row`,
  `Papers.arxiv_2405_20159.slopeMulRight01Half`, `Papers.arxiv_2405_20159.slopeAlg2Table`,
  `Papers.arxiv_2405_20159.slopeAlg2Discrepancy`, `Papers.arxiv_2405_20159.slopeAlg3Run`,
  `Papers.arxiv_2405_20159.slopeAlg3Discrepancy`:
  slope-grouped Algorithm 2 DP table and Algorithm 3 iterative runner, proved equal under
  `evalSlope` and `slopeToMTCoords` to `discrepancy` and `alg2Table` / `alg3Discrepancy`.
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Polynomial Matrix
open scoped MatrixGroups

/-! ### 1. `SlopeCoords` ($H \to_0 R[\eta]$) Representation and `MTCoords` Conversion -/

/-- Slope-grouped coordinate representation indexed by half-plane slopes $s \in H$ with
polynomial coefficients in $R[\eta]$ (`Polynomial.X` represents $\eta$). -/
abbrev SlopeCoords (R : Type*) [CommRing R] :=
  HalfPlane →₀ R[X]

variable {R : Type*} [CommRing R]

private lemma halfPlane_p_nonneg_sc (s : HalfPlane) : 0 ≤ s.p := by
  rcases (isHalfPlane_iff s.p s.q).mp s.hpq with hp | ⟨hp, _⟩ <;> omega

private lemma halfPlane_toHalfPlane_cases_sc (a b : ℤ) :
    ((HalfPlane.toHalfPlane a b).p = a ∧ (HalfPlane.toHalfPlane a b).q = b) ∨
    ((HalfPlane.toHalfPlane a b).p = -a ∧ (HalfPlane.toHalfPlane a b).q = -b) := by
  by_cases hhp : IsHalfPlane a b
  · left
    let s : HalfPlane := ⟨a, b, hhp⟩
    have hs : HalfPlane.toHalfPlane a b = s := HalfPlane.toHalfPlane_self s
    rw [hs]; exact ⟨rfl, rfl⟩
  · right
    have hneg : IsHalfPlane (-a) (-b) := by rw [isHalfPlane_iff] at hhp ⊢; omega
    let s : HalfPlane := ⟨-a, -b, hneg⟩
    have hs : HalfPlane.toHalfPlane a b = s := by
      rw [← HalfPlane.toHalfPlane_neg a b]; exact HalfPlane.toHalfPlane_self s
    rw [hs]; exact ⟨rfl, rfl⟩

private lemma halfPlane_toHalfPlane_eq_zero_iff_sc (a b : ℤ) :
    HalfPlane.toHalfPlane a b = HalfPlane.zero ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hp : (HalfPlane.toHalfPlane a b).p = 0 := by rw [h]; simp
    have hq : (HalfPlane.toHalfPlane a b).q = 0 := by rw [h]; simp
    rcases halfPlane_toHalfPlane_cases_sc a b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rintro ⟨rfl, rfl⟩; exact HalfPlane.toHalfPlane_zero

private lemma torusCurve_halfPlane_sc (A : Rˣ) (a b : ℤ) :
    torusCurve (R := R) A (HalfPlane.toHalfPlane a b).p (HalfPlane.toHalfPlane a b).q =
      torusCurve A a b := by
  rcases halfPlane_toHalfPlane_cases_sc a b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, torusCurve_neg]

private lemma finsupp_finset_sum_apply_sc {ι α β : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi _ => simp [Finset.sum_insert hi]

private lemma sl2ActHalfPlane_zero_sc (γ : SL(2, ℤ)) :
    actHalfPlane γ HalfPlane.zero = HalfPlane.zero := by
  rw [actHalfPlane_def]; simp

private lemma sl2ActHalfPlane_eq_zero_iff_sc (γ : SL(2, ℤ)) (s : HalfPlane) :
    actHalfPlane γ s = HalfPlane.zero ↔ s = HalfPlane.zero := by
  rw [actHalfPlane_def, halfPlane_toHalfPlane_eq_zero_iff_sc]
  constructor
  · rintro ⟨h1, h2⟩
    have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.prop
    have hp0 : s.p = 0 := by
      linear_combination (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * h1 -
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * h2 - s.p * hdet
    have hq0 : s.q = 0 := by
      linear_combination -(γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * h1 +
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * h2 - s.q * hdet
    ext <;> simp [hp0, hq0]
  · intro hs; subst hs; simp

/-- Evaluation of a polynomial $p(\eta) \in R[\eta]$ at $\eta = \mathrm{eta}(A)$ multiplied by a
slope basis curve ($1$ for `HalfPlane.zero` and $\binom{s.p}{s.q}_T$ otherwise). -/
noncomputable def evalPolySlope (A : Rˣ) (s : HalfPlane) (p : R[X]) : PuncturedTorusSkein R A :=
  p.sum fun k r ↦ r • mtBasisElem A (k, s)

private lemma evalPolySlope_zero (A : Rˣ) (s : HalfPlane) :
    evalPolySlope (R := R) A s 0 = 0 := by
  simp [evalPolySlope]

private lemma evalPolySlope_add (A : Rˣ) (s : HalfPlane) (p q : R[X]) :
    evalPolySlope (R := R) A s (p + q) = evalPolySlope A s p + evalPolySlope A s q := by
  simp only [evalPolySlope]
  exact Polynomial.sum_add_index _ _ _ (fun _ ↦ zero_smul R _) (fun _ r₁ r₂ ↦ add_smul r₁ r₂ _)

/-- Evaluation of `SlopeCoords R` into `PuncturedTorusSkein R A`. -/
noncomputable def evalSlope (A : Rˣ) (c : SlopeCoords R) : PuncturedTorusSkein R A :=
  c.sum fun s p ↦ evalPolySlope A s p

theorem evalSlope_def (A : Rˣ) (c : SlopeCoords R) :
    evalSlope (R := R) A c = c.sum fun s p ↦ evalPolySlope A s p := by
  rw [evalSlope]

@[simp]
theorem evalSlope_zero (A : Rˣ) : evalSlope (R := R) A 0 = 0 := by
  simp [evalSlope_def]

@[simp]
theorem evalSlope_add (A : Rˣ) (c₁ c₂ : SlopeCoords R) :
    evalSlope (R := R) A (c₁ + c₂) = evalSlope A c₁ + evalSlope A c₂ := by
  rw [evalSlope_def, evalSlope_def, evalSlope_def]
  exact Finsupp.sum_add_index' (evalPolySlope_zero A) (evalPolySlope_add A)

@[simp]
theorem evalSlope_sub (A : Rˣ) (c₁ c₂ : SlopeCoords R) :
    evalSlope (R := R) A (c₁ - c₂) = evalSlope A c₁ - evalSlope A c₂ := by
  have h : evalSlope (R := R) A (c₁ - c₂) + evalSlope A c₂ = evalSlope A c₁ := by
    rw [← evalSlope_add, sub_add_cancel]
  exact eq_sub_of_add_eq h

@[simp]
theorem evalSlope_single (A : Rˣ) (s : HalfPlane) (p : R[X]) :
    evalSlope (R := R) A (Finsupp.single s p) = evalPolySlope A s p := by
  rw [evalSlope_def]
  exact Finsupp.sum_single_index (evalPolySlope_zero A s)

theorem evalSlope_single_C (A : Rˣ) (s : HalfPlane) (r : R) :
    evalSlope (R := R) A (Finsupp.single s (Polynomial.C r)) = r • mtBasisElem A (0, s) := by
  rw [evalSlope_single, evalPolySlope, Polynomial.sum_C_index (by simp)]

@[simp]
theorem evalSlope_C_smul (A : Rˣ) (r : R) (c : SlopeCoords R) :
    evalSlope (R := R) A (Polynomial.C r • c) = r • evalSlope A c := by
  rw [evalSlope_def, evalSlope_def, Finsupp.smul_sum]
  rw [Finsupp.sum_of_support_subset (Polynomial.C r • c) Finsupp.support_smul
    (fun s p ↦ evalPolySlope A s p) (fun s _ ↦ evalPolySlope_zero A s), Finsupp.sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finsupp.smul_apply, smul_eq_mul, ← Polynomial.smul_eq_C_mul]
  simp only [evalPolySlope, Polynomial.sum_def, Finset.smul_sum]
  rw [Finset.sum_subset (Polynomial.support_smul r (c s))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, smul_smul]
  · intro k _ hk
    rw [Polynomial.notMem_support_iff.mp hk, zero_smul]

private lemma poly_to_mt (s : HalfPlane) (p : R[X]) (idx : ℕ × HalfPlane) :
    (p.sum (fun k r ↦ Finsupp.single (k, s) r)) idx =
      if idx.2 = s then p.coeff idx.1 else 0 := by
  classical
  rw [Polynomial.sum_def, finsupp_finset_sum_apply_sc]
  by_cases hs : idx.2 = s
  · rw [ite_eq_left hs]
    rcases idx with ⟨k, s'⟩
    dsimp only at hs; subst hs
    by_cases hk : k ∈ p.support
    · rw [Finset.sum_eq_single k]
      · exact Finsupp.single_eq_same
      · intro j _ hne
        exact Finsupp.single_eq_of_ne (fun h ↦ hne (congr_arg Prod.fst h).symm)
      · intro hni; exact absurd hk hni
    · rw [Polynomial.notMem_support_iff.mp hk]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      apply Finsupp.single_eq_of_ne
      intro h
      have hj_eq : j = k := (congr_arg Prod.fst h).symm
      subst hj_eq; exact hk hj
  · rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    exact Finsupp.single_eq_of_ne (fun h ↦ hs (congr_arg Prod.snd h))

/-- Expand a slope-grouped coordinate vector `c : SlopeCoords R` into flat `MTCoords R`. -/
noncomputable def slopeToMTCoords (c : SlopeCoords R) : MTCoords R :=
  c.sum fun s p ↦ p.sum fun k r ↦ Finsupp.single (k, s) r

/-- Group a flat coordinate vector `c : MTCoords R` into `SlopeCoords R` by slope. -/
noncomputable def mtToSlopeCoords (c : MTCoords R) : SlopeCoords R :=
  c.sum fun idx r ↦ Finsupp.single idx.2 (Polynomial.C r * Polynomial.X ^ idx.1)

@[simp]
theorem slopeToMTCoords_zero : slopeToMTCoords (0 : SlopeCoords R) = 0 := by
  simp [slopeToMTCoords]

@[simp]
theorem slopeToMTCoords_add (c₁ c₂ : SlopeCoords R) :
    slopeToMTCoords (c₁ + c₂) = slopeToMTCoords c₁ + slopeToMTCoords c₂ := by
  rw [slopeToMTCoords, slopeToMTCoords, slopeToMTCoords]
  exact Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦
    Polynomial.sum_add_index _ _ _ (by simp) (fun _ _ _ ↦ Finsupp.single_add _ _ _))

@[simp]
theorem slopeToMTCoords_sub (c₁ c₂ : SlopeCoords R) :
    slopeToMTCoords (c₁ - c₂) = slopeToMTCoords c₁ - slopeToMTCoords c₂ := by
  have h : slopeToMTCoords (c₁ - c₂) + slopeToMTCoords c₂ = slopeToMTCoords c₁ := by
    rw [← slopeToMTCoords_add, sub_add_cancel]
  exact eq_sub_of_add_eq h

@[simp]
theorem slopeToMTCoords_single (s : HalfPlane) (p : R[X]) :
    slopeToMTCoords (Finsupp.single s p) = p.sum fun k r ↦ Finsupp.single (k, s) r := by
  rw [slopeToMTCoords]
  exact Finsupp.sum_single_index (by simp)

theorem slopeToMTCoords_apply (c : SlopeCoords R) (idx : ℕ × HalfPlane) :
    slopeToMTCoords c idx = (c idx.2).coeff idx.1 := by
  classical
  rw [slopeToMTCoords, Finsupp.sum, finsupp_finset_sum_apply_sc]
  by_cases hs : idx.2 ∈ c.support
  · rw [Finset.sum_eq_single idx.2]
    · simp [poly_to_mt]
    · intro s' _ hne
      rw [poly_to_mt, ite_eq_right hne.symm]
    · intro hni; exact absurd hs hni
  · rw [Finsupp.notMem_support_iff.mp hs, Polynomial.coeff_zero]
    refine Finset.sum_eq_zero fun s' hs' ↦ ?_
    rw [poly_to_mt, ite_eq_right (ne_of_mem_of_not_mem hs' hs).symm]

@[simp]
theorem slopeToMTCoords_C_smul (r : R) (c : SlopeCoords R) :
    slopeToMTCoords (Polynomial.C r • c) = r • slopeToMTCoords c := by
  ext ⟨k, s⟩
  rw [Finsupp.smul_apply, smul_eq_mul, slopeToMTCoords_apply, slopeToMTCoords_apply,
    Finsupp.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul]

@[simp]
theorem evalMT_slopeToMTCoords (A : Rˣ) (c : SlopeCoords R) :
    evalMT (R := R) A (slopeToMTCoords c) = evalSlope A c := by
  classical
  rw [slopeToMTCoords, evalSlope_def, Finsupp.sum, Finsupp.sum]
  have hfold : ∀ (s : Finset HalfPlane) (f : HalfPlane → R[X]),
      evalMT (R := R) A (∑ hs ∈ s, (f hs).sum fun k r ↦ Finsupp.single (k, hs) r) =
      ∑ hs ∈ s, evalPolySlope A hs (f hs) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, evalMT_add, ih, Finset.sum_insert ha]
      congr 1
      rw [evalPolySlope, Polynomial.sum_def, Polynomial.sum_def]
      induction (f a).support using Finset.induction_on with
      | empty => simp
      | insert k t hk iht =>
        rw [Finset.sum_insert hk, evalMT_add, evalMT_single, iht, Finset.sum_insert hk]
  exact hfold c.support c

theorem evalSlope_injective (A : Rˣ) : Function.Injective (evalSlope (R := R) A) := by
  intro c₁ c₂ h
  have hmt : slopeToMTCoords c₁ = slopeToMTCoords c₂ :=
    evalMT_injective A (by rw [evalMT_slopeToMTCoords, evalMT_slopeToMTCoords, h])
  ext s n
  have := congr_arg (fun f : MTCoords R ↦ f (n, s)) hmt
  simpa only [slopeToMTCoords_apply] using this

theorem slopeToMTCoords_injective : Function.Injective (slopeToMTCoords (R := R)) :=
  fun _ _ h ↦ evalSlope_injective (1 : Rˣ)
    (by rw [← evalMT_slopeToMTCoords, ← evalMT_slopeToMTCoords, h])

/-- Linearity of `evalSlope` across finite sums. -/
theorem evalSlope_finset_sum {ι : Type*} (A : Rˣ) (s : Finset ι) (f : ι → SlopeCoords R) :
    evalSlope (R := R) A (∑ i ∈ s, f i) = ∑ i ∈ s, evalSlope A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, evalSlope_add, ih, Finset.sum_insert hi]

/-- Linearity of `slopeToMTCoords` across finite sums. -/
theorem slopeToMTCoords_finset_sum {ι : Type*} (s : Finset ι) (f : ι → SlopeCoords R) :
    slopeToMTCoords (∑ i ∈ s, f i) = ∑ i ∈ s, slopeToMTCoords (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, slopeToMTCoords_add, ih, Finset.sum_insert hi]

@[simp]
theorem evalSlope_mtToSlopeCoords (A : Rˣ) (c : MTCoords R) :
    evalSlope (R := R) A (mtToSlopeCoords c) = evalMT A c := by
  classical
  rw [mtToSlopeCoords, Finsupp.sum, evalSlope_finset_sum, evalMT_def, Finsupp.sum]
  refine Finset.sum_congr rfl fun ⟨k, s⟩ hks ↦ ?_
  rw [evalSlope_single, evalPolySlope]
  have hr : c (k, s) ≠ 0 := Finsupp.mem_support_iff.mp hks
  have hsupp : (Polynomial.C (c (k, s)) * (Polynomial.X : R[X]) ^ k).support = {k} :=
    Polynomial.support_C_mul_X_pow k hr
  rw [Polynomial.sum_def, hsupp, Finset.sum_singleton, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]

theorem slopeToMTCoords_mtToSlopeCoords (c : MTCoords R) :
    slopeToMTCoords (mtToSlopeCoords c) = c :=
  evalMT_injective (1 : Rˣ)
    (by rw [evalMT_slopeToMTCoords, evalSlope_mtToSlopeCoords])

theorem mtToSlopeCoords_slopeToMTCoords (c : SlopeCoords R) :
    mtToSlopeCoords (slopeToMTCoords c) = c :=
  evalSlope_injective (1 : Rˣ)
    (by rw [evalSlope_mtToSlopeCoords, evalMT_slopeToMTCoords])

/-- Membership characterization for `(slopeToMTCoords c).support`. -/
theorem mem_slopeToMTCoords_support_iff {c : SlopeCoords R} {k : ℕ} {s : HalfPlane} :
    (k, s) ∈ (slopeToMTCoords c).support ↔ k ∈ (c s).support := by
  simp only [Finsupp.mem_support_iff, Polynomial.mem_support_iff, slopeToMTCoords_apply]

/-- Slope-support projection of `slopeToMTCoords c` equals `c.support` identically. -/
theorem slopeSupport_slopeToMTCoords_eq (c : SlopeCoords R) :
    (slopeToMTCoords c).support.image Prod.snd = c.support := by
  classical
  ext s
  simp only [Finset.mem_image, Prod.exists, Finsupp.mem_support_iff, ne_eq]
  constructor
  · rintro ⟨a, k, hk, rfl⟩ hc0
    rw [slopeToMTCoords_apply, hc0, Polynomial.coeff_zero] at hk
    exact hk rfl
  · intro hne
    obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr hne
    rw [Polynomial.mem_support_iff] at hk
    exact ⟨k, s, by rwa [slopeToMTCoords_apply], rfl⟩

/-! ### 2. Slope-Grouped Curve, $\eta$-Multiplication, and Symmetries -/

/-- Slope-grouped representation of the Chebyshev curve $\binom{a}{b}_T$. -/
noncomputable def slopeOfCurve (a b : ℤ) : SlopeCoords R :=
  if a = 0 ∧ b = 0 then Finsupp.single HalfPlane.zero (Polynomial.C 2)
  else Finsupp.single (HalfPlane.toHalfPlane a b) (Polynomial.C 1)

@[simp]
theorem slopeToMTCoords_slopeOfCurve (a b : ℤ) :
    slopeToMTCoords (R := R) (slopeOfCurve a b) = coordOfCurve a b := by
  rw [slopeOfCurve]
  apply evalMT_injective (1 : Rˣ)
  rw [evalMT_slopeToMTCoords, evalMT_coordOfCurve]
  by_cases h0 : a = 0 ∧ b = 0
  · rw [ite_eq_left h0, evalSlope_single, evalPolySlope, Polynomial.sum_C_index (by simp),
      mtBasisElem_zero_slope, pow_zero, h0.1, h0.2, torusCurve_zero_zero, two_smul]
  · rw [ite_eq_right h0, evalSlope_single, evalPolySlope, Polynomial.sum_C_index (by simp)]
    have hne : HalfPlane.toHalfPlane a b ≠ HalfPlane.zero := by
      rwa [ne_eq, halfPlane_toHalfPlane_eq_zero_iff_sc]
    rw [mtBasisElem_of_ne_zero (1 : Rˣ) 0 hne, pow_zero, one_mul, one_smul, torusCurve_halfPlane_sc]

@[simp]
theorem evalSlope_slopeOfCurve (A : Rˣ) (a b : ℤ) :
    evalSlope (R := R) A (slopeOfCurve a b) = torusCurve A a b := by
  rw [← evalMT_slopeToMTCoords, slopeToMTCoords_slopeOfCurve, evalMT_coordOfCurve]

/-- Slope-grouped $\eta$-multiplication: multiplies each polynomial $p(\eta)$ by `Polynomial.X`. -/
noncomputable def slopeMulEta (c : SlopeCoords R) : SlopeCoords R :=
  c.mapRange (fun p ↦ Polynomial.X * p) (mul_zero _)

@[simp]
theorem slopeToMTCoords_slopeMulEta (c : SlopeCoords R) :
    slopeToMTCoords (slopeMulEta c) = coordMulEta (slopeToMTCoords c) := by
  ext ⟨k, s⟩
  rw [slopeToMTCoords_apply, slopeMulEta, Finsupp.mapRange_apply, coordMulEta_def,
    Finsupp.mapDomain_apply]
  have hsingle : ∀ (a : ℕ × HalfPlane) (r : R),
      (Finsupp.single (a.1 + 1, a.2) r : MTCoords R) (k, s) =
        if a.1 + 1 = k ∧ a.2 = s then r else 0 := fun a r ↦ by
    rw [Finsupp.single_apply]
    simp [Prod.ext_iff, eq_comm]
  rcases k with _ | k
  · rw [Polynomial.coeff_X_mul_zero]
    symm
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    dsimp only
    rw [hsingle, ite_eq_right_iff]
    intro h; omega
  · rw [Polynomial.coeff_X_mul, Finsupp.sum]
    symm
    by_cases hmem : (k, s) ∈ (slopeToMTCoords c).support
    · rw [Finset.sum_eq_single (k, s)]
      · rw [Finsupp.single_eq_same, slopeToMTCoords_apply]
      · intro idx _ hne
        rw [hsingle, ite_eq_right_iff]
        intro ⟨hk, hs⟩
        exfalso; apply hne
        exact Prod.ext (Nat.succ.inj hk) hs
      · intro hni; exact absurd hmem hni
    · have h0 : slopeToMTCoords c (k, s) = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [slopeToMTCoords_apply] at h0
      rw [h0]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      rw [hsingle, ite_eq_right_iff]
      intro ⟨hk, hs⟩
      have hidx : idx = (k, s) := Prod.ext (Nat.succ.inj hk) hs
      subst hidx
      rw [slopeToMTCoords_apply, h0]

@[simp]
theorem evalSlope_slopeMulEta (A : Rˣ) (c : SlopeCoords R) :
    evalSlope (R := R) A (slopeMulEta c) = eta A * evalSlope A c := by
  rw [← evalMT_slopeToMTCoords, slopeToMTCoords_slopeMulEta, evalMT_coordMulEta,
    evalMT_slopeToMTCoords]

/-- Slope-grouped $\mathrm{SL}(2, \mathbb{Z})$ action on `SlopeCoords R`. -/
noncomputable def slopeSL2 (γ : SL(2, ℤ)) (c : SlopeCoords R) : SlopeCoords R :=
  c.mapDomain (actHalfPlane γ)

@[simp]
theorem slopeToMTCoords_slopeSL2 (γ : SL(2, ℤ)) (c : SlopeCoords R) :
    slopeToMTCoords (slopeSL2 γ c) = coordSL2 γ (slopeToMTCoords c) := by
  apply evalMT_injective (1 : Rˣ)
  rw [evalMT_slopeToMTCoords, evalMT_coordSL2, evalMT_slopeToMTCoords]
  rw [slopeSL2, evalSlope_def, Finsupp.sum_mapDomain_index (evalPolySlope_zero 1)
    (evalPolySlope_add 1), evalSlope_def, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [evalPolySlope]
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]; congr 1
  by_cases hs : s = HalfPlane.zero
  · subst hs
    rw [sl2ActHalfPlane_zero_sc, mtBasisElem_zero_slope, map_pow, sl2Act_eta]
  · have hs' : actHalfPlane γ s ≠ HalfPlane.zero := by
      rwa [ne_eq, sl2ActHalfPlane_eq_zero_iff_sc]
    have hact_curve : torusCurve (R := R) 1 (actHalfPlane γ s).p (actHalfPlane γ s).q =
        sl2Act (R := R) 1 γ (torusCurve 1 s.p s.q) := by
      rw [sl2Act_torusCurve, actHalfPlane_def]
      exact torusCurve_halfPlane_sc 1 _ _
    rw [mtBasisElem_of_ne_zero (1 : Rˣ) k hs, mtBasisElem_of_ne_zero (1 : Rˣ) k hs', map_mul,
      map_pow, sl2Act_eta, hact_curve]

@[simp]
theorem evalSlope_slopeSL2 (A : Rˣ) (γ : SL(2, ℤ)) (c : SlopeCoords R) :
    evalSlope (R := R) A (slopeSL2 γ c) = sl2Act A γ (evalSlope A c) := by
  rw [← evalMT_slopeToMTCoords, slopeToMTCoords_slopeSL2, evalMT_coordSL2,
    evalMT_slopeToMTCoords]

/-- Slope-grouped $n$-th Dehn twist $\mathrm{tw}^n$ ($n \in \mathbb{Z}$). -/
noncomputable def slopeTwPow (n : ℤ) (c : SlopeCoords R) : SlopeCoords R :=
  c.mapDomain fun s ↦ HalfPlane.toHalfPlane s.p (s.q + n * s.p)

private lemma coe_tPrime_zpow_sc (n : ℤ) :
    ((TauCeti.ModularGroup.tPrime ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; n, 1] := by
  have hpos (k : ℕ) :
      ((TauCeti.ModularGroup.tPrime ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 0; (k : ℤ), 1] := by
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> rfl
    | succ k ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, TauCeti.ModularGroup.coe_tPrime]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hinv :
      ((TauCeti.ModularGroup.tPrime⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 0; -1, 1] := by
    have hm_det : (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      rw [Matrix.det_fin_two]; simp [Matrix.of_apply]
    let invTp : SL(2, ℤ) := ⟨!![1, 0; -1, 1], hm_det⟩
    have hmul : (TauCeti.ModularGroup.tPrime : SL(2, ℤ)) * invTp = 1 := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, TauCeti.ModularGroup.coe_tPrime,
        Matrix.SpecialLinearGroup.coe_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [invTp, Matrix.mul_apply, Fin.sum_univ_two]
    rw [inv_eq_of_mul_eq_one_right hmul]
  have hneg (k : ℕ) :
      ((TauCeti.ModularGroup.tPrime⁻¹ ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 0; -(k : ℤ), 1] := by
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> rfl
    | succ k ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hinv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rcases n with k | k
  · simpa using hpos k
  · rw [zpow_negSucc, ← _root_.inv_pow, hneg (k + 1)]; simp [Int.negSucc_eq]

private lemma slopeTwPow_eq_slopeSL2 (n : ℤ) (c : SlopeCoords R) :
    slopeTwPow n c = slopeSL2 (TauCeti.ModularGroup.tPrime ^ n) c := by
  rw [slopeTwPow, slopeSL2]
  congr 1; funext s
  rw [actHalfPlane_def, coe_tPrime_zpow_sc]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_mul, zero_mul, add_zero]
  rw [add_comm (n * s.p)]

@[simp]
theorem slopeToMTCoords_slopeTwPow (n : ℤ) (c : SlopeCoords R) :
    slopeToMTCoords (slopeTwPow n c) = coordTwPow n (slopeToMTCoords c) := by
  apply evalMT_injective (1 : Rˣ)
  rw [slopeTwPow_eq_slopeSL2, evalMT_slopeToMTCoords, evalSlope_slopeSL2, evalMT_coordTwPow,
    evalMT_slopeToMTCoords, tw_def, tauMinus_def, ← map_zpow]

@[simp]
theorem evalSlope_slopeTwPow (A : Rˣ) (n : ℤ) (c : SlopeCoords R) :
    evalSlope (R := R) A (slopeTwPow n c) = ((tw A) ^ n) (evalSlope A c) := by
  rw [← evalMT_slopeToMTCoords, slopeToMTCoords_slopeTwPow, evalMT_coordTwPow,
    evalMT_slopeToMTCoords]

/-- Slope-grouped reverse involution $\mathrm{rev}$. -/
noncomputable def slopeRev (c : SlopeCoords R) : SlopeCoords R :=
  c.mapDomain fun s ↦ HalfPlane.toHalfPlane s.q s.p

private lemma rev_eta_pow_sc (A : Rˣ) (k : ℕ) :
    rev (R := R) A (eta A ^ k) = eta A ^ k := by
  induction k with
  | zero => rw [pow_zero, rev_def, revEquiv_one]
  | succ k ih => rw [pow_succ', rev_mul, ih, rev_eta, (commute_eta A (eta A ^ k)).eq]

@[simp]
theorem slopeToMTCoords_slopeRev (c : SlopeCoords R) :
    slopeToMTCoords (slopeRev c) = coordRev (slopeToMTCoords c) := by
  apply evalMT_injective (1 : Rˣ)
  rw [evalMT_slopeToMTCoords, evalMT_coordRev, evalMT_slopeToMTCoords]
  rw [slopeRev, evalSlope_def, Finsupp.sum_mapDomain_index (evalPolySlope_zero 1)
    (evalPolySlope_add 1), evalSlope_def, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [evalPolySlope]
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul]; congr 1
  by_cases hs : s = HalfPlane.zero
  · subst hs
    rw [HalfPlane.zero_q, HalfPlane.zero_p, HalfPlane.toHalfPlane_zero, mtBasisElem_zero_slope,
      rev_eta_pow_sc]
  · have hs_ne : ¬(s.q = 0 ∧ s.p = 0) := fun h ↦ hs (by ext <;> simp [h.1, h.2])
    have hs' : HalfPlane.toHalfPlane s.q s.p ≠ HalfPlane.zero := by
      rwa [ne_eq, halfPlane_toHalfPlane_eq_zero_iff_sc]
    rw [mtBasisElem_of_ne_zero (1 : Rˣ) k hs, mtBasisElem_of_ne_zero (1 : Rˣ) k hs', rev_mul,
      rev_eta_pow_sc, rev_torusCurve, torusCurve_halfPlane_sc,
      ((commute_eta (1 : Rˣ) (torusCurve (1 : Rˣ) s.q s.p)).pow_left k).eq]

@[simp]
theorem evalSlope_slopeRev (A : Rˣ) (c : SlopeCoords R) :
    evalSlope (R := R) A (slopeRev c) = rev A (evalSlope A c) := by
  rw [← evalMT_slopeToMTCoords, slopeToMTCoords_slopeRev, evalMT_coordRev,
    evalMT_slopeToMTCoords]

/-- Slope-grouped $\sigma$-semilinear opposition involution $\mathrm{opp}$. -/
noncomputable def slopeOpp (σ : R →+* R) (c : SlopeCoords R) : SlopeCoords R :=
  (c.mapRange (Polynomial.map σ) (Polynomial.map_zero σ)).mapDomain
    fun s ↦ HalfPlane.toHalfPlane s.p (s.p - s.q)

@[simp]
theorem slopeToMTCoords_slopeOpp (σ : R →+* R) (c : SlopeCoords R) :
    slopeToMTCoords (slopeOpp σ c) = coordOpp σ (slopeToMTCoords c) := by
  have hσ1 : σ (1 : Rˣ).val = (↑(1 : Rˣ)⁻¹ : R) := by simp
  apply evalMT_injective (1 : Rˣ)
  rw [evalMT_slopeToMTCoords, evalMT_coordOpp σ hσ1, evalMT_slopeToMTCoords]
  rw [slopeOpp, evalSlope_def, Finsupp.sum_mapDomain_index (evalPolySlope_zero 1)
    (evalPolySlope_add 1), Finsupp.sum_mapRange_index (fun _ ↦ evalPolySlope_zero 1 _)]
  rw [evalSlope_def, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [evalPolySlope, evalPolySlope, Polynomial.sum_def,
    Finset.sum_subset (Polynomial.support_map_subset σ (c s))
      (fun k _ hk ↦ by simp [Polynomial.notMem_support_iff.mp hk]),
    Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_map, opp_def, oppHom_smul]
  congr 1
  by_cases hs : s = HalfPlane.zero
  · subst hs
    simp [mtBasisElem_zero_slope, oppHom_eta]
  · have hs_ne : ¬(s.p = 0 ∧ s.p - s.q = 0) := by
      intro h; apply hs; ext <;> simp <;> omega
    have hs' : HalfPlane.toHalfPlane s.p (s.p - s.q) ≠ HalfPlane.zero := by
      rwa [ne_eq, halfPlane_toHalfPlane_eq_zero_iff_sc]
    rw [mtBasisElem_of_ne_zero (1 : Rˣ) k hs, mtBasisElem_of_ne_zero (1 : Rˣ) k hs', map_mul,
      map_pow, oppHom_eta, oppHom_torusCurve, torusCurve_halfPlane_sc]

@[simp]
theorem evalSlope_slopeOpp (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R))
    (c : SlopeCoords R) :
    evalSlope (R := R) A (slopeOpp σ c) = opp σ hσA (evalSlope A c) := by
  rw [← evalMT_slopeToMTCoords, slopeToMTCoords_slopeOpp, evalMT_coordOpp σ hσA,
    evalMT_slopeToMTCoords]

/-- Slope-grouped vertical reflection $\mathrm{refl} = \mathrm{tw}^{-1} \circ \mathrm{opp}$. -/
noncomputable def slopeRefl (σ : R →+* R) (c : SlopeCoords R) : SlopeCoords R :=
  slopeTwPow (-1) (slopeOpp σ c)

@[simp]
theorem slopeToMTCoords_slopeRefl (σ : R →+* R) (c : SlopeCoords R) :
    slopeToMTCoords (slopeRefl σ c) = coordRefl σ (slopeToMTCoords c) := by
  rw [slopeRefl, slopeToMTCoords_slopeTwPow, slopeToMTCoords_slopeOpp, ← coordRefl_def]

@[simp]
theorem evalSlope_slopeRefl (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R))
    (c : SlopeCoords R) :
    evalSlope (R := R) A (slopeRefl σ c) = reflHom σ hσA (evalSlope A c) := by
  rw [← evalMT_slopeToMTCoords, slopeToMTCoords_slopeRefl, evalMT_coordRefl σ hσA,
    evalMT_slopeToMTCoords]

/-! ### 3. Support Bounds and Polynomial-Term Complexity Bounds on `SlopeCoords R` -/

/-- Slope-grouped coordinate support bound: every `(s, k)` with `k ∈ (c s).support` satisfies
$2 k + |s.p| \le P$ and $2 k + |s.q| \le Q$. -/
def BoundedSlopeCoords (P Q : ℕ) (c : SlopeCoords R) : Prop :=
  ∀ s ∈ c.support, ∀ k ∈ (c s).support, 2 * k + s.p.natAbs ≤ P ∧ 2 * k + s.q.natAbs ≤ Q

theorem boundedSlopeCoords_def (P Q : ℕ) (c : SlopeCoords R) :
    BoundedSlopeCoords (R := R) P Q c ↔
      ∀ s ∈ c.support, ∀ k ∈ (c s).support, 2 * k + s.p.natAbs ≤ P ∧ 2 * k + s.q.natAbs ≤ Q := by
  rw [BoundedSlopeCoords]

theorem boundedSlopeCoords_iff_boundedMTCoords (P Q : ℕ) (c : SlopeCoords R) :
    BoundedSlopeCoords (R := R) P Q c ↔ BoundedMTCoords P Q (slopeToMTCoords c) := by
  rw [BoundedSlopeCoords, boundedMTCoords_def]
  constructor
  · intro h ⟨k, s⟩ hks
    rw [mem_slopeToMTCoords_support_iff] at hks
    have hs : s ∈ c.support := by
      rw [Finsupp.mem_support_iff]
      intro hc0
      rw [hc0, Polynomial.support_zero] at hks
      simp at hks
    exact h s hs k hks
  · intro h s _ k hk
    exact h (k, s) (mem_slopeToMTCoords_support_iff.mpr hk)

theorem boundedSlopeCoords_iff_mem_coordSpan (A : Rˣ) (P Q : ℕ) (c : SlopeCoords R) :
    BoundedSlopeCoords P Q c ↔ evalSlope A c ∈ coordSpan A P Q := by
  rw [boundedSlopeCoords_iff_boundedMTCoords, boundedMTCoords_iff_mem_coordSpan A,
    evalMT_slopeToMTCoords]

theorem boundedSlopeCoords_mono {P₁ Q₁ P₂ Q₂ : ℕ} (hP : P₁ ≤ P₂) (hQ : Q₁ ≤ Q₂)
    {c : SlopeCoords R} (hc : BoundedSlopeCoords P₁ Q₁ c) : BoundedSlopeCoords P₂ Q₂ c := by
  intro s hs k hk
  obtain ⟨h1, h2⟩ := hc s hs k hk
  exact ⟨h1.trans hP, h2.trans hQ⟩

/-- Any `c : SlopeCoords R` satisfying `BoundedSlopeCoords P Q c` has at most
`(P + 1) * (2 * Q + 1)` active slopes in `c.support`. -/
theorem card_support_boundedSlopeCoords_le {P Q : ℕ} {c : SlopeCoords R}
    (hc : BoundedSlopeCoords P Q c) :
    c.support.card ≤ (P + 1) * (2 * Q + 1) := by
  classical
  let enc : HalfPlane → ℕ × ℕ := fun hp ↦ (hp.p.toNat, (hp.q + (Q : ℤ)).toNat)
  let B : Finset (ℕ × ℕ) := Finset.range (P + 1) ×ˢ Finset.range (2 * Q + 1)
  have hmem : ∀ s ∈ c.support, s.p.natAbs ≤ P ∧ s.q.natAbs ≤ Q := by
    intro s hs
    obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr (Finsupp.mem_support_iff.mp hs)
    obtain ⟨h1, h2⟩ := hc s hs k hk
    exact ⟨by omega, by omega⟩
  have hinj : Set.InjOn enc ↑c.support := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hb₁ := (hmem s₁ hs₁).2
    have hb₂ := (hmem s₂ hs₂).2
    have hp1 : s₁.p.toNat = s₂.p.toNat := congr_arg Prod.fst heq
    have hq1 : (s₁.q + (Q : ℤ)).toNat = (s₂.q + (Q : ℤ)).toNat := congr_arg Prod.snd heq
    have hp0₁ := halfPlane_p_nonneg_sc s₁
    have hp0₂ := halfPlane_p_nonneg_sc s₂
    ext <;> omega
  have hsub : c.support.image enc ⊆ B := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    obtain ⟨h1, h2⟩ := hmem s hs
    have hp0 := halfPlane_p_nonneg_sc s
    have hq_nonneg : 0 ≤ s.q + (Q : ℤ) := by omega
    have hq_lt : s.q + (Q : ℤ) < 2 * (Q : ℤ) + 1 := by omega
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by dsimp [enc]; omega),
       Finset.mem_range.mpr (by dsimp [enc]; omega)⟩
  calc c.support.card
      = (c.support.image enc).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ B.card := Finset.card_le_card hsub
    _ = (P + 1) * (2 * Q + 1) := by simp [B]

private lemma card_mapDomain_slope_le (f : HalfPlane → HalfPlane) (c : SlopeCoords R) :
    (c.mapDomain f).support.card ≤ c.support.card := by
  classical
  exact (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le

/-- Slope-grouped $\mathrm{SL}(2, \mathbb{Z})$ action never increases `c.support.card`. -/
theorem card_support_slopeSL2_le (γ : SL(2, ℤ)) (c : SlopeCoords R) :
    (slopeSL2 γ c).support.card ≤ c.support.card :=
  card_mapDomain_slope_le _ c

/-- Slope-grouped Dehn twist power never increases `c.support.card`. -/
theorem card_support_slopeTwPow_le (n : ℤ) (c : SlopeCoords R) :
    (slopeTwPow n c).support.card ≤ c.support.card :=
  card_mapDomain_slope_le _ c

/-- Slope-grouped reverse involution never increases `c.support.card`. -/
theorem card_support_slopeRev_le (c : SlopeCoords R) :
    (slopeRev c).support.card ≤ c.support.card :=
  card_mapDomain_slope_le _ c

/-- Slope-grouped opposition involution never increases `c.support.card`. -/
theorem card_support_slopeOpp_le (σ : R →+* R) (c : SlopeCoords R) :
    (slopeOpp σ c).support.card ≤ c.support.card :=
  (card_mapDomain_slope_le _ _).trans (Finset.card_le_card Finsupp.support_mapRange)

/-- Slope-grouped vertical reflection never increases `c.support.card`. -/
theorem card_support_slopeRefl_le (σ : R →+* R) (c : SlopeCoords R) :
    (slopeRefl σ c).support.card ≤ c.support.card :=
  (card_support_slopeTwPow_le (-1) _).trans (card_support_slopeOpp_le σ c)

/-- Slope-grouped $\eta$-multiplication never increases `c.support.card`. -/
theorem card_support_slopeMulEta_le (c : SlopeCoords R) :
    (slopeMulEta c).support.card ≤ c.support.card :=
  Finset.card_le_card Finsupp.support_mapRange

/-- Under `BoundedSlopeCoords P Q c`, every slope polynomial `c s` has `natDegree ≤ min P Q / 2`,
so expanding `c` to flat `MTCoords R` touches at most `c.support.card * (min P Q / 2 + 1)`
entries (and `(slopeToMTCoords c).support.card` is bounded by the same). -/
theorem card_support_poly_boundedSlopeCoords_le {P Q : ℕ} {c : SlopeCoords R}
    (hc : BoundedSlopeCoords P Q c) {s : HalfPlane} (hs : s ∈ c.support) :
    (c s).support.card ≤ min P Q / 2 + 1 := by
  have hsub : (c s).support ⊆ Finset.range (min P Q / 2 + 1) := by
    intro k hk
    obtain ⟨h1, h2⟩ := hc s hs k hk
    exact Finset.mem_range.mpr (by omega)
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Upper bound on the expanded flat `MTCoords` support size under `BoundedSlopeCoords P Q`. -/
theorem card_slopeToMTCoords_boundedSlopeCoords_le {P Q : ℕ} {c : SlopeCoords R}
    (hc : BoundedSlopeCoords P Q c) :
    (slopeToMTCoords c).support.card ≤ c.support.card * (min P Q / 2 + 1) := by
  classical
  have hsub : (slopeToMTCoords c).support ⊆
      Finset.range (min P Q / 2 + 1) ×ˢ c.support := by
    intro ⟨k, s⟩ hks
    rw [mem_slopeToMTCoords_support_iff] at hks
    have hs : s ∈ c.support := by
      rw [Finsupp.mem_support_iff]; intro h0; rw [h0, Polynomial.support_zero] at hks; simp at hks
    obtain ⟨h1, h2⟩ := hc s hs k hks
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hs⟩
  calc (slopeToMTCoords c).support.card
      ≤ (Finset.range (min P Q / 2 + 1) ×ˢ c.support).card := Finset.card_le_card hsub
    _ = c.support.card * (min P Q / 2 + 1) := by
      rw [Finset.card_product, Finset.card_range, mul_comm]

/-! ### 4. Slope-Grouped Lookups and Curve Multiplications -/

/-- Slope-grouped lookup of $D(p, q; 0, 1)$ from a full row table `row`. -/
noncomputable def slopeLookupD01FromRows (row : ℕ → ℕ → SlopeCoords R) (p : ℕ) (q : ℤ) :
    SlopeCoords R :=
  if p ≤ 1 then 0
  else if p = 2 then
    if q % 2 = 0 then 0 else Finsupp.single HalfPlane.zero (Polynomial.C 1)
  else
    let c : ℕ := (q % (p : ℤ)).toNat
    if c = 0 then 0 else slopeTwPow (q / (p : ℤ)) (row c p)

/-- Slope-grouped lookup of $D(1, 0; p, q)$ from a full row table `row`. -/
noncomputable def slopeLookupD10FromRows (row : ℕ → ℕ → SlopeCoords R) (p q : ℤ) :
    SlopeCoords R :=
  if 0 ≤ q then slopeRev (slopeLookupD01FromRows row q.natAbs p)
  else slopeRev (slopeLookupD01FromRows row q.natAbs (-p))

/-- Slope-grouped lookup of $D(p, q; 0, 1)$ from a half-range row table `row`. -/
noncomputable def slopeLookupD01Half (σ : R →+* R) (row : ℕ → ℕ → SlopeCoords R) (p : ℕ)
    (q : ℤ) : SlopeCoords R :=
  if p ≤ 1 then 0
  else if p = 2 then
    if q % 2 = 0 then 0 else Finsupp.single HalfPlane.zero (Polynomial.C 1)
  else
    let c : ℕ := (q % (p : ℤ)).toNat
    if c = 0 then 0
    else if c ≤ p / 2 then slopeTwPow (q / (p : ℤ)) (row c p)
    else slopeTwPow (q / (p : ℤ)) (slopeOpp σ (row (p - c) p))

/-- Slope-grouped lookup of $D(1, 0; m, n + 1)$ from previous rows `< n`. -/
noncomputable def slopeLookupExtraPlus1 (σ : R →+* R) (prevRows : ℕ → ℕ → SlopeCoords R)
    (m n : ℕ) : SlopeCoords R :=
  if n = 1 then slopeRev (slopeLookupD01FromRows prevRows 2 m)
  else
    let k : ℕ := n + 1
    let c : ℕ := m % k
    let base : SlopeCoords R :=
      if c = 0 then 0 else if c = n then slopeOpp σ (prevRows 1 k) else prevRows c k
    slopeRev (slopeTwPow ((m / k : ℕ) : ℤ) base)

lemma evalSlope_slopeLookupD01FromRows {A : Rˣ} {row : ℕ → ℕ → SlopeCoords R}
    {p : ℕ} {q : ℤ}
    (hrow : 3 ≤ p → (q % (p : ℤ)).toNat ≠ 0 →
      evalSlope A (row (q % (p : ℤ)).toNat p) = discrepancy A p (q % (p : ℤ)) 0 1) :
    evalSlope A (slopeLookupD01FromRows row p q) = discrepancy A p q 0 1 := by
  rw [slopeLookupD01FromRows]
  by_cases hp1 : p ≤ 1
  · rw [ite_eq_left hp1, evalSlope_zero]
    rcases p with _ | _ | p
    · exact (discrepancy_zero_left A q 1).symm
    · exact (discrepancy_one_left A q 1).symm
    · omega
  · rw [ite_eq_right hp1]
    by_cases hp2 : p = 2
    · rw [ite_eq_left hp2]; subst hp2
      rw [Nat.cast_ofNat, discrepancy_2_q_0_1]
      by_cases hq2 : q % 2 = 0
      · have hev : Even q := Int.even_iff.mpr hq2
        rw [ite_eq_left hq2, ite_eq_left hev, evalSlope_zero]
      · have hodd : ¬Even q := by rw [Int.even_iff]; exact hq2
        rw [ite_eq_right hq2, ite_eq_right hodd, evalSlope_single, evalPolySlope,
          Polynomial.sum_C_index (by simp), mtBasisElem_zero_slope, pow_zero, one_smul]
    · rw [ite_eq_right hp2]
      have hp3 : 3 ≤ p := by omega
      have hnn : 0 ≤ q % (p : ℤ) := Int.emod_nonneg q (by omega)
      dsimp only
      by_cases hc0 : (q % (p : ℤ)).toNat = 0
      · rw [ite_eq_left hc0, evalSlope_zero]
        have hrem0 : q % (p : ℤ) = 0 := by omega
        have hdiv : (q / (p : ℤ)) * (p : ℤ) + 0 = q := by
          have := Int.mul_ediv_add_emod q (p : ℤ); linarith
        have htw := tw_zpow_discrepancy_s (R := R) A (q / (p : ℤ)) p 0 1
        rw [hdiv, discrepancy_p_0_0_1, map_zero] at htw; exact htw
      · rw [ite_eq_right hc0, evalSlope_slopeTwPow, hrow hp3 hc0, tw_zpow_discrepancy_s]
        congr 1; have := Int.mul_ediv_add_emod q (p : ℤ); linarith

lemma evalSlope_slopeLookupD10FromRows {A : Rˣ} {row : ℕ → ℕ → SlopeCoords R}
    {p q : ℤ}
    (hrow : ∀ c : ℕ, 1 ≤ c → c < q.natAbs →
      evalSlope A (row c q.natAbs) = discrepancy A q.natAbs c 0 1) :
    evalSlope A (slopeLookupD10FromRows row p q) = discrepancy A 1 0 p q := by
  rw [slopeLookupD10FromRows, discrepancy_1_0_p_q_eq_rev]
  by_cases hq : 0 ≤ q
  · rw [ite_eq_left hq, evalSlope_slopeRev]
    have hq_eq : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hq
    rw [evalSlope_slopeLookupD01FromRows]
    · rw [hq_eq]
    · intro hp3 hc0
      have hnn := Int.emod_nonneg p (by omega : (q.natAbs : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos p (by omega : (0 : ℤ) < (q.natAbs : ℤ))
      have heq : (((p % (q.natAbs : ℤ)).toNat : ℕ) : ℤ) = p % (q.natAbs : ℤ) :=
        Int.toNat_of_nonneg hnn
      rw [← heq]; exact hrow _ (by omega) (by omega)
  · rw [ite_eq_right hq, evalSlope_slopeRev]
    have hq_eq : (q.natAbs : ℤ) = -q := by omega
    rw [evalSlope_slopeLookupD01FromRows]
    · rw [hq_eq, discrepancy_neg_left]
    · intro hp3 hc0
      have hnn := Int.emod_nonneg (-p) (by omega : (q.natAbs : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos (-p) (by omega : (0 : ℤ) < (q.natAbs : ℤ))
      have heq : (((-p % (q.natAbs : ℤ)).toNat : ℕ) : ℤ) = -p % (q.natAbs : ℤ) :=
        Int.toNat_of_nonneg hnn
      rw [← heq]; exact hrow _ (by omega) (by omega)

lemma evalSlope_slopeLookupD01Half {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {row : ℕ → ℕ → SlopeCoords R} {p : ℕ} {q : ℤ}
    (hrow : ∀ c : ℕ, 1 ≤ c → c ≤ p / 2 → evalSlope A (row c p) = discrepancy A p c 0 1) :
    evalSlope A (slopeLookupD01Half σ row p q) = discrepancy A p q 0 1 := by
  rw [slopeLookupD01Half]
  by_cases hp1 : p ≤ 1
  · rw [ite_eq_left hp1, evalSlope_zero]
    rcases p with _ | _ | p
    · exact (discrepancy_zero_left A q 1).symm
    · exact (discrepancy_one_left A q 1).symm
    · omega
  · rw [ite_eq_right hp1]
    by_cases hp2 : p = 2
    · rw [ite_eq_left hp2]; subst hp2
      rw [Nat.cast_ofNat, discrepancy_2_q_0_1]
      by_cases hq2 : q % 2 = 0
      · have hev : Even q := Int.even_iff.mpr hq2
        rw [ite_eq_left hq2, ite_eq_left hev, evalSlope_zero]
      · have hodd : ¬Even q := by rw [Int.even_iff]; exact hq2
        rw [ite_eq_right hq2, ite_eq_right hodd, evalSlope_single, evalPolySlope,
          Polynomial.sum_C_index (by simp), mtBasisElem_zero_slope, pow_zero, one_smul]
    · rw [ite_eq_right hp2]
      have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
      have hnn : 0 ≤ q % (p : ℤ) := Int.emod_nonneg q (by omega)
      have hlt : q % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos q hp_pos
      dsimp only; set c : ℕ := (q % (p : ℤ)).toNat
      have hc_eq : (c : ℤ) = q % (p : ℤ) := Int.toNat_of_nonneg hnn
      have hc_lt : c < p := by omega
      by_cases hc0 : c = 0
      · rw [ite_eq_left hc0, evalSlope_zero]
        have hrem0 : q % (p : ℤ) = 0 := by omega
        have hdiv : (q / (p : ℤ)) * (p : ℤ) + 0 = q := by
          have := Int.mul_ediv_add_emod q (p : ℤ); linarith
        have htw := tw_zpow_discrepancy_s (R := R) A (q / (p : ℤ)) p 0 1
        rw [hdiv, discrepancy_p_0_0_1, map_zero] at htw; exact htw
      · rw [ite_eq_right hc0]
        by_cases hchalf : c ≤ p / 2
        · rw [ite_eq_left hchalf, evalSlope_slopeTwPow, hrow c (by omega) hchalf, hc_eq,
            tw_zpow_discrepancy_s]
          congr 1; have := Int.mul_ediv_add_emod q (p : ℤ); linarith
        · rw [ite_eq_right hchalf, evalSlope_slopeTwPow, evalSlope_slopeOpp σ hσA,
            hrow (p - c) (by omega) (by omega), opp_discrepancy σ hσA,
            show (p : ℤ) - ((p - c : ℕ) : ℤ) = (c : ℤ) by omega, hc_eq, tw_zpow_discrepancy_s]
          congr 1; have := Int.mul_ediv_add_emod q (p : ℤ); linarith

lemma evalSlope_slopeLookupExtraPlus1 {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {prevRows : ℕ → ℕ → SlopeCoords R} {m n : ℕ} (hn : 1 ≤ n)
    (hprev : ∀ c : ℕ, 1 ≤ c → c < n → evalSlope A (prevRows c (n + 1)) =
      discrepancy A ((n + 1 : ℕ) : ℤ) c 0 1) :
    evalSlope A (slopeLookupExtraPlus1 σ prevRows m n) = discrepancy A 1 0 m ((n + 1 : ℕ) : ℤ) := by
  rw [slopeLookupExtraPlus1]
  by_cases hn1 : n = 1
  · rw [ite_eq_left hn1, evalSlope_slopeRev, evalSlope_slopeLookupD01FromRows (fun h3 _ ↦ by omega),
      hn1]
    simpa using (discrepancy_1_0_p_q_eq_rev (R := R) A m 2).symm
  · rw [ite_eq_right hn1]
    have hn2 : 2 ≤ n := by omega
    dsimp only; set k : ℕ := n + 1; set c : ℕ := m % k
    have hc_lt : c < k := Nat.mod_lt m (by omega)
    have hbase : evalSlope A
        (if c = 0 then 0 else if c = n then slopeOpp σ (prevRows 1 k) else prevRows c k) =
        discrepancy A k c 0 1 := by
      by_cases hc0 : c = 0
      · rw [ite_eq_left hc0, evalSlope_zero, hc0, Nat.cast_zero, discrepancy_p_0_0_1]
      · rw [ite_eq_right hc0]
        by_cases hcn : c = n
        · rw [ite_eq_left hcn, evalSlope_slopeOpp σ hσA, hprev 1 (by omega) (by omega),
            opp_discrepancy σ hσA, hcn]
          congr 1; omega
        · rw [ite_eq_right hcn, hprev c (by omega) (by omega)]
    rw [evalSlope_slopeRev, evalSlope_slopeTwPow, hbase, tw_zpow_discrepancy_s,
      ← discrepancy_1_0_p_q_eq_rev]
    congr 1
    have hdiv : k * (m / k) + c = m := Nat.div_add_mod m k
    exact_mod_cast (by rw [mul_comm]; exact hdiv)

private lemma evalSlope_finsuppSum (A : Rˣ) (u : SlopeCoords R)
    (g : HalfPlane → R[X] → SlopeCoords R) :
    evalSlope (R := R) A (u.sum g) = u.support.sum fun s ↦ evalSlope A (g s (u s)) := by
  rw [Finsupp.sum, evalSlope_finset_sum]

private lemma evalPolySlope_mul (A : Rˣ) (s : HalfPlane) (p : R[X]) :
    evalPolySlope (R := R) A s p =
      Polynomial.aeval (eta A) p * torusCurvePrime A s.p s.q := by
  rw [evalPolySlope, Polynomial.sum_def]
  have h1 : ∀ k : ℕ, (p.coeff k) • mtBasisElem (R := R) A (k, s) =
      (p.coeff k • eta A ^ k) * torusCurvePrime A s.p s.q := fun k ↦ by
    rw [mtBasisElem_def, smul_mul_assoc]
  simp_rw [h1, ← Finset.sum_mul]; congr 1
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Algebra.smul_def]

private lemma evalSlope_polynomial_smul_base (A : Rˣ) (p : R[X]) (u : SlopeCoords R) :
    evalSlope (R := R) A (p • u) = Polynomial.aeval (eta A) p * evalSlope A u := by
  classical
  have hsub : (p • u).support ⊆ u.support := Finsupp.support_smul
  have h1 : (p • u).sum (fun s q ↦ evalPolySlope A s q) =
      u.support.sum (fun s ↦ evalPolySlope A s ((p • u) s)) :=
    Finsupp.sum_of_support_subset (p • u) hsub (fun s q ↦ evalPolySlope A s q)
      (fun s _ ↦ evalPolySlope_zero A s)
  rw [evalSlope_def, h1, evalSlope_def, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finsupp.smul_apply, smul_eq_mul, evalPolySlope_mul, evalPolySlope_mul, map_mul, mul_assoc]

private lemma commute_aeval_eta (A : Rˣ) (p : R[X]) (y : PuncturedTorusSkein R A) :
    Commute (Polynomial.aeval (eta A) p) y := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  refine Commute.sum_left _ _ _ fun k _ ↦ ?_
  simpa only [Algebra.smul_def] using ((commute_eta A y).pow_left k).smul_left (p.coeff k)

/-- Slope-grouped left multiplication `(1, 0)_T * u` iterating strictly over `s ∈ u.support`
with $R[\eta]$-polynomial scaling `p • ...` (`Polynomial.X` represents $\eta$). -/
noncomputable def slopeMulLeft10 (A : Rˣ) (row : ℕ → ℕ → SlopeCoords R) (u : SlopeCoords R) :
    SlopeCoords R :=
  u.sum fun s p ↦
    p • (if s = HalfPlane.zero then
      Finsupp.single (HalfPlane.toHalfPlane 1 0) (1 : R[X])
    else
      let a := s.p; let b := s.q
      Polynomial.C (A ^ b : Rˣ).val • slopeOfCurve (1 + a) b +
        Polynomial.C (A ^ (-b) : Rˣ).val • slopeOfCurve (1 - a) (-b) +
        slopeMulEta (slopeLookupD10FromRows row a b))

/-- Correctness of `slopeMulLeft10`: evaluates to `torusCurve A 1 0 * evalSlope A u`. -/
theorem evalSlope_slopeMulLeft10 {A : Rˣ} {row : ℕ → ℕ → SlopeCoords R} {u : SlopeCoords R}
    (hrow : ∀ s ∈ u.support, ∀ c : ℕ, 1 ≤ c → c < s.q.natAbs →
      evalSlope A (row c s.q.natAbs) = discrepancy A s.q.natAbs c 0 1) :
    evalSlope A (slopeMulLeft10 A row u) = torusCurve A 1 0 * evalSlope A u := by
  rw [slopeMulLeft10, evalSlope_finsuppSum, evalSlope_def, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [evalSlope_polynomial_smul_base, evalPolySlope_mul, ← mul_assoc,
    ← (commute_aeval_eta A (u s) (torusCurve A 1 0)).eq, mul_assoc]
  congr 1
  by_cases h0 : s = HalfPlane.zero
  · subst h0
    rw [ite_eq_left rfl, evalSlope_single, evalPolySlope_mul, map_one, one_mul,
      HalfPlane.zero_p, HalfPlane.zero_q, torusCurvePrime_zero_zero, mul_one]
    let s10 : HalfPlane := ⟨1, 0, (isHalfPlane_iff 1 0).mpr (Or.inl (by omega))⟩
    have h10 : HalfPlane.toHalfPlane 1 0 = s10 := HalfPlane.toHalfPlane_self s10
    have hne : s10.p ≠ 0 ∨ s10.q ≠ 0 := Or.inl (by simp [s10])
    rw [h10, torusCurvePrime_of_ne hne]
  · rw [ite_eq_right h0, evalSlope_add, evalSlope_add, evalSlope_C_smul, evalSlope_C_smul,
      evalSlope_slopeOfCurve, evalSlope_slopeOfCurve, evalSlope_slopeMulEta,
      evalSlope_slopeLookupD10FromRows (fun c hc1 hclt ↦ hrow s hs c hc1 hclt)]
    have hne : s.p ≠ 0 ∨ s.q ≠ 0 := by
      by_contra h; push Not at h; apply h0; ext <;> simp [h.1, h.2]
    rw [torusCurvePrime_of_ne hne,
      torusCurve_mul_eq_add_eta_mul_discrepancy A 1 0 s.p s.q]
    simp [Units.smul_def]

/-- Slope-grouped right multiplication `u * (0, 1)_T` using a row table `row`. -/
noncomputable def slopeMulRight01Row (A : Rˣ) (σ : R →+* R) (row : ℕ → ℕ → SlopeCoords R)
    (u : SlopeCoords R) : SlopeCoords R :=
  u.sum fun s p ↦
    p • (if s = HalfPlane.zero then
      Finsupp.single (HalfPlane.toHalfPlane 0 1) (1 : R[X])
    else
      let a := s.p; let b := s.q
      let dCoords :=
        if 0 ≤ b then slopeLookupD01FromRows row a.natAbs b
        else slopeRefl σ (slopeLookupD01FromRows row a.natAbs (-b))
      Polynomial.C (A ^ a : Rˣ).val • slopeOfCurve a (b + 1) +
        Polynomial.C (A ^ (-a) : Rˣ).val • slopeOfCurve a (b - 1) +
        slopeMulEta dCoords)

/-- Correctness of `slopeMulRight01Row`: evaluates to `evalSlope A u * torusCurve A 0 1`. -/
theorem evalSlope_slopeMulRight01Row {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {row : ℕ → ℕ → SlopeCoords R} {u : SlopeCoords R}
    (hrow : ∀ s ∈ u.support, ∀ c : ℕ, 1 ≤ c → c ≤ s.q.natAbs →
      evalSlope A (row c s.p.natAbs) = discrepancy A s.p.natAbs c 0 1) :
    evalSlope A (slopeMulRight01Row A σ row u) = evalSlope A u * torusCurve A 0 1 := by
  rw [slopeMulRight01Row, evalSlope_finsuppSum, evalSlope_def, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [evalSlope_polynomial_smul_base, evalPolySlope_mul, mul_assoc]
  congr 1
  by_cases h0 : s = HalfPlane.zero
  · subst h0
    rw [ite_eq_left rfl, evalSlope_single, evalPolySlope_mul, map_one, one_mul,
      HalfPlane.zero_p, HalfPlane.zero_q, torusCurvePrime_zero_zero, one_mul]
    let s01 : HalfPlane := ⟨0, 1, (isHalfPlane_iff 0 1).mpr (Or.inr ⟨rfl, by omega⟩)⟩
    have h01 : HalfPlane.toHalfPlane 0 1 = s01 := HalfPlane.toHalfPlane_self s01
    have hne : s01.p ≠ 0 ∨ s01.q ≠ 0 := Or.inr (by simp [s01])
    rw [h01, torusCurvePrime_of_ne hne]
  · have hp_nn : 0 ≤ s.p := halfPlane_p_nonneg_sc s
    have hp_eq : (s.p.natAbs : ℤ) = s.p := Int.natAbs_of_nonneg hp_nn
    rw [ite_eq_right h0]
    have hd : evalSlope A
        (if 0 ≤ s.q then slopeLookupD01FromRows row s.p.natAbs s.q
         else slopeRefl σ (slopeLookupD01FromRows row s.p.natAbs (-s.q))) =
        discrepancy A s.p s.q 0 1 := by
      by_cases hq_nn : 0 ≤ s.q
      · rw [ite_eq_left hq_nn, evalSlope_slopeLookupD01FromRows]
        · rw [hp_eq]
        · intro hp3 hc0
          have hq_eq : (s.q.natAbs : ℤ) = s.q := Int.natAbs_of_nonneg hq_nn
          rw [← hq_eq, ← Int.natCast_mod, Int.toNat_natCast] at hc0 ⊢
          exact hrow s hs _ (by omega) (Nat.mod_le _ _)
      · rw [ite_eq_right hq_nn, evalSlope_slopeRefl σ hσA, evalSlope_slopeLookupD01FromRows]
        · rw [hp_eq, reflHom_discrepancy_s σ hσA, neg_neg]
        · intro hp3 hc0
          have hq_eq : (s.q.natAbs : ℤ) = -s.q := Int.ofNat_natAbs_of_nonpos (by omega)
          rw [← hq_eq, ← Int.natCast_mod, Int.toNat_natCast] at hc0 ⊢
          exact hrow s hs _ (by omega) (Nat.mod_le _ _)
    have hne : s.p ≠ 0 ∨ s.q ≠ 0 := by
      by_contra h; push Not at h; apply h0; ext <;> simp [h.1, h.2]
    rw [evalSlope_add, evalSlope_add, evalSlope_C_smul, evalSlope_C_smul, evalSlope_slopeOfCurve,
      evalSlope_slopeOfCurve, evalSlope_slopeMulEta, hd, torusCurvePrime_of_ne hne,
      torusCurve_mul_eq_add_eta_mul_discrepancy A s.p s.q 0 1]
    simp [Units.smul_def]

/-- Slope-grouped right multiplication `u * (0, 1)_T` using a half-range table `row`. -/
noncomputable def slopeMulRight01Half (A : Rˣ) (σ : R →+* R) (row : ℕ → ℕ → SlopeCoords R)
    (u : SlopeCoords R) : SlopeCoords R :=
  u.sum fun s p ↦
    p • (if s = HalfPlane.zero then
      Finsupp.single (HalfPlane.toHalfPlane 0 1) (1 : R[X])
    else
      let a := s.p; let b := s.q
      Polynomial.C (A ^ a : Rˣ).val • slopeOfCurve a (b + 1) +
        Polynomial.C (A ^ (-a) : Rˣ).val • slopeOfCurve a (b - 1) +
        slopeMulEta (slopeLookupD01Half σ row a.natAbs b))

/-- Correctness of `slopeMulRight01Half`: evaluates to `evalSlope A u * torusCurve A 0 1`. -/
theorem evalSlope_slopeMulRight01Half {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {row : ℕ → ℕ → SlopeCoords R} {u : SlopeCoords R}
    (hrow : ∀ s ∈ u.support, ∀ c : ℕ, 1 ≤ c → c ≤ s.p.natAbs / 2 →
      evalSlope A (row c s.p.natAbs) = discrepancy A s.p.natAbs c 0 1) :
    evalSlope A (slopeMulRight01Half A σ row u) = evalSlope A u * torusCurve A 0 1 := by
  rw [slopeMulRight01Half, evalSlope_finsuppSum, evalSlope_def, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [evalSlope_polynomial_smul_base, evalPolySlope_mul, mul_assoc]
  congr 1
  by_cases h0 : s = HalfPlane.zero
  · subst h0
    rw [ite_eq_left rfl, evalSlope_single, evalPolySlope_mul, map_one, one_mul,
      HalfPlane.zero_p, HalfPlane.zero_q, torusCurvePrime_zero_zero, one_mul]
    let s01 : HalfPlane := ⟨0, 1, (isHalfPlane_iff 0 1).mpr (Or.inr ⟨rfl, by omega⟩)⟩
    have h01 : HalfPlane.toHalfPlane 0 1 = s01 := HalfPlane.toHalfPlane_self s01
    have hne : s01.p ≠ 0 ∨ s01.q ≠ 0 := Or.inr (by simp [s01])
    rw [h01, torusCurvePrime_of_ne hne]
  · have hp_nn : 0 ≤ s.p := halfPlane_p_nonneg_sc s
    have hp_eq : (s.p.natAbs : ℤ) = s.p := Int.natAbs_of_nonneg hp_nn
    have hne : s.p ≠ 0 ∨ s.q ≠ 0 := by
      by_contra h; push Not at h; apply h0; ext <;> simp [h.1, h.2]
    rw [ite_eq_right h0, evalSlope_add, evalSlope_add, evalSlope_C_smul, evalSlope_C_smul,
      evalSlope_slopeOfCurve, evalSlope_slopeOfCurve, evalSlope_slopeMulEta,
      evalSlope_slopeLookupD01Half hσA (fun c hc1 hcle ↦ hrow s hs c hc1 hcle), hp_eq,
      torusCurvePrime_of_ne hne, torusCurve_mul_eq_add_eta_mul_discrepancy A s.p s.q 0 1]
    simp [Units.smul_def]

/-! ### 5. Slope-Grouped Algorithms 2 and 3 and Exact Equivalence -/

/-- Slope-grouped inner loop of Algorithm 2 computing row `n` (`m ↦ D(m, n; 0, 1)`) in
`SlopeCoords R` directly over `R[η]`. -/
noncomputable def slopeBuildAlg2Row (A : Rˣ) (σ : R →+* R) (prevRows : ℕ → ℕ → SlopeCoords R)
    (n : ℕ) : ℕ → SlopeCoords R :=
  let rec go : ℕ → SlopeCoords R × SlopeCoords R
    | 0 => (0, 0)
    | 1 => (0, 0)
    | 2 =>
      let v2 : SlopeCoords R :=
        if n % 2 = 0 then 0 else Finsupp.single HalfPlane.zero (Polynomial.C 1)
      (v2, 0)
    | p + 1 =>
      let (prev1, prev2) := go p
      if p + 1 < n then (slopeLookupD01FromRows prevRows (p + 1) n, prev1)
      else if p + 1 = n then (0, prev1)
      else if p + 1 = n + 1 then
        (if n = 1 then Finsupp.single HalfPlane.zero (Polynomial.C 1)
         else slopeOpp σ (prevRows 1 (n + 1)), prev1)
      else
        let pZ : ℤ := (p : ℤ); let nZ : ℤ := (n : ℤ)
        let term1 := Polynomial.C (A ^ (-nZ) : Rˣ).val • slopeMulLeft10 A prevRows prev1
        let term2 := Polynomial.C (A ^ (-2 * nZ) : Rˣ).val • prev2
        let term3 := Polynomial.C (A ^ (-pZ - nZ) : Rˣ).val •
          slopeLookupD10FromRows prevRows pZ (nZ - 1)
        let d10pn := slopeLookupD10FromRows prevRows pZ nZ
        let term4 := Polynomial.C (A ^ (-nZ) : Rˣ).val •
          slopeMulRight01Row A σ prevRows d10pn
        let term5 := Polynomial.C (A ^ (pZ - nZ) : Rˣ).val •
          slopeLookupExtraPlus1 σ prevRows p n
        (term1 - term2 + term3 - term4 + term5, prev1)
  fun m ↦ (go m).1

/-- Slope-grouped outer DP table `slopeAlg2Table A σ n m = D(m, n; 0, 1)` in `SlopeCoords R`. -/
noncomputable def slopeAlg2Table (A : Rˣ) (σ : R →+* R) : ℕ → ℕ → SlopeCoords R
  | 0 => fun _ ↦ 0
  | n + 1 =>
    let prev (k : ℕ) : ℕ → SlopeCoords R :=
      if k ≤ n then slopeAlg2Table A σ k else fun _ ↦ 0
    slopeBuildAlg2Row A σ prev (n + 1)

/-- Slope-grouped Algorithm 2 computing $D\binom{p\ 0}{q\ 1}$ in `SlopeCoords R`. -/
noncomputable def slopeAlg2Discrepancy (A : Rˣ) (σ : R →+* R) (p q : ℕ) : SlopeCoords R :=
  if q = 0 ∨ p ≤ 1 then 0
  else if q ≤ p / 2 then slopeAlg2Table A σ q p
  else slopeLookupD01Half σ (fun c m ↦ slopeAlg2Table A σ c m) p q

private lemma slopeBuildAlg2Row_go_snd (A : Rˣ) (σ : R →+* R)
    (prevRows : ℕ → ℕ → SlopeCoords R) (n m : ℕ) (hm : 2 ≤ m) :
    (slopeBuildAlg2Row.go A σ prevRows n (m + 1)).2 =
      (slopeBuildAlg2Row.go A σ prevRows n m).1 := by
  rcases m with _ | _ | k
  · omega
  · omega
  · simp only [slopeBuildAlg2Row.go]; split_ifs <;> rfl

/-- Exact correctness of `slopeAlg2Table`:
`evalSlope A (slopeAlg2Table A σ n m) = discrepancy A m n 0 1` for all `n m : ℕ`. -/
theorem evalSlope_slopeAlg2Table {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (n m : ℕ) :
    evalSlope A (slopeAlg2Table A σ n m) = discrepancy A m n 0 1 := by
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih_n =>
    rcases n with _ | n'
    · rw [slopeAlg2Table, evalSlope_zero, Nat.cast_zero, discrepancy_p_0_0_1]
    · rw [slopeAlg2Table]; set n := n' + 1; have hn_pos : 1 ≤ n := by omega
      set prev : ℕ → ℕ → SlopeCoords R :=
        fun k ↦ if k ≤ n' then slopeAlg2Table A σ k else fun _ ↦ 0
      have hprev : ∀ k < n, ∀ p', evalSlope A (prev k p') = discrepancy A p' k 0 1 := by
        intro k hk p'; have hle : k ≤ n' := by omega
        dsimp only [prev]; rw [ite_eq_left hle]; exact ih_n k hk p'
      change evalSlope A (slopeBuildAlg2Row A σ prev n m) = discrepancy A m n 0 1
      rw [slopeBuildAlg2Row]
      induction m using Nat.strong_induction_on with
      | _ m ih_m =>
        rcases m with _ | _ | _ | p'
        · rw [slopeBuildAlg2Row.go, evalSlope_zero, Nat.cast_zero, discrepancy_zero_left]
        · rw [slopeBuildAlg2Row.go, evalSlope_zero, Nat.cast_one, discrepancy_one_left]
        · rw [slopeBuildAlg2Row.go, show ((0 + 1 + 1 : ℕ) : ℤ) = 2 by rfl, discrepancy_2_q_0_1]
          dsimp only
          by_cases hn2 : n % 2 = 0
          · have hev : Even (n : ℤ) := by rw [Int.even_iff]; omega
            rw [ite_eq_left hn2, ite_eq_left hev, evalSlope_zero]
          · have hodd : ¬Even (n : ℤ) := by rw [Int.even_iff]; omega
            rw [ite_eq_right hn2, ite_eq_right hodd, evalSlope_single, evalPolySlope,
              Polynomial.sum_C_index (by simp), mtBasisElem_zero_slope, pow_zero, one_smul]
        · let p := p' + 2; have hp2 : 2 ≤ p := by omega
          have ih_p : evalSlope A (slopeBuildAlg2Row.go A σ prev n p).1 = discrepancy A p n 0 1 :=
            ih_m p (by omega)
          have ih_pm1 : evalSlope A (slopeBuildAlg2Row.go A σ prev n (p - 1)).1 =
              discrepancy A ((p - 1 : ℕ) : ℤ) n 0 1 := ih_m (p - 1) (by omega)
          have hsnd : (slopeBuildAlg2Row.go A σ prev n p).2 =
              (slopeBuildAlg2Row.go A σ prev n (p - 1)).1 := by
            rcases p' with _ | p''
            · rfl
            · exact slopeBuildAlg2Row_go_snd A σ prev n (p'' + 2) (by omega)
          have hgo : slopeBuildAlg2Row.go A σ prev n (p' + 3) =
              let (prev1, prev2) := slopeBuildAlg2Row.go A σ prev n p
              if p + 1 < n then (slopeLookupD01FromRows prev (p + 1) n, prev1)
              else if p + 1 = n then (0, prev1)
              else if p + 1 = n + 1 then
                (if n = 1 then Finsupp.single HalfPlane.zero (Polynomial.C 1)
                 else slopeOpp σ (prev 1 (n + 1)), prev1)
              else
                let pZ : ℤ := (p : ℤ); let nZ : ℤ := (n : ℤ)
                let term1 := Polynomial.C (A ^ (-nZ) : Rˣ).val • slopeMulLeft10 A prev prev1
                let term2 := Polynomial.C (A ^ (-2 * nZ) : Rˣ).val • prev2
                let term3 := Polynomial.C (A ^ (-pZ - nZ) : Rˣ).val •
                  slopeLookupD10FromRows prev pZ (nZ - 1)
                let d10pn := slopeLookupD10FromRows prev pZ nZ
                let term4 := Polynomial.C (A ^ (-nZ) : Rˣ).val •
                  slopeMulRight01Row A σ prev d10pn
                let term5 := Polynomial.C (A ^ (pZ - nZ) : Rˣ).val •
                  slopeLookupExtraPlus1 σ prev p n
                (term1 - term2 + term3 - term4 + term5, prev1) := rfl
          change evalSlope A (slopeBuildAlg2Row.go A σ prev n (p' + 3)).1 =
            discrepancy A ((p + 1 : ℕ) : ℤ) n 0 1
          rw [hgo]; dsimp only
          by_cases hlt_n : p + 1 < n
          · rw [ite_eq_left hlt_n]; dsimp only
            apply evalSlope_slopeLookupD01FromRows
            intro _ hc0
            have hnn := Int.emod_nonneg (n : ℤ) (by omega : ((p + 1 : ℕ) : ℤ) ≠ 0)
            have hlt := Int.emod_lt_of_pos (n : ℤ) (by omega : (0 : ℤ) < ((p + 1 : ℕ) : ℤ))
            have heq : ((((n : ℤ) % ((p + 1 : ℕ) : ℤ)).toNat : ℕ) : ℤ) =
                (n : ℤ) % ((p + 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
            rw [← heq]; exact hprev _ (by omega) (p + 1)
          · rw [ite_eq_right hlt_n]
            by_cases heq_n : p + 1 = n
            · rw [ite_eq_left heq_n, evalSlope_zero, heq_n]
              have htw := tw_discrepancy (R := R) A n 0
              rw [add_zero, discrepancy_p_0_0_1, map_zero] at htw; exact htw
            · rw [ite_eq_right heq_n]
              by_cases heq_np1 : p + 1 = n + 1
              · rw [ite_eq_left heq_np1]
                by_cases hn1 : n = 1
                · omega
                · dsimp only
                  rw [ite_eq_right hn1, evalSlope_slopeOpp σ hσA, hprev 1 (by omega) (n + 1),
                    opp_discrepancy σ hσA, heq_np1]
                  congr 1; push_cast; ring
              · rw [ite_eq_right heq_np1]; dsimp only
                have hp_ge_np1 : n + 1 ≤ p := by omega
                have ht1 : evalSlope A
                    (slopeMulLeft10 A prev (slopeBuildAlg2Row.go A σ prev n p).1) =
                    torusCurve A 1 0 * discrepancy A p n 0 1 := by
                  rw [evalSlope_slopeMulLeft10, ih_p]
                  intro s hs c hc1 hclt
                  have hbd : BoundedSlopeCoords (p - 2) (n - 1)
                      (slopeBuildAlg2Row.go A σ prev n p).1 := by
                    rw [boundedSlopeCoords_iff_mem_coordSpan A, ih_p]
                    exact discrepancy_mem_coordSpan_0_1 A p n
                  obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr (Finsupp.mem_support_iff.mp hs)
                  have hq_le : s.q.natAbs ≤ n - 1 := by
                    have := (hbd s hs k hk).2; omega
                  exact hprev c (by omega) s.q.natAbs
                have ht2 : evalSlope A (slopeBuildAlg2Row.go A σ prev n p).2 =
                    discrepancy A ((p : ℤ) - 1) n 0 1 := by
                  rw [hsnd, ih_pm1]; congr 1; omega
                have ht3 : evalSlope A (slopeLookupD10FromRows prev (p : ℤ) ((n : ℤ) - 1)) =
                    discrepancy A 1 0 p ((n : ℤ) - 1) := by
                  apply evalSlope_slopeLookupD10FromRows
                  intro c _ hclt; exact hprev c (by omega) ((n : ℤ) - 1).natAbs
                have hd10pn : evalSlope A (slopeLookupD10FromRows prev (p : ℤ) (n : ℤ)) =
                    discrepancy A 1 0 p n := by
                  apply evalSlope_slopeLookupD10FromRows
                  intro c _ hclt; rw [Int.natAbs_natCast] at hclt ⊢; exact hprev c hclt n
                have ht4 : evalSlope A
                    (slopeMulRight01Row A σ prev (slopeLookupD10FromRows prev (p : ℤ) (n : ℤ))) =
                    discrepancy A 1 0 p n * torusCurve A 0 1 := by
                  rw [evalSlope_slopeMulRight01Row hσA, hd10pn]
                  intro s hs c _ hcle
                  have hbd : BoundedSlopeCoords (p - 1) (n - 2)
                      (slopeLookupD10FromRows prev (p : ℤ) (n : ℤ)) := by
                    rw [boundedSlopeCoords_iff_mem_coordSpan A, hd10pn, discrepancy_1_0_p_q_eq_rev,
                      rev_def]
                    have hcs := discrepancy_mem_coordSpan_int (R := R) A n p 1
                    have hrev := revEquiv_mem_coordSpan A hcs
                    exact coordSpan_mono A (by simp) (by simp) hrev
                  obtain ⟨k, hk⟩ := Polynomial.support_nonempty.mpr (Finsupp.mem_support_iff.mp hs)
                  have hq_le : s.q.natAbs ≤ n - 2 := by
                    have := (hbd s hs k hk).2; omega
                  exact hprev c (by omega) s.p.natAbs
                have ht5 : evalSlope A (slopeLookupExtraPlus1 σ prev p n) =
                    discrepancy A 1 0 p ((n : ℤ) + 1) := by
                  simpa [Nat.cast_add, Nat.cast_one] using
                    evalSlope_slopeLookupExtraPlus1 hσA hn_pos
                      (fun c _ hclt ↦ hprev c hclt (n + 1))
                simp only [evalSlope_add, evalSlope_sub, evalSlope_C_smul, ht1, ht2, ht3, ht4, ht5]
                have hrec := discrepancy_one_recursion (R := R) A p n
                rw [show ((p + 1 : ℕ) : ℤ) = (p : ℤ) + 1 by push_cast; ring, hrec]
                simp [Units.smul_def]

/-- Exact coordinate equivalence `slopeToMTCoords (slopeAlg2Table A σ n m) = alg2Table A σ n m`. -/
theorem slopeToMTCoords_slopeAlg2Table {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (n m : ℕ) :
    slopeToMTCoords (slopeAlg2Table A σ n m) = alg2Table A σ n m :=
  evalMT_injective A
    (by rw [evalMT_slopeToMTCoords, evalSlope_slopeAlg2Table hσA, evalMT_alg2Table hσA])

/-- Exact correctness of `slopeAlg2Discrepancy`. -/
theorem evalSlope_slopeAlg2Discrepancy {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (p q : ℕ) :
    evalSlope A (slopeAlg2Discrepancy A σ p q) = discrepancy A p q 0 1 := by
  rw [slopeAlg2Discrepancy]
  by_cases h0 : q = 0 ∨ p ≤ 1
  · rw [ite_eq_left h0, evalSlope_zero]
    rcases h0 with rfl | hp1
    · rw [Nat.cast_zero, discrepancy_p_0_0_1]
    · rcases p with _ | _ | p
      · exact (discrepancy_zero_left A q 1).symm
      · exact (discrepancy_one_left A q 1).symm
      · omega
  · rw [ite_eq_right h0]
    by_cases hhalf : q ≤ p / 2
    · rw [ite_eq_left hhalf]; exact evalSlope_slopeAlg2Table hσA q p
    · rw [ite_eq_right hhalf]
      exact evalSlope_slopeLookupD01Half hσA (fun c _ _ ↦ evalSlope_slopeAlg2Table hσA c p)

/-- Exact equivalence `slopeToMTCoords (slopeAlg2Discrepancy ...) = alg2Discrepancy ...`. -/
theorem slopeToMTCoords_slopeAlg2Discrepancy {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (p q : ℕ) :
    slopeToMTCoords (slopeAlg2Discrepancy A σ p q) = alg2Discrepancy A σ p q :=
  evalMT_injective A
    (by
      rw [evalMT_slopeToMTCoords, evalSlope_slopeAlg2Discrepancy hσA, alg2Discrepancy_correct hσA])

/-- Slope-grouped iterative runner computing $(D(p, q; 0, k), D(p, q; 0, k - 1))$ in
`SlopeCoords R` from any half-range $s = 1$ discrepancy table `row`. -/
noncomputable def slopeAlg3Run (A : Rˣ) (σ : R →+* R) (row : ℕ → ℕ → SlopeCoords R)
    (p q : ℕ) : ℕ → SlopeCoords R × SlopeCoords R
  | 0 => (0, 0)
  | 1 => (slopeLookupD01Half σ row p q, 0)
  | k + 2 =>
    let (prev1, prev2) := slopeAlg3Run A σ row p q (k + 1)
    let k1 : ℤ := ((k + 1 : ℕ) : ℤ); let pZ : ℤ := (p : ℤ); let qZ : ℤ := (q : ℤ)
    let term1 := slopeMulRight01Half A σ row prev1
    let term3 := Polynomial.C (A ^ (pZ * k1) : Rˣ).val • slopeLookupD01Half σ row p (qZ + k1)
    let term4 := Polynomial.C (A ^ (-(pZ * k1)) : Rˣ).val • slopeLookupD01Half σ row p (qZ - k1)
    (term1 - prev2 + term3 + term4, prev1)

/-- Slope-grouped Algorithm 3 computing $D\binom{p\ 0}{q\ s}$ in `SlopeCoords R`. -/
noncomputable def slopeAlg3Discrepancy (A : Rˣ) (σ : R →+* R) (p q s : ℕ) : SlopeCoords R :=
  if s = 0 ∨ p ≤ 1 then 0
  else if s = 1 then slopeAlg2Discrepancy A σ p q
  else
    let row (c m : ℕ) : SlopeCoords R := if c ≤ p / 2 then slopeAlg2Table A σ c m else 0
    (slopeAlg3Run A σ row p q s).1

theorem slopeAlg3Run_snd (A : Rˣ) (σ : R →+* R) (row : ℕ → ℕ → SlopeCoords R)
    (p q k : ℕ) :
    (slopeAlg3Run A σ row p q (k + 1)).2 = (slopeAlg3Run A σ row p q k).1 := by
  rcases k with _ | _ <;> rfl

/-- Correctness of `slopeAlg3Run` on any shared half-range table `row`. -/
theorem evalSlope_slopeAlg3Run_fst {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {row : ℕ → ℕ → SlopeCoords R} {p : ℕ}
    (hrow : ∀ m ≤ p, ∀ c : ℕ, 1 ≤ c → c ≤ m / 2 →
      evalSlope A (row c m) = discrepancy A m c 0 1)
    (q k : ℕ) :
    evalSlope A (slopeAlg3Run A σ row p q k).1 = discrepancy A p q 0 k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k'
    · rw [slopeAlg3Run, evalSlope_zero, Nat.cast_zero]
      exact (discrepancy_eq_zero_of_det_le_one A (by simp)).symm
    · rw [slopeAlg3Run, Nat.cast_one]
      exact evalSlope_slopeLookupD01Half hσA (hrow p le_rfl)
    · have ih1 := ih (k' + 1) (by omega); have ih0 := ih k' (by omega)
      have hsnd := slopeAlg3Run_snd A σ row p q k'
      change evalSlope A (slopeAlg3Run A σ row p q (k' + 2)).1 = discrepancy A p q 0 (k' + 2 : ℕ)
      simp only [slopeAlg3Run]
      have ht1 : evalSlope A (slopeMulRight01Half A σ row (slopeAlg3Run A σ row p q (k' + 1)).1) =
          discrepancy A p q 0 (k' + 1 : ℕ) * torusCurve A 0 1 := by
        rw [evalSlope_slopeMulRight01Half hσA, ih1]
        intro s hs c hc1 hcle
        have hbd : BoundedSlopeCoords (p - 2) (q + (k' + 1) - 1)
            (slopeAlg3Run A σ row p q (k' + 1)).1 := by
          rw [boundedSlopeCoords_iff_mem_coordSpan A, ih1]
          exact discrepancy_mem_coordSpan_0_s A p q (k' + 1)
        obtain ⟨m, hm⟩ := Polynomial.support_nonempty.mpr (Finsupp.mem_support_iff.mp hs)
        have ha_le : s.p.natAbs ≤ p := by have := (hbd s hs m hm).1; omega
        exact hrow s.p.natAbs ha_le c hc1 hcle
      have ht2 : evalSlope A (slopeAlg3Run A σ row p q (k' + 1)).2 =
          discrepancy A p q 0 (((k' + 1 : ℕ) : ℤ) - 1) := by
        rw [hsnd, ih0]; congr 1; omega
      have ht3 := evalSlope_slopeLookupD01Half hσA (hrow p le_rfl)
        (q := (q : ℤ) + ((k' + 1 : ℕ) : ℤ))
      have ht4 := evalSlope_slopeLookupD01Half hσA (hrow p le_rfl)
        (q := (q : ℤ) - ((k' + 1 : ℕ) : ℤ))
      simp only [evalSlope_add, evalSlope_sub, evalSlope_C_smul, ht1, ht2, ht3, ht4]
      have hrec := discrepancy_s_recursion (R := R) A p q ((k' + 1 : ℕ) : ℤ)
      rw [show ((k' + 2 : ℕ) : ℤ) = ((k' + 1 : ℕ) : ℤ) + 1 by push_cast; ring, hrec]
      simp [Units.smul_def]

/-- Exact correctness of `slopeAlg3Discrepancy`. -/
theorem evalSlope_slopeAlg3Discrepancy {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (p q s : ℕ) :
    evalSlope A (slopeAlg3Discrepancy A σ p q s) = discrepancy A p q 0 s := by
  rw [slopeAlg3Discrepancy]
  by_cases h0 : s = 0 ∨ p ≤ 1
  · rw [ite_eq_left h0, evalSlope_zero]
    rcases h0 with rfl | hp1
    · exact (discrepancy_eq_zero_of_det_le_one A (by simp)).symm
    · rcases p with _ | _ | p
      · exact (discrepancy_zero_left A q s).symm
      · exact (discrepancy_one_left A q s).symm
      · omega
  · rw [ite_eq_right h0]
    by_cases hs1 : s = 1
    · rw [ite_eq_left hs1, hs1, Nat.cast_one]; exact evalSlope_slopeAlg2Discrepancy hσA p q
    · rw [ite_eq_right hs1]; dsimp only
      set row : ℕ → ℕ → SlopeCoords R := fun c m ↦ if c ≤ p / 2 then slopeAlg2Table A σ c m else 0
      refine evalSlope_slopeAlg3Run_fst hσA (row := row) (p := p) ?_ q s
      intro m hm c _ hcm
      have hcp : c ≤ p / 2 := by omega
      dsimp only [row]; rw [ite_eq_left hcp]; exact evalSlope_slopeAlg2Table hσA c m

/-- Exact equivalence `slopeToMTCoords (slopeAlg3Discrepancy ...) = alg3Discrepancy ...`. -/
theorem slopeToMTCoords_slopeAlg3Discrepancy {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (p q s : ℕ) :
    slopeToMTCoords (slopeAlg3Discrepancy A σ p q s) = alg3Discrepancy A σ p q s :=
  evalMT_injective A
    (by
      rw [evalMT_slopeToMTCoords, evalSlope_slopeAlg3Discrepancy hσA, alg3Discrepancy_correct hσA])

end Papers.arxiv_2405_20159
