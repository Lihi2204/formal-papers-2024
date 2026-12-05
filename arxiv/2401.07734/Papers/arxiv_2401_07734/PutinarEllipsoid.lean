module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Alessandro Rudi, "Solving
   Moment and Polynomial Optimization Problems on Sobolev Spaces", arXiv:2401.07734v3,
   https://arxiv.org/abs/2401.07734, DOI: https://doi.org/10.1137/24m163133x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07734.MomentCones
public import Papers.arxiv_2401_07734.SolutionRecovery

import PaperLib.Algebra.Order.Positivstellensatz
import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Putinar–Jacobi Positivstellensatz and Riesz–Haviland on the Real Fourier Ellipsoid

Formalization of the Putinar–Jacobi Positivstellensatz, Archimedean/Cauchy–Schwarz moment bounds,
and finite-harmonic-degree and infinite-dimensional Riesz–Haviland representation theorems on the
real Fourier ellipsoid `fourierEllipsoidReal n m` for Didier Henrion and Alessandro Rudi,
*Solving Moment and Polynomial Optimization Problems on Sobolev Spaces*, arXiv:2401.07734v3
(`sobolevmoments-arxiv3.tex`, Section 4).

## Main declarations

* `Papers.arxiv_2401_07734.truncModeLpReal`,
  `Papers.arxiv_2401_07734.truncModeLpReal_apply`,
  `Papers.arxiv_2401_07734.truncModeLpReal_mem_fourierEllipsoidReal`,
  `Papers.arxiv_2401_07734.continuous_truncModeLpReal`,
  `Papers.arxiv_2401_07734.isCompact_truncModeLpReal_image`:
  zero-padding frequency truncation onto `modeBoxInt n ρ` and compactness of its image.
* `Papers.arxiv_2401_07734.putinar_fourierEllipsoidReal`,
  `Papers.arxiv_2401_07734.putinar_fourierEllipsoidReal_inf`,
  `Papers.arxiv_2401_07734.rieszEval_re_nonneg_of_nonneg_fixed_rho`,
  `Papers.arxiv_2401_07734.rieszEval_re_nonneg_of_nonneg_inf`:
  Putinar–Jacobi Positivstellensatz on `fourierEllipsoidReal n m` and nonnegativity of the Riesz
  functional on nonnegative Hermitian polynomials.
* `Papers.arxiv_2401_07734.rieszEval_zero_re_nonneg_of_quadModule`,
  `Papers.arxiv_2401_07734.norm_rieszEval_le_of_quadModule`:
  Cauchy–Schwarz and Archimedean moment bounds for truncated quadratic modules `Q_{r,ρ}`.
* `Papers.arxiv_2401_07734.exists_measure_of_nonneg_quadModule_fixed_rho`,
  `Papers.arxiv_2401_07734.exists_measure_of_nonneg_quadModuleInf`:
  finite-`ρ` and infinite-dimensional Riesz–Haviland moment representation theorems on
  `fourierEllipsoidReal n m`.

All proofs use standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2401_07734

/-! ### 1. Zero-Padding Frequency Truncation `truncModeLpReal` -/

section TruncMode

private lemma neg_mem_modeBoxInt_iff {n ρ : ℕ} {a : Fin n → ℤ} :
    (-a) ∈ modeBoxInt n ρ ↔ a ∈ modeBoxInt n ρ := by
  simp only [mem_modeBoxInt_iff, Pi.neg_apply, Int.natAbs_neg]

private lemma zero_mem_modeBoxInt (n ρ : ℕ) : (0 : Fin n → ℤ) ∈ modeBoxInt n ρ := by
  simp [mem_modeBoxInt_iff]

/-- Zero-padding frequency truncation of `c : LpReal n` to the integer box `modeBoxInt n ρ`. -/
def truncModeLpReal (n ρ : ℕ) (c : LpReal n) : LpReal n :=
  let f : (Fin n → ℤ) → ℂ := fun a ↦
    if a ∈ modeBoxInt n ρ then (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a else 0
  have hmem : Memℓp f 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    exact summable_of_ne_finset_zero (s := modeBoxInt n ρ) fun a ha ↦ by
      simp only [f, ite_eq_right ha, norm_zero, ENNReal.toReal_ofNat, Real.rpow_two,
        zero_pow (by norm_num : 2 ≠ 0)]
  ⟨⟨f, hmem⟩, (mem_lpRealSubmodule_iff n _).2 fun a ↦ by
    change f (-a) = star (f a)
    by_cases ha : a ∈ modeBoxInt n ρ
    · have hna : -a ∈ modeBoxInt n ρ := neg_mem_modeBoxInt_iff.2 ha
      simp only [f, ite_eq_left ha, ite_eq_left hna]; exact c.coeff_neg_eq_star a
    · have hna : -a ∉ modeBoxInt n ρ := fun h ↦ ha (neg_mem_modeBoxInt_iff.1 h)
      simp only [f, ite_eq_right ha, ite_eq_right hna, star_zero]⟩

theorem truncModeLpReal_apply (n ρ : ℕ) (c : LpReal n) (a : Fin n → ℤ) :
    ((truncModeLpReal n ρ c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a) =
      if a ∈ modeBoxInt n ρ then (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a else 0 := by rfl

theorem truncModeLpReal_mem_fourierEllipsoidReal {n m ρ : ℕ} {c : LpReal n}
    (hc : c ∈ fourierEllipsoidReal n m) : truncModeLpReal n ρ c ∈ fourierEllipsoidReal n m := by
  rw [mem_fourierEllipsoidReal_iff, mem_fourierEllipsoid_iff_summable] at hc ⊢
  have hzero : ∀ a ∉ modeBoxInt n ρ,
      sobolevWeight n m a *
        ‖(truncModeLpReal n ρ c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a‖ ^ 2 = 0 := fun a ha ↦ by
    simp only [truncModeLpReal_apply, ite_eq_right ha, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  have hEq :
      (∑ a ∈ modeBoxInt n ρ, sobolevWeight n m a *
          ‖(truncModeLpReal n ρ c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a‖ ^ 2) =
        ∑ a ∈ modeBoxInt n ρ, sobolevWeight n m a *
          ‖(c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a‖ ^ 2 :=
    Finset.sum_congr rfl fun a ha ↦ by simp only [truncModeLpReal_apply, ite_eq_left ha]
  rw [hEq]
  exact (hc.1.sum_le_tsum (modeBoxInt n ρ) fun a _ ↦
    mul_nonneg (sobolevWeight_nonneg n m a) (sq_nonneg _)).trans hc.2

theorem continuous_truncModeLpReal (n ρ : ℕ) : Continuous (truncModeLpReal n ρ) := by
  rw [continuous_induced_rng]
  have heq : (fun c : LpReal n ↦ (truncModeLpReal n ρ c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) =
      fun c : LpReal n ↦ ∑ a ∈ modeBoxInt n ρ,
        (lp.evalCLM ℂ (fun _ : Fin n → ℤ ↦ ℂ) 2 a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) •
          lp.single 2 a (1 : ℂ) := by
    ext c b
    rw [truncModeLpReal_apply, lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.evalCLM_apply, lp.coeFn_single]
    by_cases hb : b ∈ modeBoxInt n ρ
    · rw [ite_eq_left hb, Finset.sum_eq_single b]
      · simp
      · intro a _ hab; simp [Ne.symm hab]
      · intro h; exact absurd hb h
    · rw [ite_eq_right hb, Finset.sum_eq_zero]
      intro a ha; simp [show b ≠ a from fun h ↦ hb (h ▸ ha)]
  change Continuous (fun c : LpReal n ↦ (truncModeLpReal n ρ c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2))
  rw [heq]
  exact continuous_finsetSum (modeBoxInt n ρ) fun a _ ↦
    ((lp.evalCLM ℂ (fun _ : Fin n → ℤ ↦ ℂ) 2 a).continuous.comp continuous_subtype_val).smul
      continuous_const

end TruncMode

/-! ### 2. Half-Box Real Coordinates and Putinar–Jacobi Positivstellensatz -/

section PutinarJacobi

private def isPosMode {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → a j = 0) ∧ 0 < a i
private instance instDecidableIsPosMode {n : ℕ} (a : Fin n → ℤ) : Decidable (isPosMode a) :=
  inferInstanceAs (Decidable (∃ i : Fin n, (∀ j : Fin n, j < i → a j = 0) ∧ 0 < a i))
private lemma not_isPosMode_zero (n : ℕ) : ¬ isPosMode (0 : Fin n → ℤ) := by
  rintro ⟨i, _, hi⟩; exact lt_irrefl 0 hi
private lemma isPosMode_neg_not {n : ℕ} {a : Fin n → ℤ} (ha : isPosMode a) : ¬ isPosMode (-a) := by
  rintro ⟨i₂, h₂, hp₂⟩; rcases ha with ⟨i₁, h₁, hp₁⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := h₂ i₁ hlt; simp only [Pi.neg_apply] at this; omega
  · simp only [Pi.neg_apply] at hp₂; omega
  · have := h₁ i₂ hgt; simp only [Pi.neg_apply] at hp₂; omega
private lemma isPosMode_or_neg {n : ℕ} {a : Fin n → ℤ} (ha : a ≠ 0) :
    isPosMode a ∨ isPosMode (-a) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ a i ≠ 0
  have hS : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; apply ha; ext i
    by_contra hi; have hmem : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
    rw [h] at hmem; exact Finset.notMem_empty i hmem
  let i₀ := S.min' hS
  have hi₀_ne : a i₀ ≠ 0 := (Finset.mem_filter.1 (Finset.min'_mem S hS)).2
  have hlt_zero : ∀ j : Fin n, j < i₀ → a j = 0 := fun j hj ↦ by
    by_contra hne
    exact not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩))
  rcases lt_or_gt_of_ne hi₀_ne with hneg | hpos
  · exact Or.inr ⟨i₀, fun j hj ↦ by simp [Pi.neg_apply, hlt_zero j hj], by
      simp only [Pi.neg_apply]; omega⟩
  · exact Or.inl ⟨i₀, hlt_zero, hpos⟩
private def posModeBox (n ρ : ℕ) : Finset (Fin n → ℤ) := (modeBoxInt n ρ).filter isPosMode
private lemma mem_posModeBox_iff {n ρ : ℕ} {a : Fin n → ℤ} :
    a ∈ posModeBox n ρ ↔ a ∈ modeBoxInt n ρ ∧ isPosMode a := Finset.mem_filter
private lemma neg_notMem_posModeBox {n ρ : ℕ} {a : Fin n → ℤ} (ha : a ∈ posModeBox n ρ) :
    -a ∉ posModeBox n ρ := fun hna ↦
  isPosMode_neg_not (mem_posModeBox_iff.1 ha).2 (mem_posModeBox_iff.1 hna).2
private lemma zero_notMem_posModeBox (n ρ : ℕ) : (0 : Fin n → ℤ) ∉ posModeBox n ρ :=
  fun h ↦ not_isPosMode_zero n (mem_posModeBox_iff.1 h).2
private lemma modeBoxInt_sum_partition {n ρ : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin n → ℤ) → M) :
    ∑ a ∈ modeBoxInt n ρ, F a = F 0 + ∑ a ∈ posModeBox n ρ, (F a + F (-a)) := by
  classical
  have hpart : modeBoxInt n ρ =
      insert (0 : Fin n → ℤ) (posModeBox n ρ ∪ (posModeBox n ρ).image (-·)) := by
    ext a; simp only [Finset.mem_insert, Finset.mem_union, mem_posModeBox_iff, Finset.mem_image]
    constructor
    · intro ha; by_cases h0 : a = 0
      · exact Or.inl h0
      · rcases isPosMode_or_neg h0 with hp | hnp
        · exact Or.inr (Or.inl ⟨ha, hp⟩)
        · exact Or.inr (Or.inr ⟨-a, ⟨neg_mem_modeBoxInt_iff.2 ha, hnp⟩, neg_neg a⟩)
    · rintro (rfl | ⟨ha, _⟩ | ⟨b, ⟨hb, _⟩, rfl⟩)
      · exact zero_mem_modeBoxInt n ρ
      · exact ha
      · exact neg_mem_modeBoxInt_iff.2 hb
  have h0_notMem : (0 : Fin n → ℤ) ∉ posModeBox n ρ ∪ (posModeBox n ρ).image (-·) := by
    simp only [Finset.mem_union, Finset.mem_image, not_or]
    exact ⟨zero_notMem_posModeBox n ρ, fun ⟨b, hb, hb0⟩ ↦
      zero_notMem_posModeBox n ρ ((neg_eq_zero.1 hb0) ▸ hb)⟩
  have hdisj : Disjoint (posModeBox n ρ) ((posModeBox n ρ).image (-·)) := by
    rw [Finset.disjoint_left]; intro a ha hna
    rcases Finset.mem_image.1 hna with ⟨b, hb, rfl⟩; exact neg_notMem_posModeBox hb ha
  rw [hpart, Finset.sum_insert h0_notMem, Finset.sum_union hdisj,
    Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h), Finset.sum_add_distrib]

/-- Real coordinate index type for Fourier modes in `modeBoxInt n ρ`. -/
private inductive HalfCoord (n ρ : ℕ)
  | hcZero
  | hcRe (a : {v : Fin n → ℤ // v ∈ posModeBox n ρ})
  | hcIm (a : {v : Fin n → ℤ // v ∈ posModeBox n ρ})
  deriving DecidableEq
private def halfCoordEquiv (n ρ : ℕ) :
    HalfCoord n ρ ≃
      Option ({v : Fin n → ℤ // v ∈ posModeBox n ρ} ⊕ {v : Fin n → ℤ // v ∈ posModeBox n ρ}) where
  toFun | .hcZero => none | .hcRe a => some (Sum.inl a) | .hcIm a => some (Sum.inr a)
  invFun | none => .hcZero | some (Sum.inl a) => .hcRe a | some (Sum.inr a) => .hcIm a
  left_inv := by rintro (_ | a | a) <;> rfl
  right_inv := by rintro (_ | (a | a)) <;> rfl
private instance instFintypeHalfCoord (n ρ : ℕ) : Fintype (HalfCoord n ρ) :=
  Fintype.ofEquiv _ (halfCoordEquiv n ρ).symm
private lemma sum_halfCoord {n ρ : ℕ} {M : Type*} [AddCommMonoid M] (f : HalfCoord n ρ → M) :
    ∑ i : HalfCoord n ρ, f i =
      f .hcZero + ∑ a : {v : Fin n → ℤ // v ∈ posModeBox n ρ}, (f (.hcRe a) + f (.hcIm a)) := by
  rw [Fintype.sum_equiv (halfCoordEquiv n ρ) f (fun x ↦ f ((halfCoordEquiv n ρ).symm x))
    (fun i ↦ by simp), Fintype.sum_option, Fintype.sum_sum_type, Finset.sum_add_distrib]; rfl

private structure PolyAlg (n : ℕ) where val : SobolevPoly n
private lemma PolyAlg.ext {n : ℕ} {p q : PolyAlg n} (h : p.val = q.val) : p = q := by
  cases p; cases q; cases h; rfl
private instance instCommRingPolyAlg (n : ℕ) : CommRing (PolyAlg n) where
  zero := ⟨0⟩; one := ⟨polyOne n⟩; add p q := ⟨p.val + q.val⟩; neg p := ⟨-p.val⟩
  sub p q := ⟨p.val - q.val⟩; mul p q := ⟨polyMul p.val q.val⟩
  nsmul k p := ⟨k • p.val⟩; zsmul k p := ⟨k • p.val⟩
  add_assoc a b c := PolyAlg.ext (add_assoc a.val b.val c.val)
  zero_add a := PolyAlg.ext (zero_add a.val); add_zero a := PolyAlg.ext (add_zero a.val)
  nsmul_zero a := PolyAlg.ext (zero_nsmul a.val); nsmul_succ k a := PolyAlg.ext (succ_nsmul a.val k)
  zsmul_zero' a := PolyAlg.ext (zero_zsmul a.val)
  zsmul_succ' k a := PolyAlg.ext (by
    change ((k + 1 : ℕ) : ℤ) • a.val = (k : ℤ) • a.val + a.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' k a := PolyAlg.ext (by
    change (Int.negSucc k) • a.val = -(((k + 1 : ℕ) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel a := PolyAlg.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := PolyAlg.ext (sub_eq_add_neg a.val b.val)
  add_comm a b := PolyAlg.ext (add_comm a.val b.val)
  left_distrib a b c := PolyAlg.ext (polyMul_add a.val b.val c.val)
  right_distrib a b c := PolyAlg.ext (add_polyMul a.val b.val c.val)
  zero_mul a := PolyAlg.ext (zero_polyMul a.val); mul_zero a := PolyAlg.ext (polyMul_zero a.val)
  mul_assoc a b c := PolyAlg.ext (polyMul_assoc a.val b.val c.val)
  one_mul a := PolyAlg.ext (polyOne_polyMul a.val); mul_one a := PolyAlg.ext (polyMul_polyOne a.val)
  mul_comm a b := PolyAlg.ext (polyMul_comm a.val b.val)
private def complexToPolyAlg (n : ℕ) : ℂ →+* PolyAlg n where
  toFun z := ⟨z • polyOne n⟩
  map_one' := PolyAlg.ext (one_smul ℂ _)
  map_mul' z w := PolyAlg.ext (by
    change (z * w) • polyOne n = polyMul (z • polyOne n) (w • polyOne n)
    rw [smul_polyMul, polyMul_smul, polyMul_polyOne, smul_smul])
  map_zero' := PolyAlg.ext (zero_smul ℂ _)
  map_add' z w := PolyAlg.ext (add_smul z w (polyOne n))
private def realToPolyAlg (n : ℕ) : ℝ →+* PolyAlg n :=
  (complexToPolyAlg n).comp Complex.ofRealHom
private def liftGen (n ρ : ℕ) : HalfCoord n ρ → SobolevPoly n
  | .hcZero => Finsupp.single {0} 1
  | .hcRe a => Finsupp.single {a.1} ((2 : ℂ)⁻¹) + Finsupp.single {-a.1} ((2 : ℂ)⁻¹)
  | .hcIm a => Finsupp.single {a.1} (-(Complex.I / 2)) + Finsupp.single {-a.1} (Complex.I / 2)
private def liftRealHom (n ρ : ℕ) : MvPolynomial (HalfCoord n ρ) ℝ →+* PolyAlg n :=
  MvPolynomial.eval₂Hom (realToPolyAlg n) (fun i ↦ ⟨liftGen n ρ i⟩)
private def liftComplexHom (n ρ : ℕ) : MvPolynomial (HalfCoord n ρ) ℂ →+* PolyAlg n :=
  MvPolynomial.eval₂Hom (complexToPolyAlg n) (fun i ↦ ⟨liftGen n ρ i⟩)
private def liftRealPoly (n ρ : ℕ) (P : MvPolynomial (HalfCoord n ρ) ℝ) : SobolevPoly n :=
  (liftRealHom n ρ P).val
private def liftComplexPoly (n ρ : ℕ) (P : MvPolynomial (HalfCoord n ρ) ℂ) : SobolevPoly n :=
  (liftComplexHom n ρ P).val

private lemma liftRealPoly_zero (n ρ : ℕ) : liftRealPoly n ρ 0 = 0 := by
  rw [liftRealPoly, map_zero]; rfl
private lemma liftRealPoly_one (n ρ : ℕ) : liftRealPoly n ρ 1 = polyOne n := by
  rw [liftRealPoly, map_one]; rfl
private lemma liftRealPoly_C (n ρ : ℕ) (r : ℝ) :
    liftRealPoly n ρ (MvPolynomial.C r) = (r : ℂ) • polyOne n := by
  simp [liftRealPoly, liftRealHom, realToPolyAlg, complexToPolyAlg]
private lemma liftRealPoly_X (n ρ : ℕ) (i : HalfCoord n ρ) :
    liftRealPoly n ρ (MvPolynomial.X i) = liftGen n ρ i := by simp [liftRealPoly, liftRealHom]
private lemma liftRealPoly_add (n ρ : ℕ) (P Q : MvPolynomial (HalfCoord n ρ) ℝ) :
    liftRealPoly n ρ (P + Q) = liftRealPoly n ρ P + liftRealPoly n ρ Q := by
  simp [liftRealPoly]; rfl
private lemma liftRealPoly_sub (n ρ : ℕ) (P Q : MvPolynomial (HalfCoord n ρ) ℝ) :
    liftRealPoly n ρ (P - Q) = liftRealPoly n ρ P - liftRealPoly n ρ Q := by
  simp [liftRealPoly]; rfl
private lemma liftRealPoly_mul (n ρ : ℕ) (P Q : MvPolynomial (HalfCoord n ρ) ℝ) :
    liftRealPoly n ρ (P * Q) = polyMul (liftRealPoly n ρ P) (liftRealPoly n ρ Q) := by
  simp [liftRealPoly]; rfl
private lemma liftRealPoly_sq (n ρ : ℕ) (P : MvPolynomial (HalfCoord n ρ) ℝ) :
    liftRealPoly n ρ (P ^ 2) = polyMul (liftRealPoly n ρ P) (liftRealPoly n ρ P) := by
  rw [sq, liftRealPoly_mul]
private lemma liftRealPoly_sum {n ρ : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → MvPolynomial (HalfCoord n ρ) ℝ) :
    liftRealPoly n ρ (∑ i ∈ s, F i) = ∑ i ∈ s, liftRealPoly n ρ (F i) := by
  classical induction s using Finset.induction_on with
  | empty => simp [liftRealPoly_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, liftRealPoly_add, ih]

private lemma liftComplexPoly_zero (n ρ : ℕ) : liftComplexPoly n ρ 0 = 0 := by
  rw [liftComplexPoly, map_zero]; rfl
private lemma liftComplexPoly_one (n ρ : ℕ) : liftComplexPoly n ρ 1 = polyOne n := by
  rw [liftComplexPoly, map_one]; rfl
private lemma liftComplexPoly_C (n ρ : ℕ) (z : ℂ) :
    liftComplexPoly n ρ (MvPolynomial.C z) = z • polyOne n := by
  simp [liftComplexPoly, liftComplexHom, complexToPolyAlg]
private lemma liftComplexPoly_X (n ρ : ℕ) (i : HalfCoord n ρ) :
    liftComplexPoly n ρ (MvPolynomial.X i) = liftGen n ρ i := by
  simp [liftComplexPoly, liftComplexHom]
private lemma liftComplexPoly_add (n ρ : ℕ) (P Q : MvPolynomial (HalfCoord n ρ) ℂ) :
    liftComplexPoly n ρ (P + Q) = liftComplexPoly n ρ P + liftComplexPoly n ρ Q := by
  simp [liftComplexPoly]; rfl
private lemma liftComplexPoly_sub (n ρ : ℕ) (P Q : MvPolynomial (HalfCoord n ρ) ℂ) :
    liftComplexPoly n ρ (P - Q) = liftComplexPoly n ρ P - liftComplexPoly n ρ Q := by
  simp [liftComplexPoly]; rfl
private lemma liftComplexPoly_mul (n ρ : ℕ) (P Q : MvPolynomial (HalfCoord n ρ) ℂ) :
    liftComplexPoly n ρ (P * Q) = polyMul (liftComplexPoly n ρ P) (liftComplexPoly n ρ Q) := by
  simp [liftComplexPoly]; rfl
private lemma liftComplexPoly_sum {n ρ : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → MvPolynomial (HalfCoord n ρ) ℂ) :
    liftComplexPoly n ρ (∑ i ∈ s, F i) = ∑ i ∈ s, liftComplexPoly n ρ (F i) := by
  classical induction s using Finset.induction_on with
  | empty => simp [liftComplexPoly_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, liftComplexPoly_add, ih]

private lemma liftComplexPoly_map_ofReal (n ρ : ℕ) (P : MvPolynomial (HalfCoord n ρ) ℝ) :
    liftComplexPoly n ρ (MvPolynomial.map Complex.ofRealHom P) = liftRealPoly n ρ P := by
  have h : (liftComplexHom n ρ).comp (MvPolynomial.map Complex.ofRealHom) = liftRealHom n ρ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [liftComplexHom, liftRealHom, realToPolyAlg]
    · intro i; simp [liftComplexHom, liftRealHom]
  exact congrArg PolyAlg.val (RingHom.congr_fun h P)
private lemma isHermitianPoly_liftGen (n ρ : ℕ) (i : HalfCoord n ρ) :
    IsHermitianPoly (liftGen n ρ i) := by
  cases i with
  | hcZero => rw [isHermitianPoly_iff, liftGen, polyStar_single, map_one]; simp
  | hcRe a =>
    rw [isHermitianPoly_iff, liftGen, polyStar_add, polyStar_single, polyStar_single]
    simp only [Multiset.map_singleton, neg_neg, map_inv₀, map_ofNat]; exact add_comm _ _
  | hcIm a =>
    rw [isHermitianPoly_iff, liftGen, polyStar_add, polyStar_single, polyStar_single]
    simp only [Multiset.map_singleton, neg_neg, map_neg, map_div₀, Complex.conj_I, map_ofNat]
    rw [neg_div, neg_neg]; exact add_comm _ _
private lemma harmonicDegree_single_singleton_le {n ρ : ℕ} {v : Fin n → ℤ}
    (hv : v ∈ modeBoxInt n ρ) (z : ℂ) :
    SobolevPoly.harmonicDegree (Finsupp.single ({v} : Multiset (Fin n → ℤ)) z) ≤ ρ := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [SobolevPoly.harmonicDegree_single _ hz, harmonicDegree_singleton]
    exact Finset.sup_le fun j _ ↦ mem_modeBoxInt_iff.1 hv j
private lemma harmonicDegree_liftGen_le (n ρ : ℕ) (i : HalfCoord n ρ) :
    (liftGen n ρ i).harmonicDegree ≤ ρ := by
  cases i with
  | hcZero => exact harmonicDegree_single_singleton_le (zero_mem_modeBoxInt n ρ) 1
  | hcRe a =>
    have ha := (mem_posModeBox_iff.1 a.2).1
    exact (SobolevPoly.harmonicDegree_add_le _ _).trans (max_le
      (harmonicDegree_single_singleton_le ha _)
      (harmonicDegree_single_singleton_le (neg_mem_modeBoxInt_iff.2 ha) _))
  | hcIm a =>
    have ha := (mem_posModeBox_iff.1 a.2).1
    exact (SobolevPoly.harmonicDegree_add_le _ _).trans (max_le
      (harmonicDegree_single_singleton_le ha _)
      (harmonicDegree_single_singleton_le (neg_mem_modeBoxInt_iff.2 ha) _))
private lemma isHermitianPoly_liftRealPoly (n ρ : ℕ) (P : MvPolynomial (HalfCoord n ρ) ℝ) :
    IsHermitianPoly (liftRealPoly n ρ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [liftRealPoly_C]; exact isHermitianPoly_polyOne.smul_real r
  | add P Q ihP ihQ => rw [liftRealPoly_add]; exact ihP.add ihQ
  | mul_X P i ihP =>
    rw [liftRealPoly_mul, liftRealPoly_X]; exact ihP.polyMul (isHermitianPoly_liftGen n ρ i)
private lemma harmonicDegree_liftRealPoly_le (n ρ : ℕ) (P : MvPolynomial (HalfCoord n ρ) ℝ) :
    (liftRealPoly n ρ P).harmonicDegree ≤ ρ := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [liftRealPoly_C]; exact (SobolevPoly.harmonicDegree_smul_le _ _).trans (by simp)
  | add P Q ihP ihQ =>
    rw [liftRealPoly_add]; exact (SobolevPoly.harmonicDegree_add_le _ _).trans (max_le ihP ihQ)
  | mul_X P i ihP =>
    rw [liftRealPoly_mul, liftRealPoly_X]
    exact (harmonicDegree_polyMul_le _ _).trans (max_le ihP (harmonicDegree_liftGen_le n ρ i))
private def coordsOfLpReal (n ρ : ℕ) (c : LpReal n) : HalfCoord n ρ → ℝ
  | .hcZero => ((c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) 0).re
  | .hcRe a => ((c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a.1).re
  | .hcIm a => ((c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a.1).im
private lemma lpReal_coeff_zero_im (n : ℕ) (c : LpReal n) :
    ((c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) 0).im = 0 := by
  have h := c.coeff_neg_eq_star 0; rw [neg_zero, star_def] at h
  exact Complex.conj_eq_iff_im.1 h.symm
private lemma evalFourierPoly_liftGen (n ρ : ℕ) (i : HalfCoord n ρ) (c : LpReal n) :
    evalFourierPoly (liftGen n ρ i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
      (coordsOfLpReal n ρ c i : ℂ) := by
  cases i with
  | hcZero =>
    simp only [liftGen, coordsOfLpReal, evalFourierPoly_single, one_mul, fourierMonomial_singleton]
    exact Complex.ext (by simp) (by simp [lpReal_coeff_zero_im])
  | hcRe a =>
    simp only [liftGen, coordsOfLpReal, evalFourierPoly_add, evalFourierPoly_single,
      fourierMonomial_singleton, LpReal.coeff_neg_eq_star, star_def]
    set z : ℂ := (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a.1
    apply Complex.ext <;> simp [z]; ring
  | hcIm a =>
    simp only [liftGen, coordsOfLpReal, evalFourierPoly_add, evalFourierPoly_single,
      fourierMonomial_singleton, LpReal.coeff_neg_eq_star, star_def]
    set z : ℂ := (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a.1
    apply Complex.ext <;> simp [z]; ring
private lemma evalRealPoly_liftRealPoly (n ρ : ℕ) (P : MvPolynomial (HalfCoord n ρ) ℝ)
    (c : LpReal n) :
    evalRealPoly (liftRealPoly n ρ P) c = MvPolynomial.eval (coordsOfLpReal n ρ c) P := by
  suffices h : evalFourierPoly (liftRealPoly n ρ P) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
      (MvPolynomial.eval (coordsOfLpReal n ρ c) P : ℂ) by
    rw [evalRealPoly_def, h, Complex.ofReal_re]
  induction P using MvPolynomial.induction_on with
  | C r => rw [liftRealPoly_C, evalFourierPoly_smul, evalFourierPoly_polyOne, mul_one,
      MvPolynomial.eval_C]
  | add P Q ihP ihQ => simp [liftRealPoly_add, ihP, ihQ]
  | mul_X P i ihP =>
    rw [liftRealPoly_mul, liftRealPoly_X, evalFourierPoly_polyMul, ihP, evalFourierPoly_liftGen,
      map_mul, MvPolynomial.eval_X, Complex.ofReal_mul]

/-- The real polynomial generator `g_ρ` defining the truncated ellipsoid in half-box coordinates. -/
private def ellipsoidGenPoly (n m ρ : ℕ) : MvPolynomial (HalfCoord n ρ) ℝ :=
  1 - MvPolynomial.X .hcZero ^ 2 -
    ∑ a : {v : Fin n → ℤ // v ∈ posModeBox n ρ},
      MvPolynomial.C (2 * sobolevWeight n m a.1) *
        (MvPolynomial.X (.hcRe a) ^ 2 + MvPolynomial.X (.hcIm a) ^ 2)

private lemma liftRealPoly_reSq_add_imSq (n ρ : ℕ) (a : {v : Fin n → ℤ // v ∈ posModeBox n ρ}) :
    liftRealPoly n ρ (MvPolynomial.X (.hcRe a) ^ 2 + MvPolynomial.X (.hcIm a) ^ 2) =
      Finsupp.single ({a.1, -a.1} : Multiset (Fin n → ℤ)) 1 := by
  rw [liftRealPoly_add, liftRealPoly_sq, liftRealPoly_sq, liftRealPoly_X, liftRealPoly_X]
  simp only [liftGen, add_polyMul, polyMul_add, polyMul_single]
  have hswap : ({-a.1} : Multiset (Fin n → ℤ)) + {a.1} = {a.1, -a.1} := by
    simp only [Multiset.singleton_add, Multiset.insert_eq_cons]
    exact Multiset.cons_swap (-a.1) a.1 0
  have hpair : ({a.1} : Multiset (Fin n → ℤ)) + {-a.1} = {a.1, -a.1} := by
    simp only [Multiset.singleton_add, Multiset.insert_eq_cons]
  rw [hswap, hpair]; ext b; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
  split_ifs <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma liftRealPoly_ellipsoidGenPoly (n m ρ : ℕ) :
    liftRealPoly n ρ (ellipsoidGenPoly n m ρ) = truncNormPoly n m ρ := by
  rw [ellipsoidGenPoly, liftRealPoly_sub, liftRealPoly_sub, liftRealPoly_one, liftRealPoly_sq,
    liftRealPoly_X, liftRealPoly_sum, truncNormPoly_def]
  have hzero : polyMul (liftGen n ρ .hcZero) (liftGen n ρ .hcZero) =
      (sobolevWeight n m 0 : ℂ) • Finsupp.single ({0, -0} : Multiset (Fin n → ℤ)) 1 := by
    simp [liftGen, Multiset.singleton_add, Multiset.insert_eq_cons]
  have hsum :
      (∑ a : {v : Fin n → ℤ // v ∈ posModeBox n ρ},
          liftRealPoly n ρ (MvPolynomial.C (2 * sobolevWeight n m a.1) *
            (MvPolynomial.X (.hcRe a) ^ 2 + MvPolynomial.X (.hcIm a) ^ 2))) =
        ∑ a ∈ posModeBox n ρ,
          ((sobolevWeight n m a : ℂ) • Finsupp.single ({a, -a} : Multiset (Fin n → ℤ)) 1 +
            (sobolevWeight n m (-a) : ℂ) •
              Finsupp.single ({-a, -(-a)} : Multiset (Fin n → ℤ)) 1) := by
    rw [← Finset.sum_attach (posModeBox n ρ)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [liftRealPoly_mul, liftRealPoly_C, liftRealPoly_reSq_add_imSq, smul_polyMul,
      polyOne_polyMul, sobolevWeight_neg, neg_neg]
    have hsw : ({-a.1, a.1} : Multiset (Fin n → ℤ)) = {a.1, -a.1} := by
      simp only [Multiset.insert_eq_cons]; exact Multiset.cons_swap (-a.1) a.1 0
    rw [hsw, ← add_smul]; push_cast; rw [two_mul]
  rw [hzero, hsum, sub_sub, ← modeBoxInt_sum_partition
    (F := fun a ↦ (sobolevWeight n m a : ℂ) • Finsupp.single ({a, -a} : Multiset (Fin n → ℤ)) 1)]

private def embedCoordVal (n ρ : ℕ) (x : HalfCoord n ρ → ℝ) (a : Fin n → ℤ) : ℂ :=
  if a = 0 then (x .hcZero : ℂ)
  else if h : a ∈ posModeBox n ρ then ⟨x (.hcRe ⟨a, h⟩), x (.hcIm ⟨a, h⟩)⟩
  else if h' : -a ∈ posModeBox n ρ then ⟨x (.hcRe ⟨-a, h'⟩), -x (.hcIm ⟨-a, h'⟩)⟩
  else 0

private lemma embedCoordVal_notMem {n ρ : ℕ} (x : HalfCoord n ρ → ℝ) {a : Fin n → ℤ}
    (ha : a ∉ modeBoxInt n ρ) : embedCoordVal n ρ x a = 0 := by
  have h0 : a ≠ 0 := fun h ↦ ha (h ▸ zero_mem_modeBoxInt n ρ)
  have h1 : a ∉ posModeBox n ρ := fun h ↦ ha (mem_posModeBox_iff.1 h).1
  have h2 : -a ∉ posModeBox n ρ := fun h ↦ ha (neg_mem_modeBoxInt_iff.1 (mem_posModeBox_iff.1 h).1)
  simp [embedCoordVal, h0, h1, h2]

private lemma embedCoordVal_neg {n ρ : ℕ} (x : HalfCoord n ρ → ℝ) (a : Fin n → ℤ) :
    embedCoordVal n ρ x (-a) = star (embedCoordVal n ρ x a) := by
  by_cases h0 : a = 0
  · subst h0; simp [embedCoordVal]
  · have hn0 : -a ≠ 0 := neg_ne_zero.2 h0
    by_cases h1 : a ∈ posModeBox n ρ
    · have hn1 : -a ∉ posModeBox n ρ := neg_notMem_posModeBox h1
      have hnn : -(-a) ∈ posModeBox n ρ := by simpa using h1
      simp only [embedCoordVal, h0, hn0, h1, hn1, hnn, ↓reduceIte, ↓reduceDIte]
      apply Complex.ext <;> simp [neg_neg]
    · by_cases h2 : -a ∈ posModeBox n ρ
      · simp only [embedCoordVal, h0, hn0, h1, h2, ↓reduceIte, ↓reduceDIte]
        apply Complex.ext <;> simp
      · simp [embedCoordVal, h0, hn0, h1, h2]

private def embedCoords (n ρ : ℕ) (x : HalfCoord n ρ → ℝ) : LpReal n :=
  have hmem : Memℓp (embedCoordVal n ρ x) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    exact summable_of_ne_finset_zero (s := modeBoxInt n ρ) fun a ha ↦ by
      simp [embedCoordVal_notMem x ha]
  ⟨⟨embedCoordVal n ρ x, hmem⟩, (mem_lpRealSubmodule_iff n _).2 (embedCoordVal_neg x)⟩

private lemma embedCoords_apply (n ρ : ℕ) (x : HalfCoord n ρ → ℝ) (a : Fin n → ℤ) :
    (embedCoords n ρ x : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a = embedCoordVal n ρ x a := rfl

private lemma coordsOfLpReal_embedCoords (n ρ : ℕ) (x : HalfCoord n ρ → ℝ) :
    coordsOfLpReal n ρ (embedCoords n ρ x) = x := by
  ext i
  cases i with
  | hcZero => simp [coordsOfLpReal, embedCoords_apply, embedCoordVal]
  | hcRe a =>
    have h0 : a.1 ≠ 0 := fun h ↦ zero_notMem_posModeBox n ρ (h ▸ a.2)
    simp [coordsOfLpReal, embedCoords_apply, embedCoordVal, h0, a.2]
  | hcIm a =>
    have h0 : a.1 ≠ 0 := fun h ↦ zero_notMem_posModeBox n ρ (h ▸ a.2)
    simp [coordsOfLpReal, embedCoords_apply, embedCoordVal, h0, a.2]

private lemma embedCoords_coordsOfLpReal (n ρ : ℕ) (c : LpReal n) :
    embedCoords n ρ (coordsOfLpReal n ρ c) = truncModeLpReal n ρ c := by
  apply Subtype.ext; ext a
  rw [embedCoords_apply, truncModeLpReal_apply]
  by_cases ha : a ∈ modeBoxInt n ρ
  · rw [ite_eq_left ha]
    by_cases h0 : a = 0
    · subst h0; simp only [embedCoordVal, ↓reduceIte, coordsOfLpReal]
      exact Complex.ext rfl (by simp [lpReal_coeff_zero_im])
    · rcases isPosMode_or_neg h0 with hp | hnp
      · have h1 : a ∈ posModeBox n ρ := mem_posModeBox_iff.2 ⟨ha, hp⟩
        simp only [embedCoordVal, h0, h1, ↓reduceIte, ↓reduceDIte, coordsOfLpReal]
      · have h2 : -a ∈ posModeBox n ρ := mem_posModeBox_iff.2 ⟨neg_mem_modeBoxInt_iff.2 ha, hnp⟩
        have h1 : a ∉ posModeBox n ρ := fun h ↦ isPosMode_neg_not (mem_posModeBox_iff.1 h).2 hnp
        simp only [embedCoordVal, h0, h1, h2, ↓reduceIte, ↓reduceDIte, coordsOfLpReal]
        have hc := c.coeff_neg_eq_star (-a); rw [neg_neg] at hc; rw [hc]
        apply Complex.ext <;> simp
  · rw [ite_eq_right ha, embedCoordVal_notMem _ ha]

private lemma continuous_embedCoordVal (n ρ : ℕ) (a : Fin n → ℤ) :
    Continuous (fun x : HalfCoord n ρ → ℝ ↦ embedCoordVal n ρ x a) := by
  by_cases h0 : a = 0
  · subst h0
    have heq : (fun x : HalfCoord n ρ → ℝ ↦ embedCoordVal n ρ x 0) = fun x ↦ (x .hcZero : ℂ) :=
      funext fun x ↦ by simp [embedCoordVal]
    rw [heq]; exact Complex.continuous_ofReal.comp (continuous_apply HalfCoord.hcZero)
  · by_cases h1 : a ∈ posModeBox n ρ
    · have heq : (fun x : HalfCoord n ρ → ℝ ↦ embedCoordVal n ρ x a) =
          fun x ↦ (x (.hcRe ⟨a, h1⟩) : ℂ) + Complex.I * (x (.hcIm ⟨a, h1⟩) : ℂ) :=
        funext fun x ↦ by
          simp only [embedCoordVal, h0, h1, ↓reduceIte, ↓reduceDIte]; apply Complex.ext <;> simp
      rw [heq]
      exact (Complex.continuous_ofReal.comp (continuous_apply (HalfCoord.hcRe ⟨a, h1⟩))).add
        (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_apply (HalfCoord.hcIm ⟨a, h1⟩))))
    · by_cases h2 : -a ∈ posModeBox n ρ
      · have heq : (fun x : HalfCoord n ρ → ℝ ↦ embedCoordVal n ρ x a) =
            fun x ↦ (x (.hcRe ⟨-a, h2⟩) : ℂ) - Complex.I * (x (.hcIm ⟨-a, h2⟩) : ℂ) :=
          funext fun x ↦ by
            simp only [embedCoordVal, h0, h1, h2, ↓reduceIte, ↓reduceDIte]
            apply Complex.ext <;> simp
        rw [heq]
        exact (Complex.continuous_ofReal.comp (continuous_apply (HalfCoord.hcRe ⟨-a, h2⟩))).sub
          (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_apply (HalfCoord.hcIm ⟨-a, h2⟩))))
      · have heq : (fun x : HalfCoord n ρ → ℝ ↦ embedCoordVal n ρ x a) = fun _ ↦ 0 :=
          funext fun x ↦ by simp [embedCoordVal, h0, h1, h2]
        rw [heq]; exact continuous_const

private lemma continuous_embedCoords (n ρ : ℕ) : Continuous (embedCoords n ρ) := by
  rw [continuous_induced_rng]
  have heq : (fun x : HalfCoord n ρ → ℝ ↦ (embedCoords n ρ x : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) =
      fun x ↦ ∑ a ∈ modeBoxInt n ρ, embedCoordVal n ρ x a • lp.single 2 a (1 : ℂ) := by
    ext x b
    rw [embedCoords_apply, lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
    by_cases hb : b ∈ modeBoxInt n ρ
    · rw [Finset.sum_eq_single b]
      · simp
      · intro a _ hab; simp [Ne.symm hab]
      · intro h; exact absurd hb h
    · rw [Finset.sum_eq_zero]
      · exact embedCoordVal_notMem x hb
      · intro a ha; simp [show b ≠ a from fun h ↦ hb (h ▸ ha)]
  change Continuous (fun x : HalfCoord n ρ → ℝ ↦
    (embedCoords n ρ x : lp (fun _ : Fin n → ℤ ↦ ℂ) 2))
  rw [heq]
  exact continuous_finsetSum (modeBoxInt n ρ) fun a _ ↦
    (continuous_embedCoordVal n ρ a).smul continuous_const

private lemma embedCoords_mem_fourierEllipsoidReal {n m ρ : ℕ} {x : HalfCoord n ρ → ℝ}
    (hx : 0 ≤ MvPolynomial.eval x (ellipsoidGenPoly n m ρ)) :
    embedCoords n ρ x ∈ fourierEllipsoidReal n m := by
  rw [mem_fourierEllipsoidReal_iff, mem_fourierEllipsoid_iff_summable]
  have hzero : ∀ a ∉ modeBoxInt n ρ,
      sobolevWeight n m a *
        ‖(embedCoords n ρ x : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a‖ ^ 2 = 0 := fun a ha ↦ by
    simp [embedCoords_apply, embedCoordVal_notMem x ha]
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  have heval : MvPolynomial.eval x (ellipsoidGenPoly n m ρ) =
      1 - ∑ a ∈ modeBoxInt n ρ, sobolevWeight n m a *
        ‖(embedCoords n ρ x : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a‖ ^ 2 := by
    conv_lhs => rw [← coordsOfLpReal_embedCoords n ρ x]
    rw [← evalRealPoly_liftRealPoly, liftRealPoly_ellipsoidGenPoly, evalRealPoly_truncNormPoly]
  linarith

private lemma isArchimedean_ellipsoidQuadModule (n m ρ : ℕ) :
    (AddSubmonoid.quadraticModuleClosure
      {ellipsoidGenPoly n m ρ}).IsArchimedeanQuadraticModule := by
  let M := AddSubmonoid.quadraticModuleClosure {ellipsoidGenPoly n m ρ}
  have hQM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure _
  rw [AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq]
  refine ⟨hQM, 1, ?_⟩
  have hdecomp :
      ((1 : ℕ) : MvPolynomial (HalfCoord n ρ) ℝ) - ∑ i : HalfCoord n ρ, MvPolynomial.X i ^ 2 =
        ellipsoidGenPoly n m ρ +
          ∑ a : {v : Fin n → ℤ // v ∈ posModeBox n ρ},
            ((MvPolynomial.C (Real.sqrt (2 * sobolevWeight n m a.1 - 1)) *
                MvPolynomial.X (HalfCoord.hcRe a)) ^ 2 +
              (MvPolynomial.C (Real.sqrt (2 * sobolevWeight n m a.1 - 1)) *
                MvPolynomial.X (HalfCoord.hcIm a)) ^ 2) := by
    rw [Nat.cast_one, sum_halfCoord, ellipsoidGenPoly]
    have hterm : ∀ a : {v : Fin n → ℤ // v ∈ posModeBox n ρ},
        (MvPolynomial.C (Real.sqrt (2 * sobolevWeight n m a.1 - 1)) *
            MvPolynomial.X (HalfCoord.hcRe a)) ^ 2 +
          (MvPolynomial.C (Real.sqrt (2 * sobolevWeight n m a.1 - 1)) *
            MvPolynomial.X (HalfCoord.hcIm a)) ^ 2 =
          MvPolynomial.C (2 * sobolevWeight n m a.1) *
            (MvPolynomial.X (HalfCoord.hcRe a) ^ 2 + MvPolynomial.X (HalfCoord.hcIm a) ^ 2) -
          (MvPolynomial.X (HalfCoord.hcRe a) ^ 2 + MvPolynomial.X (HalfCoord.hcIm a) ^ 2) := by
      intro a
      have hnn : 0 ≤ 2 * sobolevWeight n m a.1 - 1 := by linarith [one_le_sobolevWeight n m a.1]
      rw [mul_pow, mul_pow, ← map_pow, Real.sq_sqrt hnn, ← mul_add, map_sub, map_one, sub_mul,
        one_mul]
    simp_rw [hterm, Finset.sum_sub_distrib]; ring
  rw [hdecomp]
  refine M.add_mem (AddSubmonoid.subset_quadraticModuleClosure _ (Set.mem_singleton _))
    (M.sum_mem fun a _ ↦ M.add_mem (hQM.sq_mem _) (hQM.sq_mem _))

private lemma embedCoords_image_basicClosedSet_eq (n m ρ : ℕ) :
    embedCoords n ρ ''
      MvPolynomial.basicClosedSet
        (AddSubmonoid.quadraticModuleClosure {ellipsoidGenPoly n m ρ} :
          Set (MvPolynomial (HalfCoord n ρ) ℝ)) =
      truncModeLpReal n ρ '' fourierEllipsoidReal n m := by
  rw [MvPolynomial.basicClosedSet_quadraticModuleClosure]
  ext c; constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨embedCoords n ρ x,
      embedCoords_mem_fourierEllipsoidReal (hx _ (Set.mem_singleton _)), ?_⟩
    rw [← embedCoords_coordsOfLpReal, coordsOfLpReal_embedCoords]
  · rintro ⟨c₀, hc₀, rfl⟩
    refine ⟨coordsOfLpReal n ρ c₀, fun f hf ↦ ?_, embedCoords_coordsOfLpReal n ρ c₀⟩
    rcases Set.mem_singleton_iff.1 hf with rfl
    rw [← evalRealPoly_liftRealPoly, liftRealPoly_ellipsoidGenPoly]
    exact evalRealPoly_truncNormPoly_nonneg hc₀

theorem isCompact_truncModeLpReal_image (n m ρ : ℕ) :
    IsCompact (truncModeLpReal n ρ '' fourierEllipsoidReal n m) := by
  rw [← embedCoords_image_basicClosedSet_eq n m ρ]
  exact (isArchimedean_ellipsoidQuadModule n m ρ).isCompact_basicClosedSet.image
    (continuous_embedCoords n ρ)

private def coordComplexPoly (n ρ : ℕ) (v : Fin n → ℤ) : MvPolynomial (HalfCoord n ρ) ℂ :=
  if v = 0 then MvPolynomial.X .hcZero
  else if h : v ∈ posModeBox n ρ then
    MvPolynomial.X (.hcRe ⟨v, h⟩) + MvPolynomial.C Complex.I * MvPolynomial.X (.hcIm ⟨v, h⟩)
  else if h' : -v ∈ posModeBox n ρ then
    MvPolynomial.X (.hcRe ⟨-v, h'⟩) - MvPolynomial.C Complex.I * MvPolynomial.X (.hcIm ⟨-v, h'⟩)
  else 0

private lemma liftComplexPoly_coordComplexPoly {n ρ : ℕ} {v : Fin n → ℤ}
    (hv : v ∈ modeBoxInt n ρ) :
    liftComplexPoly n ρ (coordComplexPoly n ρ v) = Finsupp.single {v} 1 := by
  by_cases h0 : v = 0
  · subst h0; simp [coordComplexPoly, liftComplexPoly_X, liftGen]
  · by_cases h1 : v ∈ posModeBox n ρ
    · have hdef : coordComplexPoly n ρ v =
          MvPolynomial.X (.hcRe ⟨v, h1⟩) +
            MvPolynomial.C Complex.I * MvPolynomial.X (.hcIm ⟨v, h1⟩) := by
        simp [coordComplexPoly, h0, h1]
      rw [hdef, liftComplexPoly_add, liftComplexPoly_mul, liftComplexPoly_C, liftComplexPoly_X,
        liftComplexPoly_X, smul_polyMul, polyOne_polyMul, liftGen, liftGen, smul_add,
        Finsupp.smul_single, Finsupp.smul_single]
      ext a; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> ring_nf <;> simp [Complex.I_sq]; ring
    · have h2 : -v ∈ posModeBox n ρ := by
        rw [mem_posModeBox_iff]
        refine ⟨neg_mem_modeBoxInt_iff.2 hv, ?_⟩
        rcases isPosMode_or_neg h0 with hp | hnp
        · exact absurd (mem_posModeBox_iff.2 ⟨hv, hp⟩) h1
        · exact hnp
      have hdef : coordComplexPoly n ρ v =
          MvPolynomial.X (.hcRe ⟨-v, h2⟩) -
            MvPolynomial.C Complex.I * MvPolynomial.X (.hcIm ⟨-v, h2⟩) := by
        simp [coordComplexPoly, h0, h1, h2]
      rw [hdef, liftComplexPoly_sub, liftComplexPoly_mul, liftComplexPoly_C, liftComplexPoly_X,
        liftComplexPoly_X, smul_polyMul, polyOne_polyMul, liftGen, liftGen, smul_add,
        Finsupp.smul_single, Finsupp.smul_single, neg_neg]
      ext a
      simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> ring_nf <;> simp [Complex.I_sq]; ring

private def mvPolyMapReal {σ : Type*} (f : ℂ → ℝ) (Q : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ Q.support, MvPolynomial.monomial d (f (Q.coeff d))

private lemma mvPolyMapReal_coeff {σ : Type*} (f : ℂ → ℝ) (hf0 : f 0 = 0)
    (Q : MvPolynomial σ ℂ) (d : σ →₀ ℕ) : (mvPolyMapReal f Q).coeff d = f (Q.coeff d) := by
  classical
  rw [mvPolyMapReal, AddMonoidAlgebra.coeff_sum]
  have hsum : (∑ i ∈ Q.support, ((MvPolynomial.monomial i) (f (Q.coeff i))).coeff) d =
      ∑ i ∈ Q.support, ((MvPolynomial.monomial i) (f (Q.coeff i))).coeff d := by simp
  rw [hsum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hd : d ∈ Q.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro e _ hed; simp [hed]
    · intro h; exact absurd hd h
  · rw [Finset.sum_eq_zero]
    · have h0 : Q.coeff d = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hd
      rw [h0, hf0]
    · intro e he; simp [show e ≠ d from fun h ↦ hd (h ▸ he)]

private lemma mvPoly_eq_re_add_I_mul_im {σ : Type*} (Q : MvPolynomial σ ℂ) :
    Q = MvPolynomial.map Complex.ofRealHom (mvPolyMapReal Complex.re Q) +
      MvPolynomial.C Complex.I *
        MvPolynomial.map Complex.ofRealHom (mvPolyMapReal Complex.im Q) := by
  apply MvPolynomial.ext; intro d
  rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_map, MvPolynomial.coeff_map,
    mvPolyMapReal_coeff Complex.re Complex.zero_re Q d,
    mvPolyMapReal_coeff Complex.im Complex.zero_im Q d]
  change Q.coeff d = (Q.coeff d).re + Complex.I * (Q.coeff d).im
  exact (Complex.re_add_im (Q.coeff d)).symm.trans (by ring)

private def toComplexMvPoly (n ρ : ℕ) (p : SobolevPoly n) : MvPolynomial (HalfCoord n ρ) ℂ :=
  ∑ a ∈ p.support, MvPolynomial.C (p a) * (a.map (coordComplexPoly n ρ)).prod

private lemma liftComplexPoly_toComplexMvPoly {n ρ : ℕ} {p : SobolevPoly n}
    (hpρ : p.harmonicDegree ≤ ρ) : liftComplexPoly n ρ (toComplexMvPoly n ρ p) = p := by
  have hmon : ∀ a : Multiset (Fin n → ℤ), harmonicDegree a ≤ ρ →
      liftComplexPoly n ρ (a.map (coordComplexPoly n ρ)).prod = Finsupp.single a 1 := by
    intro a ha
    induction a using Multiset.induction_on with
    | empty => simp [liftComplexPoly_one, polyOne_def]
    | cons v a ih =>
      have hv : v ∈ modeBoxInt n ρ :=
        mem_modeBoxInt_iff.2 fun i ↦
          (natAbs_le_harmonicDegree (Multiset.mem_cons_self v a) i).trans ha
      have ha' : harmonicDegree a ≤ ρ := harmonicDegree_le_iff.2 fun w hw ↦
        harmonicDegree_le_iff.1 ha w (Multiset.mem_cons_of_mem hw)
      rw [Multiset.map_cons, Multiset.prod_cons, liftComplexPoly_mul,
        liftComplexPoly_coordComplexPoly hv, ih ha', polyMul_single, one_mul,
        Multiset.singleton_add]
  rw [toComplexMvPoly, liftComplexPoly_sum]
  have hsum : (∑ a ∈ p.support, liftComplexPoly n ρ
      (MvPolynomial.C (p a) * (a.map (coordComplexPoly n ρ)).prod)) =
      ∑ a ∈ p.support, Finsupp.single a (p a) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [liftComplexPoly_mul, liftComplexPoly_C,
      hmon a (SobolevPoly.harmonicDegree_le_iff.1 hpρ a ha), smul_polyMul, polyOne_polyMul]
    simp
  rw [hsum]; exact Finsupp.sum_single p

private lemma exists_realMvPoly_lift_eq {n ρ : ℕ} {p : SobolevPoly n}
    (hpH : IsHermitianPoly p) (hpρ : p.harmonicDegree ≤ ρ) :
    ∃ P : MvPolynomial (HalfCoord n ρ) ℝ, liftRealPoly n ρ P = p := by
  let Q := toComplexMvPoly n ρ p
  refine ⟨mvPolyMapReal Complex.re Q, ?_⟩
  have hp_eq : p = liftRealPoly n ρ (mvPolyMapReal Complex.re Q) +
      Complex.I • liftRealPoly n ρ (mvPolyMapReal Complex.im Q) := by
    rw [← liftComplexPoly_toComplexMvPoly hpρ]
    change liftComplexPoly n ρ Q = _
    conv_lhs => rw [mvPoly_eq_re_add_I_mul_im Q]
    rw [liftComplexPoly_add, liftComplexPoly_mul, liftComplexPoly_C,
      liftComplexPoly_map_ofReal, liftComplexPoly_map_ofReal, smul_polyMul, polyOne_polyMul]
  have hstar : polyStar p = liftRealPoly n ρ (mvPolyMapReal Complex.re Q) -
      Complex.I • liftRealPoly n ρ (mvPolyMapReal Complex.im Q) := by
    conv_lhs => rw [hp_eq]
    rw [polyStar_add, polyStar_smul, Complex.conj_I,
      isHermitianPoly_iff.1 (isHermitianPoly_liftRealPoly n ρ _),
      isHermitianPoly_iff.1 (isHermitianPoly_liftRealPoly n ρ _), neg_smul, sub_eq_add_neg]
  have hadd : p + p = liftRealPoly n ρ (mvPolyMapReal Complex.re Q) +
      liftRealPoly n ρ (mvPolyMapReal Complex.re Q) := by
    calc p + p = p + polyStar p := by rw [isHermitianPoly_iff.1 hpH]
      _ = _ := by rw [hstar, hp_eq]; abel
  ext a
  have ha := congrArg (fun f : SobolevPoly n ↦ f a) hadd
  simp only [Finsupp.coe_add, Pi.add_apply] at ha
  exact (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination ha)).symm

private lemma liftRealPoly_mem_quadModule_of_mem_closure {n m ρ : ℕ}
    {P : MvPolynomial (HalfCoord n ρ) ℝ}
    (hP : P ∈ AddSubmonoid.quadraticModuleClosure {ellipsoidGenPoly n m ρ}) :
    ∃ r : ℕ, liftRealPoly n ρ P ∈ quadModule n m r ρ := by
  rw [AddSubmonoid.quadraticModuleClosure_def] at hP
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hP
  · rintro Q (⟨a, rfl⟩ | ⟨a, g, hg, rfl⟩)
    · let q := liftRealPoly n ρ a
      refine ⟨q.algebraicDegree, hermitianSOS_subset_quadModule n m _ ρ ?_⟩
      have hH : polyStar q = q := isHermitianPoly_iff.1 (isHermitianPoly_liftRealPoly n ρ a)
      have hsq : liftRealPoly n ρ (a ^ 2) = polyMul (polyStar q) q := by
        rw [liftRealPoly_sq, hH]
      rw [hsq]
      exact polyMul_polyStar_self_mem_hermitianSOS
        (inPolySubspace_iff.2 ⟨le_rfl, harmonicDegree_liftRealPoly_le n ρ a⟩)
    · rcases Set.mem_singleton_iff.1 hg with rfl
      let q := liftRealPoly n ρ a
      refine ⟨q.algebraicDegree + 1, mem_quadModule_succ_iff.2
        ⟨0, zero_mem_hermitianSOS n _ ρ, polyMul (polyStar q) q,
          polyMul_polyStar_self_mem_hermitianSOS
            (inPolySubspace_iff.2 ⟨le_rfl, harmonicDegree_liftRealPoly_le n ρ a⟩), ?_⟩⟩
      rw [zero_add, liftRealPoly_mul, liftRealPoly_sq, liftRealPoly_ellipsoidGenPoly,
        isHermitianPoly_iff.1 (isHermitianPoly_liftRealPoly n ρ a)]
  · exact ⟨0, by rw [liftRealPoly_zero]; exact zero_mem_quadModule n m 0 ρ⟩
  · rintro P₁ P₂ _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩
    refine ⟨max r₁ r₂, ?_⟩
    rw [liftRealPoly_add]
    exact add_mem_quadModule (quadModule_mono (le_max_left r₁ r₂) le_rfl hr₁)
      (quadModule_mono (le_max_right r₁ r₂) le_rfl hr₂)

/-- **Putinar–Jacobi Positivstellensatz on `fourierEllipsoidReal n m`** (fixed harmonic degree
`ρ`): every strictly positive Hermitian polynomial of harmonic degree `≤ ρ` lies in
`quadModule n m r ρ` for some algebraic degree `r`. -/
theorem putinar_fourierEllipsoidReal {n m ρ : ℕ} {p : SobolevPoly n}
    (hpH : IsHermitianPoly p) (hpρ : p.harmonicDegree ≤ ρ)
    (hpos : ∀ c ∈ fourierEllipsoidReal n m, 0 < evalRealPoly p c) :
    ∃ r : ℕ, p ∈ quadModule n m r ρ := by
  obtain ⟨P, rfl⟩ := exists_realMvPoly_lift_eq hpH hpρ
  let M := AddSubmonoid.quadraticModuleClosure {ellipsoidGenPoly n m ρ}
  have hPpos : ∀ x ∈ MvPolynomial.basicClosedSet (M : Set (MvPolynomial (HalfCoord n ρ) ℝ)),
      0 < MvPolynomial.eval x P := by
    intro x hx
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure] at hx
    have hlt := hpos (embedCoords n ρ x)
      (embedCoords_mem_fourierEllipsoidReal (hx _ (Set.mem_singleton _)))
    rwa [evalRealPoly_liftRealPoly, coordsOfLpReal_embedCoords] at hlt
  exact liftRealPoly_mem_quadModule_of_mem_closure
    (MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule
      (isArchimedean_ellipsoidQuadModule n m ρ) hPpos)

/-- **Infinite-dimensional Putinar–Jacobi Positivstellensatz on `fourierEllipsoidReal n m`**:
every strictly positive Hermitian polynomial lies in `quadModuleInf n m`. -/
theorem putinar_fourierEllipsoidReal_inf {n m : ℕ} {p : SobolevPoly n}
    (hpH : IsHermitianPoly p)
    (hpos : ∀ c ∈ fourierEllipsoidReal n m, 0 < evalRealPoly p c) :
    p ∈ quadModuleInf n m := by
  obtain ⟨r, hr⟩ := putinar_fourierEllipsoidReal hpH le_rfl hpos
  exact mem_quadModuleInf_iff.2 ⟨r, p.harmonicDegree, hr⟩

/-- Nonnegativity of `y 0` from nonnegativity on `quadModule n m r ρ`. -/
theorem rieszEval_zero_re_nonneg_of_quadModule {n m r ρ : ℕ} {y : Multiset (Fin n → ℤ) → ℂ}
    (hQ : ∀ p ∈ quadModule n m r ρ, 0 ≤ (rieszEval y p).re) :
    0 ≤ (y 0).re := by
  simpa [polyOne_def] using hQ (polyOne n) (polyOne_mem_quadModule n m r ρ)

/-- For a fixed harmonic degree `ρ`, nonnegativity of `ℓ_y` on `⋃ r, quadModule n m r ρ` implies
nonnegativity of `(ℓ_y p).re` on all nonnegative Hermitian polynomials of harmonic degree `≤ ρ`. -/
theorem rieszEval_re_nonneg_of_nonneg_fixed_rho {n m ρ : ℕ} {y : Multiset (Fin n → ℤ) → ℂ}
    (hQ : ∀ r, ∀ p ∈ quadModule n m r ρ, 0 ≤ (rieszEval y p).re)
    {p : SobolevPoly n} (hpH : IsHermitianPoly p) (hpρ : p.harmonicDegree ≤ ρ)
    (hnn : ∀ c ∈ fourierEllipsoidReal n m, 0 ≤ evalRealPoly p c) :
    0 ≤ (rieszEval y p).re := by
  have hy0 : 0 ≤ (y 0).re := rieszEval_zero_re_nonneg_of_quadModule (hQ 0)
  by_contra hlt; push Not at hlt
  set ε : ℝ := -(rieszEval y p).re / (2 * ((y 0).re + 1))
  have hε : 0 < ε := div_pos (neg_pos.2 hlt) (by linarith)
  let pε : SobolevPoly n := p + (ε : ℂ) • polyOne n
  have hpεH : IsHermitianPoly pε := hpH.add (isHermitianPoly_polyOne.smul_real ε)
  have hpερ : pε.harmonicDegree ≤ ρ :=
    (SobolevPoly.harmonicDegree_add_le _ _).trans
      (max_le hpρ ((SobolevPoly.harmonicDegree_smul_le _ _).trans (by simp)))
  have hpεpos : ∀ c ∈ fourierEllipsoidReal n m, 0 < evalRealPoly pε c := fun c hc ↦ by
    rw [evalRealPoly_add, evalRealPoly_smul_real, evalRealPoly_polyOne, mul_one]
    linarith [hnn c hc]
  obtain ⟨r, hr⟩ := putinar_fourierEllipsoidReal hpεH hpερ hpεpos
  have hge := hQ r pε hr
  have hre : (rieszEval y pε).re = (rieszEval y p).re + ε * (y 0).re := by simp [pε, polyOne_def]
  rw [hre] at hge
  have hmul : ε * ((y 0).re + 1) = -(rieszEval y p).re / 2 := by dsimp only [ε]; field_simp
  nlinarith

/-- Nonnegativity of `ℓ_y` on `quadModuleInf n m` implies nonnegativity of `(ℓ_y p).re` on all
nonnegative Hermitian polynomials. -/
theorem rieszEval_re_nonneg_of_nonneg_inf {n m : ℕ} {y : Multiset (Fin n → ℤ) → ℂ}
    (hQ : ∀ p ∈ quadModuleInf n m, 0 ≤ (rieszEval y p).re)
    {p : SobolevPoly n} (hpH : IsHermitianPoly p)
    (hnn : ∀ c ∈ fourierEllipsoidReal n m, 0 ≤ evalRealPoly p c) :
    0 ≤ (rieszEval y p).re :=
  rieszEval_re_nonneg_of_nonneg_fixed_rho
    (fun r q hq ↦ hQ q (quadModule_subset_quadModuleInf n m r p.harmonicDegree hq))
    hpH le_rfl hnn

end PutinarJacobi

/-! ### 3. Cauchy–Schwarz and Archimedean Moment Bounds on `Q_{r,ρ}` -/

section MomentBounds

private lemma rieszEval_neg {n : ℕ} (y : Multiset (Fin n → ℤ) → ℂ) (p : SobolevPoly n) :
    rieszEval y (-p) = -rieszEval y p := by
  rw [← neg_one_smul ℂ p, rieszEval_smul, neg_one_mul]

private lemma rieszEval_sub {n : ℕ} (y : Multiset (Fin n → ℤ) → ℂ) (p q : SobolevPoly n) :
    rieszEval y (p - q) = rieszEval y p - rieszEval y q := by
  rw [sub_eq_add_neg, rieszEval_add, rieszEval_neg, ← sub_eq_add_neg]

private lemma polyMul_sos_pair_mem_hermitianSOS {n r ρ : ℕ} {s : SobolevPoly n}
    (hs : s ∈ hermitianSOS n r ρ) {v : Fin n → ℤ} (hv : v ∈ modeBoxInt n ρ) :
    polyMul s (Finsupp.single ({v, -v} : Multiset (Fin n → ℤ)) (1 : ℂ)) ∈
      hermitianSOS n (r + 1) ρ := by
  let w : SobolevPoly n := Finsupp.single {v} 1
  have hw_deg : inPolySubspace 1 ρ w := inPolySubspace_iff.2 ⟨by simp [w],
    harmonicDegree_single_singleton_le hv 1⟩
  have hpair : Finsupp.single ({v, -v} : Multiset (Fin n → ℤ)) (1 : ℂ) =
      polyMul (polyStar w) w := by
    rw [polyStar_single, map_one, polyMul_single, mul_one]; congr 1
    simp only [Multiset.map_singleton, Multiset.singleton_add, Multiset.insert_eq_cons]
    exact Multiset.cons_swap v (-v) 0
  rcases mem_hermitianSOS_iff.1 hs with ⟨k, q, hq, rfl⟩
  refine mem_hermitianSOS_iff.2 ⟨k, fun i ↦ polyMul (q i) w, fun i ↦
    inPolySubspace_iff.2 ⟨(algebraicDegree_polyMul_le _ _).trans
        (Nat.add_le_add (inPolySubspace_iff.1 (hq i)).1 (inPolySubspace_iff.1 hw_deg).1),
      (harmonicDegree_polyMul_le _ _).trans
        (max_le (inPolySubspace_iff.1 (hq i)).2 (inPolySubspace_iff.1 hw_deg).2)⟩, ?_⟩
  rw [sum_polyMul, hpair]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only
  rw [polyStar_polyMul, polyMul_assoc, polyMul_assoc, ← polyMul_assoc (q i) (polyStar w) w,
    polyMul_comm (q i) (polyStar w), polyMul_assoc]

private lemma re_symm_moment_le_zero {n m r ρ : ℕ} {y : Multiset (Fin n → ℤ) → ℂ}
    (hQ : ∀ p ∈ quadModule n m r ρ, 0 ≤ (rieszEval y p).re)
    {b : Multiset (Fin n → ℤ)} (hd : algebraicDegree b ≤ r) (hρ : harmonicDegree b ≤ ρ) :
    (y (b + b.map (-·))).re ≤ (y 0).re := by
  classical
  induction b using Multiset.induction_on with
  | empty => simp
  | cons v b ih =>
    have hb_deg : algebraicDegree b + 1 ≤ r := by simpa using hd
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
    have hb_deg' : algebraicDegree b ≤ r' := by omega
    have hv_box : v ∈ modeBoxInt n ρ :=
      mem_modeBoxInt_iff.2 fun i ↦
        (natAbs_le_harmonicDegree (Multiset.mem_cons_self v b) i).trans hρ
    have hb_hdeg : harmonicDegree b ≤ ρ := harmonicDegree_le_iff.2 fun w hw ↦
      harmonicDegree_le_iff.1 hρ w (Multiset.mem_cons_of_mem hw)
    let sb : SobolevPoly n := Finsupp.single b 1
    have hsb_sub : inPolySubspace r' ρ sb := inPolySubspace_iff.2
      ⟨by rw [SobolevPoly.algebraicDegree_single _ one_ne_zero]; exact hb_deg',
        by rw [SobolevPoly.harmonicDegree_single _ one_ne_zero]; exact hb_hdeg⟩
    let s₁ : SobolevPoly n := polyMul (polyStar sb) sb
    have hs₁ : s₁ ∈ hermitianSOS n r' ρ := polyMul_polyStar_self_mem_hermitianSOS hsb_sub
    have hs₁_eq : s₁ = Finsupp.single (b + b.map (-·)) 1 := by simp [s₁, sb, add_comm]
    let pairPoly : (Fin n → ℤ) → SobolevPoly n := fun u ↦
      Finsupp.single ({u, -u} : Multiset (Fin n → ℤ)) (1 : ℂ)
    let rem : SobolevPoly n :=
      ((sobolevWeight n m v - 1 : ℝ) : ℂ) • polyMul s₁ (pairPoly v) +
        ∑ u ∈ (modeBoxInt n ρ).erase v, (sobolevWeight n m u : ℂ) • polyMul s₁ (pairPoly u)
    have hrem : rem ∈ hermitianSOS n (r' + 1) ρ := add_mem_hermitianSOS
      (smul_mem_hermitianSOS (sub_nonneg.2 (one_le_sobolevWeight n m v))
        (polyMul_sos_pair_mem_hermitianSOS hs₁ hv_box))
      (sum_mem_hermitianSOS _ fun u hu ↦ smul_mem_hermitianSOS (sobolevWeight_nonneg n m u)
        (polyMul_sos_pair_mem_hermitianSOS hs₁ (Finset.mem_of_mem_erase hu)))
    have hmem : rem + polyMul s₁ (truncNormPoly n m ρ) ∈ quadModule n m (r' + 1) ρ :=
      mem_quadModule_succ_iff.2 ⟨rem, hrem, s₁, hs₁, rfl⟩
    have hid : rem + polyMul s₁ (truncNormPoly n m ρ) = s₁ - polyMul s₁ (pairPoly v) := by
      have hsplit : (∑ u ∈ modeBoxInt n ρ, (sobolevWeight n m u : ℂ) • pairPoly u) =
          (sobolevWeight n m v : ℂ) • pairPoly v +
            ∑ u ∈ (modeBoxInt n ρ).erase v, (sobolevWeight n m u : ℂ) • pairPoly u :=
        (Finset.add_sum_erase _ _ hv_box).symm
      rw [truncNormPoly_def]
      change rem + polyMul s₁ (polyOne n - ∑ u ∈ modeBoxInt n ρ,
        (sobolevWeight n m u : ℂ) • pairPoly u) = _
      rw [hsplit, sub_eq_add_neg, polyMul_add, polyMul_polyOne, ← neg_one_smul ℂ, polyMul_smul,
        neg_one_smul, polyMul_add, polyMul_smul, polyMul_sum]
      have hsum_smul : (∑ u ∈ (modeBoxInt n ρ).erase v,
          polyMul s₁ ((sobolevWeight n m u : ℂ) • pairPoly u)) =
          ∑ u ∈ (modeBoxInt n ρ).erase v, (sobolevWeight n m u : ℂ) • polyMul s₁ (pairPoly u) :=
        Finset.sum_congr rfl fun u _ ↦ polyMul_smul _ _ _
      rw [hsum_smul]
      have hwsub : ((sobolevWeight n m v - 1 : ℝ) : ℂ) • polyMul s₁ (pairPoly v) =
          (sobolevWeight n m v : ℂ) • polyMul s₁ (pairPoly v) - polyMul s₁ (pairPoly v) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      dsimp only [rem]; rw [hwsub]; abel
    have hstep := hQ _ hmem
    rw [hid, hs₁_eq, show pairPoly v = Finsupp.single ({v, -v} : Multiset (Fin n → ℤ)) 1 from rfl,
      polyMul_single, mul_one] at hstep
    have hidx : b + b.map (-·) + {v, -v} = (v ::ₘ b) + (v ::ₘ b).map (-·) := by
      ext x; simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; ring
    rw [hidx, rieszEval_sub, rieszEval_single, rieszEval_single, one_mul, one_mul,
      Complex.sub_re] at hstep
    have hih := ih (hb_deg'.trans (Nat.le_succ r')) hb_hdeg
    linarith

/-- **Cauchy–Schwarz / Archimedean moment bound**: for any Hermitian sequence `y` nonnegative on
`quadModule n m r ρ`, `‖y a‖ ≤ (y 0).re` whenever `algebraicDegree a ≤ 2 * r` and
`harmonicDegree a ≤ ρ`. -/
theorem norm_rieszEval_le_of_quadModule {n m r ρ : ℕ} {y : Multiset (Fin n → ℤ) → ℂ}
    (hy : IsHermitianSeq y)
    (hQ : ∀ p ∈ quadModule n m r ρ, 0 ≤ (rieszEval y p).re)
    {a : Multiset (Fin n → ℤ)} (hd : algebraicDegree a ≤ 2 * r) (hρ : harmonicDegree a ≤ ρ) :
    ‖y a‖ ≤ (y 0).re := by
  by_cases hya : y a = 0
  · rw [hya, norm_zero]; exact rieszEval_zero_re_nonneg_of_quadModule hQ
  · obtain ⟨l, hl⟩ := Quotient.exists_rep a
    have hl_eq : Multiset.ofList l = a := hl
    let b : Multiset (Fin n → ℤ) := Multiset.ofList (l.take r)
    let c : Multiset (Fin n → ℤ) := Multiset.ofList (l.drop r)
    have hbc : b + c = a := by
      rw [← hl_eq]
      change Multiset.ofList (l.take r) + Multiset.ofList (l.drop r) = Multiset.ofList l
      rw [Multiset.coe_add, List.take_append_drop]
    have hlen : l.length ≤ 2 * r := by
      rw [← hl_eq, algebraicDegree_def, Multiset.coe_card] at hd; exact hd
    have hb_deg : algebraicDegree b ≤ r := by simp [b, algebraicDegree_def]
    have hc_deg : algebraicDegree c ≤ r := by simp [c, algebraicDegree_def]; omega
    have hb_hdeg : harmonicDegree b ≤ ρ := by
      have h := harmonicDegree_add b c; rw [hbc] at h; exact (le_max_left _ _).trans (h ▸ hρ)
    have hc_hdeg : harmonicDegree c ≤ ρ := by
      have h := harmonicDegree_add b c; rw [hbc] at h; exact (le_max_right _ _).trans (h ▸ hρ)
    let z : ℂ := starRingEnd ℂ (y a) / (‖y a‖ : ℂ)
    have hnorm_pos : (0 : ℝ) < ‖y a‖ := norm_pos_iff.2 hya
    have hne : (‖y a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hnorm_pos.ne'
    have hznorm : starRingEnd ℂ z * z = 1 := by
      simp only [z, map_div₀, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply,
        div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← sq]
      rw [Complex.ofReal_pow, div_self (pow_ne_zero 2 hne)]
    have hzy : (z * y a).re = ‖y a‖ := by
      have h1 : z * y a = (‖y a‖ : ℂ) := by
        dsimp only [z]
        rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_right₀ _ hne]
      rw [h1, Complex.ofReal_re]
    let q₁ : SobolevPoly n := Finsupp.single (b.map (-·)) 1
    let q₂ : SobolevPoly n := Finsupp.single c z
    let q : SobolevPoly n := q₁ - q₂
    have hq_sub : inPolySubspace r ρ q := inPolySubspace_iff.2
      ⟨(SobolevPoly.algebraicDegree_sub_le _ _).trans (max_le
          (by rw [SobolevPoly.algebraicDegree_single _ one_ne_zero,
                algebraicDegree_map_neg]; exact hb_deg)
          (by by_cases hz : z = 0
              · simp [q₂, hz]
              · rw [SobolevPoly.algebraicDegree_single _ hz]; exact hc_deg)),
        (SobolevPoly.harmonicDegree_sub_le _ _).trans (max_le
          (by rw [SobolevPoly.harmonicDegree_single _ one_ne_zero,
                harmonicDegree_map_neg]; exact hb_hdeg)
          (by by_cases hz : z = 0
              · simp [q₂, hz]
              · rw [SobolevPoly.harmonicDegree_single _ hz]; exact hc_hdeg))⟩
    have hpos := hQ _ (hermitianSOS_subset_quadModule n m r ρ
      (polyMul_polyStar_self_mem_hermitianSOS hq_sub))
    have hmapneg : ∀ u : Multiset (Fin n → ℤ), (u.map (-·)).map (-·) = u := fun u ↦ by
      rw [Multiset.map_map,
        show ((fun x : Fin n → ℤ ↦ -x) ∘ fun x ↦ -x) = id from funext neg_neg, Multiset.map_id]
    have hexpand : polyMul (polyStar q) q =
        Finsupp.single (b + b.map (-·)) 1 + Finsupp.single (c + c.map (-·)) 1 -
          Finsupp.single (b + c) z - Finsupp.single ((b + c).map (-·)) (starRingEnd ℂ z) := by
      have hneg_mul : ∀ u v : SobolevPoly n, polyMul (-u) v = -polyMul u v := fun u v ↦ by
        rw [← neg_one_smul ℂ u, smul_polyMul, neg_one_smul]
      have hmul_neg : ∀ u v : SobolevPoly n, polyMul u (-v) = -polyMul u v := fun u v ↦ by
        rw [← neg_one_smul ℂ v, polyMul_smul, neg_one_smul]
      dsimp only [q]
      rw [polyStar_sub, sub_eq_add_neg, sub_eq_add_neg, add_polyMul, polyMul_add, polyMul_add,
        hneg_mul, hmul_neg, hmul_neg, hneg_mul, neg_neg]
      simp only [q₁, q₂, polyStar_single, map_one, polyMul_single, hmapneg, one_mul, mul_one,
        hznorm, add_comm (c.map (-·)) c, Multiset.map_add, add_comm (c.map (-·)) (b.map (-·))]
      abel
    rw [hexpand, rieszEval_sub, rieszEval_sub, rieszEval_add, rieszEval_single, rieszEval_single,
      rieszEval_single, rieszEval_single, one_mul, one_mul, hbc, isHermitianSeq_iff.1 hy a,
      ← map_mul, Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.conj_re, hzy] at hpos
    have hb_le := re_symm_moment_le_zero hQ hb_deg hb_hdeg
    have hc_le := re_symm_moment_le_zero hQ hc_deg hc_hdeg
    linarith

end MomentBounds

/-! ### 4. Riesz–Haviland Moment Representation Theorems on `fourierEllipsoidReal n m` -/

section RieszHaviland

private def monoRePoly {n : ℕ} (a : Multiset (Fin n → ℤ)) : SobolevPoly n :=
  ((2 : ℂ)⁻¹) • (Finsupp.single a 1 + polyStar (Finsupp.single a 1))
private def monoImPoly {n : ℕ} (a : Multiset (Fin n → ℤ)) : SobolevPoly n :=
  (-(Complex.I / 2)) • (Finsupp.single a 1 - polyStar (Finsupp.single a 1))
private lemma isHermitianPoly_monoRePoly {n : ℕ} (a : Multiset (Fin n → ℤ)) :
    IsHermitianPoly (monoRePoly a) := by
  rw [isHermitianPoly_iff, monoRePoly, polyStar_smul, polyStar_add, polyStar_polyStar,
    map_inv₀, map_ofNat, add_comm]
private lemma isHermitianPoly_monoImPoly {n : ℕ} (a : Multiset (Fin n → ℤ)) :
    IsHermitianPoly (monoImPoly a) := by
  rw [isHermitianPoly_iff, monoImPoly, polyStar_smul, polyStar_sub, polyStar_polyStar]
  simp only [map_neg, map_div₀, Complex.conj_I, map_ofNat]
  rw [neg_div, neg_neg, ← neg_sub (Finsupp.single a 1) (polyStar (Finsupp.single a 1)), smul_neg,
    ← neg_smul]
private lemma harmonicDegree_monoRePoly_le {n : ℕ} (a : Multiset (Fin n → ℤ)) :
    (monoRePoly a).harmonicDegree ≤ harmonicDegree a :=
  (SobolevPoly.harmonicDegree_smul_le _ _).trans
    ((SobolevPoly.harmonicDegree_add_le _ _).trans
      (max_le (by simp) (by rw [harmonicDegree_polyStar]; simp)))
private lemma harmonicDegree_monoImPoly_le {n : ℕ} (a : Multiset (Fin n → ℤ)) :
    (monoImPoly a).harmonicDegree ≤ harmonicDegree a :=
  (SobolevPoly.harmonicDegree_smul_le _ _).trans
    ((SobolevPoly.harmonicDegree_sub_le _ _).trans
      (max_le (by simp) (by rw [harmonicDegree_polyStar]; simp)))
private lemma evalFourierPoly_monoRePoly {n : ℕ} (a : Multiset (Fin n → ℤ)) (c : LpReal n) :
    evalFourierPoly (monoRePoly a) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
      ((fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)).re : ℂ) := by
  rw [monoRePoly, evalFourierPoly_smul, evalFourierPoly_add, evalFourierPoly_polyStar,
    evalFourierPoly_single, one_mul]
  set z : ℂ := fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
  apply Complex.ext <;> simp [z]; ring
private lemma evalFourierPoly_monoImPoly {n : ℕ} (a : Multiset (Fin n → ℤ)) (c : LpReal n) :
    evalFourierPoly (monoImPoly a) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
      ((fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)).im : ℂ) := by
  rw [monoImPoly, evalFourierPoly_smul, evalFourierPoly_sub, evalFourierPoly_polyStar,
    evalFourierPoly_single, one_mul]
  set z : ℂ := fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
  apply Complex.ext <;> simp [z]; ring
private lemma rieszEval_monoRePoly_re {n : ℕ} {y : Multiset (Fin n → ℤ) → ℂ}
    (hy : IsHermitianSeq y) (a : Multiset (Fin n → ℤ)) :
    (rieszEval y (monoRePoly a)).re = (y a).re := by
  rw [monoRePoly, rieszEval_smul, rieszEval_add, rieszEval_polyStar hy, rieszEval_single, one_mul]
  simp; ring
private lemma rieszEval_monoImPoly_re {n : ℕ} {y : Multiset (Fin n → ℤ) → ℂ}
    (hy : IsHermitianSeq y) (a : Multiset (Fin n → ℤ)) :
    (rieszEval y (monoImPoly a)).re = (y a).im := by
  rw [monoImPoly, rieszEval_smul, rieszEval_sub, rieszEval_polyStar hy, rieszEval_single, one_mul]
  simp; ring

private lemma fourierMonomial_truncModeLpReal {n ρ : ℕ} {a : Multiset (Fin n → ℤ)}
    (haρ : harmonicDegree a ≤ ρ) (c : LpReal n) :
    fourierMonomial a (truncModeLpReal n ρ c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
      fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons v a ih =>
    have hv_box : v ∈ modeBoxInt n ρ :=
      mem_modeBoxInt_iff.2 fun i ↦
        (natAbs_le_harmonicDegree (Multiset.mem_cons_self v a) i).trans haρ
    have ha' : harmonicDegree a ≤ ρ := harmonicDegree_le_iff.2 fun w hw ↦
      harmonicDegree_le_iff.1 haρ w (Multiset.mem_cons_of_mem hw)
    rw [fourierMonomial_cons, fourierMonomial_cons, truncModeLpReal_apply, ite_eq_left hv_box,
      ih ha']

private lemma evalRealPoly_truncModeLpReal {n ρ : ℕ} {p : SobolevPoly n}
    (hpρ : p.harmonicDegree ≤ ρ) (c : LpReal n) :
    evalRealPoly p (truncModeLpReal n ρ c) = evalRealPoly p c := by
  rw [evalRealPoly_def, evalRealPoly_def, evalFourierPoly_def, evalFourierPoly_def,
    Finsupp.sum, Finsupp.sum]
  congr 1
  exact Finset.sum_congr rfl fun a ha ↦ by
    rw [fourierMonomial_truncModeLpReal (SobolevPoly.harmonicDegree_le_iff.1 hpρ a ha)]

/-- Unified Riesz–Haviland construction on a compact subset `K ⊆ fourierEllipsoidReal n m`
equipped with a uniformly dense subalgebra of real-valued polynomial functions. -/
private lemma exists_measure_of_dense_polySubalgebra {n m : ℕ}
    {K : Set (LpReal n)} (hK_sub : K ⊆ fourierEllipsoidReal n m) (hK_comp : IsCompact K)
    {P : SobolevPoly n → Prop} (hP_one : P (polyOne n))
    (hP_add : ∀ {p q}, P p → P q → P (p + q))
    (hP_sub : ∀ {p q}, P p → P q → P (p - q))
    (hP_smul : ∀ (r : ℝ) {p}, P p → P ((r : ℂ) • p))
    (A : Subalgebra ℝ C(K, ℝ))
    (hA_rep : ∀ f ∈ A, ∃ p : SobolevPoly n, IsHermitianPoly p ∧ P p ∧
      ∀ c : K, f c = evalRealPoly p c.1)
    (hA_dense :
      let _ : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
      A.topologicalClosure = ⊤)
    {y : Multiset (Fin n → ℤ) → ℂ} (hy : IsHermitianSeq y)
    (hpos : ∀ {p : SobolevPoly n}, IsHermitianPoly p → P p →
      (∀ c ∈ K, 0 ≤ evalRealPoly p c) → 0 ≤ (rieszEval y p).re)
    (hA_mono : ∀ a : Multiset (Fin n → ℤ), P (monoRePoly a) → P (monoImPoly a) →
      (⟨fun c : K ↦ evalRealPoly (monoRePoly a) c.1,
        (continuous_evalRealPoly (monoRePoly a)).comp continuous_subtype_val⟩ : C(K, ℝ)) ∈ A ∧
      (⟨fun c : K ↦ evalRealPoly (monoImPoly a) c.1,
        (continuous_evalRealPoly (monoImPoly a)).comp continuous_subtype_val⟩ : C(K, ℝ)) ∈ A) :
    ∃ ν : Measure (LpReal n), IsFiniteMeasure ν ∧ ν (fourierEllipsoidReal n m)ᶜ = 0 ∧
      ∀ a : Multiset (Fin n → ℤ), P (monoRePoly a) → P (monoImPoly a) →
        y a = fourierMomentReal m ν a := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  have hy0 : 0 ≤ (y 0).re := by
    simpa [polyOne_def] using hpos isHermitianPoly_polyOne hP_one (fun c _ ↦ by simp)
  have hwell : ∀ {p q : SobolevPoly n}, IsHermitianPoly p → P p → IsHermitianPoly q → P q →
      (∀ c : K, evalRealPoly p c.1 = evalRealPoly q c.1) →
      (rieszEval y p).re = (rieszEval y q).re := fun hpH hpP hqH hqP heq ↦ by
    have h1 := hpos (hpH.sub hqH) (hP_sub hpP hqP) fun c hc ↦ by
      rw [evalRealPoly_sub, heq ⟨c, hc⟩, sub_self]
    have h2 := hpos (hqH.sub hpH) (hP_sub hqP hpP) fun c hc ↦ by
      rw [evalRealPoly_sub, heq ⟨c, hc⟩, sub_self]
    rw [rieszEval_sub, Complex.sub_re] at h1 h2; linarith
  have hbound : ∀ (f : C(K, ℝ)) {p : SobolevPoly n}, IsHermitianPoly p → P p →
      (∀ c : K, f c = evalRealPoly p c.1) → |(rieszEval y p).re| ≤ (y 0).re * ‖f‖ := by
    intro f p hpH hpP hf
    have h1 := hpos ((isHermitianPoly_polyOne.smul_real ‖f‖).sub hpH)
      (hP_sub (hP_smul ‖f‖ hP_one) hpP) fun c hc ↦ by
        rw [evalRealPoly_sub, evalRealPoly_smul_real, evalRealPoly_polyOne, mul_one, ← hf ⟨c, hc⟩]
        have hle := ContinuousMap.norm_coe_le_norm f ⟨c, hc⟩
        rw [Real.norm_eq_abs] at hle; linarith [le_abs_self (f ⟨c, hc⟩)]
    have h2 := hpos ((isHermitianPoly_polyOne.smul_real ‖f‖).add hpH)
      (hP_add (hP_smul ‖f‖ hP_one) hpP) fun c hc ↦ by
        rw [evalRealPoly_add, evalRealPoly_smul_real, evalRealPoly_polyOne, mul_one, ← hf ⟨c, hc⟩]
        have hle := ContinuousMap.norm_coe_le_norm f ⟨c, hc⟩
        rw [Real.norm_eq_abs] at hle; linarith [neg_abs_le (f ⟨c, hc⟩)]
    rw [rieszEval_sub, rieszEval_smul, polyOne_def, rieszEval_single, one_mul, Complex.sub_re,
      Complex.re_ofReal_mul] at h1
    rw [rieszEval_add, rieszEval_smul, polyOne_def, rieszEval_single, one_mul, Complex.add_re,
      Complex.re_ofReal_mul] at h2
    rw [abs_le]; constructor <;> linarith
  let repPoly : A.toSubmodule → SobolevPoly n := fun g ↦ (hA_rep g.1 g.2).choose
  have hrep_spec (g : A.toSubmodule) :
      IsHermitianPoly (repPoly g) ∧ P (repPoly g) ∧
        ∀ c : K, g.1 c = evalRealPoly (repPoly g) c.1 := (hA_rep g.1 g.2).choose_spec
  have hpsi_val (g : A.toSubmodule) {p : SobolevPoly n} (hpH : IsHermitianPoly p) (hpP : P p)
      (hg : ∀ c : K, g.1 c = evalRealPoly p c.1) :
      (rieszEval y (repPoly g)).re = (rieszEval y p).re :=
    hwell (hrep_spec g).1 (hrep_spec g).2.1 hpH hpP fun c ↦ by rw [← (hrep_spec g).2.2 c, hg c]
  let ψLin : A.toSubmodule →ₗ[ℝ] ℝ :=
    { toFun := fun g ↦ (rieszEval y (repPoly g)).re
      map_add' := fun g₁ g₂ ↦ by
        rw [hpsi_val (g₁ + g₂) ((hrep_spec g₁).1.add (hrep_spec g₂).1)
          (hP_add (hrep_spec g₁).2.1 (hrep_spec g₂).2.1) fun c ↦ by
            simp [(hrep_spec g₁).2.2 c, (hrep_spec g₂).2.2 c]]
        simp
      map_smul' := fun r g ↦ by
        rw [hpsi_val (r • g) ((hrep_spec g).1.smul_real r) (hP_smul r (hrep_spec g).2.1) fun c ↦ by
          change r * g.1 c = evalRealPoly ((r : ℂ) • repPoly g) c.1
          rw [evalRealPoly_smul_real, (hrep_spec g).2.2 c]]
        rw [rieszEval_smul, Complex.re_ofReal_mul]; rfl }
  let ψ : StrongDual ℝ A.toSubmodule :=
    LinearMap.mkContinuous ψLin (y 0).re fun g ↦ by
      rw [Real.norm_eq_abs]
      exact hbound g.1 (hrep_spec g).1 (hrep_spec g).2.1 (hrep_spec g).2.2
  obtain ⟨φ, hφ_ext, hφ_norm⟩ := exists_extension_norm_eq A.toSubmodule ψ
  have hφ_le : ‖φ‖ ≤ (y 0).re := by rw [hφ_norm]; exact LinearMap.mkContinuous_norm_le _ hy0 _
  have hφ_one : φ 1 = (y 0).re := by
    have h := hφ_ext ⟨1, A.one_mem⟩
    dsimp only [ψ, LinearMap.mkContinuous_apply, ψLin, LinearMap.coe_mk, AddHom.coe_mk] at h
    rw [h, hpsi_val ⟨1, A.one_mem⟩ isHermitianPoly_polyOne hP_one fun _ ↦ by simp]
    simp [polyOne_def]
  have hφ_nonneg : ∀ f : C(K, ℝ), 0 ≤ f → 0 ≤ φ f := by
    intro f hf; by_contra hlt; push Not at hlt
    have hdense : f ∈ closure (A : Set C(K, ℝ)) := by
      have htop : f ∈ (⊤ : Subalgebra ℝ C(K, ℝ)) := trivial
      rw [← hA_dense] at htop; exact htop
    set ε : ℝ := -(φ f) / (3 * ((y 0).re + 1))
    have hε : 0 < ε := div_pos (neg_pos.2 hlt) (by linarith)
    obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.1 hdense ε hε
    have hg_nonneg : ∀ c : K, 0 ≤ (g + ε • (1 : C(K, ℝ))) c := fun c ↦ by
      have hle : |f c - g c| ≤ dist f g := by
        rw [dist_eq_norm]
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f - g) c
      have hfc : 0 ≤ f c := hf c
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
      linarith [hfc, le_abs_self (f c - g c)]
    have hg_mem : g + ε • (1 : C(K, ℝ)) ∈ A := A.add_mem hgA (A.smul_mem A.one_mem ε)
    have hφg : 0 ≤ φ (g + ε • (1 : C(K, ℝ))) := by
      have heq := hφ_ext ⟨g + ε • (1 : C(K, ℝ)), hg_mem⟩
      dsimp only [ψ, LinearMap.mkContinuous_apply, ψLin, LinearMap.coe_mk, AddHom.coe_mk] at heq
      rw [heq]
      refine hpos (hrep_spec ⟨_, hg_mem⟩).1 (hrep_spec ⟨_, hg_mem⟩).2.1 fun c hc ↦ ?_
      rw [← (hrep_spec ⟨_, hg_mem⟩).2.2 ⟨c, hc⟩]; exact hg_nonneg ⟨c, hc⟩
    rw [map_add, map_smul, smul_eq_mul, hφ_one] at hφg
    have hdiff : |φ f - φ g| ≤ (y 0).re * ε := by
      rw [← map_sub, ← Real.norm_eq_abs]
      calc ‖φ (f - g)‖ ≤ ‖φ‖ * ‖f - g‖ := φ.le_opNorm (f - g)
        _ ≤ (y 0).re * ε := mul_le_mul hφ_le (by rw [← dist_eq_norm]; exact hdist.le)
            (norm_nonneg _) hy0
    have hmul : ε * ((y 0).re + 1) = -(φ f) / 3 := by dsimp only [ε]; field_simp
    linarith [neg_abs_le (φ f - φ g)]
  let μR := MeasureTheory.signedRieszMarkovEquiv φ
  have hμR_nn : 0 ≤ μR := (MeasureTheory.signedRieszMarkovEquiv_nonneg_iff φ).2 hφ_nonneg
  let ν₀ : Measure K := μR.toSignedMeasure.toJordanDecomposition.posPart
  have hneg0 : μR.toSignedMeasure.toJordanDecomposition.negPart = 0 :=
    MeasureTheory.RadonSignedMeasure.negPart_eq_zero_of_nonneg hμR_nn
  have hφ_int : ∀ f : C(K, ℝ), φ f = ∫ x : K, f x ∂ν₀ := fun f ↦ by
    have h := MeasureTheory.signedRieszMarkovEquiv_apply_integral φ f
    change φ f = ∫ x : K, f x ∂ν₀ -
      ∫ x : K, f x ∂μR.toSignedMeasure.toJordanDecomposition.negPart at h
    rw [hneg0] at h; simpa using h
  let ν : Measure (LpReal n) := Measure.map Subtype.val ν₀
  have hν_K : ν Kᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe hK_comp.isClosed.measurableSet.compl]
    have hempty : (Subtype.val : K → LpReal n) ⁻¹' Kᶜ = ∅ := by ext ⟨c, hc⟩; simp
    rw [hempty, measure_empty]
  have hν_E : ν (fourierEllipsoidReal n m)ᶜ = 0 :=
    le_antisymm ((measure_mono (Set.compl_subset_compl.2 hK_sub)).trans_eq hν_K) bot_le
  refine ⟨ν, inferInstance, hν_E, fun a haRe haIm ↦ ?_⟩
  have hmemA := hA_mono a haRe haIm
  let fRe : C(K, ℝ) := ⟨fun c : K ↦ evalRealPoly (monoRePoly a) c.1,
    (continuous_evalRealPoly (monoRePoly a)).comp continuous_subtype_val⟩
  let fIm : C(K, ℝ) := ⟨fun c : K ↦ evalRealPoly (monoImPoly a) c.1,
    (continuous_evalRealPoly (monoImPoly a)).comp continuous_subtype_val⟩
  have hφ_fRe : φ fRe = (y a).re := by
    have heq := hφ_ext ⟨fRe, hmemA.1⟩
    dsimp only [ψ, LinearMap.mkContinuous_apply, ψLin, LinearMap.coe_mk, AddHom.coe_mk] at heq
    rw [heq, hpsi_val ⟨fRe, hmemA.1⟩ (isHermitianPoly_monoRePoly a) haRe (fun _ ↦ rfl),
      rieszEval_monoRePoly_re hy a]
  have hφ_fIm : φ fIm = (y a).im := by
    have heq := hφ_ext ⟨fIm, hmemA.2⟩
    dsimp only [ψ, LinearMap.mkContinuous_apply, ψLin, LinearMap.coe_mk, AddHom.coe_mk] at heq
    rw [heq, hpsi_val ⟨fIm, hmemA.2⟩ (isHermitianPoly_monoImPoly a) haIm (fun _ ↦ rfl),
      rieszEval_monoImPoly_re hy a]
  have hmom : fourierMomentReal m ν a =
      ∫ x : K, fourierMonomial a (x.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂ν₀ := by
    rw [fourierMomentReal_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hν_E)]
    exact integral_map
      (f := fun c : LpReal n ↦ fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2))
      measurable_subtype_coe.aemeasurable
      ((continuous_fourierMonomial n a).comp continuous_subtype_val).aestronglyMeasurable
  have hint : Integrable (fun x : K ↦
      fourierMonomial a (x.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) ν₀ :=
    ((continuous_fourierMonomial n a).comp
      (continuous_subtype_val.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hre_mom : (fourierMomentReal m ν a).re = ∫ x : K, fRe x ∂ν₀ := by
    rw [hmom]
    have hcomm := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [fRe, evalRealPoly_def, evalFourierPoly_monoRePoly])
  have him_mom : (fourierMomentReal m ν a).im = ∫ x : K, fIm x ∂ν₀ := by
    rw [hmom]
    have hcomm := Complex.imCLM.integral_comp_comm hint
    simp only [Complex.imCLM_apply] at hcomm
    rw [← hcomm]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [fIm, evalRealPoly_def, evalFourierPoly_monoImPoly])
  exact Complex.ext (by rw [← hφ_fRe, hφ_int fRe, hre_mom])
    (by rw [← hφ_fIm, hφ_int fIm, him_mom])

private def truncPolySubalgebra (n m ρ : ℕ) :
    Subalgebra ℝ C(truncModeLpReal n ρ '' fourierEllipsoidReal n m, ℝ) where
  carrier := {f | ∃ p : SobolevPoly n, IsHermitianPoly p ∧ p.harmonicDegree ≤ ρ ∧
    ∀ c : truncModeLpReal n ρ '' fourierEllipsoidReal n m, f c = evalRealPoly p c.1}
  mul_mem' := by
    rintro f g ⟨p, hpH, hpρ, hp⟩ ⟨q, hqH, hqρ, hq⟩
    refine ⟨polyMul p q, hpH.polyMul hqH,
      (harmonicDegree_polyMul_le p q).trans (max_le hpρ hqρ), fun c ↦ ?_⟩
    rw [ContinuousMap.mul_apply, hp c, hq c, evalRealPoly_polyMul_of_isHermitianPoly hpH hqH]
  one_mem' := ⟨polyOne n, isHermitianPoly_polyOne, by simp, fun _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨p, hpH, hpρ, hp⟩ ⟨q, hqH, hqρ, hq⟩
    refine ⟨p + q, hpH.add hqH, (SobolevPoly.harmonicDegree_add_le p q).trans (max_le hpρ hqρ),
      fun c ↦ ?_⟩
    rw [ContinuousMap.add_apply, hp c, hq c, evalRealPoly_add]
  zero_mem' := ⟨0, by simp [isHermitianPoly_iff], by simp, fun _ ↦ by simp⟩
  algebraMap_mem' r := ⟨(r : ℂ) • polyOne n, isHermitianPoly_polyOne.smul_real r,
    (SobolevPoly.harmonicDegree_smul_le _ _).trans (by simp), fun c ↦ by
      change r = evalRealPoly ((r : ℂ) • polyOne n) c.1
      rw [evalRealPoly_smul_real, evalRealPoly_polyOne, mul_one]⟩

private lemma truncPolySubalgebra_separatesPoints (n m ρ : ℕ) :
    (truncPolySubalgebra n m ρ).SeparatesPoints := by
  intro c₁ c₂ hne
  have hex : ∃ a : Fin n → ℤ,
      (c₁.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a ≠ (c₂.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a := by
    by_contra h; push Not at h
    exact hne (Subtype.ext (Subtype.ext (lp.ext (funext h))))
  rcases hex with ⟨a, ha⟩
  have ha_box : a ∈ modeBoxInt n ρ := by
    by_contra hnot
    rcases c₁.2 with ⟨x₁, _, hx₁⟩; rcases c₂.2 with ⟨x₂, _, hx₂⟩
    have h1 : (c₁.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a = 0 := by
      rw [← hx₁, truncModeLpReal_apply, ite_eq_right hnot]
    have h2 : (c₂.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a = 0 := by
      rw [← hx₂, truncModeLpReal_apply, ite_eq_right hnot]
    exact ha (h1.trans h2.symm)
  have hdeg_sing : harmonicDegree ({a} : Multiset (Fin n → ℤ)) ≤ ρ := by
    rw [harmonicDegree_singleton, Finset.sup_le_iff]
    exact fun i _ ↦ mem_modeBoxInt_iff.1 ha_box i
  by_cases hre : ((c₁.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a).re ≠
      ((c₂.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a).re
  · let f : C(truncModeLpReal n ρ '' fourierEllipsoidReal n m, ℝ) :=
      ⟨fun c ↦ evalRealPoly (monoRePoly {a}) c.1,
        (continuous_evalRealPoly (monoRePoly {a})).comp continuous_subtype_val⟩
    refine ⟨f, ⟨f, ⟨monoRePoly {a}, isHermitianPoly_monoRePoly {a},
      (harmonicDegree_monoRePoly_le {a}).trans hdeg_sing, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
    simpa [f, evalRealPoly_def, evalFourierPoly_monoRePoly] using hre
  · push Not at hre
    have him : ((c₁.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a).im ≠
        ((c₂.1 : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a).im := fun him ↦ ha (Complex.ext hre him)
    let f : C(truncModeLpReal n ρ '' fourierEllipsoidReal n m, ℝ) :=
      ⟨fun c ↦ evalRealPoly (monoImPoly {a}) c.1,
        (continuous_evalRealPoly (monoImPoly {a})).comp continuous_subtype_val⟩
    refine ⟨f, ⟨f, ⟨monoImPoly {a}, isHermitianPoly_monoImPoly {a},
      (harmonicDegree_monoImPoly_le {a}).trans hdeg_sing, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
    simpa [f, evalRealPoly_def, evalFourierPoly_monoImPoly] using him

/-- **Finite-`ρ` Riesz–Haviland theorem on `fourierEllipsoidReal n m`** (valid for ALL `n m ρ`):
if a Hermitian sequence `y` is nonnegative on `quadModule n m r ρ` for all `r`, then there exists
a finite Borel measure `ν` supported on `fourierEllipsoidReal n m` representing all moments `y a`
of harmonic degree `≤ ρ`. -/
theorem exists_measure_of_nonneg_quadModule_fixed_rho {n m ρ : ℕ}
    {y : Multiset (Fin n → ℤ) → ℂ} (hy : IsHermitianSeq y)
    (hQ : ∀ r, ∀ p ∈ quadModule n m r ρ, 0 ≤ (rieszEval y p).re) :
    ∃ ν : Measure (LpReal n), IsFiniteMeasure ν ∧ ν (fourierEllipsoidReal n m)ᶜ = 0 ∧
      ∀ a : Multiset (Fin n → ℤ), harmonicDegree a ≤ ρ → y a = fourierMomentReal m ν a := by
  have hK_sub : truncModeLpReal n ρ '' fourierEllipsoidReal n m ⊆ fourierEllipsoidReal n m := by
    rintro _ ⟨c, hc, rfl⟩; exact truncModeLpReal_mem_fourierEllipsoidReal hc
  have hK_comp : IsCompact (truncModeLpReal n ρ '' fourierEllipsoidReal n m) :=
    isCompact_truncModeLpReal_image n m ρ
  have hdense :
      let _ : CompactSpace (truncModeLpReal n ρ '' fourierEllipsoidReal n m) :=
        isCompact_iff_compactSpace.1 hK_comp
      (truncPolySubalgebra n m ρ).topologicalClosure = ⊤ := by
    have : CompactSpace (truncModeLpReal n ρ '' fourierEllipsoidReal n m) :=
      isCompact_iff_compactSpace.1 hK_comp
    exact ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      (truncPolySubalgebra n m ρ) (truncPolySubalgebra_separatesPoints n m ρ)
  obtain ⟨ν, hfin, hsupp, hmom⟩ :=
    exists_measure_of_dense_polySubalgebra (m := m)
      (K := truncModeLpReal n ρ '' fourierEllipsoidReal n m)
      hK_sub hK_comp (P := fun p ↦ p.harmonicDegree ≤ ρ) (by simp)
      (fun hp hq ↦ (SobolevPoly.harmonicDegree_add_le _ _).trans (max_le hp hq))
      (fun hp hq ↦ (SobolevPoly.harmonicDegree_sub_le _ _).trans (max_le hp hq))
      (fun r _ hp ↦ (SobolevPoly.harmonicDegree_smul_le _ _).trans hp)
      (truncPolySubalgebra n m ρ) (fun _ hf ↦ hf) hdense hy
      (fun {p} hpH hpρ hnn ↦ rieszEval_re_nonneg_of_nonneg_fixed_rho hQ hpH hpρ fun c hc ↦ by
        rw [← evalRealPoly_truncModeLpReal hpρ c]; exact hnn _ ⟨c, hc, rfl⟩)
      (fun a haRe haIm ↦
        ⟨⟨monoRePoly a, isHermitianPoly_monoRePoly a, haRe, fun _ ↦ rfl⟩,
          ⟨monoImPoly a, isHermitianPoly_monoImPoly a, haIm, fun _ ↦ rfl⟩⟩)
  exact ⟨ν, hfin, hsupp, fun a ha ↦
    hmom a ((harmonicDegree_monoRePoly_le a).trans ha) ((harmonicDegree_monoImPoly_le a).trans ha)⟩

/-- **Infinite-dimensional Riesz–Haviland theorem on `fourierEllipsoidReal n m`** (`1 ≤ m`):
if a Hermitian sequence `y` is nonnegative on `quadModuleInf n m`, then there exists a finite Borel
measure `ν` supported on `fourierEllipsoidReal n m` representing all moments `y a`. -/
theorem exists_measure_of_nonneg_quadModuleInf {n m : ℕ} (hm : 1 ≤ m)
    {y : Multiset (Fin n → ℤ) → ℂ} (hy : IsHermitianSeq y)
    (hQ : ∀ p ∈ quadModuleInf n m, 0 ≤ (rieszEval y p).re) :
    ∃ ν : Measure (LpReal n), IsFiniteMeasure ν ∧ ν (fourierEllipsoidReal n m)ᶜ = 0 ∧
      ∀ a : Multiset (Fin n → ℤ), y a = fourierMomentReal m ν a := by
  have hrep : ∀ f ∈ hermitianPolySubalgebra n m,
      ∃ p : SobolevPoly n, IsHermitianPoly p ∧ True ∧
        ∀ c : fourierEllipsoidReal n m, f c = evalRealPoly p c.1 := by
    intro f hf
    rcases mem_hermitianPolySubalgebra_iff.1 hf with ⟨p, hp⟩
    let q : SobolevPoly n := ((2 : ℂ)⁻¹) • (p + polyStar p)
    have hqH : IsHermitianPoly q := by
      dsimp only [q]
      rw [isHermitianPoly_iff, polyStar_smul, polyStar_add, polyStar_polyStar,
        map_inv₀, map_ofNat, add_comm]
    refine ⟨q, hqH, trivial, fun c ↦ ?_⟩
    dsimp only [q]
    rw [evalRealPoly_def, evalFourierPoly_smul, evalFourierPoly_add, evalFourierPoly_polyStar,
      ← hp c, Complex.conj_ofReal]
    simp; ring
  have hmono : ∀ a : Multiset (Fin n → ℤ), True → True →
      (⟨fun c : fourierEllipsoidReal n m ↦ evalRealPoly (monoRePoly a) c.1,
        (continuous_evalRealPoly (monoRePoly a)).comp continuous_subtype_val⟩ :
          C(fourierEllipsoidReal n m, ℝ)) ∈ hermitianPolySubalgebra n m ∧
      (⟨fun c : fourierEllipsoidReal n m ↦ evalRealPoly (monoImPoly a) c.1,
        (continuous_evalRealPoly (monoImPoly a)).comp continuous_subtype_val⟩ :
          C(fourierEllipsoidReal n m, ℝ)) ∈ hermitianPolySubalgebra n m := fun a _ _ ↦
    ⟨mem_hermitianPolySubalgebra_iff.2 ⟨monoRePoly a, fun c ↦
        (isHermitianPoly_monoRePoly a).ofReal_evalRealPoly c.1⟩,
      mem_hermitianPolySubalgebra_iff.2 ⟨monoImPoly a, fun c ↦
        (isHermitianPoly_monoImPoly a).ofReal_evalRealPoly c.1⟩⟩
  obtain ⟨ν, hfin, hsupp, hmom⟩ :=
    exists_measure_of_dense_polySubalgebra (m := m) (K := fourierEllipsoidReal n m)
      Set.Subset.rfl (isCompact_fourierEllipsoidReal n hm) (P := fun _ ↦ True)
      trivial (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
      (hermitianPolySubalgebra n m) hrep (hermitianPolySubalgebra_dense n hm) hy
      (fun {p} hpH _ hnn ↦ rieszEval_re_nonneg_of_nonneg_inf hQ hpH hnn) hmono
  exact ⟨ν, hfin, hsupp, fun a ↦ hmom a trivial trivial⟩

end RieszHaviland

end Papers.arxiv_2401_07734
