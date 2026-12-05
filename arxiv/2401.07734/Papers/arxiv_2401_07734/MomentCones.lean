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

public import PaperLib.Optimization.Conic.Spectrahedron
public import Papers.arxiv_2401_07734.FourierEmbedding

import Mathlib.Analysis.Complex.Order
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Semidefinite Approximations of the Sobolev Moment Cone

Formalization of Section 4 of Didier Henrion and Alessandro Rudi,
*Solving Moment and Polynomial Optimization Problems on Sobolev Spaces*, arXiv:2401.07734v3
(`sobolevmoments-arxiv3.tex`, lines 219–332):
algebraic operations and Hermitian polynomials on `SobolevPoly n`, SOS cones `Σ_{r,ρ}`,
quadratic modules `Q_{r,ρ}` and `Q_{∞,∞}`, Riesz functional `ℓ_y`, outer approximations
`C^{out}_{r,ρ}(A)` and Proposition 5, inner approximations `C^{inn}_{r,ρ}(A)`
and Proposition 8, and a canonical full-support Borel probability measure `γ`
on `fourierEllipsoidReal n m`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal Matrix ComplexOrder

namespace Papers.arxiv_2401_07734

/-! ### 1. Algebraic Operations and Hermitian Polynomials on `SobolevPoly n` -/

section PolyAlgebra
variable {n m : ℕ}

/-- The constant polynomial `1` in `SobolevPoly n`. -/
def polyOne (n : ℕ) : SobolevPoly n := Finsupp.single 0 1
theorem polyOne_def (n : ℕ) : polyOne n = Finsupp.single 0 1 := by rfl
@[simp] theorem evalFourierPoly_polyOne (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    evalFourierPoly (polyOne n) c = 1 := by simp [polyOne]
@[simp] theorem evalPoly_polyOne (f : TorusSobolev n m) :
    evalPoly (polyOne n) f = 1 := by simp [polyOne]
@[simp] theorem algebraicDegree_polyOne : (polyOne n).algebraicDegree = 0 := by
  simp [polyOne, one_ne_zero]
@[simp] theorem harmonicDegree_polyOne : (polyOne n).harmonicDegree = 0 := by
  simp [polyOne, one_ne_zero]

/-- Cauchy product of two `SobolevPoly n` polynomials. -/
def polyMul (p q : SobolevPoly n) : SobolevPoly n :=
  p.sum fun a za ↦ q.sum fun b zb ↦ Finsupp.single (a + b) (za * zb)
theorem polyMul_def (p q : SobolevPoly n) :
    polyMul p q = p.sum fun a za ↦ q.sum fun b zb ↦ Finsupp.single (a + b) (za * zb) := by rfl
@[simp] theorem polyMul_zero (p : SobolevPoly n) : polyMul p 0 = 0 := by simp [polyMul]
@[simp] theorem zero_polyMul (q : SobolevPoly n) : polyMul 0 q = 0 := by simp [polyMul]
@[simp] theorem polyMul_single (a b : Multiset (Fin n → ℤ)) (za zb : ℂ) :
    polyMul (Finsupp.single a za) (Finsupp.single b zb) = Finsupp.single (a + b) (za * zb) := by
  simp [polyMul, Finsupp.sum_single_index]
theorem polyMul_comm (p q : SobolevPoly n) : polyMul p q = polyMul q p := by
  simp only [polyMul, Finsupp.sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [add_comm, mul_comm]
theorem polyMul_add (p q₁ q₂ : SobolevPoly n) :
    polyMul p (q₁ + q₂) = polyMul p q₁ + polyMul p q₂ := by
  simp only [polyMul, ← Finsupp.sum_add]
  exact Finsupp.sum_congr fun _ _ ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [mul_add, Finsupp.single_add])
theorem add_polyMul (p₁ p₂ q : SobolevPoly n) :
    polyMul (p₁ + p₂) q = polyMul p₁ q + polyMul p₂ q := by
  rw [polyMul_comm, polyMul_add, polyMul_comm q, polyMul_comm q]
theorem smul_polyMul (z : ℂ) (p q : SobolevPoly n) : polyMul (z • p) q = z • polyMul p q := by
  induction p using Finsupp.induction_linear with
  | zero => simp | add _ _ ih₁ ih₂ => rw [smul_add, add_polyMul, add_polyMul, ih₁, ih₂, smul_add]
  | single a za =>
    induction q using Finsupp.induction_linear with
    | zero => simp | add _ _ ih₁ ih₂ => rw [polyMul_add, polyMul_add, ih₁, ih₂, smul_add]
    | single b zb => simp only [Finsupp.smul_single, polyMul_single, smul_eq_mul, mul_assoc]
theorem polyMul_smul (z : ℂ) (p q : SobolevPoly n) : polyMul p (z • q) = z • polyMul p q := by
  rw [polyMul_comm, smul_polyMul, polyMul_comm]
theorem polyMul_sum {ι : Type*} (s : Finset ι) (p : SobolevPoly n) (f : ι → SobolevPoly n) :
    polyMul p (∑ i ∈ s, f i) = ∑ i ∈ s, polyMul p (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, polyMul_add, ih]
theorem sum_polyMul {ι : Type*} (s : Finset ι) (f : ι → SobolevPoly n) (q : SobolevPoly n) :
    polyMul (∑ i ∈ s, f i) q = ∑ i ∈ s, polyMul (f i) q := by
  rw [polyMul_comm, polyMul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ polyMul_comm _ _
@[simp] theorem polyMul_polyOne (p : SobolevPoly n) : polyMul p (polyOne n) = p := by
  simp [polyMul, polyOne, Finsupp.sum_single_index]
@[simp] theorem polyOne_polyMul (p : SobolevPoly n) : polyMul (polyOne n) p = p := by
  rw [polyMul_comm, polyMul_polyOne]
theorem polyMul_assoc (p q r : SobolevPoly n) :
    polyMul (polyMul p q) r = polyMul p (polyMul q r) := by
  induction p using Finsupp.induction_linear with
  | zero => simp | add _ _ ih₁ ih₂ => simp [add_polyMul, ih₁, ih₂]
  | single a za =>
    induction q using Finsupp.induction_linear with
    | zero => simp | add _ _ ih₁ ih₂ => simp [polyMul_add, add_polyMul, ih₁, ih₂]
    | single b zb =>
      induction r using Finsupp.induction_linear with
      | zero => simp | add _ _ ih₁ ih₂ => rw [polyMul_add, polyMul_add, polyMul_add, ih₁, ih₂]
      | single c zc => simp [add_assoc, mul_assoc]

@[simp] theorem evalFourierPoly_sum {ι : Type*} (s : Finset ι) (f : ι → SobolevPoly n)
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    evalFourierPoly (∑ i ∈ s, f i) c = ∑ i ∈ s, evalFourierPoly (f i) c := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, ih]
@[simp] theorem evalFourierPoly_neg (p : SobolevPoly n) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    evalFourierPoly (-p) c = -evalFourierPoly p c := by
  simpa using evalFourierPoly_smul (-1 : ℂ) p c
@[simp] theorem evalFourierPoly_sub (p q : SobolevPoly n) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    evalFourierPoly (p - q) c = evalFourierPoly p c - evalFourierPoly q c := by
  rw [sub_eq_add_neg, evalFourierPoly_add, evalFourierPoly_neg, ← sub_eq_add_neg]
@[simp] theorem evalFourierPoly_polyMul (p q : SobolevPoly n)
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    evalFourierPoly (polyMul p q) c = evalFourierPoly p c * evalFourierPoly q c := by
  induction p using Finsupp.induction_linear with
  | zero => simp | add _ _ ih₁ ih₂ => simp [add_polyMul, ih₁, ih₂, add_mul]
  | single a za =>
    induction q using Finsupp.induction_linear with
    | zero => simp | add _ _ ih₁ ih₂ => simp [polyMul_add, ih₁, ih₂, mul_add]
    | single b zb => simp only [polyMul_single, evalFourierPoly_single, fourierMonomial_add]; ring
@[simp] theorem evalPoly_polyMul (p q : SobolevPoly n) (f : TorusSobolev n m) :
    evalPoly (polyMul p q) f = evalPoly p f * evalPoly q f := by
  simp only [← evalFourierPoly_fourierTransform, evalFourierPoly_polyMul]

private lemma map_neg_map_neg (a : Multiset (Fin n → ℤ)) : (a.map (-·)).map (-·) = a := by
  rw [Multiset.map_map, show ((fun x : Fin n → ℤ ↦ -x) ∘ fun x ↦ -x) = id from funext neg_neg,
    Multiset.map_id]

/-- Hermitian involution `p^*` on `SobolevPoly n`, mapping `z c^a ↦ conj z * c^{-a}`. -/
def polyStar (p : SobolevPoly n) : SobolevPoly n :=
  p.sum fun a z ↦ Finsupp.single (a.map (-·)) (starRingEnd ℂ z)
theorem polyStar_def (p : SobolevPoly n) :
    polyStar p = p.sum fun a z ↦ Finsupp.single (a.map (-·)) (starRingEnd ℂ z) := by rfl
@[simp] theorem polyStar_apply (p : SobolevPoly n) (a : Multiset (Fin n → ℤ)) :
    polyStar p a = starRingEnd ℂ (p (a.map (-·))) := by
  classical rw [polyStar, Finsupp.sum_apply, Finsupp.sum]; simp only [Finsupp.single_apply]
  have hmem : ∀ b : Multiset (Fin n → ℤ), (b.map (-·) = a) ↔ b = a.map (-·) := fun b ↦
    ⟨fun h ↦ by rw [← h, map_neg_map_neg], fun h ↦ by rw [h, map_neg_map_neg]⟩
  simp_rw [hmem]; by_cases ha : a.map (-·) ∈ p.support
  · rw [Finset.sum_eq_single (a.map (-·)) (fun _ _ hba ↦ ite_eq_right hba) (fun h ↦ absurd ha h),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right (fun h : b = a.map (-·) ↦ ha (h ▸ hb)),
      Finsupp.notMem_support_iff.1 ha, map_zero]
@[simp] theorem polyStar_zero : polyStar (0 : SobolevPoly n) = 0 := by ext a; simp
@[simp] theorem polyStar_polyOne : polyStar (polyOne n) = polyOne n := by
  ext a; simp only [polyStar_apply, polyOne, Finsupp.single_apply]
  by_cases h : a = 0
  · subst h; simp
  · have hne : (0 : Multiset (Fin n → ℤ)) ≠ a.map (-·) := fun heq ↦
      h (by rw [← map_neg_map_neg a, ← heq, Multiset.map_zero])
    simp [hne, Ne.symm h]
@[simp] theorem polyStar_single (a : Multiset (Fin n → ℤ)) (z : ℂ) :
    polyStar (Finsupp.single a z) = Finsupp.single (a.map (-·)) (starRingEnd ℂ z) := by
  ext b; simp only [polyStar_apply, Finsupp.single_apply]
  by_cases h : a = b.map (-·)
  · simp [h]
  · have h' : a.map (-·) ≠ b := fun heq ↦ h (by rw [← heq, map_neg_map_neg]); simp [h, h']
@[simp] theorem polyStar_add (p q : SobolevPoly n) :
    polyStar (p + q) = polyStar p + polyStar q := by ext a; simp
@[simp] theorem polyStar_sub (p q : SobolevPoly n) :
    polyStar (p - q) = polyStar p - polyStar q := by ext a; simp
@[simp] theorem polyStar_smul (z : ℂ) (p : SobolevPoly n) :
    polyStar (z • p) = starRingEnd ℂ z • polyStar p := by ext a; simp
@[simp] theorem polyStar_polyStar (p : SobolevPoly n) : polyStar (polyStar p) = p := by ext a; simp
theorem polyStar_sum {ι : Type*} (s : Finset ι) (f : ι → SobolevPoly n) :
    polyStar (∑ i ∈ s, f i) = ∑ i ∈ s, polyStar (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, ih]
@[simp] theorem polyStar_polyMul (p q : SobolevPoly n) :
    polyStar (polyMul p q) = polyMul (polyStar p) (polyStar q) := by
  induction p using Finsupp.induction_linear with
  | zero => simp | add _ _ ih₁ ih₂ => simp [add_polyMul, ih₁, ih₂]
  | single a za =>
    induction q using Finsupp.induction_linear with
    | zero => simp | add _ _ ih₁ ih₂ => simp [polyMul_add, ih₁, ih₂]
    | single b zb => simp [Multiset.map_add]

theorem fourierMonomial_map_neg (a : Multiset (Fin n → ℤ)) (c : LpReal n) :
    fourierMonomial (a.map (-·)) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
      starRingEnd ℂ (fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons v a ih =>
    rw [Multiset.map_cons, fourierMonomial_cons, fourierMonomial_cons, map_mul, ih,
      c.coeff_neg_eq_star, star_def]
@[simp] theorem evalFourierPoly_polyStar (p : SobolevPoly n) (c : LpReal n) :
    evalFourierPoly (polyStar p) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
      starRingEnd ℂ (evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) := by
  induction p using Finsupp.induction_linear with
  | zero => simp | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | single a z => simp [fourierMonomial_map_neg]

/-- A polynomial `p : SobolevPoly n` is Hermitian iff `polyStar p = p`. -/
def IsHermitianPoly (p : SobolevPoly n) : Prop := polyStar p = p
theorem isHermitianPoly_def (p : SobolevPoly n) : IsHermitianPoly p = (polyStar p = p) := by rfl
@[simp] theorem isHermitianPoly_iff {p : SobolevPoly n} : IsHermitianPoly p ↔ polyStar p = p :=
  Iff.rfl
theorem isHermitianPoly_polyOne : IsHermitianPoly (polyOne n) := polyStar_polyOne
theorem IsHermitianPoly.add {p q : SobolevPoly n} (hp : IsHermitianPoly p)
    (hq : IsHermitianPoly q) : IsHermitianPoly (p + q) := by
  rw [isHermitianPoly_iff, polyStar_add, hp, hq]
theorem IsHermitianPoly.sub {p q : SobolevPoly n} (hp : IsHermitianPoly p)
    (hq : IsHermitianPoly q) : IsHermitianPoly (p - q) := by
  rw [isHermitianPoly_iff, polyStar_sub, hp, hq]
theorem IsHermitianPoly.smul_real {p : SobolevPoly n} (hp : IsHermitianPoly p) (r : ℝ) :
    IsHermitianPoly ((r : ℂ) • p) := by
  rw [isHermitianPoly_iff, polyStar_smul, Complex.conj_ofReal, hp]
theorem IsHermitianPoly.polyMul {p q : SobolevPoly n} (hp : IsHermitianPoly p)
    (hq : IsHermitianPoly q) : IsHermitianPoly (polyMul p q) := by
  rw [isHermitianPoly_iff, polyStar_polyMul, hp, hq]
theorem isHermitianPoly_polyMul_polyStar_self (q : SobolevPoly n) :
    IsHermitianPoly (polyMul (polyStar q) q) := by
  rw [isHermitianPoly_iff, polyStar_polyMul, polyStar_polyStar, polyMul_comm]
theorem isHermitianPoly_sum {ι : Type*} (s : Finset ι) {f : ι → SobolevPoly n}
    (hf : ∀ i ∈ s, IsHermitianPoly (f i)) : IsHermitianPoly (∑ i ∈ s, f i) := by
  rw [isHermitianPoly_iff, polyStar_sum]; exact Finset.sum_congr rfl fun i hi ↦ hf i hi

/-- Real-part evaluation of `p : SobolevPoly n` on `LpReal n`. -/
def evalRealPoly (p : SobolevPoly n) (c : LpReal n) : ℝ :=
  (evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)).re
theorem evalRealPoly_def (p : SobolevPoly n) (c : LpReal n) :
    evalRealPoly p c = (evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)).re := by rfl
@[simp] theorem evalRealPoly_zero (c : LpReal n) : evalRealPoly (0 : SobolevPoly n) c = 0 := by
  simp [evalRealPoly]
@[simp] theorem evalRealPoly_polyOne (c : LpReal n) : evalRealPoly (polyOne n) c = 1 := by
  simp [evalRealPoly]
@[simp] theorem evalRealPoly_add (p q : SobolevPoly n) (c : LpReal n) :
    evalRealPoly (p + q) c = evalRealPoly p c + evalRealPoly q c := by simp [evalRealPoly]
@[simp] theorem evalRealPoly_sub (p q : SobolevPoly n) (c : LpReal n) :
    evalRealPoly (p - q) c = evalRealPoly p c - evalRealPoly q c := by simp [evalRealPoly]
theorem evalRealPoly_smul_real (r : ℝ) (p : SobolevPoly n) (c : LpReal n) :
    evalRealPoly ((r : ℂ) • p) c = r * evalRealPoly p c := by
  rw [evalRealPoly, evalFourierPoly_smul, Complex.re_ofReal_mul]; rfl
theorem IsHermitianPoly.evalFourierPoly_im_eq_zero {p : SobolevPoly n} (hp : IsHermitianPoly p)
    (c : LpReal n) : (evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)).im = 0 := by
  have h := evalFourierPoly_polyStar p c; rw [hp] at h; exact Complex.conj_eq_iff_im.1 h.symm
theorem IsHermitianPoly.ofReal_evalRealPoly {p : SobolevPoly n} (hp : IsHermitianPoly p)
    (c : LpReal n) :
    (evalRealPoly p c : ℂ) = evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :=
  Complex.ext (by simp [evalRealPoly]) (by simp [hp.evalFourierPoly_im_eq_zero c])
theorem evalRealPoly_polyMul_of_isHermitianPoly {p q : SobolevPoly n} (hp : IsHermitianPoly p)
    (hq : IsHermitianPoly q) (c : LpReal n) :
    evalRealPoly (polyMul p q) c = evalRealPoly p c * evalRealPoly q c := by
  rw [evalRealPoly, evalFourierPoly_polyMul, ← hp.ofReal_evalRealPoly c,
    ← hq.ofReal_evalRealPoly c, ← Complex.ofReal_mul, Complex.ofReal_re]
theorem evalRealPoly_polyMul_polyStar_self (q : SobolevPoly n) (c : LpReal n) :
    evalRealPoly (polyMul (polyStar q) q) c =
      ‖evalFourierPoly q (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖ ^ 2 := by
  rw [evalRealPoly, evalFourierPoly_polyMul, evalFourierPoly_polyStar, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]
theorem continuous_evalRealPoly (p : SobolevPoly n) : Continuous (evalRealPoly p) :=
  Complex.continuous_re.comp ((continuous_evalFourierPoly p).comp continuous_subtype_val)

theorem SobolevPoly.algebraicDegree_le_iff {p : SobolevPoly n} {r : ℕ} :
    p.algebraicDegree ≤ r ↔ ∀ a ∈ p.support, Papers.arxiv_2401_07734.algebraicDegree a ≤ r := by
  rw [SobolevPoly.algebraicDegree_def, Finset.sup_le_iff]
theorem SobolevPoly.harmonicDegree_le_iff {p : SobolevPoly n} {ρ : ℕ} :
    p.harmonicDegree ≤ ρ ↔ ∀ a ∈ p.support, Papers.arxiv_2401_07734.harmonicDegree a ≤ ρ := by
  rw [SobolevPoly.harmonicDegree_def, Finset.sup_le_iff]

private theorem sup_support_union_le (deg : Multiset (Fin n → ℤ) → ℕ) {p q r : SobolevPoly n}
    (h : r.support ⊆ p.support ∪ q.support) :
    r.support.sup deg ≤ max (p.support.sup deg) (q.support.sup deg) := by
  classical refine Finset.sup_le fun a ha ↦ ?_
  rcases Finset.mem_union.1 (h ha) with h' | h'
  · exact (Finset.le_sup h').trans (le_max_left _ _)
  · exact (Finset.le_sup h').trans (le_max_right _ _)
private theorem sup_support_sum_le {ι : Type*} (deg : Multiset (Fin n → ℤ) → ℕ) (s : Finset ι)
    (f : ι → SobolevPoly n) {d : ℕ} (hf : ∀ i ∈ s, (f i).support.sup deg ≤ d) :
    (∑ i ∈ s, f i).support.sup deg ≤ d := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (sup_support_union_le deg Finsupp.support_add).trans (max_le
      (hf i (Finset.mem_insert_self i s)) (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))
private theorem sup_support_polyStar {deg : Multiset (Fin n → ℤ) → ℕ}
    (hdeg : ∀ a, deg (a.map (-·)) = deg a) (p : SobolevPoly n) :
    (polyStar p).support.sup deg = p.support.sup deg := by
  apply le_antisymm <;> refine Finset.sup_le fun a ha ↦ ?_
  · rw [Finsupp.mem_support_iff, polyStar_apply, map_ne_zero] at ha
    rw [← hdeg a]; exact Finset.le_sup (Finsupp.mem_support_iff.2 ha)
  · have hm : a.map (-·) ∈ (polyStar p).support := by
      rw [Finsupp.mem_support_iff, polyStar_apply, map_neg_map_neg, map_ne_zero]
      exact Finsupp.mem_support_iff.1 ha
    rw [← hdeg a]; exact Finset.le_sup hm

theorem SobolevPoly.algebraicDegree_add_le (p q : SobolevPoly n) :
    (p + q).algebraicDegree ≤ max p.algebraicDegree q.algebraicDegree := by
  classical simp only [SobolevPoly.algebraicDegree_def]
  exact sup_support_union_le _ Finsupp.support_add
theorem SobolevPoly.harmonicDegree_add_le (p q : SobolevPoly n) :
    (p + q).harmonicDegree ≤ max p.harmonicDegree q.harmonicDegree := by
  classical simp only [SobolevPoly.harmonicDegree_def]
  exact sup_support_union_le _ Finsupp.support_add
theorem SobolevPoly.algebraicDegree_sub_le (p q : SobolevPoly n) :
    (p - q).algebraicDegree ≤ max p.algebraicDegree q.algebraicDegree := by
  classical simp only [SobolevPoly.algebraicDegree_def]
  exact sup_support_union_le _ Finsupp.support_sub
theorem SobolevPoly.harmonicDegree_sub_le (p q : SobolevPoly n) :
    (p - q).harmonicDegree ≤ max p.harmonicDegree q.harmonicDegree := by
  classical simp only [SobolevPoly.harmonicDegree_def]
  exact sup_support_union_le _ Finsupp.support_sub
theorem SobolevPoly.algebraicDegree_smul_le (z : ℂ) (p : SobolevPoly n) :
    (z • p).algebraicDegree ≤ p.algebraicDegree :=
  SobolevPoly.algebraicDegree_le_iff.2 fun a ha ↦
    SobolevPoly.algebraicDegree_le_iff.1 le_rfl a (Finsupp.support_smul ha)
theorem SobolevPoly.harmonicDegree_smul_le (z : ℂ) (p : SobolevPoly n) :
    (z • p).harmonicDegree ≤ p.harmonicDegree :=
  SobolevPoly.harmonicDegree_le_iff.2 fun a ha ↦
    SobolevPoly.harmonicDegree_le_iff.1 le_rfl a (Finsupp.support_smul ha)
theorem SobolevPoly.algebraicDegree_sum_le {ι : Type*} (s : Finset ι) (f : ι → SobolevPoly n)
    {r : ℕ} (hf : ∀ i ∈ s, (f i).algebraicDegree ≤ r) : (∑ i ∈ s, f i).algebraicDegree ≤ r := by
  rw [SobolevPoly.algebraicDegree_def]
  exact sup_support_sum_le _ s f fun i hi ↦ by rw [← SobolevPoly.algebraicDegree_def]; exact hf i hi
theorem SobolevPoly.harmonicDegree_sum_le {ι : Type*} (s : Finset ι) (f : ι → SobolevPoly n)
    {ρ : ℕ} (hf : ∀ i ∈ s, (f i).harmonicDegree ≤ ρ) : (∑ i ∈ s, f i).harmonicDegree ≤ ρ := by
  rw [SobolevPoly.harmonicDegree_def]
  exact sup_support_sum_le _ s f fun i hi ↦ by rw [← SobolevPoly.harmonicDegree_def]; exact hf i hi
theorem algebraicDegree_polyMul_le (p q : SobolevPoly n) :
    (polyMul p q).algebraicDegree ≤ p.algebraicDegree + q.algebraicDegree := by
  rw [polyMul, Finsupp.sum]
  refine SobolevPoly.algebraicDegree_sum_le _ _ fun a ha ↦
    SobolevPoly.algebraicDegree_sum_le _ _ fun b hb ↦ ?_
  by_cases h0 : p a * q b = 0
  · simp [h0]
  · rw [SobolevPoly.algebraicDegree_single _ h0, algebraicDegree_add]
    exact Nat.add_le_add (SobolevPoly.algebraicDegree_le_iff.1 le_rfl a ha)
      (SobolevPoly.algebraicDegree_le_iff.1 le_rfl b hb)
theorem harmonicDegree_polyMul_le (p q : SobolevPoly n) :
    (polyMul p q).harmonicDegree ≤ max p.harmonicDegree q.harmonicDegree := by
  rw [polyMul, Finsupp.sum]
  refine SobolevPoly.harmonicDegree_sum_le _ _ fun a ha ↦
    SobolevPoly.harmonicDegree_sum_le _ _ fun b hb ↦ ?_
  by_cases h0 : p a * q b = 0
  · simp [h0]
  · rw [SobolevPoly.harmonicDegree_single _ h0, harmonicDegree_add]
    exact max_le_max (SobolevPoly.harmonicDegree_le_iff.1 le_rfl a ha)
      (SobolevPoly.harmonicDegree_le_iff.1 le_rfl b hb)
@[simp] theorem algebraicDegree_polyStar (p : SobolevPoly n) :
    (polyStar p).algebraicDegree = p.algebraicDegree := by
  simp only [SobolevPoly.algebraicDegree_def]; exact sup_support_polyStar algebraicDegree_map_neg p
@[simp] theorem harmonicDegree_polyStar (p : SobolevPoly n) :
    (polyStar p).harmonicDegree = p.harmonicDegree := by
  simp only [SobolevPoly.harmonicDegree_def]; exact sup_support_polyStar harmonicDegree_map_neg p

end PolyAlgebra

/-! ### 2. Truncated Polynomial Spaces, SOS Cone `Σ_{r,ρ}`, and Quadratic Modules `Q_{r,ρ}` -/

section QuadraticModules
variable {n m : ℕ}

/-- The integer frequency box `{a : Fin n → ℤ | ∀ i, (a i).natAbs ≤ ρ}` of size `(2ρ + 1)^n`. -/
def modeBoxInt (n ρ : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(ρ : ℤ)) (ρ : ℤ)
theorem modeBoxInt_def (n ρ : ℕ) :
    modeBoxInt n ρ = Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(ρ : ℤ)) (ρ : ℤ) := by rfl
@[simp] theorem mem_modeBoxInt_iff {ρ : ℕ} {a : Fin n → ℤ} :
    a ∈ modeBoxInt n ρ ↔ ∀ i : Fin n, (a i).natAbs ≤ ρ := by
  simp only [modeBoxInt, Fintype.mem_piFinset, Finset.mem_Icc]
  refine forall_congr' fun i ↦ ?_; rw [← abs_le, ← Int.natCast_natAbs]; exact_mod_cast Iff.rfl
theorem card_modeBoxInt (n ρ : ℕ) : (modeBoxInt n ρ).card = (2 * ρ + 1) ^ n := by
  rw [modeBoxInt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; rw [Int.card_Icc]; omega
theorem modeBoxInt_mono {ρ' ρ : ℕ} (h : ρ' ≤ ρ) : modeBoxInt n ρ' ⊆ modeBoxInt n ρ :=
  fun _ ha ↦ mem_modeBoxInt_iff.2 fun i ↦ (mem_modeBoxInt_iff.1 ha i).trans h

/-- Finite set of all multi-indices `a : Multiset (Fin n → ℤ)` with `d_a ≤ r` and `δ_a ≤ ρ`. -/
def monomialIndexFinset (n r ρ : ℕ) : Finset (Multiset (Fin n → ℤ)) :=
  have : DecidableEq (Multiset (Fin n → ℤ)) := Classical.decEq _
  (Finset.range (r + 1)).biUnion fun k ↦
    (Fintype.piFinset fun _ : Fin k ↦ modeBoxInt n ρ).image fun f ↦ Multiset.ofList (List.ofFn f)
@[simp] theorem mem_monomialIndexFinset_iff {r ρ : ℕ} {a : Multiset (Fin n → ℤ)} :
    a ∈ monomialIndexFinset n r ρ ↔ algebraicDegree a ≤ r ∧ harmonicDegree a ≤ ρ := by
  classical
  simp only [monomialIndexFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨k, hk, f, hf, rfl⟩
    refine ⟨by simp only [algebraicDegree_def, Multiset.coe_card, List.length_ofFn]; omega,
      harmonicDegree_le_iff.2 fun v hv ↦ ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hv); exact mem_modeBoxInt_iff.1 (hf i)
  · rintro ⟨hd, hδ⟩
    have hl : ∃ l : List (Fin n → ℤ), Multiset.ofList l = a := Quotient.exists_rep a
    obtain ⟨l, rfl⟩ := hl
    refine ⟨l.length, by rw [algebraicDegree_def, Multiset.coe_card] at hd; omega, l.get,
      fun i ↦ mem_modeBoxInt_iff.2 (harmonicDegree_le_iff.1 hδ _
        (Multiset.mem_coe.2 (List.get_mem l i))), by simp [List.ofFn_get]⟩
theorem map_neg_mem_monomialIndexFinset_iff {r ρ : ℕ} {a : Multiset (Fin n → ℤ)} :
    a.map (-·) ∈ monomialIndexFinset n r ρ ↔ a ∈ monomialIndexFinset n r ρ := by
  simp [mem_monomialIndexFinset_iff]

/-- The truncated Sobolev-norm polynomial `1 - ∑_{δ_a ≤ ρ} w_a c_a c_{-a}` (line 240). -/
def truncNormPoly (n m ρ : ℕ) : SobolevPoly n :=
  polyOne n - ∑ a ∈ modeBoxInt n ρ,
    (sobolevWeight n m a : ℂ) • Finsupp.single ({a, -a} : Multiset (Fin n → ℤ)) 1
theorem truncNormPoly_def (n m ρ : ℕ) :
    truncNormPoly n m ρ = polyOne n - ∑ a ∈ modeBoxInt n ρ,
      (sobolevWeight n m a : ℂ) • Finsupp.single ({a, -a} : Multiset (Fin n → ℤ)) 1 := by rfl
theorem isHermitianPoly_truncNormPoly (n m ρ : ℕ) : IsHermitianPoly (truncNormPoly n m ρ) := by
  refine isHermitianPoly_polyOne.sub (isHermitianPoly_sum _ fun a _ ↦
    IsHermitianPoly.smul_real ?_ (sobolevWeight n m a))
  rw [isHermitianPoly_iff, polyStar_single, map_one]; congr 1
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, neg_neg]
  exact Multiset.cons_swap (-a) a 0
theorem algebraicDegree_truncNormPoly_le (n m ρ : ℕ) :
    (truncNormPoly n m ρ).algebraicDegree ≤ 2 := by
  rw [truncNormPoly]
  refine (SobolevPoly.algebraicDegree_sub_le _ _).trans (max_le (by simp)
    (SobolevPoly.algebraicDegree_sum_le _ _ fun a _ ↦
      (SobolevPoly.algebraicDegree_smul_le _ _).trans
        (by rw [SobolevPoly.algebraicDegree_single _ one_ne_zero, algebraicDegree_def]; simp)))
theorem harmonicDegree_truncNormPoly_le (n m ρ : ℕ) :
    (truncNormPoly n m ρ).harmonicDegree ≤ ρ := by
  rw [truncNormPoly]
  refine (SobolevPoly.harmonicDegree_sub_le _ _).trans (max_le (by simp)
    (SobolevPoly.harmonicDegree_sum_le _ _ fun a ha ↦
      (SobolevPoly.harmonicDegree_smul_le _ _).trans ?_))
  rw [SobolevPoly.harmonicDegree_single _ one_ne_zero, harmonicDegree_le_iff]
  intro v hv i
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> simpa using mem_modeBoxInt_iff.1 ha i
theorem evalRealPoly_truncNormPoly (n m ρ : ℕ) (c : LpReal n) :
    evalRealPoly (truncNormPoly n m ρ) c =
      1 - ∑ a ∈ modeBoxInt n ρ,
        sobolevWeight n m a * ‖(c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a‖ ^ 2 := by
  rw [evalRealPoly, truncNormPoly, evalFourierPoly_sub, evalFourierPoly_polyOne,
    evalFourierPoly_sum, Complex.sub_re, Complex.one_re, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [evalFourierPoly_smul, evalFourierPoly_single, one_mul, Multiset.insert_eq_cons,
    fourierMonomial_cons, fourierMonomial_singleton, c.mul_neg_eq_normSq,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
theorem evalRealPoly_truncNormPoly_nonneg {n m ρ : ℕ} {c : LpReal n}
    (hc : c ∈ fourierEllipsoidReal n m) : 0 ≤ evalRealPoly (truncNormPoly n m ρ) c := by
  rw [evalRealPoly_truncNormPoly, sub_nonneg]
  obtain ⟨hsum, hle⟩ := mem_fourierEllipsoid_iff_summable.1 (mem_fourierEllipsoidReal_iff.1 hc)
  exact (hsum.sum_le_tsum (modeBoxInt n ρ) fun a _ ↦
    mul_nonneg (sobolevWeight_nonneg n m a) (sq_nonneg _)).trans hle

/-- Membership in the truncated polynomial subspace `ℂ[c]_{r,ρ}` (`d(p) ≤ r`, `δ(p) ≤ ρ`). -/
def inPolySubspace (r ρ : ℕ) (p : SobolevPoly n) : Prop :=
  p.algebraicDegree ≤ r ∧ p.harmonicDegree ≤ ρ
theorem inPolySubspace_def (r ρ : ℕ) (p : SobolevPoly n) :
    inPolySubspace r ρ p = (p.algebraicDegree ≤ r ∧ p.harmonicDegree ≤ ρ) := by rfl
@[simp] theorem inPolySubspace_iff {r ρ : ℕ} {p : SobolevPoly n} :
    inPolySubspace r ρ p ↔ p.algebraicDegree ≤ r ∧ p.harmonicDegree ≤ ρ := Iff.rfl
theorem inPolySubspace_mono {r' r ρ' ρ : ℕ} (hr : r' ≤ r) (hρ : ρ' ≤ ρ) {p : SobolevPoly n}
    (hp : inPolySubspace r' ρ' p) : inPolySubspace r ρ p := ⟨hp.1.trans hr, hp.2.trans hρ⟩
theorem support_subset_monomialIndexFinset_of_inPolySubspace {r ρ : ℕ} {p : SobolevPoly n}
    (hp : inPolySubspace r ρ p) : p.support ⊆ monomialIndexFinset n r ρ := fun _ ha ↦
  mem_monomialIndexFinset_iff.2 ⟨SobolevPoly.algebraicDegree_le_iff.1 hp.1 _ ha,
    SobolevPoly.harmonicDegree_le_iff.1 hp.2 _ ha⟩

/-- The cone of Hermitian polynomial sums of squares `Σ_{r,ρ}` (line 239). -/
def hermitianSOS (n r ρ : ℕ) : Set (SobolevPoly n) :=
  {p | ∃ (k : ℕ) (q : Fin k → SobolevPoly n),
    (∀ i, inPolySubspace r ρ (q i)) ∧ p = ∑ i : Fin k, polyMul (polyStar (q i)) (q i)}
theorem hermitianSOS_def (n r ρ : ℕ) :
    hermitianSOS n r ρ = {p | ∃ (k : ℕ) (q : Fin k → SobolevPoly n),
      (∀ i, inPolySubspace r ρ (q i)) ∧ p = ∑ i : Fin k, polyMul (polyStar (q i)) (q i)} := by rfl
@[simp] theorem mem_hermitianSOS_iff {r ρ : ℕ} {p : SobolevPoly n} :
    p ∈ hermitianSOS n r ρ ↔ ∃ (k : ℕ) (q : Fin k → SobolevPoly n),
      (∀ i, inPolySubspace r ρ (q i)) ∧ p = ∑ i : Fin k, polyMul (polyStar (q i)) (q i) := Iff.rfl
theorem zero_mem_hermitianSOS (n r ρ : ℕ) : (0 : SobolevPoly n) ∈ hermitianSOS n r ρ :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
theorem polyMul_polyStar_self_mem_hermitianSOS {r ρ : ℕ} {q : SobolevPoly n}
    (hq : inPolySubspace r ρ q) : polyMul (polyStar q) q ∈ hermitianSOS n r ρ :=
  ⟨1, fun _ ↦ q, fun _ ↦ hq, by simp⟩
theorem polyOne_mem_hermitianSOS (n r ρ : ℕ) : polyOne n ∈ hermitianSOS n r ρ := by
  simpa using polyMul_polyStar_self_mem_hermitianSOS (q := polyOne n) (r := r) (ρ := ρ)
    ⟨by simp, by simp⟩
theorem add_mem_hermitianSOS {r ρ : ℕ} {p₁ p₂ : SobolevPoly n}
    (h₁ : p₁ ∈ hermitianSOS n r ρ) (h₂ : p₂ ∈ hermitianSOS n r ρ) :
    p₁ + p₂ ∈ hermitianSOS n r ρ := by
  rcases h₁ with ⟨k₁, q₁, hq₁, rfl⟩; rcases h₂ with ⟨k₂, q₂, hq₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.append q₁ q₂, Fin.addCases (by simpa using hq₁) (by simpa using hq₂), ?_⟩
  rw [Fin.sum_univ_add]; congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by simp
theorem smul_mem_hermitianSOS {r ρ : ℕ} {c : ℝ} (hc : 0 ≤ c) {p : SobolevPoly n}
    (hp : p ∈ hermitianSOS n r ρ) : (c : ℂ) • p ∈ hermitianSOS n r ρ := by
  rcases hp with ⟨k, q, hq, rfl⟩
  refine ⟨k, fun i ↦ (Real.sqrt c : ℂ) • q i, fun i ↦
    ⟨(SobolevPoly.algebraicDegree_smul_le _ _).trans (hq i).1,
      (SobolevPoly.harmonicDegree_smul_le _ _).trans (hq i).2⟩, ?_⟩
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [polyStar_smul, Complex.conj_ofReal, smul_polyMul, polyMul_smul, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
theorem sum_mem_hermitianSOS {ι : Type*} {r ρ : ℕ} (s : Finset ι) {f : ι → SobolevPoly n}
    (hf : ∀ i ∈ s, f i ∈ hermitianSOS n r ρ) : ∑ i ∈ s, f i ∈ hermitianSOS n r ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_hermitianSOS n r ρ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_hermitianSOS (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
theorem hermitianSOS_mono {r' r ρ' ρ : ℕ} (hr : r' ≤ r) (hρ : ρ' ≤ ρ) :
    hermitianSOS n r' ρ' ⊆ hermitianSOS n r ρ := fun _ ⟨k, q, hq, h⟩ ↦
  ⟨k, q, fun i ↦ inPolySubspace_mono hr hρ (hq i), h⟩
theorem isHermitianPoly_of_mem_hermitianSOS {r ρ : ℕ} {p : SobolevPoly n}
    (hp : p ∈ hermitianSOS n r ρ) : IsHermitianPoly p := by
  rcases hp with ⟨_, _, _, rfl⟩
  exact isHermitianPoly_sum _ fun _ _ ↦ isHermitianPoly_polyMul_polyStar_self _
theorem algebraicDegree_le_of_mem_hermitianSOS {r ρ : ℕ} {p : SobolevPoly n}
    (hp : p ∈ hermitianSOS n r ρ) : p.algebraicDegree ≤ 2 * r := by
  rcases hp with ⟨_, q, hq, rfl⟩
  refine SobolevPoly.algebraicDegree_sum_le _ _ fun i _ ↦ (algebraicDegree_polyMul_le _ _).trans
    (by rw [algebraicDegree_polyStar]; have := (hq i).1; omega)
theorem harmonicDegree_le_of_mem_hermitianSOS {r ρ : ℕ} {p : SobolevPoly n}
    (hp : p ∈ hermitianSOS n r ρ) : p.harmonicDegree ≤ ρ := by
  rcases hp with ⟨_, q, hq, rfl⟩
  refine SobolevPoly.harmonicDegree_sum_le _ _ fun i _ ↦ (harmonicDegree_polyMul_le _ _).trans
    (by rw [harmonicDegree_polyStar, max_self]; exact (hq i).2)
theorem evalRealPoly_nonneg_of_mem_hermitianSOS {r ρ : ℕ} {p : SobolevPoly n}
    (hp : p ∈ hermitianSOS n r ρ) (c : LpReal n) : 0 ≤ evalRealPoly p c := by
  rcases hp with ⟨_, q, _, rfl⟩
  rw [evalRealPoly, evalFourierPoly_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ by
    change 0 ≤ evalRealPoly (polyMul (polyStar (q i)) (q i)) c
    rw [evalRealPoly_polyMul_polyStar_self]; exact sq_nonneg _

/-- The truncated quadratic module `Q_{r,ρ}` associated to the Fourier ellipsoid (line 240). -/
def quadModule (n m : ℕ) : ℕ → ℕ → Set (SobolevPoly n)
  | 0, ρ => hermitianSOS n 0 ρ
  | r + 1, ρ => {p | ∃ s₀ ∈ hermitianSOS n (r + 1) ρ, ∃ s₁ ∈ hermitianSOS n r ρ,
      p = s₀ + polyMul s₁ (truncNormPoly n m ρ)}
theorem quadModule_zero_def (n m ρ : ℕ) : quadModule n m 0 ρ = hermitianSOS n 0 ρ := by rfl
theorem quadModule_succ_def (n m r ρ : ℕ) :
    quadModule n m (r + 1) ρ = {p | ∃ s₀ ∈ hermitianSOS n (r + 1) ρ, ∃ s₁ ∈ hermitianSOS n r ρ,
      p = s₀ + polyMul s₁ (truncNormPoly n m ρ)} := by rfl
@[simp] theorem mem_quadModule_zero_iff {ρ : ℕ} {p : SobolevPoly n} :
    p ∈ quadModule n m 0 ρ ↔ p ∈ hermitianSOS n 0 ρ := Iff.rfl
@[simp] theorem mem_quadModule_succ_iff {r ρ : ℕ} {p : SobolevPoly n} :
    p ∈ quadModule n m (r + 1) ρ ↔ ∃ s₀ ∈ hermitianSOS n (r + 1) ρ, ∃ s₁ ∈ hermitianSOS n r ρ,
      p = s₀ + polyMul s₁ (truncNormPoly n m ρ) := Iff.rfl
theorem hermitianSOS_subset_quadModule (n m r ρ : ℕ) :
    hermitianSOS n r ρ ⊆ quadModule n m r ρ := by
  cases r with
  | zero => exact Set.Subset.rfl
  | succ r => exact fun s₀ hs₀ ↦ ⟨s₀, hs₀, 0, zero_mem_hermitianSOS n r ρ, by simp⟩
theorem zero_mem_quadModule (n m r ρ : ℕ) : (0 : SobolevPoly n) ∈ quadModule n m r ρ :=
  hermitianSOS_subset_quadModule n m r ρ (zero_mem_hermitianSOS n r ρ)
theorem polyOne_mem_quadModule (n m r ρ : ℕ) : polyOne n ∈ quadModule n m r ρ :=
  hermitianSOS_subset_quadModule n m r ρ (polyOne_mem_hermitianSOS n r ρ)
theorem add_mem_quadModule {r ρ : ℕ} {p₁ p₂ : SobolevPoly n}
    (h₁ : p₁ ∈ quadModule n m r ρ) (h₂ : p₂ ∈ quadModule n m r ρ) :
    p₁ + p₂ ∈ quadModule n m r ρ := by
  cases r with
  | zero => exact add_mem_hermitianSOS h₁ h₂
  | succ r =>
    rcases h₁ with ⟨s₀, hs₀, s₁, hs₁, rfl⟩; rcases h₂ with ⟨t₀, ht₀, t₁, ht₁, rfl⟩
    exact ⟨s₀ + t₀, add_mem_hermitianSOS hs₀ ht₀, s₁ + t₁, add_mem_hermitianSOS hs₁ ht₁,
      by rw [add_polyMul]; abel⟩
theorem smul_mem_quadModule {r ρ : ℕ} {c : ℝ} (hc : 0 ≤ c) {p : SobolevPoly n}
    (hp : p ∈ quadModule n m r ρ) : (c : ℂ) • p ∈ quadModule n m r ρ := by
  cases r with
  | zero => exact smul_mem_hermitianSOS hc hp
  | succ r =>
    rcases hp with ⟨s₀, hs₀, s₁, hs₁, rfl⟩
    exact ⟨(c : ℂ) • s₀, smul_mem_hermitianSOS hc hs₀,
      (c : ℂ) • s₁, smul_mem_hermitianSOS hc hs₁, by rw [smul_add, smul_polyMul]⟩

private theorem polyMul_sos_weighted_pair_mem_hermitianSOS {r ρ : ℕ} {s : SobolevPoly n}
    (hs : s ∈ hermitianSOS n r ρ) {a : Fin n → ℤ} (ha : a ∈ modeBoxInt n ρ) :
    polyMul s ((sobolevWeight n m a : ℂ) • Finsupp.single ({a, -a} : Multiset (Fin n → ℤ)) 1) ∈
      hermitianSOS n (r + 1) ρ := by
  let w : SobolevPoly n := Finsupp.single {a} (Real.sqrt (sobolevWeight n m a) : ℂ)
  have hne : (Real.sqrt (sobolevWeight n m a) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (sobolevWeight_pos n m a)).ne'
  have hw_deg : inPolySubspace 1 ρ w := ⟨by simp [w, hne], by
    rw [SobolevPoly.harmonicDegree_single _ hne, harmonicDegree_singleton, Finset.sup_le_iff]
    exact fun i _ ↦ mem_modeBoxInt_iff.1 ha i⟩
  have hpair : (sobolevWeight n m a : ℂ) • Finsupp.single ({a, -a} : Multiset (Fin n → ℤ)) 1 =
      polyMul (polyStar w) w := by
    rw [polyStar_single, Complex.conj_ofReal, polyMul_single, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sobolevWeight_nonneg n m a), Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 1; simp only [Multiset.map_singleton, Multiset.singleton_add, Multiset.insert_eq_cons]
    exact Multiset.cons_swap a (-a) 0
  rcases hs with ⟨k, q, hq, rfl⟩
  refine ⟨k, fun i ↦ polyMul (q i) w, fun i ↦
    ⟨(algebraicDegree_polyMul_le _ _).trans (Nat.add_le_add (hq i).1 hw_deg.1),
      (harmonicDegree_polyMul_le _ _).trans (max_le (hq i).2 hw_deg.2)⟩, ?_⟩
  rw [sum_polyMul, hpair]; refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only
  rw [polyStar_polyMul, polyMul_assoc, polyMul_assoc, ← polyMul_assoc (q i) (polyStar w) w,
    polyMul_comm (q i) (polyStar w), polyMul_assoc]

theorem quadModule_mono {r' r ρ' ρ : ℕ} (hr : r' ≤ r) (hρ : ρ' ≤ ρ) :
    quadModule n m r' ρ' ⊆ quadModule n m r ρ := by
  cases r' with
  | zero =>
    exact (hermitianSOS_mono (Nat.zero_le r) hρ).trans (hermitianSOS_subset_quadModule n m r ρ)
  | succ r' =>
    cases r with
    | zero => omega
    | succ r =>
      have hr' : r' ≤ r := Nat.succ_le_succ_iff.1 hr
      rintro p ⟨s₀, hs₀, s₁, hs₁, rfl⟩; classical
      let term : (Fin n → ℤ) → SobolevPoly n := fun a ↦
        (sobolevWeight n m a : ℂ) • Finsupp.single ({a, -a} : Multiset (Fin n → ℤ)) (1 : ℂ)
      have hdiff : truncNormPoly n m ρ' = truncNormPoly n m ρ +
          ∑ a ∈ modeBoxInt n ρ \ modeBoxInt n ρ', term a := by
        have hsum := Finset.sum_sdiff (modeBoxInt_mono (n := n) hρ) (f := term)
        change polyOne n - ∑ a ∈ modeBoxInt n ρ', term a =
          polyOne n - ∑ a ∈ modeBoxInt n ρ, term a + ∑ a ∈ modeBoxInt n ρ \ modeBoxInt n ρ', term a
        rw [← hsum]; abel
      have hrem : polyMul s₁ (∑ a ∈ modeBoxInt n ρ \ modeBoxInt n ρ', term a) ∈
          hermitianSOS n (r + 1) ρ := by
        rw [polyMul_sum]; exact sum_mem_hermitianSOS _ fun a ha ↦
          polyMul_sos_weighted_pair_mem_hermitianSOS (hermitianSOS_mono hr' hρ hs₁)
            (Finset.mem_sdiff.1 ha).1
      exact ⟨s₀ + polyMul s₁ (∑ a ∈ modeBoxInt n ρ \ modeBoxInt n ρ', term a),
        add_mem_hermitianSOS (hermitianSOS_mono hr hρ hs₀) hrem,
        s₁, hermitianSOS_mono hr' hρ hs₁, by rw [hdiff, polyMul_add]; abel⟩

theorem isHermitianPoly_of_mem_quadModule {r ρ : ℕ} {p : SobolevPoly n}
    (hp : p ∈ quadModule n m r ρ) : IsHermitianPoly p := by
  cases r with
  | zero => exact isHermitianPoly_of_mem_hermitianSOS hp
  | succ r =>
    rcases hp with ⟨s₀, hs₀, s₁, hs₁, rfl⟩
    exact (isHermitianPoly_of_mem_hermitianSOS hs₀).add
      ((isHermitianPoly_of_mem_hermitianSOS hs₁).polyMul (isHermitianPoly_truncNormPoly n m ρ))
theorem algebraicDegree_le_of_mem_quadModule {r ρ : ℕ} {p : SobolevPoly n}
    (hp : p ∈ quadModule n m r ρ) : p.algebraicDegree ≤ 2 * r := by
  cases r with
  | zero => exact algebraicDegree_le_of_mem_hermitianSOS hp
  | succ r =>
    rcases hp with ⟨s₀, hs₀, s₁, hs₁, rfl⟩
    refine (SobolevPoly.algebraicDegree_add_le _ _).trans
      (max_le (algebraicDegree_le_of_mem_hermitianSOS hs₀) ((algebraicDegree_polyMul_le _ _).trans
        (by have := algebraicDegree_le_of_mem_hermitianSOS hs₁
            have := algebraicDegree_truncNormPoly_le n m ρ; omega)))
theorem harmonicDegree_le_of_mem_quadModule {r ρ : ℕ} {p : SobolevPoly n}
    (hp : p ∈ quadModule n m r ρ) : p.harmonicDegree ≤ ρ := by
  cases r with
  | zero => exact harmonicDegree_le_of_mem_hermitianSOS hp
  | succ r =>
    rcases hp with ⟨s₀, hs₀, s₁, hs₁, rfl⟩
    refine (SobolevPoly.harmonicDegree_add_le _ _).trans
      (max_le (harmonicDegree_le_of_mem_hermitianSOS hs₀) ((harmonicDegree_polyMul_le _ _).trans
        (max_le (harmonicDegree_le_of_mem_hermitianSOS hs₁)
          (harmonicDegree_truncNormPoly_le n m ρ))))
theorem evalRealPoly_nonneg_of_mem_quadModule {r ρ : ℕ} {p : SobolevPoly n}
    (hp : p ∈ quadModule n m r ρ) {c : LpReal n} (hc : c ∈ fourierEllipsoidReal n m) :
    0 ≤ evalRealPoly p c := by
  cases r with
  | zero => exact evalRealPoly_nonneg_of_mem_hermitianSOS hp c
  | succ r =>
    rcases hp with ⟨s₀, hs₀, s₁, hs₁, rfl⟩
    rw [evalRealPoly_add, evalRealPoly_polyMul_of_isHermitianPoly
      (isHermitianPoly_of_mem_hermitianSOS hs₁) (isHermitianPoly_truncNormPoly n m ρ)]
    exact add_nonneg (evalRealPoly_nonneg_of_mem_hermitianSOS hs₀ c)
      (mul_nonneg (evalRealPoly_nonneg_of_mem_hermitianSOS hs₁ c)
        (evalRealPoly_truncNormPoly_nonneg hc))

/-- The infinite quadratic module `Q_{∞,∞} = ⋃_{r,ρ} Q_{r,ρ}` (line 268). -/
def quadModuleInf (n m : ℕ) : Set (SobolevPoly n) := ⋃ r, ⋃ ρ, quadModule n m r ρ
theorem quadModuleInf_def (n m : ℕ) : quadModuleInf n m = ⋃ r, ⋃ ρ, quadModule n m r ρ := by rfl
@[simp] theorem mem_quadModuleInf_iff {p : SobolevPoly n} :
    p ∈ quadModuleInf n m ↔ ∃ r ρ, p ∈ quadModule n m r ρ := by simp [quadModuleInf]
theorem quadModule_subset_quadModuleInf (n m r ρ : ℕ) :
    quadModule n m r ρ ⊆ quadModuleInf n m := fun _ hp ↦ mem_quadModuleInf_iff.2 ⟨r, ρ, hp⟩
theorem isHermitianPoly_of_mem_quadModuleInf {p : SobolevPoly n}
    (hp : p ∈ quadModuleInf n m) : IsHermitianPoly p := by
  rcases mem_quadModuleInf_iff.1 hp with ⟨_, _, h⟩; exact isHermitianPoly_of_mem_quadModule h
theorem evalRealPoly_nonneg_of_mem_quadModuleInf {p : SobolevPoly n}
    (hp : p ∈ quadModuleInf n m) {c : LpReal n} (hc : c ∈ fourierEllipsoidReal n m) :
    0 ≤ evalRealPoly p c := by
  rcases mem_quadModuleInf_iff.1 hp with ⟨_, _, h⟩; exact evalRealPoly_nonneg_of_mem_quadModule h hc

end QuadraticModules

/-! ### 3. Riesz Functional, Outer Approximations, and Proposition 5 -/

section OuterApproximations
variable {n m N : ℕ}

/-- Hermitian symmetry condition `y(a.map (-·)) = conj (y a)` for a moment sequence `y`. -/
def IsHermitianSeq (y : Multiset (Fin n → ℤ) → ℂ) : Prop :=
  ∀ a, y (a.map (-·)) = starRingEnd ℂ (y a)
theorem isHermitianSeq_def (y : Multiset (Fin n → ℤ) → ℂ) :
    IsHermitianSeq y = ∀ a, y (a.map (-·)) = starRingEnd ℂ (y a) := by rfl
@[simp] theorem isHermitianSeq_iff {y : Multiset (Fin n → ℤ) → ℂ} :
    IsHermitianSeq y ↔ ∀ a, y (a.map (-·)) = starRingEnd ℂ (y a) := Iff.rfl
theorem isHermitianSeq_fourierMomentReal (m : ℕ) (ν : Measure (LpReal n)) :
    IsHermitianSeq (fourierMomentReal m ν) := fun a ↦ by
  rw [fourierMomentReal_def, fourierMomentReal_def, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun c ↦ fourierMonomial_map_neg a c)

/-- The Riesz linear functional `ℓ_y(p) = ∑_a p_a y_a` (line 241). -/
def rieszEval (y : Multiset (Fin n → ℤ) → ℂ) (p : SobolevPoly n) : ℂ := p.sum fun a z ↦ z * y a
theorem rieszEval_def (y : Multiset (Fin n → ℤ) → ℂ) (p : SobolevPoly n) :
    rieszEval y p = p.sum fun a z ↦ z * y a := by rfl
@[simp] theorem rieszEval_zero (y : Multiset (Fin n → ℤ) → ℂ) : rieszEval y 0 = 0 := by
  simp [rieszEval]
@[simp] theorem rieszEval_single (y : Multiset (Fin n → ℤ) → ℂ) (a : Multiset (Fin n → ℤ))
    (z : ℂ) : rieszEval y (Finsupp.single a z) = z * y a := by simp [rieszEval]
@[simp] theorem rieszEval_add (y : Multiset (Fin n → ℤ) → ℂ) (p q : SobolevPoly n) :
    rieszEval y (p + q) = rieszEval y p + rieszEval y q := by
  simp [rieszEval, Finsupp.sum_add_index', add_mul]
@[simp] theorem rieszEval_smul (y : Multiset (Fin n → ℤ) → ℂ) (z : ℂ) (p : SobolevPoly n) :
    rieszEval y (z • p) = z * rieszEval y p := by
  simp [rieszEval, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_assoc]
theorem rieszEval_sum {ι : Type*} (s : Finset ι) (y : Multiset (Fin n → ℤ) → ℂ)
    (f : ι → SobolevPoly n) : rieszEval y (∑ i ∈ s, f i) = ∑ i ∈ s, rieszEval y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, ih]
theorem rieszEval_polyStar {y : Multiset (Fin n → ℤ) → ℂ} (hy : IsHermitianSeq y)
    (p : SobolevPoly n) : rieszEval y (polyStar p) = starRingEnd ℂ (rieszEval y p) := by
  induction p using Finsupp.induction_linear with
  | zero => simp | add _ _ ih₁ ih₂ => simp [ih₁, ih₂] | single a z => simp [hy a]
theorem rieszEval_im_eq_zero {y : Multiset (Fin n → ℤ) → ℂ} (hy : IsHermitianSeq y)
    {p : SobolevPoly n} (hp : IsHermitianPoly p) : (rieszEval y p).im = 0 := by
  have h := rieszEval_polyStar hy p; rw [hp] at h; exact Complex.conj_eq_iff_im.1 h.symm
private theorem norm_fourierMonomial_le_of_mem_fourierEllipsoidReal (a : Multiset (Fin n → ℤ))
    {c : LpReal n} (hc : c ∈ fourierEllipsoidReal n m) :
    ‖fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖ ≤ 1 := by
  have hcE := mem_fourierEllipsoidReal_iff.1 hc
  induction a using Multiset.induction_on with
  | empty => simp
  | cons v a ih =>
    rw [fourierMonomial_cons, norm_mul]
    have hv : ‖(c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) v‖ ≤ 1 :=
      (fourierEllipsoid_subset_hilbertBox hcE v).trans
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_sobolevWeight n m v) (by norm_num))
    exact (mul_le_mul hv ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
private theorem norm_evalFourierPoly_le_of_mem_fourierEllipsoidReal (p : SobolevPoly n)
    {c : LpReal n} (hc : c ∈ fourierEllipsoidReal n m) :
    ‖evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖ ≤ ∑ a ∈ p.support, ‖p a‖ := by
  rw [evalFourierPoly_def, Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (norm_fourierMonomial_le_of_mem_fourierEllipsoidReal a hc)
theorem rieszEval_fourierMomentReal (ν : Measure (LpReal n))
    [IsFiniteMeasure (ν.restrict (fourierEllipsoidReal n m))] (p : SobolevPoly n) :
    rieszEval (fourierMomentReal m ν) p =
      ∫ c in fourierEllipsoidReal n m, evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂ν := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ ih₁ ih₂ =>
    have hi (q : SobolevPoly n) : IntegrableOn
        (fun c : LpReal n ↦ evalFourierPoly q (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2))
        (fourierEllipsoidReal n m) ν :=
      Integrable.of_bound
        ((continuous_evalFourierPoly q).comp continuous_subtype_val).aestronglyMeasurable
        (∑ a ∈ q.support, ‖q a‖) <| by
          filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
          exact norm_evalFourierPoly_le_of_mem_fourierEllipsoidReal q hc
    simp only [rieszEval_add, evalFourierPoly_add, ih₁, ih₂]
    exact (integral_add (hi p₁) (hi p₂)).symm
  | single a z =>
    simp only [rieszEval_single, evalFourierPoly_single, fourierMomentReal_def, integral_const_mul]

/-- Algebraic degree `d_A = max_{a ∈ A} d_a` of a finite index tuple `A` (line 242). -/
def indexAlgDegree (A : Fin N → Multiset (Fin n → ℤ)) : ℕ :=
  Finset.univ.sup fun i ↦ algebraicDegree (A i)
/-- Harmonic degree `ρ_A = max_{a ∈ A} δ_a` of a finite index tuple `A` (line 243). -/
def indexHarmDegree (A : Fin N → Multiset (Fin n → ℤ)) : ℕ :=
  Finset.univ.sup fun i ↦ harmonicDegree (A i)
theorem indexAlgDegree_def (A : Fin N → Multiset (Fin n → ℤ)) :
    indexAlgDegree A = Finset.univ.sup fun i ↦ algebraicDegree (A i) := by rfl
theorem indexHarmDegree_def (A : Fin N → Multiset (Fin n → ℤ)) :
    indexHarmDegree A = Finset.univ.sup fun i ↦ harmonicDegree (A i) := by rfl
theorem algebraicDegree_le_indexAlgDegree (A : Fin N → Multiset (Fin n → ℤ)) (i : Fin N) :
    algebraicDegree (A i) ≤ indexAlgDegree A :=
  Finset.le_sup (f := fun j ↦ algebraicDegree (A j)) (Finset.mem_univ i)
theorem harmonicDegree_le_indexHarmDegree (A : Fin N → Multiset (Fin n → ℤ)) (i : Fin N) :
    harmonicDegree (A i) ≤ indexHarmDegree A :=
  Finset.le_sup (f := fun j ↦ harmonicDegree (A j)) (Finset.mem_univ i)

/-- Outer moment cone approximation `C^{out}_{r,ρ}(A)` (line 246). -/
def outerMomentCone (n m N r ρ : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) : Set (Fin N → ℂ) :=
  {v | ∃ y : Multiset (Fin n → ℤ) → ℂ, IsHermitianSeq y ∧
    (∀ p ∈ quadModule n m r ρ, 0 ≤ (rieszEval y p).re) ∧ ∀ i, v i = y (A i)}
theorem outerMomentCone_def (n m N r ρ : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) :
    outerMomentCone n m N r ρ A = {v | ∃ y : Multiset (Fin n → ℤ) → ℂ, IsHermitianSeq y ∧
      (∀ p ∈ quadModule n m r ρ, 0 ≤ (rieszEval y p).re) ∧ ∀ i, v i = y (A i)} := by rfl
@[simp] theorem mem_outerMomentCone_iff {r ρ : ℕ} {A : Fin N → Multiset (Fin n → ℤ)}
    {v : Fin N → ℂ} :
    v ∈ outerMomentCone n m N r ρ A ↔ ∃ y : Multiset (Fin n → ℤ) → ℂ, IsHermitianSeq y ∧
      (∀ p ∈ quadModule n m r ρ, 0 ≤ (rieszEval y p).re) ∧ ∀ i, v i = y (A i) := Iff.rfl
/-- Infinite outer moment cone `C^{out}_{∞,∞}(A)` defined by `Q_{∞,∞}`. -/
def outerMomentConeInf (n m N : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) : Set (Fin N → ℂ) :=
  {v | ∃ y : Multiset (Fin n → ℤ) → ℂ, IsHermitianSeq y ∧
    (∀ p ∈ quadModuleInf n m, 0 ≤ (rieszEval y p).re) ∧ ∀ i, v i = y (A i)}
theorem outerMomentConeInf_def (n m N : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) :
    outerMomentConeInf n m N A = {v | ∃ y : Multiset (Fin n → ℤ) → ℂ, IsHermitianSeq y ∧
      (∀ p ∈ quadModuleInf n m, 0 ≤ (rieszEval y p).re) ∧ ∀ i, v i = y (A i)} := by rfl
@[simp] theorem mem_outerMomentConeInf_iff {A : Fin N → Multiset (Fin n → ℤ)} {v : Fin N → ℂ} :
    v ∈ outerMomentConeInf n m N A ↔ ∃ y : Multiset (Fin n → ℤ) → ℂ, IsHermitianSeq y ∧
      (∀ p ∈ quadModuleInf n m, 0 ≤ (rieszEval y p).re) ∧ ∀ i, v i = y (A i) := Iff.rfl
theorem outerMomentCone_anti {r' r ρ' ρ : ℕ} (hr : r' ≤ r) (hρ : ρ' ≤ ρ)
    (A : Fin N → Multiset (Fin n → ℤ)) :
    outerMomentCone n m N r ρ A ⊆ outerMomentCone n m N r' ρ' A := fun _ ⟨y, hy, hpos, hv⟩ ↦
  ⟨y, hy, fun p hp ↦ hpos p (quadModule_mono hr hρ hp), hv⟩
theorem outerMomentConeInf_subset_outerMomentCone (n m N r ρ : ℕ)
    (A : Fin N → Multiset (Fin n → ℤ)) :
    outerMomentConeInf n m N A ⊆ outerMomentCone n m N r ρ A := fun _ ⟨y, hy, hpos, hv⟩ ↦
  ⟨y, hy, fun p hp ↦ hpos p (quadModule_subset_quadModuleInf n m r ρ hp), hv⟩
private theorem rieszEval_fourierMomentReal_re_nonneg (ν : Measure (LpReal n))
    [IsFiniteMeasure (ν.restrict (fourierEllipsoidReal n m))] {p : SobolevPoly n}
    (hpH : IsHermitianPoly p) (hpnn : ∀ c ∈ fourierEllipsoidReal n m, 0 ≤ evalRealPoly p c) :
    0 ≤ (rieszEval (fourierMomentReal m ν) p).re := by
  have heq : (fun c : LpReal n ↦ evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) =
      fun c ↦ (evalRealPoly p c : ℂ) := funext fun c ↦ (hpH.ofReal_evalRealPoly c).symm
  rw [rieszEval_fourierMomentReal, heq, integral_complex_ofReal, Complex.ofReal_re]
  exact setIntegral_nonneg (measurableSet_fourierEllipsoidReal n m) hpnn
/-- **Proposition 5 (outer inclusion)**: `C(A) ⊆ C^{out}_{r,ρ}(A)`. -/
theorem sobolevMomentConeReal_subset_outerMomentCone (n m N r ρ : ℕ)
    (A : Fin N → Multiset (Fin n → ℤ)) :
    sobolevMomentConeReal n m N A ⊆ outerMomentCone n m N r ρ A := by
  rw [sobolevMomentConeReal_eq_fourierMomentConeReal]; intro v hv
  rcases mem_fourierMomentConeReal_iff.1 hv with ⟨ν, _, _, hν⟩
  exact ⟨fourierMomentReal m ν, isHermitianSeq_fourierMomentReal m ν, fun _ hp ↦
    rieszEval_fourierMomentReal_re_nonneg ν (isHermitianPoly_of_mem_quadModule hp)
      fun _ hc ↦ evalRealPoly_nonneg_of_mem_quadModule hp hc, hν⟩
theorem sobolevMomentConeReal_subset_outerMomentConeInf (n m N : ℕ)
    (A : Fin N → Multiset (Fin n → ℤ)) :
    sobolevMomentConeReal n m N A ⊆ outerMomentConeInf n m N A := by
  rw [sobolevMomentConeReal_eq_fourierMomentConeReal]; intro v hv
  rcases mem_fourierMomentConeReal_iff.1 hv with ⟨ν, _, _, hν⟩
  exact ⟨fourierMomentReal m ν, isHermitianSeq_fourierMomentReal m ν, fun _ hp ↦
    rieszEval_fourierMomentReal_re_nonneg ν (isHermitianPoly_of_mem_quadModuleInf hp)
      fun _ hc ↦ evalRealPoly_nonneg_of_mem_quadModuleInf hp hc, hν⟩

/-- A subset `S ⊆ ℂ^N` is semidefinite representable if it is an `ℝ`-linear image of a
finite-dimensional real `Matrix.spectrahedron` (Proposition 5 footnote, line 251). -/
def IsSemidefiniteRepresentable (S : Set (Fin N → ℂ)) : Prop :=
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (H₀ : Matrix κ κ ℝ) (H : ι → Matrix κ κ ℝ)
    (π : (ι → ℝ) →ₗ[ℝ] (Fin N → ℂ)), S = π '' Matrix.spectrahedron H₀ H
theorem isSemidefiniteRepresentable_def (S : Set (Fin N → ℂ)) :
    IsSemidefiniteRepresentable S = (∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
      (H₀ : Matrix κ κ ℝ) (H : ι → Matrix κ κ ℝ) (π : (ι → ℝ) →ₗ[ℝ] (Fin N → ℂ)),
      S = π '' Matrix.spectrahedron H₀ H) := by rfl
@[simp] theorem isSemidefiniteRepresentable_iff {S : Set (Fin N → ℂ)} :
    IsSemidefiniteRepresentable S ↔ ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ)
      (H₀ : Matrix κ κ ℝ) (H : ι → Matrix κ κ ℝ) (π : (ι → ℝ) →ₗ[ℝ] (Fin N → ℂ)),
      S = π '' Matrix.spectrahedron H₀ H := Iff.rfl

/-! #### Realification and linear-pencil engine for Propositions 5 and 8 -/

private def realifyMatrix {α : Type} (M : Matrix α α ℂ) : Matrix (α ⊕ α) (α ⊕ α) ℝ :=
  Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im) (M.map Complex.re)
private def realifyMatrixLM (α : Type) : Matrix α α ℂ →ₗ[ℝ] Matrix (α ⊕ α) (α ⊕ α) ℝ where
  toFun := realifyMatrix
  map_add' _ _ := by ext (i | i) (j | j) <;> simp [realifyMatrix]; ring
  map_smul' _ _ := by ext (i | i) (j | j) <;> simp [realifyMatrix, mul_neg]
private theorem isHermitian_realifyMatrix_iff {α : Type} (M : Matrix α α ℂ) :
    (realifyMatrix M).IsHermitian ↔ M.IsHermitian := by
  constructor
  · intro h; ext i j
    have hre := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
    have him := congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
    simp only [Matrix.conjTranspose_apply, star_trivial, realifyMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.map_apply,
      Matrix.neg_apply] at hre him
    exact Complex.ext (by simp [Matrix.conjTranspose_apply, hre])
      (by simp [Matrix.conjTranspose_apply, him])
  · intro h
    have hre (i j : α) : (M j i).re = (M i j).re := by
      simpa [Matrix.conjTranspose_apply] using congrArg Complex.re (congrFun (congrFun h i) j)
    have him (i j : α) : -(M j i).im = (M i j).im := by
      simpa [Matrix.conjTranspose_apply] using congrArg Complex.im (congrFun (congrFun h i) j)
    ext (i | i) (j | j) <;>
      simp only [Matrix.conjTranspose_apply, star_trivial, realifyMatrix, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.map_apply, Matrix.neg_apply] <;> linarith [hre i j, him i j]
private theorem realifyMatrix_quadForm {α : Type} [Fintype α] (M : Matrix α α ℂ)
    (v : α ⊕ α → ℝ) :
    star v ⬝ᵥ (realifyMatrix M).mulVec v =
      (star (fun i ↦ (⟨v (Sum.inl i), v (Sum.inr i)⟩ : ℂ)) ⬝ᵥ
        M.mulVec (fun i ↦ ⟨v (Sum.inl i), v (Sum.inr i)⟩)).re := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, realifyMatrix,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.neg_apply, Complex.re_sum, Complex.im_sum,
    Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
private theorem posSemidef_realifyMatrix_iff {α : Type} [Finite α] (M : Matrix α α ℂ) :
    (realifyMatrix M).PosSemidef ↔ M.PosSemidef := by
  have := Fintype.ofFinite α
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec,
    isHermitian_realifyMatrix_iff]
  refine and_congr_right fun hM ↦ ⟨fun h z ↦ ?_, fun h v ↦ ?_⟩
  · have him : (star z ⬝ᵥ M.mulVec z).im = 0 := by
      rw [← Complex.conj_eq_iff_im]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : starRingEnd ℂ (M j i) = M i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM i) j
      rw [hij]; ring
    have hre : 0 ≤ (star z ⬝ᵥ M.mulVec z).re := by
      have hv := h (Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im))
      rw [realifyMatrix_quadForm] at hv
      simpa only [Sum.elim_inl, Sum.elim_inr, Complex.eta] using hv
    exact Complex.le_def.2 ⟨hre, him.symm⟩
  · rw [realifyMatrix_quadForm]
    exact (Complex.le_def.1 (h fun i ↦ ⟨v (Sum.inl i), v (Sum.inr i)⟩)).1
private theorem posSemidef_fromBlocks_zero_iff {α β : Type} [Finite α] [Finite β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    (Matrix.fromBlocks A (0 : Matrix α β ℝ) (0 : Matrix β α ℝ) B).PosSemidef ↔
      A.PosSemidef ∧ B.PosSemidef := by
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  have hh : (Matrix.fromBlocks A (0 : Matrix α β ℝ) (0 : Matrix β α ℝ) B).IsHermitian ↔
      A.IsHermitian ∧ B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]
    refine ⟨fun h ↦ ⟨by ext i j; simpa using congrFun (congrFun h (Sum.inl i)) (Sum.inl j),
      by ext i j; simpa using congrFun (congrFun h (Sum.inr i)) (Sum.inr j)⟩,
      fun ⟨hA, hB⟩ ↦ by rw [hA.eq, hB.eq, Matrix.conjTranspose_zero]⟩
  have hquad (v : α ⊕ β → ℝ) :
      star v ⬝ᵥ (Matrix.fromBlocks A 0 0 B).mulVec v =
        star (v ∘ Sum.inl) ⬝ᵥ A.mulVec (v ∘ Sum.inl) +
          star (v ∘ Sum.inr) ⬝ᵥ B.mulVec (v ∘ Sum.inr) := by
    simp [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
  refine ⟨fun ⟨hH, hq⟩ ↦ ⟨⟨(hh.1 hH).1, fun x ↦ ?_⟩, ⟨(hh.1 hH).2, fun y ↦ ?_⟩⟩,
    fun ⟨⟨hA, hqA⟩, ⟨hB, hqB⟩⟩ ↦
      ⟨hh.2 ⟨hA, hB⟩, fun v ↦ by rw [hquad]; exact add_nonneg (hqA _) (hqB _)⟩⟩
  · have h := hq (Sum.elim x 0); rw [hquad] at h; simpa using h
  · have h := hq (Sum.elim 0 y); rw [hquad] at h; simpa using h
private theorem isSemidefiniteRepresentable_of_linear_posSemidef {ι κ : Type}
    [Finite ι] [Finite κ] (L : (ι → ℝ) →ₗ[ℝ] Matrix κ κ ℝ) (π : (ι → ℝ) →ₗ[ℝ] (Fin N → ℂ))
    {S : Set (Fin N → ℂ)} (hS : S = π '' {u : ι → ℝ | (L u).PosSemidef}) :
    IsSemidefiniteRepresentable S := by
  classical
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  refine ⟨ι, κ, ‹_›, ‹_›, 0, fun l ↦ L (Pi.single l 1), π, ?_⟩
  rw [hS]; congr 1; ext u
  change (L u).PosSemidef ↔ (Matrix.lmiEval 0 (fun l ↦ L (Pi.single l 1)) u).PosSemidef
  rw [Matrix.lmiEval_def, zero_add]
  have hu : u = ∑ l : ι, u l • Pi.single l (1 : ℝ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  have hL : L u = ∑ l : ι, u l • L (Pi.single l 1) := by
    conv_lhs => rw [hu]
    rw [map_sum]; exact Finset.sum_congr rfl fun l _ ↦ map_smul L (u l) _
  rw [hL]
private theorem isSemidefiniteRepresentable_of_complex_linear_posSemidef {ι α : Type}
    [Finite ι] [Finite α] (M : (ι → ℝ) →ₗ[ℝ] Matrix α α ℂ) (π : (ι → ℝ) →ₗ[ℝ] (Fin N → ℂ))
    {S : Set (Fin N → ℂ)} (hS : S = π '' {u : ι → ℝ | (M u).PosSemidef}) :
    IsSemidefiniteRepresentable S :=
  isSemidefiniteRepresentable_of_linear_posSemidef ((realifyMatrixLM α).comp M) π (by
    rw [hS]; congr 1; ext u; exact (posSemidef_realifyMatrix_iff (M u)).symm)
private theorem isSemidefiniteRepresentable_of_two_complex_linear_posSemidef {ι α β : Type}
    [Finite ι] [Finite α] [Finite β]
    (M₁ : (ι → ℝ) →ₗ[ℝ] Matrix α α ℂ) (M₂ : (ι → ℝ) →ₗ[ℝ] Matrix β β ℂ)
    (π : (ι → ℝ) →ₗ[ℝ] (Fin N → ℂ)) {S : Set (Fin N → ℂ)}
    (hS : S = π '' {u : ι → ℝ | (M₁ u).PosSemidef ∧ (M₂ u).PosSemidef}) :
    IsSemidefiniteRepresentable S := by
  let L : (ι → ℝ) →ₗ[ℝ] Matrix ((α ⊕ α) ⊕ (β ⊕ β)) ((α ⊕ α) ⊕ (β ⊕ β)) ℝ :=
    { toFun := fun u ↦ Matrix.fromBlocks (realifyMatrixLM α (M₁ u)) 0 0 (realifyMatrixLM β (M₂ u))
      map_add' := fun u v ↦ by simp [Matrix.fromBlocks_add]
      map_smul' := fun t u ↦ by simp [Matrix.fromBlocks_smul] }
  refine isSemidefiniteRepresentable_of_linear_posSemidef L π ?_
  rw [hS]; congr 1; ext u
  change ((M₁ u).PosSemidef ∧ (M₂ u).PosSemidef) ↔
    (Matrix.fromBlocks (realifyMatrix (M₁ u)) 0 0 (realifyMatrix (M₂ u))).PosSemidef
  rw [posSemidef_fromBlocks_zero_iff, posSemidef_realifyMatrix_iff, posSemidef_realifyMatrix_iff]

private theorem finsupp_sum_apply {α ι M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert i s hi _ => simp [Finset.sum_insert hi]

private def weightedMomentMatrix (n r ρ : ℕ) (g : SobolevPoly n) (y : Multiset (Fin n → ℤ) → ℂ) :
    Matrix ↥(monomialIndexFinset n r ρ) ↥(monomialIndexFinset n r ρ) ℂ :=
  fun a b ↦ rieszEval y (polyMul (Finsupp.single (a.1.map (-·) + b.1) 1) g)
private theorem poly_eq_sum_monomialIndex {r ρ : ℕ} {q : SobolevPoly n}
    (hq : inPolySubspace r ρ q) :
    q = ∑ a : ↥(monomialIndexFinset n r ρ), Finsupp.single a.1 (q a.1) := by
  classical ext b; rw [finsupp_sum_apply]; simp only [Finsupp.single_apply]
  by_cases hb : b ∈ monomialIndexFinset n r ρ
  · rw [Finset.sum_eq_single ⟨b, hb⟩ (fun _ _ hab ↦ ite_eq_right fun h ↦ hab (Subtype.ext h))
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun a _ ↦ ite_eq_right (fun h : a.1 = b ↦ hb (h ▸ a.2))]
    by_contra hq0
    exact hb (support_subset_monomialIndexFinset_of_inPolySubspace hq
      (Finsupp.mem_support_iff.2 hq0))
private theorem inPolySubspace_sum_single {r ρ : ℕ} (v : ↥(monomialIndexFinset n r ρ) → ℂ) :
    inPolySubspace r ρ (∑ a : ↥(monomialIndexFinset n r ρ), Finsupp.single a.1 (v a)) := by
  refine ⟨SobolevPoly.algebraicDegree_sum_le _ _ fun a _ ↦ ?_,
    SobolevPoly.harmonicDegree_sum_le _ _ fun a _ ↦ ?_⟩
  · by_cases hv : v a = 0
    · simp [hv]
    · rw [SobolevPoly.algebraicDegree_single _ hv]; exact (mem_monomialIndexFinset_iff.1 a.2).1
  · by_cases hv : v a = 0
    · simp [hv]
    · rw [SobolevPoly.harmonicDegree_single _ hv]; exact (mem_monomialIndexFinset_iff.1 a.2).2
private theorem weightedMomentMatrix_quadForm {r ρ : ℕ} (g : SobolevPoly n)
    (y : Multiset (Fin n → ℤ) → ℂ) (v : ↥(monomialIndexFinset n r ρ) → ℂ) :
    let q : SobolevPoly n := ∑ a : ↥(monomialIndexFinset n r ρ), Finsupp.single a.1 (v a)
    star v ⬝ᵥ (weightedMomentMatrix n r ρ g y).mulVec v =
      rieszEval y (polyMul (polyMul (polyStar q) q) g) := by
  intro q; simp only [q, polyStar_sum, polyStar_single, sum_polyMul, polyMul_sum, polyMul_single,
    rieszEval_sum, dotProduct, Matrix.mulVec, weightedMomentMatrix, Pi.star_apply, Complex.star_def,
    Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hs : Finsupp.single (a.1.map (-·) + b.1) (starRingEnd ℂ (v a) * v b) =
      (starRingEnd ℂ (v a) * v b) • Finsupp.single (a.1.map (-·) + b.1) 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hs, smul_polyMul, rieszEval_smul]; ring
private theorem weightedMomentMatrix_posSemidef_iff {r ρ : ℕ} {g : SobolevPoly n}
    (hg : IsHermitianPoly g) {y : Multiset (Fin n → ℤ) → ℂ} (hy : IsHermitianSeq y) :
    (weightedMomentMatrix n r ρ g y).PosSemidef ↔
      ∀ s ∈ hermitianSOS n r ρ, 0 ≤ (rieszEval y (polyMul s g)).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hq⟩ s hs ↦ ?_, fun h ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · rcases hs with ⟨_, q, hq_deg, rfl⟩; rw [sum_polyMul, rieszEval_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_; have hv := hq (fun a ↦ q i a.1)
    rw [weightedMomentMatrix_quadForm, ← poly_eq_sum_monomialIndex (hq_deg i)] at hv
    exact (Complex.le_def.1 hv).1
  · ext a b; simp only [Matrix.conjTranspose_apply, weightedMomentMatrix, Complex.star_def]
    rw [← rieszEval_polyStar hy, polyStar_polyMul, polyStar_single, map_one, Multiset.map_add,
      map_neg_map_neg, add_comm, hg]
  · rw [weightedMomentMatrix_quadForm]
    exact Complex.le_def.2 ⟨h _ (polyMul_polyStar_self_mem_hermitianSOS
      (inPolySubspace_sum_single v)),
      (rieszEval_im_eq_zero hy ((isHermitianPoly_polyMul_polyStar_self _).polyMul hg)).symm⟩

private def hermSeqOfReal (n r ρ : ℕ)
    (u : ↥(monomialIndexFinset n r ρ) × Bool → ℝ) (a : Multiset (Fin n → ℤ)) : ℂ :=
  have : Decidable (a ∈ monomialIndexFinset n r ρ) := Classical.dec _
  if ha : a ∈ monomialIndexFinset n r ρ then
    (1 / 2 : ℂ) * (⟨u (⟨a, ha⟩, false), u (⟨a, ha⟩, true)⟩ +
      starRingEnd ℂ ⟨u (⟨a.map (-·), map_neg_mem_monomialIndexFinset_iff.2 ha⟩, false),
        u (⟨a.map (-·), map_neg_mem_monomialIndexFinset_iff.2 ha⟩, true)⟩)
  else 0
private theorem isHermitianSeq_hermSeqOfReal (n r ρ : ℕ)
    (u : ↥(monomialIndexFinset n r ρ) × Bool → ℝ) :
    IsHermitianSeq (hermSeqOfReal n r ρ u) := fun a ↦ by
  classical by_cases ha : a ∈ monomialIndexFinset n r ρ
  · have ha' : a.map (-·) ∈ monomialIndexFinset n r ρ := map_neg_mem_monomialIndexFinset_iff.2 ha
    simp only [hermSeqOfReal, dite_eq_left ha, dite_eq_left ha', map_mul, map_add,
      RingHomCompTriple.comp_apply, RingHom.id_apply, map_div₀, map_one, map_ofNat]
    have hneg : (⟨(a.map (-·)).map (-·), map_neg_mem_monomialIndexFinset_iff.2 ha'⟩ :
        ↥(monomialIndexFinset n r ρ)) = ⟨a, ha⟩ := Subtype.ext (map_neg_map_neg a)
    rw [hneg, add_comm]
  · have ha' : a.map (-·) ∉ monomialIndexFinset n r ρ := mt map_neg_mem_monomialIndexFinset_iff.1 ha
    simp [hermSeqOfReal, ha, ha']
private theorem hermSeqOfReal_add (n r ρ : ℕ) (u v : ↥(monomialIndexFinset n r ρ) × Bool → ℝ)
    (a : Multiset (Fin n → ℤ)) :
    hermSeqOfReal n r ρ (u + v) a = hermSeqOfReal n r ρ u a + hermSeqOfReal n r ρ v a := by
  classical by_cases ha : a ∈ monomialIndexFinset n r ρ
  · simp only [hermSeqOfReal, dite_eq_left ha, Pi.add_apply]; apply Complex.ext <;> simp <;> ring
  · simp [hermSeqOfReal, ha]
private theorem hermSeqOfReal_smul (n r ρ : ℕ) (t : ℝ)
    (u : ↥(monomialIndexFinset n r ρ) × Bool → ℝ) (a : Multiset (Fin n → ℤ)) :
    hermSeqOfReal n r ρ (t • u) a = (t : ℂ) * hermSeqOfReal n r ρ u a := by
  classical by_cases ha : a ∈ monomialIndexFinset n r ρ
  · simp only [hermSeqOfReal, dite_eq_left ha, Pi.smul_apply, smul_eq_mul]
    apply Complex.ext <;> simp <;> ring
  · simp [hermSeqOfReal, ha]
private theorem exists_hermSeqOfReal_eq {n r ρ : ℕ} {y : Multiset (Fin n → ℤ) → ℂ}
    (hy : IsHermitianSeq y) :
    ∃ u : ↥(monomialIndexFinset n r ρ) × Bool → ℝ,
      ∀ a ∈ monomialIndexFinset n r ρ, hermSeqOfReal n r ρ u a = y a := by
  refine ⟨fun p ↦ if p.2 then (y p.1.1).im else (y p.1.1).re, fun a ha ↦ ?_⟩; classical
  simp only [hermSeqOfReal, dite_eq_left ha, Bool.false_eq_true, ↓reduceIte, Complex.eta, hy a,
    RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
private theorem rieszEval_congr_on_monomialIndexFinset {r ρ : ℕ}
    {y₁ y₂ : Multiset (Fin n → ℤ) → ℂ} {p : SobolevPoly n} (hp : inPolySubspace r ρ p)
    (h : ∀ a ∈ monomialIndexFinset n r ρ, y₁ a = y₂ a) : rieszEval y₁ p = rieszEval y₂ p := by
  rw [rieszEval, rieszEval, Finsupp.sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun a ha ↦ by
    rw [h a (support_subset_monomialIndexFinset_of_inPolySubspace hp ha)]
private def outerProjLM (n N d ρ : ℕ) (A : Fin N → Multiset (Fin n → ℤ)) :
    (↥(monomialIndexFinset n d ρ) × Bool → ℝ) →ₗ[ℝ] (Fin N → ℂ) where
  toFun u i := hermSeqOfReal n d ρ u (A i)
  map_add' u v := funext fun i ↦ hermSeqOfReal_add n d ρ u v (A i)
  map_smul' t u := funext fun i ↦ by
    change hermSeqOfReal n d ρ (t • u) (A i) = t • hermSeqOfReal n d ρ u (A i)
    rw [hermSeqOfReal_smul, Complex.real_smul]
private def weightedMomentMatrixLM (n d r ρ : ℕ) (g : SobolevPoly n) :
    (↥(monomialIndexFinset n d ρ) × Bool → ℝ) →ₗ[ℝ]
      Matrix ↥(monomialIndexFinset n r ρ) ↥(monomialIndexFinset n r ρ) ℂ where
  toFun u := weightedMomentMatrix n r ρ g (hermSeqOfReal n d ρ u)
  map_add' u v := by
    ext a b
    simp only [weightedMomentMatrix, Matrix.add_apply, rieszEval, Finsupp.sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hermSeqOfReal_add, mul_add]
  map_smul' t u := by
    ext a b
    change rieszEval (hermSeqOfReal n d ρ (t • u)) _ =
      (t : ℂ) * rieszEval (hermSeqOfReal n d ρ u) _
    simp only [rieszEval, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hermSeqOfReal_smul]; ring

/-- **Proposition 5 (semidefinite representability)**: for `d_A ≤ 2r` and
`ρ_A ≤ ρ` (in particular for `r ≥ d_A`, `ρ ≥ ρ_A`), `C^{out}_{r,ρ}(A)` is semidefinite
representable as an `ℝ`-linear projection of a finite-dimensional spectrahedral cone. -/
theorem isSemidefiniteRepresentable_outerMomentCone {r ρ : ℕ}
    {A : Fin N → Multiset (Fin n → ℤ)}
    (hr : indexAlgDegree A ≤ 2 * r) (hρ : indexHarmDegree A ≤ ρ) :
    IsSemidefiniteRepresentable (outerMomentCone n m N r ρ A) := by
  classical
  have hA (i : Fin N) : A i ∈ monomialIndexFinset n (2 * r) ρ := mem_monomialIndexFinset_iff.2
    ⟨(algebraicDegree_le_indexAlgDegree A i).trans hr,
      (harmonicDegree_le_indexHarmDegree A i).trans hρ⟩
  cases r with
  | zero =>
    refine isSemidefiniteRepresentable_of_complex_linear_posSemidef
      (weightedMomentMatrixLM n 0 0 ρ (polyOne n)) (outerProjLM n N 0 ρ A) ?_
    ext v; constructor
    · rintro ⟨y, hy, hpos, hv⟩
      obtain ⟨u, hu⟩ := exists_hermSeqOfReal_eq (n := n) (r := 0) (ρ := ρ) hy
      refine ⟨u, ?_, funext fun i ↦ (hu (A i) (hA i)).trans (hv i).symm⟩
      change (weightedMomentMatrix n 0 ρ (polyOne n) (hermSeqOfReal n 0 ρ u)).PosSemidef
      rw [weightedMomentMatrix_posSemidef_iff isHermitianPoly_polyOne
        (isHermitianSeq_hermSeqOfReal n 0 ρ u)]
      intro s hs; rw [polyMul_polyOne, rieszEval_congr_on_monomialIndexFinset
        ⟨algebraicDegree_le_of_mem_hermitianSOS hs, harmonicDegree_le_of_mem_hermitianSOS hs⟩ hu]
      exact hpos s hs
    · rintro ⟨u, hu, rfl⟩
      refine ⟨hermSeqOfReal n 0 ρ u, isHermitianSeq_hermSeqOfReal n 0 ρ u, fun p hp ↦ ?_,
        fun _ ↦ rfl⟩
      simpa using (weightedMomentMatrix_posSemidef_iff isHermitianPoly_polyOne
        (isHermitianSeq_hermSeqOfReal n 0 ρ u)).1 hu p hp
  | succ r =>
    refine isSemidefiniteRepresentable_of_two_complex_linear_posSemidef
      (weightedMomentMatrixLM n (2 * (r + 1)) (r + 1) ρ (polyOne n))
      (weightedMomentMatrixLM n (2 * (r + 1)) r ρ (truncNormPoly n m ρ))
      (outerProjLM n N (2 * (r + 1)) ρ A) ?_
    ext v; constructor
    · rintro ⟨y, hy, hpos, hv⟩
      obtain ⟨u, hu⟩ := exists_hermSeqOfReal_eq (n := n) (r := 2 * (r + 1)) (ρ := ρ) hy
      have hyu := isHermitianSeq_hermSeqOfReal n (2 * (r + 1)) ρ u
      refine ⟨u, ⟨?_, ?_⟩, funext fun i ↦ (hu (A i) (hA i)).trans (hv i).symm⟩
      · change (weightedMomentMatrix n (r + 1) ρ (polyOne n) _).PosSemidef
        rw [weightedMomentMatrix_posSemidef_iff isHermitianPoly_polyOne hyu]
        intro s₀ hs₀; have hm := hermitianSOS_subset_quadModule n m (r + 1) ρ hs₀
        rw [polyMul_polyOne, rieszEval_congr_on_monomialIndexFinset
          ⟨algebraicDegree_le_of_mem_quadModule hm, harmonicDegree_le_of_mem_quadModule hm⟩ hu]
        exact hpos s₀ hm
      · change (weightedMomentMatrix n r ρ (truncNormPoly n m ρ) _).PosSemidef
        rw [weightedMomentMatrix_posSemidef_iff (isHermitianPoly_truncNormPoly n m ρ) hyu]
        intro s₁ hs₁; have hm : polyMul s₁ (truncNormPoly n m ρ) ∈ quadModule n m (r + 1) ρ :=
          ⟨0, zero_mem_hermitianSOS n (r + 1) ρ, s₁, hs₁, by simp⟩
        rw [rieszEval_congr_on_monomialIndexFinset
          ⟨algebraicDegree_le_of_mem_quadModule hm, harmonicDegree_le_of_mem_quadModule hm⟩ hu]
        exact hpos _ hm
    · rintro ⟨u, ⟨hM, hL⟩, rfl⟩
      have hyu := isHermitianSeq_hermSeqOfReal n (2 * (r + 1)) ρ u
      have hM' := (weightedMomentMatrix_posSemidef_iff isHermitianPoly_polyOne hyu).1 hM
      have hL' := (weightedMomentMatrix_posSemidef_iff (isHermitianPoly_truncNormPoly n m ρ) hyu).1
        hL
      refine ⟨hermSeqOfReal n (2 * (r + 1)) ρ u, hyu, fun p ⟨s₀, hs₀, s₁, hs₁, hp⟩ ↦ ?_,
        fun _ ↦ rfl⟩
      rw [hp, rieszEval_add, Complex.add_re]
      exact add_nonneg (by simpa using hM' s₀ hs₀) (hL' s₁ hs₁)

end OuterApproximations

/-! ### 4. Inner Approximations, Proposition 8, and Canonical Reference Measure -/

section InnerApproximations
variable {n m N : ℕ}

/-- Inner moment cone approximation `C^{inn}_{r,ρ}(A)` relative to `γ` (line 311). -/
def innerMomentCone (n m N r ρ : ℕ) (γ : Measure (LpReal n))
    (A : Fin N → Multiset (Fin n → ℤ)) : Set (Fin N → ℂ) :=
  {v | ∃ p ∈ quadModule n m r ρ, ∀ i, v i = ∫ c in fourierEllipsoidReal n m,
    fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
      evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂γ}
theorem innerMomentCone_def (n m N r ρ : ℕ) (γ : Measure (LpReal n))
    (A : Fin N → Multiset (Fin n → ℤ)) :
    innerMomentCone n m N r ρ γ A = {v | ∃ p ∈ quadModule n m r ρ, ∀ i,
      v i = ∫ c in fourierEllipsoidReal n m,
        fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
          evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂γ} := by rfl
@[simp] theorem mem_innerMomentCone_iff {r ρ : ℕ} {γ : Measure (LpReal n)}
    {A : Fin N → Multiset (Fin n → ℤ)} {v : Fin N → ℂ} :
    v ∈ innerMomentCone n m N r ρ γ A ↔ ∃ p ∈ quadModule n m r ρ, ∀ i,
      v i = ∫ c in fourierEllipsoidReal n m,
        fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
          evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂γ := Iff.rfl

/-- Infinite inner moment cone `C^{inn}_{∞,∞}(A) = ⋃_{r,ρ} C^{inn}_{r,ρ}(A)`. -/
def innerMomentConeInf (n m N : ℕ) (γ : Measure (LpReal n))
    (A : Fin N → Multiset (Fin n → ℤ)) : Set (Fin N → ℂ) :=
  ⋃ r, ⋃ ρ, innerMomentCone n m N r ρ γ A
theorem innerMomentConeInf_def (n m N : ℕ) (γ : Measure (LpReal n))
    (A : Fin N → Multiset (Fin n → ℤ)) :
    innerMomentConeInf n m N γ A = ⋃ r, ⋃ ρ, innerMomentCone n m N r ρ γ A := by rfl
@[simp] theorem mem_innerMomentConeInf_iff {γ : Measure (LpReal n)}
    {A : Fin N → Multiset (Fin n → ℤ)} {v : Fin N → ℂ} :
    v ∈ innerMomentConeInf n m N γ A ↔ ∃ r ρ, v ∈ innerMomentCone n m N r ρ γ A := by
  simp [innerMomentConeInf]
theorem innerMomentCone_mono {r' r ρ' ρ : ℕ} (hr : r' ≤ r) (hρ : ρ' ≤ ρ)
    (γ : Measure (LpReal n)) (A : Fin N → Multiset (Fin n → ℤ)) :
    innerMomentCone n m N r' ρ' γ A ⊆ innerMomentCone n m N r ρ γ A := fun _ ⟨p, hp, hv⟩ ↦
  ⟨p, quadModule_mono hr hρ hp, hv⟩
theorem innerMomentCone_subset_innerMomentConeInf (n m N r ρ : ℕ) (γ : Measure (LpReal n))
    (A : Fin N → Multiset (Fin n → ℤ)) :
    innerMomentCone n m N r ρ γ A ⊆ innerMomentConeInf n m N γ A :=
  fun _ hv ↦ mem_innerMomentConeInf_iff.2 ⟨r, ρ, hv⟩

/-- **Proposition 8 (inner inclusion)**: `C^{inn}_{r,ρ}(A) ⊆ C(A)`. -/
theorem innerMomentCone_subset_sobolevMomentConeReal (n m N r ρ : ℕ)
    (γ : Measure (LpReal n)) [IsFiniteMeasure (γ.restrict (fourierEllipsoidReal n m))]
    (A : Fin N → Multiset (Fin n → ℤ)) :
    innerMomentCone n m N r ρ γ A ⊆ sobolevMomentConeReal n m N A := by
  rw [sobolevMomentConeReal_eq_fourierMomentConeReal]
  rintro v ⟨p, hp, hv⟩; rw [mem_fourierMomentConeReal_iff]
  let γE := γ.restrict (fourierEllipsoidReal n m)
  let dens : LpReal n → ℝ≥0∞ := fun c ↦ ENNReal.ofReal (evalRealPoly p c)
  let ν : Measure (LpReal n) := γE.withDensity dens
  have hmeas_d : Measurable dens :=
    ENNReal.measurable_ofReal.comp (continuous_evalRealPoly p).measurable
  have hfin : IsFiniteMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (∑ a ∈ p.support, ‖p a‖)) ?_).trans_lt
      (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
    filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
    exact ENNReal.ofReal_le_ofReal
      ((Complex.re_le_norm _).trans (norm_evalFourierPoly_le_of_mem_fourierEllipsoidReal p hc))⟩
  have hsupp : ν (fourierEllipsoidReal n m)ᶜ = 0 := by
    rw [withDensity_apply _ (measurableSet_fourierEllipsoidReal n m).compl]
    have hzero : γE (fourierEllipsoidReal n m)ᶜ = 0 := by
      simp [γE, Measure.restrict_apply (measurableSet_fourierEllipsoidReal n m).compl]
    simp [Measure.restrict_eq_zero.2 hzero]
  refine ⟨ν, hfin, hsupp, fun i ↦ ?_⟩
  rw [hv i, fourierMomentReal_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp),
    integral_withDensity_eq_integral_toReal_smul hmeas_d
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
  rw [ENNReal.toReal_ofReal (evalRealPoly_nonneg_of_mem_quadModule hp hc), Complex.real_smul,
    (isHermitianPoly_of_mem_quadModule hp).ofReal_evalRealPoly c, mul_comm]
theorem innerMomentConeInf_subset_sobolevMomentConeReal (n m N : ℕ)
    (γ : Measure (LpReal n)) [IsFiniteMeasure (γ.restrict (fourierEllipsoidReal n m))]
    (A : Fin N → Multiset (Fin n → ℤ)) :
    innerMomentConeInf n m N γ A ⊆ sobolevMomentConeReal n m N A := fun _ hv ↦ by
  rcases mem_innerMomentConeInf_iff.1 hv with ⟨r, ρ, h⟩
  exact innerMomentCone_subset_sobolevMomentConeReal n m N r ρ γ A h

/-! #### Gram-matrix semidefinite representability for Proposition 8 -/

private def gramPoly {r ρ : ℕ}
    (G : Matrix ↥(monomialIndexFinset n r ρ) ↥(monomialIndexFinset n r ρ) ℂ) : SobolevPoly n :=
  ∑ a : ↥(monomialIndexFinset n r ρ), ∑ b : ↥(monomialIndexFinset n r ρ),
    Finsupp.single (a.1.map (-·) + b.1) (G a b)
private theorem finsupp_single_sum {α ι : Type*} (s : Finset ι) (a : α) (f : ι → ℂ) :
    Finsupp.single a (∑ i ∈ s, f i) = ∑ i ∈ s, Finsupp.single a (f i) := by
  classical
  ext c; rw [finsupp_sum_apply]; simp only [Finsupp.single_apply]; split_ifs <;> simp
private theorem mem_hermitianSOS_iff_exists_gramPoly {r ρ : ℕ} {p : SobolevPoly n} :
    p ∈ hermitianSOS n r ρ ↔
      ∃ G : Matrix ↥(monomialIndexFinset n r ρ) ↥(monomialIndexFinset n r ρ) ℂ,
        G.PosSemidef ∧ gramPoly G = p := by
  constructor
  · rintro ⟨k, q, hq, rfl⟩
    let G : Matrix ↥(monomialIndexFinset n r ρ) ↥(monomialIndexFinset n r ρ) ℂ :=
      fun a b ↦ ∑ i : Fin k, starRingEnd ℂ (q i a.1) * q i b.1
    refine ⟨G, Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun v ↦ ?_⟩, ?_⟩
    · ext a b
      change starRingEnd ℂ (∑ i : Fin k, starRingEnd ℂ (q i b.1) * q i a.1) =
        ∑ i : Fin k, starRingEnd ℂ (q i a.1) * q i b.1
      simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · have hrhs (i : Fin k) :
          ((‖∑ a : ↥(monomialIndexFinset n r ρ), q i a.1 * v a‖ ^ 2 : ℝ) : ℂ) =
            ∑ a : ↥(monomialIndexFinset n r ρ), ∑ b : ↥(monomialIndexFinset n r ρ),
              starRingEnd ℂ (v a) * (starRingEnd ℂ (q i a.1) * q i b.1 * v b) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; simp only [map_mul]; ring
      have hqform : star v ⬝ᵥ G.mulVec v =
          ∑ i : Fin k, ((‖∑ a : ↥(monomialIndexFinset n r ρ), q i a.1 * v a‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [hrhs]; simp only [dotProduct, Matrix.mulVec, G, Pi.star_apply, Complex.star_def,
          Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hqform, ← Complex.ofReal_sum]
      exact Complex.le_def.2 ⟨by rw [Complex.zero_re, Complex.ofReal_re]
                                 exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
        by rw [Complex.zero_im, Complex.ofReal_im]⟩
    · simp only [gramPoly, G, finsupp_single_sum]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [poly_eq_sum_monomialIndex (hq i)]
      simp only [polyStar_sum, polyStar_single, sum_polyMul, polyMul_sum, polyMul_single]
      exact Finset.sum_comm
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨B, hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.1 hG
    let e := Fintype.equivFin ↥(monomialIndexFinset n r ρ)
    let q : Fin (Fintype.card ↥(monomialIndexFinset n r ρ)) → SobolevPoly n := fun i ↦
      ∑ b : ↥(monomialIndexFinset n r ρ), Finsupp.single b.1 (B (e.symm i) b)
    refine ⟨Fintype.card ↥(monomialIndexFinset n r ρ), q, fun i ↦ inPolySubspace_sum_single _, ?_⟩
    rw [hB]; symm; simp only [q]
    rw [Equiv.sum_comp e.symm (fun k : ↥(monomialIndexFinset n r ρ) ↦
      polyMul (polyStar (∑ b : ↥(monomialIndexFinset n r ρ), Finsupp.single b.1 (B k b)))
        (∑ b : ↥(monomialIndexFinset n r ρ), Finsupp.single b.1 (B k b)))]
    simp only [polyStar_sum, polyStar_single, sum_polyMul, polyMul_sum, polyMul_single,
      gramPoly, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, finsupp_single_sum]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

private def hermMatOfReal {α : Type} (u : α × α × Bool → ℝ) : Matrix α α ℂ :=
  fun a b ↦ (1 / 2 : ℂ) * (⟨u (a, b, false), u (a, b, true)⟩ +
    starRingEnd ℂ ⟨u (b, a, false), u (b, a, true)⟩)
private def hermMatLM (α : Type) : (α × α × Bool → ℝ) →ₗ[ℝ] Matrix α α ℂ where
  toFun := hermMatOfReal
  map_add' u v := by ext a b; apply Complex.ext <;> simp [hermMatOfReal] <;> ring
  map_smul' t u := by
    ext a b; change hermMatOfReal (t • u) a b = (t : ℂ) * hermMatOfReal u a b
    apply Complex.ext <;> simp [hermMatOfReal] <;> ring
private theorem exists_hermMatOfReal_eq {α : Type} {G : Matrix α α ℂ} (hG : G.IsHermitian) :
    ∃ u : α × α × Bool → ℝ, hermMatOfReal u = G := by
  refine ⟨fun p ↦ if p.2.2 then (G p.1 p.2.1).im else (G p.1 p.2.1).re, ?_⟩; ext a b
  have hba : starRingEnd ℂ (G b a) = G a b := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hG a) b
  simp only [hermMatOfReal, Bool.false_eq_true, ↓reduceIte, Complex.eta, hba]; ring
private def gramPolyMatLM (n r ρ : ℕ) :
    Matrix ↥(monomialIndexFinset n r ρ) ↥(monomialIndexFinset n r ρ) ℂ →ₗ[ℝ] SobolevPoly n where
  toFun := gramPoly
  map_add' G₁ G₂ := by
    simp only [gramPoly, Matrix.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' t G := by
    change gramPoly ((t : ℂ) • G) = (t : ℂ) • gramPoly G
    simp only [gramPoly, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, Finsupp.smul_single]
private def innerProjLM (n m N : ℕ) (γ : Measure (LpReal n))
    [IsFiniteMeasure (γ.restrict (fourierEllipsoidReal n m))]
    (A : Fin N → Multiset (Fin n → ℤ)) : SobolevPoly n →ₗ[ℝ] (Fin N → ℂ) where
  toFun p i := ∫ c in fourierEllipsoidReal n m,
    fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
      evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂γ
  map_add' p₁ p₂ := funext fun i ↦ by
    have hi (q : SobolevPoly n) : IntegrableOn
        (fun c : LpReal n ↦ fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
          evalFourierPoly q (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) (fourierEllipsoidReal n m) γ :=
      Integrable.of_bound
        (((continuous_fourierMonomial n (A i)).mul (continuous_evalFourierPoly q)).comp
          continuous_subtype_val).aestronglyMeasurable (∑ b ∈ q.support, ‖q b‖) <| by
        filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
        rw [norm_mul]
        exact (mul_le_mul (norm_fourierMonomial_le_of_mem_fourierEllipsoidReal (A i) hc)
          (norm_evalFourierPoly_le_of_mem_fourierEllipsoidReal q hc)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    simp_rw [evalFourierPoly_add, mul_add]; exact integral_add (hi p₁) (hi p₂)
  map_smul' t p := funext fun i ↦ by
    change (∫ c in fourierEllipsoidReal n m,
        fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
          evalFourierPoly ((t : ℂ) • p) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂γ) =
      t • ∫ c in fourierEllipsoidReal n m,
        fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
          evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂γ
    rw [Complex.real_smul, ← integral_const_mul]; congr 1; ext c; rw [evalFourierPoly_smul]; ring

/-- **Proposition 8 (semidefinite representability)**: for every `r, ρ`,
`C^{inn}_{r,ρ}(A)` is semidefinite representable as an `ℝ`-linear projection of a
finite-dimensional spectrahedral cone. -/
theorem isSemidefiniteRepresentable_innerMomentCone (n m N r ρ : ℕ)
    (γ : Measure (LpReal n)) [IsFiniteMeasure (γ.restrict (fourierEllipsoidReal n m))]
    (A : Fin N → Multiset (Fin n → ℤ)) :
    IsSemidefiniteRepresentable (innerMomentCone n m N r ρ γ A) := by
  classical
  cases r with
  | zero =>
    refine isSemidefiniteRepresentable_of_complex_linear_posSemidef
      (hermMatLM ↥(monomialIndexFinset n 0 ρ))
      ((innerProjLM n m N γ A).comp ((gramPolyMatLM n 0 ρ).comp (hermMatLM _))) ?_
    ext v; constructor
    · rintro ⟨p, hp, hv⟩
      obtain ⟨G, hG, rfl⟩ := mem_hermitianSOS_iff_exists_gramPoly.1 hp
      obtain ⟨u, hu⟩ := exists_hermMatOfReal_eq hG.isHermitian
      refine ⟨u, by simpa [hermMatLM, hu] using hG, funext fun i ↦ ?_⟩
      change innerProjLM n m N γ A (gramPoly (hermMatOfReal u)) i = v i; rw [hu, hv i]; rfl
    · rintro ⟨u, hu, rfl⟩
      exact ⟨gramPoly (hermMatOfReal u),
        mem_hermitianSOS_iff_exists_gramPoly.2 ⟨hermMatOfReal u, hu, rfl⟩, fun _ ↦ rfl⟩
  | succ r =>
    let J₀ := ↥(monomialIndexFinset n (r + 1) ρ); let J₁ := ↥(monomialIndexFinset n r ρ)
    let ι := (J₀ × J₀ × Bool) ⊕ (J₁ × J₁ × Bool)
    let projL : (ι → ℝ) →ₗ[ℝ] (J₀ × J₀ × Bool → ℝ) :=
      { toFun := fun u ↦ u ∘ Sum.inl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let projR : (ι → ℝ) →ₗ[ℝ] (J₁ × J₁ × Bool → ℝ) :=
      { toFun := fun u ↦ u ∘ Sum.inr, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let mulNormLM : SobolevPoly n →ₗ[ℝ] SobolevPoly n :=
      { toFun := fun p ↦ polyMul p (truncNormPoly n m ρ)
        map_add' := fun p q ↦ add_polyMul p q _, map_smul' := fun t p ↦ smul_polyMul (t : ℂ) p _ }
    let polyLM : (ι → ℝ) →ₗ[ℝ] SobolevPoly n :=
      ((gramPolyMatLM n (r + 1) ρ).comp (hermMatLM J₀)).comp projL +
        (mulNormLM.comp ((gramPolyMatLM n r ρ).comp (hermMatLM J₁))).comp projR
    refine isSemidefiniteRepresentable_of_two_complex_linear_posSemidef
      ((hermMatLM J₀).comp projL) ((hermMatLM J₁).comp projR)
      ((innerProjLM n m N γ A).comp polyLM) ?_
    ext v; constructor
    · rintro ⟨p, ⟨s₀, hs₀, s₁, hs₁, rfl⟩, hv⟩
      obtain ⟨G₀, hG₀, rfl⟩ := mem_hermitianSOS_iff_exists_gramPoly.1 hs₀
      obtain ⟨G₁, hG₁, rfl⟩ := mem_hermitianSOS_iff_exists_gramPoly.1 hs₁
      obtain ⟨w₀, hw₀⟩ := exists_hermMatOfReal_eq hG₀.isHermitian
      obtain ⟨w₁, hw₁⟩ := exists_hermMatOfReal_eq hG₁.isHermitian
      refine ⟨Sum.elim w₀ w₁, ⟨by change (hermMatOfReal w₀).PosSemidef; rwa [hw₀],
        by change (hermMatOfReal w₁).PosSemidef; rwa [hw₁]⟩, funext fun i ↦ ?_⟩
      have hp : polyLM (Sum.elim w₀ w₁) =
          gramPoly G₀ + polyMul (gramPoly G₁) (truncNormPoly n m ρ) := by
        change gramPoly (hermMatOfReal w₀) +
          polyMul (gramPoly (hermMatOfReal w₁)) (truncNormPoly n m ρ) = _; rw [hw₀, hw₁]
      change innerProjLM n m N γ A (polyLM (Sum.elim w₀ w₁)) i = v i; rw [hp, hv i]; rfl
    · rintro ⟨u, ⟨h₀, h₁⟩, rfl⟩
      exact ⟨polyLM u, ⟨gramPoly (hermMatOfReal (u ∘ Sum.inl)),
        mem_hermitianSOS_iff_exists_gramPoly.2 ⟨_, h₀, rfl⟩,
        gramPoly (hermMatOfReal (u ∘ Sum.inr)),
        mem_hermitianSOS_iff_exists_gramPoly.2 ⟨_, h₁, rfl⟩, rfl⟩, fun _ ↦ rfl⟩

/-! #### Canonical full-support finite Borel reference measure on `fourierEllipsoidReal n m` -/

/-- A finite Borel measure `γ` on `LpReal n` is supported on `fourierEllipsoidReal n m` with full
topological support iff `γ (E_ℝ)ᶜ = 0` and every open set meeting `E_ℝ` has positive measure. -/
def HasFullSupportOnEllipsoid (n m : ℕ) (γ : Measure (LpReal n)) : Prop :=
  IsFiniteMeasure γ ∧ γ (fourierEllipsoidReal n m)ᶜ = 0 ∧
    ∀ U : Set (LpReal n), IsOpen U → (U ∩ fourierEllipsoidReal n m).Nonempty →
      0 < γ (U ∩ fourierEllipsoidReal n m)
theorem hasFullSupportOnEllipsoid_def (n m : ℕ) (γ : Measure (LpReal n)) :
    HasFullSupportOnEllipsoid n m γ = (IsFiniteMeasure γ ∧ γ (fourierEllipsoidReal n m)ᶜ = 0 ∧
      ∀ U : Set (LpReal n), IsOpen U → (U ∩ fourierEllipsoidReal n m).Nonempty →
        0 < γ (U ∩ fourierEllipsoidReal n m)) := by rfl
@[simp] theorem hasFullSupportOnEllipsoid_iff {γ : Measure (LpReal n)} :
    HasFullSupportOnEllipsoid n m γ ↔ IsFiniteMeasure γ ∧ γ (fourierEllipsoidReal n m)ᶜ = 0 ∧
      ∀ U : Set (LpReal n), IsOpen U → (U ∩ fourierEllipsoidReal n m).Nonempty →
        0 < γ (U ∩ fourierEllipsoidReal n m) := Iff.rfl

private theorem zero_mem_fourierEllipsoidReal (n m : ℕ) :
    (0 : LpReal n) ∈ fourierEllipsoidReal n m := by
  rw [fourierEllipsoidReal_eq_diagWeightOpReal_image]; exact ⟨0, by simp, map_zero _⟩
private def denseEllipsoidSeq (n m : ℕ) : ℕ → ↥(fourierEllipsoidReal n m) :=
  have : Nonempty ↥(fourierEllipsoidReal n m) := ⟨⟨0, zero_mem_fourierEllipsoidReal n m⟩⟩
  (TopologicalSpace.exists_dense_seq ↥(fourierEllipsoidReal n m)).choose
private theorem denseRange_denseEllipsoidSeq (n m : ℕ) : DenseRange (denseEllipsoidSeq n m) := by
  have : Nonempty ↥(fourierEllipsoidReal n m) := ⟨⟨0, zero_mem_fourierEllipsoidReal n m⟩⟩
  exact (TopologicalSpace.exists_dense_seq ↥(fourierEllipsoidReal n m)).choose_spec

/-- Explicit canonical full-support Borel probability measure `∑' k, 2^{-(k+1)} δ_{d_k}` on
`fourierEllipsoidReal n m`. -/
def canonicalRefMeasure (n m : ℕ) : Measure (LpReal n) :=
  Measure.sum fun k : ℕ ↦
    ((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac (denseEllipsoidSeq n m k : LpReal n)
theorem isProbabilityMeasure_canonicalRefMeasure (n m : ℕ) :
    IsProbabilityMeasure (canonicalRefMeasure n m) := ⟨by
  rw [canonicalRefMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h1 : (1 - (2 : ℝ≥0∞)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (1 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ from ENNReal.inv_two_add_inv_two.symm,
      ENNReal.add_sub_cancel_right (by norm_num)]
  rw [h1, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
theorem hasFullSupportOnEllipsoid_canonicalRefMeasure (n m : ℕ) :
    HasFullSupportOnEllipsoid n m (canonicalRefMeasure n m) := by
  have : IsProbabilityMeasure (canonicalRefMeasure n m) :=
    isProbabilityMeasure_canonicalRefMeasure n m
  refine ⟨inferInstance, ?_, fun U hU ⟨x, hxU, hxE⟩ ↦ ?_⟩
  · rw [canonicalRefMeasure, Measure.sum_apply _ (measurableSet_fourierEllipsoidReal n m).compl]
    refine tsum_eq_zero_iff.2 fun k ↦ ?_
    simp only [smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_fourierEllipsoidReal n m).compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 (denseEllipsoidSeq n m k).2), mul_zero]
  · obtain ⟨k, hk⟩ := (denseRange_denseEllipsoidSeq n m).exists_mem_open
      (hU.preimage continuous_subtype_val) ⟨⟨x, hxE⟩, hxU⟩
    have hmem : (denseEllipsoidSeq n m k : LpReal n) ∈ U ∩ fourierEllipsoidReal n m :=
      ⟨hk, (denseEllipsoidSeq n m k).2⟩
    have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := ENNReal.pow_pos (by norm_num) (k + 1)
    refine hpos.trans_le ?_
    rw [canonicalRefMeasure,
      Measure.sum_apply _ (hU.measurableSet.inter (measurableSet_fourierEllipsoidReal n m))]
    refine (le_tsum _ k).trans_eq' ?_
    simp [Measure.dirac_apply' _ (hU.measurableSet.inter (measurableSet_fourierEllipsoidReal n m)),
      hmem]

end InnerApproximations

end Papers.arxiv_2401_07734
