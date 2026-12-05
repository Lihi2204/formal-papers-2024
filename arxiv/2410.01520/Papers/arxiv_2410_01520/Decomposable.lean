module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Bouarroudj, Ana-Maria Radu,
   "Lagrangian extensions and left symmetric structures on the four-dimensional real Lie
   superalgebras", arXiv:2410.01520, https://arxiv.org/abs/2410.01520. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01520.BackhouseCore
public import PaperLib.Algebra.LieSuperalgebra.BilinearForm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quasi-Frobenius Classification of Decomposable 4D Real Lie Superalgebras (Section 7)

Complete classification of quasi-Frobenius (symplectic) structures on decomposable 4D real Lie
superalgebras from Section 7 (Appendix) of Bouarroudj–Radu (`arXiv:2410.01520`):

- Section 7.1: Abelian 4D real Lie superalgebras (`ℝ^{1|3}`, `ℝ^{3|1}`, `ℝ^{2|2}`, `ℝ^{0|4}`).
- Section 7.2 (Table 7): All six 2D real Lie superalgebras (`Al`, `ℝ^{2|0}`, `B`, `A_{1,2}+A`,
  `ℝ^{1|1}`, `ℝ^{0|2}`) and all 13 direct-sum families `L ⊕ M`.
- Section 7.3 (Table 8): All 22 direct-sum families `L ⊕ ℝ^{1|0}` and `L ⊕ ℝ^{0|1}` with `L`
  three-dimensional, using the mathematically repaired forms on `C^1_{1/2} ⊕ ℝ^{0|1}`,
  `C^2_{-1} ⊕ ℝ^{1|0}`, `C^5_0 ⊕ ℝ^{1|0}`, and `C^5_0 ⊕ ℝ^{0|1}`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_01520

open Superalgebra LieSuperalgebra

/-! ### Shared helpers: superdimension obstructions, `wedge4`, and direct constructors -/

/-- Parity profile for superdimension `0|4` (all four basis vectors odd). -/
def par04 : Fin 4 → ZMod 2 := ![1, 1, 1, 1]
/-- The `0|4`-grading on `Fin 4 → ℝ`. -/
abbrev grading04 : ZMod 2 → Submodule ℝ (Fin 4 → ℝ) := coordGrading par04
/-- No orthosymplectic (even) quasi-Frobenius form exists when the even dimension is odd. -/
theorem not_isOrthosymplecticQF_of_odd_evenDim {p : Fin 4 → ZMod 2}
    [LieSuperalgebra ℝ (coordGrading p)]
    (hodd : Odd (Fintype.card {k : Fin 4 // p k = 0}))
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    ¬ IsOrthosymplecticQuasiFrobenius (coordGrading p) ω := by
  intro h
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hev := even_finrank_zero_of_orthosymplectic h.isOrthosymplectic
  rw [finrank_coordGrading_zero] at hev; exact Nat.not_even_iff_odd.mpr hodd hev
/-- No periplectic (odd) quasi-Frobenius form exists when even and odd dimensions differ. -/
theorem not_isPeriplecticQF_of_ne_sdim {p : Fin 4 → ZMod 2}
    [LieSuperalgebra ℝ (coordGrading p)]
    (hne : Fintype.card {k : Fin 4 // p k = 0} ≠ Fintype.card {k : Fin 4 // p k = 1})
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    ¬ IsPeriplecticQuasiFrobenius (coordGrading p) ω := by
  intro h
  have heq := finrank_zero_eq_finrank_one_of_periplectic h.isPeriplectic
  rw [finrank_coordGrading_zero, finrank_coordGrading_one] at heq; exact hne heq

/-- Standard coordinate dual functional `eᵢ* : (Fin 4 → ℝ) →ₗ[ℝ] ℝ`. -/
def coordDual4 (i : Fin 4) : Module.Dual ℝ (Fin 4 → ℝ) := LinearMap.proj i
@[simp] theorem coordDual4_apply (i : Fin 4) (x : Fin 4 → ℝ) : coordDual4 i x = x i := by rfl
/-- Each coordinate dual `coordDual4 i` is homogeneous of parity `p i` for `coordGrading p`. -/
theorem isHomogeneousDual_coordDual4 (p : Fin 4 → ZMod 2) (i : Fin 4) :
    IsHomogeneousDual (coordGrading p) (p i) (coordDual4 i) :=
  isHomogeneousDual_iff.mpr fun _ _ hx hne ↦ (mem_coordGrading_iff.mp hx) i (Ne.symm hne)

/-- Elementary super-wedge 2-form `eᵢ* ∧ eⱼ*` on `(Fin 4 → ℝ, coordGrading p)`. -/
def wedge4 (p : Fin 4 → ZMod 2) (i j : Fin 4) : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  superWedge (coordGrading p) (p i) (p j) (coordDual4 i) (coordDual4 j)
@[simp] theorem wedge4_apply (p : Fin 4 → ZMod 2) (i j : Fin 4) (x y : Fin 4 → ℝ) :
    wedge4 p i j x y = koszulSign (p i) (p j) • (x i * y j) - x j * y i :=
  superWedge_apply_of_isHomogeneousDual (coordGrading p)
    (isHomogeneousDual_coordDual4 p i) (isHomogeneousDual_coordDual4 p j) x y
theorem isSuperSkew_wedge4 (p : Fin 4 → ZMod 2) (i j : Fin 4) :
    IsSuperSkewBilinForm (coordGrading p) (wedge4 p i j) :=
  isSuperSkewBilinForm_superWedge (coordGrading p) (p i) (p j) (coordDual4 i) (coordDual4 j)
theorem isHomogeneous_wedge4 (p : Fin 4 → ZMod 2) (i j : Fin 4) :
    IsHomogeneousBilinForm (coordGrading p) (p i + p j) (wedge4 p i j) :=
  isHomogeneousBilinForm_superWedge (coordGrading p) (p i) (p j) (coordDual4 i) (coordDual4 j)
private lemma isHomogeneous_wedge4_eq {p : Fin 4 → ZMod 2} {i j : Fin 4} {γ : ZMod 2}
    (h : p i + p j = γ) : IsHomogeneousBilinForm (coordGrading p) γ (wedge4 p i j) :=
  h ▸ isHomogeneous_wedge4 p i j
private lemma cg0 {p : Fin 4 → ZMod 2} {i : ZMod 2} {x : Fin 4 → ℝ}
    (hx : x ∈ coordGrading p i) (k : Fin 4) (h : p k ≠ i) : x k = 0 :=
  (mem_coordGrading_iff.mp hx) k h
private lemma bilin4_eq_zero_of_basis {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)} {v : Fin 4 → ℝ}
    (h1 : ω v e1 = 0) (h2 : ω v e2 = 0) (h3 : ω v e3 = 0) (h4 : ω v e4 = 0)
    (y : Fin 4 → ℝ) : ω v y = 0 := by
  rw [vec4_eq_sum_e y]
  simp only [map_add, map_smul, smul_eq_mul, h1, h2, h3, h4, mul_zero, add_zero]
private lemma e1_mem_cg {p : Fin 4 → ZMod 2} : e1 ∈ coordGrading p (p 0) := by
  simpa only [stdBasis4_zero] using stdBasis4_mem_coordGrading p 0
private lemma e2_mem_cg {p : Fin 4 → ZMod 2} : e2 ∈ coordGrading p (p 1) := by
  simpa only [stdBasis4_one] using stdBasis4_mem_coordGrading p 1
private lemma e3_mem_cg {p : Fin 4 → ZMod 2} : e3 ∈ coordGrading p (p 2) := by
  simpa only [stdBasis4_two] using stdBasis4_mem_coordGrading p 2
private lemma e4_mem_cg {p : Fin 4 → ZMod 2} : e4 ∈ coordGrading p (p 3) := by
  simpa only [stdBasis4_three] using stdBasis4_mem_coordGrading p 3
private lemma koszulSign_smul_real (a b : ZMod 2) (r : ℝ) :
    (koszulSign a b • r : ℝ) = ((koszulSign a b : ℤ) : ℝ) * r := by
  rw [koszulSign_smul_eq_ite, coe_koszulSign]; split_ifs <;> simp
private lemma linind_e2_e3 (a b : ℝ) (hab : a • e2 - b • e3 = 0) : a = 0 ∧ b = 0 := by
  have h1 := congrFun hab 1; have h2 := congrFun hab 2
  simp only [sub4_apply, smul4_apply, e2_apply, e3_apply, zero4_apply, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2; exact ⟨h1, h2⟩
private lemma linind_e2_e4 (a b : ℝ) (hab : a • e2 - b • e4 = 0) : a = 0 ∧ b = 0 := by
  have h1 := congrFun hab 1; have h3 := congrFun hab 3
  simp only [sub4_apply, smul4_apply, e2_apply, e4_apply, zero4_apply, Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h3; exact ⟨h1, h3⟩
private lemma nondegenerate_of_pair4 {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hL : ∀ x : Fin 4 → ℝ, ω x e1 = 0 → ω x e2 = 0 → ω x e3 = 0 → ω x e4 = 0 →
      x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0)
    (hR : ∀ y : Fin 4 → ℝ, ω e1 y = 0 → ω e2 y = 0 → ω e3 y = 0 → ω e4 y = 0 →
      y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0) : ω.Nondegenerate :=
  ⟨fun x hx ↦ by
      obtain ⟨h0, h1, h2, h3⟩ := hL x (hx e1) (hx e2) (hx e3) (hx e4)
      funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3],
   fun y hy ↦ by
      obtain ⟨h0, h1, h2, h3⟩ := hR y (hy e1) (hy e2) (hy e3) (hy e4)
      funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]⟩
private lemma nondeg_wedge4_pair {p : Fin 4 → ZMod 2} {i₁ j₁ i₂ j₂ : Fin 4}
    (h12 : i₁ ≠ j₁) (h34 : i₂ ≠ j₂) (h13 : i₁ ≠ i₂) (h14 : i₁ ≠ j₂)
    (h23 : j₁ ≠ i₂) (h24 : j₁ ≠ j₂) :
    (wedge4 p i₁ j₁ + wedge4 p i₂ j₂).Nondegenerate := by
  have hks (a b : ZMod 2) : ((koszulSign a b : ℤ) : ℝ) ≠ 0 := by
    rw [coe_koszulSign]; split_ifs <;> norm_num
  have hL {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
      {x : Fin 4 → ℝ} (hx : ∀ y, (wedge4 p a b + wedge4 p c d) x y = 0) : x a = 0 ∧ x b = 0 := by
    have h1 := hx (stdBasis4 b); have h2 := hx (stdBasis4 a)
    simp only [LinearMap.add_apply, wedge4_apply, stdBasis4_apply, koszulSign_smul_real, hab,
      hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, ↓reduceIte, mul_one, mul_zero,
      sub_zero, add_zero] at h1 h2
    exact ⟨(mul_eq_zero.mp h1).resolve_left (hks _ _), by linarith⟩
  have hR {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
      {y : Fin 4 → ℝ} (hy : ∀ x, (wedge4 p a b + wedge4 p c d) x y = 0) : y a = 0 ∧ y b = 0 := by
    have h1 := hy (stdBasis4 b); have h2 := hy (stdBasis4 a)
    simp only [LinearMap.add_apply, wedge4_apply, stdBasis4_apply, koszulSign_smul_real, hab,
      hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, ↓reduceIte, one_mul, zero_mul,
      mul_zero, sub_zero, add_zero] at h1 h2
    exact ⟨by linarith, (mul_eq_zero.mp h2).resolve_left (hks _ _)⟩
  have hcov (k : Fin 4) : k = i₁ ∨ k = j₁ ∨ k = i₂ ∨ k = j₂ := by revert k i₁ j₁ i₂ j₂; decide
  refine ⟨fun x hx ↦ funext fun k ↦ ?_, fun y hy ↦ funext fun k ↦ ?_⟩
  · have ⟨ha, hb⟩ := hL h12 h13 h14 h23 h24 hx
    have hx' : ∀ y, (wedge4 p i₂ j₂ + wedge4 p i₁ j₁) x y = 0 := by simpa only [add_comm] using hx
    have ⟨hc, hd⟩ := hL h34 h13.symm h23.symm h14.symm h24.symm hx'
    rcases hcov k with rfl | rfl | rfl | rfl <;> assumption
  · have ⟨ha, hb⟩ := hR h12 h13 h14 h23 h24 hy
    have hy' : ∀ x, (wedge4 p i₂ j₂ + wedge4 p i₁ j₁) x y = 0 := by simpa only [add_comm] using hy
    have ⟨hc, hd⟩ := hR h34 h13.symm h23.symm h14.symm h24.symm hy'
    rcases hcov k with rfl | rfl | rfl | rfl <;> assumption
@[instance_reducible]
private def mkLieSuper4Direct (p : Fin 4 → ZMod 2) (F : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ)
    (haddL : ∀ x₁ x₂ y k, F (x₁ + x₂) y k = F x₁ y k + F x₂ y k)
    (hsmulL : ∀ r x y k, F (r • x) y k = r * F x y k)
    (haddR : ∀ x y₁ y₂ k, F x (y₁ + y₂) k = F x y₁ k + F x y₂ k)
    (hsmulR : ∀ r x y k, F x (r • y) k = r * F x y k)
    (hgrad : ∀ i j x y,
      x ∈ coordGrading p i → y ∈ coordGrading p j → F x y ∈ coordGrading p (i + j))
    (hskew : ∀ i j x y, x ∈ coordGrading p i → y ∈ coordGrading p j →
      ∀ k, F x y k = -(((koszulSign i j : ℤ) : ℝ) * F y x k))
    (hjac : ∀ i j x y z, x ∈ coordGrading p i → y ∈ coordGrading p j →
      ∀ k, F x (F y z) k = F (F x y) z k + ((koszulSign i j : ℤ) : ℝ) * F y (F x z) k) :
    LieSuperalgebra ℝ (coordGrading p) where
  bracket := LinearMap.mk₂ ℝ F (fun _ _ _ ↦ funext (haddL _ _ _))
    (fun _ _ _ ↦ funext (hsmulL _ _ _)) (fun _ _ _ ↦ funext (haddR _ _ _))
    (fun _ _ _ ↦ funext (hsmulR _ _ _))
  bracket_mem_grading := fun {_ _ _ _} hx hy ↦ hgrad _ _ _ _ hx hy
  bracket_skew := fun {i j x y} hx hy ↦ funext fun k ↦ by
    change F x y k = -(koszulSign i j • F y x k)
    rw [koszulSign_smul_real]; exact hskew _ _ _ _ hx hy k
  bracket_jacobi := fun {i j x y} z hx hy ↦ funext fun k ↦ by
    change F x (F y z) k = F (F x y) z k + koszulSign i j • F y (F x z) k
    rw [koszulSign_smul_real]; exact hjac _ _ _ _ z hx hy k
private lemma isOSQF_of_isQF {p : Fin 4 → ZMod 2} {L : LieSuperalgebra ℝ (coordGrading p)}
    {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hQF : let _ := L; IsQuasiFrobenius (coordGrading p) ω)
    (hh : IsHomogeneousBilinForm (coordGrading p) 0 ω) :
    let _ := L; IsOrthosymplecticQuasiFrobenius (coordGrading p) ω := by
  let _ := L
  exact (isOrthosymplecticQuasiFrobenius_iff (coordGrading p)).mpr
    ⟨isOrthosymplecticForm_iff.mpr ⟨hh, hQF.isSuperSkew, hQF.nondegenerate⟩, hQF.isClosed⟩
private lemma isPeripQF_of_isQF {p : Fin 4 → ZMod 2} {L : LieSuperalgebra ℝ (coordGrading p)}
    {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hQF : let _ := L; IsQuasiFrobenius (coordGrading p) ω)
    (hh : IsHomogeneousBilinForm (coordGrading p) 1 ω) :
    let _ := L; IsPeriplecticQuasiFrobenius (coordGrading p) ω := by
  let _ := L
  exact (isPeriplecticQuasiFrobenius_iff (coordGrading p)).mpr
    ⟨isPeriplecticForm_iff.mpr ⟨hh, hQF.isSuperSkew, hQF.nondegenerate⟩, hQF.isClosed⟩
private lemma nhQF_of_sdim {p : Fin 4 → ZMod 2} {L : LieSuperalgebra ℝ (coordGrading p)}
    {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hQF : let _ := L; IsQuasiFrobenius (coordGrading p) ω)
    (hodd : Odd (Fintype.card {k : Fin 4 // p k = 0}))
    (hne : Fintype.card {k : Fin 4 // p k = 0} ≠ Fintype.card {k : Fin 4 // p k = 1}) :
    let _ := L
    IsQuasiFrobenius (coordGrading p) ω ∧
    (∀ ω', ¬ IsOrthosymplecticQuasiFrobenius (coordGrading p) ω') ∧
    (∀ ω', ¬ IsPeriplecticQuasiFrobenius (coordGrading p) ω') := by
  let _ := L
  exact ⟨hQF, not_isOrthosymplecticQF_of_odd_evenDim hodd, not_isPeriplecticQF_of_ne_sdim hne⟩

/-! ### Section 7.1: Abelian 4D real Lie superalgebras -/

/-- Abelian four-dimensional real Lie superalgebra on `coordGrading p` (zero bracket). -/
@[instance_reducible]
def abelianLSA (p : Fin 4 → ZMod 2) : LieSuperalgebra ℝ (coordGrading p) where
  bracket := 0
  bracket_mem_grading := fun {_ _ _ _} _ _ ↦ zero_mem _
  bracket_skew := fun {_ _ _ _} _ _ ↦ by simp
  bracket_jacobi := fun {_ _ _ _} _ _ _ ↦ by simp
/-- Every bilinear form on `abelianLSA p` is closed. -/
theorem isClosedSuperForm_abelianLSA (p : Fin 4 → ZMod 2)
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := abelianLSA p
    IsClosedSuperForm (coordGrading p) ω := by
  let _ := abelianLSA p
  exact (isClosedSuperForm_iff (coordGrading p)).mpr fun _ _ _ _ _ _ _ _ _ ↦ by
    change koszulSign _ _ • ω _ 0 + koszulSign _ _ • ω _ 0 + koszulSign _ _ • ω _ 0 = 0
    simp only [map_zero, smul_zero, add_zero]
private lemma isQF_abelian_01_23 (p : Fin 4 → ZMod 2) :
    let _ := abelianLSA p
    IsQuasiFrobenius (coordGrading p) (wedge4 p 0 1 + wedge4 p 2 3) := by
  let _ := abelianLSA p
  exact (isQuasiFrobenius_iff (coordGrading p)).mpr
    ⟨(isSuperSkew_wedge4 p 0 1).add (isSuperSkew_wedge4 p 2 3),
     nondeg_wedge4_pair (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     isClosedSuperForm_abelianLSA p _⟩
/-- Explicit nonhomogeneous quasi-Frobenius form `e₁* ∧ e₂* + e₃* ∧ e₄*` on `ℝ^{1|3}`. -/
theorem isQuasiFrobenius_abelian13 :
    let _ := abelianLSA par13
    IsQuasiFrobenius grading13 (wedge4 par13 0 1 + wedge4 par13 2 3) := isQF_abelian_01_23 par13
/-- `ℝ^{1|3}` admits no homogeneous quasi-Frobenius form (Section 7.1, item 1). -/
theorem not_homogeneousQF_abelian13 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := abelianLSA par13
    ¬ IsOrthosymplecticQuasiFrobenius grading13 ω ∧ ¬ IsPeriplecticQuasiFrobenius grading13 ω := by
  let _ := abelianLSA par13
  exact ⟨not_isOrthosymplecticQF_of_odd_evenDim (by rw [par13_def]; decide) ω,
    not_isPeriplecticQF_of_ne_sdim (by rw [par13_def]; decide) ω⟩
/-- Explicit nonhomogeneous quasi-Frobenius form `e₁* ∧ e₂* + e₃* ∧ e₄*` on `ℝ^{3|1}`. -/
theorem isQuasiFrobenius_abelian31 :
    let _ := abelianLSA par31
    IsQuasiFrobenius grading31 (wedge4 par31 0 1 + wedge4 par31 2 3) := isQF_abelian_01_23 par31
/-- `ℝ^{3|1}` admits no homogeneous quasi-Frobenius form (Section 7.1, item 1). -/
theorem not_homogeneousQF_abelian31 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := abelianLSA par31
    ¬ IsOrthosymplecticQuasiFrobenius grading31 ω ∧ ¬ IsPeriplecticQuasiFrobenius grading31 ω := by
  let _ := abelianLSA par31
  exact ⟨not_isOrthosymplecticQF_of_odd_evenDim (by rw [par31_def]; decide) ω,
    not_isPeriplecticQF_of_ne_sdim (by rw [par31_def]; decide) ω⟩
/-- Periplectic (odd) quasi-Frobenius structure `e₁* ∧ e₃* + e₂* ∧ e₄*` on `ℝ^{2|2}`. -/
theorem isPeriplecticQF_abelian22 :
    let _ := abelianLSA par22
    IsPeriplecticQuasiFrobenius grading22 (wedge4 par22 0 2 + wedge4 par22 1 3) :=
  isPeripQF_of_isQF
    (by let _ := abelianLSA par22
        exact (isQuasiFrobenius_iff grading22).mpr
          ⟨(isSuperSkew_wedge4 par22 0 2).add (isSuperSkew_wedge4 par22 1 3),
           nondeg_wedge4_pair (by decide) (by decide) (by decide) (by decide) (by decide)
             (by decide), isClosedSuperForm_abelianLSA par22 _⟩)
    ((isHomogeneous_wedge4_eq (by rw [par22_def]; decide)).add
      (isHomogeneous_wedge4_eq (by rw [par22_def]; decide)))
/-- Orthosymplectic (even) quasi-Frobenius structure `e₁* ∧ e₂* + e₃* ∧ e₄*` on `ℝ^{2|2}`. -/
theorem isOrthosymplecticQF_abelian22 :
    let _ := abelianLSA par22
    IsOrthosymplecticQuasiFrobenius grading22 (wedge4 par22 0 1 + wedge4 par22 2 3) :=
  isOSQF_of_isQF (isQF_abelian_01_23 par22)
    ((isHomogeneous_wedge4_eq (by rw [par22_def]; decide)).add
      (isHomogeneous_wedge4_eq (by rw [par22_def]; decide)))
/-- Orthosymplectic (even) quasi-Frobenius structure `e₁* ∧ e₂* + e₃* ∧ e₄*` on `ℝ^{0|4}`. -/
theorem isOrthosymplecticQF_abelian04 :
    let _ := abelianLSA par04
    IsOrthosymplecticQuasiFrobenius grading04 (wedge4 par04 0 1 + wedge4 par04 2 3) :=
  isOSQF_of_isQF (isQF_abelian_01_23 par04)
    ((isHomogeneous_wedge4_eq (by decide)).add (isHomogeneous_wedge4_eq (by decide)))

/-! ### Section 7.2: 2D Lie superalgebras (Table 7) and 4D direct sums `L ⊕ M` -/

/-- Explicit two-coordinate vector constructor on `Fin 2 → ℝ`. -/
@[expose] def vec2 (a b : ℝ) : Fin 2 → ℝ
  | 0 => a
  | 1 => b
@[simp] theorem vec2_zero (a b : ℝ) : vec2 a b 0 = a := by rfl
@[simp] theorem vec2_one (a b : ℝ) : vec2 a b 1 = b := by rfl
/-- Exhaustive case split on `Fin 2`. -/
theorem fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp

/-- Parity profile `2|0` on `Fin 2`. -/
def par20_2 : Fin 2 → ZMod 2 := ![0, 0]
/-- Parity profile `1|1` on `Fin 2`. -/
def par11_2 : Fin 2 → ZMod 2 := ![0, 1]
/-- Parity profile `0|2` on `Fin 2`. -/
def par02_2 : Fin 2 → ZMod 2 := ![1, 1]

/-- Coordinate `ZMod 2`-grading on `Fin 2 → ℝ` for a 2D parity profile `p`. -/
def coordGrading2 (p : Fin 2 → ZMod 2) (i : ZMod 2) : Submodule ℝ (Fin 2 → ℝ) where
  carrier := {x : Fin 2 → ℝ | ∀ k : Fin 2, p k ≠ i → x k = 0}
  add_mem' {x y} hx hy k hk := by simp [hx k hk, hy k hk]
  zero_mem' _ _ := rfl
  smul_mem' _ {x} hx k hk := by simp [hx k hk]
@[simp] theorem mem_coordGrading2_iff {p : Fin 2 → ZMod 2} {i : ZMod 2} {x : Fin 2 → ℝ} :
    x ∈ coordGrading2 p i ↔ ∀ k : Fin 2, p k ≠ i → x k = 0 := by rfl
private lemma cg20 {p : Fin 2 → ZMod 2} {i : ZMod 2} {x : Fin 2 → ℝ}
    (hx : x ∈ coordGrading2 p i) (k : Fin 2) (h : p k ≠ i) : x k = 0 :=
  (mem_coordGrading2_iff.mp hx) k h

/-- Computable `DirectSum.Decomposition` for `coordGrading2 p`. -/
instance instDecompositionCoordGrading2 (p : Fin 2 → ZMod 2) :
    DirectSum.Decomposition (coordGrading2 p) :=
  let mkProj (i : ZMod 2) : (Fin 2 → ℝ) →ₗ[ℝ] ↥(coordGrading2 p i) :=
    { toFun := fun x ↦ ⟨fun k ↦ if p k = i then x k else 0,
        mem_coordGrading2_iff.mpr fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk⟩
      map_add' := fun x y ↦ Subtype.ext <| funext fun k ↦ by
        change (if p k = i then (x + y) k else 0) =
          (if p k = i then x k else 0) + (if p k = i then y k else 0); split_ifs <;> simp
      map_smul' := fun r x ↦ Subtype.ext <| funext fun k ↦ by
        change (if p k = i then (r • x) k else 0) = r • (if p k = i then x k else 0)
        split_ifs <;> simp }
  DirectSum.Decomposition.ofLinearMap (coordGrading2 p)
    ((DirectSum.lof ℝ (ZMod 2) (fun i ↦ ↥(coordGrading2 p i)) 0).comp (mkProj 0) +
      (DirectSum.lof ℝ (ZMod 2) (fun i ↦ ↥(coordGrading2 p i)) 1).comp (mkProj 1))
    (LinearMap.ext fun x ↦ funext fun k ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, mkProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      rcases eq_zero_or_eq_one (p k) with h | h <;> simp [h])
    (DirectSum.linearMap_ext ℝ fun i ↦ LinearMap.ext fun y ↦ by
      have hself (j : ZMod 2) (z : ↥(coordGrading2 p j)) : mkProj j (z : Fin 2 → ℝ) = z :=
        Subtype.ext <| funext fun k ↦ by
          change (if p k = j then (z : Fin 2 → ℝ) k else 0) = (z : Fin 2 → ℝ) k
          split_ifs with hk; exacts [rfl, (z.2 k hk).symm]
      have hother (j j' : ZMod 2) (hne : j ≠ j') (z : ↥(coordGrading2 p j)) :
          mkProj j' (z : Fin 2 → ℝ) = 0 :=
        Subtype.ext <| funext fun k ↦ by
          change (if p k = j' then (z : Fin 2 → ℝ) k else 0) = 0
          split_ifs with hk; exacts [z.2 k (hk ▸ hne.symm), rfl]
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [hself 0 y, hother 0 1 (by decide) y, map_zero, add_zero]
      · rw [hother 1 0 (by decide) y, hself 1 y, map_zero, zero_add])

/-- Coordinate dual on `Fin 2 → ℝ`. -/
def coordDual2 (i : Fin 2) : Module.Dual ℝ (Fin 2 → ℝ) := LinearMap.proj i
@[simp] theorem coordDual2_apply (i : Fin 2) (x : Fin 2 → ℝ) : coordDual2 i x = x i := by rfl

/-- Canonical 2D form `e₁* ∧ e₂*` on `(Fin 2 → ℝ, coordGrading2 p)`. -/
def stdForm2 (p : Fin 2 → ZMod 2) : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  superWedge (coordGrading2 p) (p 0) (p 1) (coordDual2 0) (coordDual2 1)
@[simp] theorem stdForm2_apply (p : Fin 2 → ZMod 2) (x y : Fin 2 → ℝ) :
    stdForm2 p x y = koszulSign (p 0) (p 1) • (x 0 * y 1) - x 1 * y 0 :=
  superWedge_apply_of_isHomogeneousDual (coordGrading2 p)
    (isHomogeneousDual_iff.mpr fun _ _ hx hne ↦ cg20 hx 0 (Ne.symm hne))
    (isHomogeneousDual_iff.mpr fun _ _ hx hne ↦ cg20 hx 1 (Ne.symm hne)) x y
private lemma isHomogeneous_stdForm2 {p : Fin 2 → ZMod 2} {γ : ZMod 2} (h : p 0 + p 1 = γ) :
    IsHomogeneousBilinForm (coordGrading2 p) γ (stdForm2 p) :=
  h ▸ isHomogeneousBilinForm_superWedge (coordGrading2 p) (p 0) (p 1) (coordDual2 0) (coordDual2 1)
private lemma nondegenerate_stdForm2 (p : Fin 2 → ZMod 2) : (stdForm2 p).Nondegenerate := by
  have hks : ((koszulSign (p 0) (p 1) : ℤ) : ℝ) ≠ 0 := by
    rw [coe_koszulSign]; split_ifs <;> norm_num
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have h0 := hx (vec2 1 0); have h1 := hx (vec2 0 1)
    simp only [stdForm2_apply, vec2_zero, vec2_one, koszulSign_smul_real] at h0 h1
    have hx0 : x 0 = 0 := (mul_eq_zero.mp (by linarith :
      ((koszulSign (p 0) (p 1) : ℤ) : ℝ) * x 0 = 0)).resolve_left hks
    funext k; rcases fin2_cases k with rfl | rfl <;> simp [hx0, show x 1 = 0 by linarith]
  · have h0 := hy (vec2 1 0); have h1 := hy (vec2 0 1)
    simp only [stdForm2_apply, vec2_zero, vec2_one, koszulSign_smul_real] at h0 h1
    have hy1 : y 1 = 0 := (mul_eq_zero.mp (by linarith :
      ((koszulSign (p 0) (p 1) : ℤ) : ℝ) * y 1 = 0)).resolve_left hks
    funext k; rcases fin2_cases k with rfl | rfl <;> simp [hy1, show y 0 = 0 by linarith]
private def quad2 (a b c : ℝ) (x y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  vec2 (a * (x 0 * y 1 - x 1 * y 0) + b * (x 1 * y 1)) (c * (x 0 * y 1 - x 1 * y 0))
@[instance_reducible]
private def mkLieSuper2 (p : Fin 2 → ZMod 2) (a b c : ℝ)
    (hgrad : ∀ i j x y,
      x ∈ coordGrading2 p i → y ∈ coordGrading2 p j → quad2 a b c x y ∈ coordGrading2 p (i + j))
    (hskew : ∀ i j x y, x ∈ coordGrading2 p i → y ∈ coordGrading2 p j →
      ∀ k, quad2 a b c x y k = -(((koszulSign i j : ℤ) : ℝ) * quad2 a b c y x k))
    (hjac : ∀ i j x y z, x ∈ coordGrading2 p i → y ∈ coordGrading2 p j →
      ∀ k, quad2 a b c x (quad2 a b c y z) k =
        quad2 a b c (quad2 a b c x y) z k +
          ((koszulSign i j : ℤ) : ℝ) * quad2 a b c y (quad2 a b c x z) k) :
    LieSuperalgebra ℝ (coordGrading2 p) where
  bracket := LinearMap.mk₂ ℝ (quad2 a b c)
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2_cases k with rfl | rfl <;>
        simp only [quad2, vec2_zero, vec2_one, Pi.add_apply] <;> ring)
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2_cases k with rfl | rfl <;>
        simp only [quad2, vec2_zero, vec2_one, Pi.smul_apply, smul_eq_mul] <;> ring)
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2_cases k with rfl | rfl <;>
        simp only [quad2, vec2_zero, vec2_one, Pi.add_apply] <;> ring)
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2_cases k with rfl | rfl <;>
        simp only [quad2, vec2_zero, vec2_one, Pi.smul_apply, smul_eq_mul] <;> ring)
  bracket_mem_grading := fun {_ _ _ _} hx hy ↦ hgrad _ _ _ _ hx hy
  bracket_skew := fun {i j x y} hx hy ↦ funext fun k ↦ by
    change quad2 a b c x y k = -(koszulSign i j • quad2 a b c y x k)
    rw [koszulSign_smul_real]; exact hskew _ _ _ _ hx hy k
  bracket_jacobi := fun {i j x y} z hx hy ↦ funext fun k ↦ by
    change quad2 a b c x (quad2 a b c y z) k =
      quad2 a b c (quad2 a b c x y) z k + koszulSign i j • quad2 a b c y (quad2 a b c x z) k
    rw [koszulSign_smul_real]; exact hjac _ _ _ _ z hx hy k
private lemma mkLieSuper2_bracket_apply (p : Fin 2 → ZMod 2) (a b c : ℝ) (h1 h2 h3)
    (x y : Fin 2 → ℝ) : (mkLieSuper2 p a b c h1 h2 h3).bracket x y = quad2 a b c x y := by rfl
@[instance_reducible]
private def abelianLSA2 (p : Fin 2 → ZMod 2) : LieSuperalgebra ℝ (coordGrading2 p) where
  bracket := 0
  bracket_mem_grading := fun {_ _ _ _} _ _ ↦ zero_mem _
  bracket_skew := fun {_ _ _ _} _ _ ↦ by simp
  bracket_jacobi := fun {_ _ _ _} _ _ _ ↦ by simp
private lemma isClosed_abelianLSA2 (p : Fin 2 → ZMod 2) (ω : LinearMap.BilinForm ℝ (Fin 2 → ℝ)) :
    let _ := abelianLSA2 p; IsClosedSuperForm (coordGrading2 p) ω := by
  let _ := abelianLSA2 p
  exact (isClosedSuperForm_iff (coordGrading2 p)).mpr fun _ _ _ _ _ _ _ _ _ ↦ by
    change koszulSign _ _ • ω _ 0 + koszulSign _ _ • ω _ 0 + koszulSign _ _ • ω _ 0 = 0
    simp only [map_zero, smul_zero, add_zero]
private lemma par20_2_elim {i : ZMod 2} {x : Fin 2 → ℝ} (hx : x ∈ coordGrading2 par20_2 i) :
    i = 0 ∨ (i = 1 ∧ x 0 = 0 ∧ x 1 = 0) := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, cg20 hx 0 (by decide), cg20 hx 1 (by decide)⟩
private lemma par11_2_elim {i : ZMod 2} {x : Fin 2 → ℝ} (hx : x ∈ coordGrading2 par11_2 i) :
    (i = 0 ∧ x 1 = 0) ∨ (i = 1 ∧ x 0 = 0) := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · exact Or.inl ⟨rfl, cg20 hx 1 (by decide)⟩
  · exact Or.inr ⟨rfl, cg20 hx 0 (by decide)⟩

/-- 2D affine Lie algebra `Al` (Table 7, sdim `2|0`): `[e₁, e₂] = e₁`. -/
@[instance_reducible]
def lsa2Al : LieSuperalgebra ℝ (coordGrading2 par20_2) :=
  mkLieSuper2 par20_2 1 0 0
    (fun _ _ _ _ hx hy ↦ mem_coordGrading2_iff.mpr fun k hk ↦ by
      rcases par20_2_elim hx with rfl | ⟨rfl, _, _⟩ <;>
        rcases par20_2_elim hy with rfl | ⟨rfl, _, _⟩ <;> rcases fin2_cases k with rfl | rfl <;>
        first | (exact absurd (by decide) hk) | (simp only [quad2, vec2_zero, vec2_one]; grind))
    (fun _ _ _ _ hx hy k ↦ by
      rcases par20_2_elim hx with rfl | ⟨rfl, _, _⟩ <;>
        rcases par20_2_elim hy with rfl | ⟨rfl, _, _⟩ <;> rcases fin2_cases k with rfl | rfl <;>
        (simp only [quad2, vec2_zero, vec2_one, coe_koszulSign, zero_ne_one, and_self, and_false,
          false_and, ↓reduceIte]; grind))
    (fun _ _ _ _ _ hx hy k ↦ by
      rcases par20_2_elim hx with rfl | ⟨rfl, _, _⟩ <;>
        rcases par20_2_elim hy with rfl | ⟨rfl, _, _⟩ <;> rcases fin2_cases k with rfl | rfl <;>
        (simp only [quad2, vec2_zero, vec2_one, coe_koszulSign, zero_ne_one, and_self, and_false,
          false_and, ↓reduceIte]; grind))
@[simp] theorem lsa2Al_bracket_apply (x y : Fin 2 → ℝ) :
    lsa2Al.bracket x y = vec2 (x 0 * y 1 - x 1 * y 0) 0 := by
  refine (mkLieSuper2_bracket_apply par20_2 1 0 0 _ _ _ x y).trans ?_
  funext k; rcases fin2_cases k with rfl | rfl <;> simp only [quad2, vec2_zero, vec2_one] <;> ring

/-- 2D abelian Lie algebra `ℝ^{2|0}` (Table 7). -/
@[instance_reducible]
def lsa2R20 : LieSuperalgebra ℝ (coordGrading2 par20_2) := abelianLSA2 par20_2

/-- 2D Lie superalgebra `B` (Table 7, sdim `1|1`): `[e₁, e₂] = e₂`. -/
@[instance_reducible]
def lsa2B : LieSuperalgebra ℝ (coordGrading2 par11_2) :=
  mkLieSuper2 par11_2 0 0 1
    (fun _ _ _ _ hx hy ↦ mem_coordGrading2_iff.mpr fun k hk ↦ by
      rcases par11_2_elim hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        rcases par11_2_elim hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases fin2_cases k with rfl | rfl <;>
        first | (exact absurd (by decide) hk) | (simp only [quad2, vec2_zero, vec2_one]; grind))
    (fun _ _ _ _ hx hy k ↦ by
      rcases par11_2_elim hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        rcases par11_2_elim hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases fin2_cases k with rfl | rfl <;>
        (simp only [quad2, vec2_zero, vec2_one, coe_koszulSign, zero_ne_one, and_self, and_false,
          false_and, ↓reduceIte]; grind))
    (fun _ _ _ _ _ hx hy k ↦ by
      rcases par11_2_elim hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        rcases par11_2_elim hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases fin2_cases k with rfl | rfl <;>
        (simp only [quad2, vec2_zero, vec2_one, coe_koszulSign, zero_ne_one, and_self, and_false,
          false_and, ↓reduceIte]; grind))
@[simp] theorem lsa2B_bracket_apply (x y : Fin 2 → ℝ) :
    lsa2B.bracket x y = vec2 0 (x 0 * y 1 - x 1 * y 0) := by
  refine (mkLieSuper2_bracket_apply par11_2 0 0 1 _ _ _ x y).trans ?_
  funext k; rcases fin2_cases k with rfl | rfl <;> simp only [quad2, vec2_zero, vec2_one] <;> ring

/-- 2D Lie superalgebra `A_{1,2}+A` (Table 7, sdim `1|1`): `[e₂, e₂] = e₁`. -/
@[instance_reducible]
def lsa2A12PlusA : LieSuperalgebra ℝ (coordGrading2 par11_2) :=
  mkLieSuper2 par11_2 0 1 0
    (fun _ _ _ _ hx hy ↦ mem_coordGrading2_iff.mpr fun k hk ↦ by
      rcases par11_2_elim hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        rcases par11_2_elim hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases fin2_cases k with rfl | rfl <;>
        first | (exact absurd (by decide) hk) | (simp only [quad2, vec2_zero, vec2_one]; grind))
    (fun _ _ _ _ hx hy k ↦ by
      rcases par11_2_elim hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
        rcases par11_2_elim hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases fin2_cases k with rfl | rfl <;>
        (simp only [quad2, vec2_zero, vec2_one, coe_koszulSign, zero_ne_one, and_self, and_false,
          false_and, ↓reduceIte]; grind))
    (fun i j _ _ _ _ _ k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases fin2_cases k with rfl | rfl <;> simp [quad2])
@[simp] theorem lsa2A12PlusA_bracket_apply (x y : Fin 2 → ℝ) :
    lsa2A12PlusA.bracket x y = vec2 (x 1 * y 1) 0 := by
  refine (mkLieSuper2_bracket_apply par11_2 0 1 0 _ _ _ x y).trans ?_
  funext k; rcases fin2_cases k with rfl | rfl <;> simp only [quad2, vec2_zero, vec2_one] <;> ring

/-- 2D abelian Lie superalgebra `ℝ^{1|1}` (Table 7). -/
@[instance_reducible]
def lsa2R11 : LieSuperalgebra ℝ (coordGrading2 par11_2) := abelianLSA2 par11_2
/-- 2D abelian Lie superalgebra `ℝ^{0|2}` (Table 7). -/
@[instance_reducible]
def lsa2R02 : LieSuperalgebra ℝ (coordGrading2 par02_2) := abelianLSA2 par02_2
/-- `Al` admits the even quasi-Frobenius form `e₁* ∧ e₂*` (Table 7). -/
theorem isOrthosymplecticQF_lsa2Al :
    let _ := lsa2Al
    IsOrthosymplecticQuasiFrobenius (coordGrading2 par20_2) (stdForm2 par20_2) := by
  let _ := lsa2Al
  refine (isOrthosymplecticQuasiFrobenius_iff (coordGrading2 par20_2)).mpr
    ⟨isOrthosymplecticForm_iff.mpr ⟨isHomogeneous_stdForm2 (by decide),
      isSuperSkewBilinForm_superWedge .., nondegenerate_stdForm2 par20_2⟩,
     (isClosedSuperForm_iff (coordGrading2 par20_2)).mpr fun i j k x y z hx hy hz ↦ ?_⟩
  change koszulSign i k • stdForm2 par20_2 x (lsa2Al.bracket y z) +
    koszulSign k j • stdForm2 par20_2 z (lsa2Al.bracket x y) +
    koszulSign j i • stdForm2 par20_2 y (lsa2Al.bracket z x) = 0
  simp only [lsa2Al_bracket_apply, stdForm2_apply, vec2_zero, vec2_one,
    show par20_2 0 = 0 by decide, show par20_2 1 = 0 by decide, koszulSign_smul_real]
  rcases par20_2_elim hx with rfl | ⟨rfl, _, _⟩ <;>
    rcases par20_2_elim hy with rfl | ⟨rfl, _, _⟩ <;>
    rcases par20_2_elim hz with rfl | ⟨rfl, _, _⟩ <;>
    (simp only [coe_koszulSign, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]; grind)
/-- `B` admits the odd quasi-Frobenius form `e₁* ∧ e₂*` (Table 7). -/
theorem isPeriplecticQF_lsa2B :
    let _ := lsa2B; IsPeriplecticQuasiFrobenius (coordGrading2 par11_2) (stdForm2 par11_2) := by
  let _ := lsa2B
  refine (isPeriplecticQuasiFrobenius_iff (coordGrading2 par11_2)).mpr
    ⟨isPeriplecticForm_iff.mpr ⟨isHomogeneous_stdForm2 (by decide),
      isSuperSkewBilinForm_superWedge .., nondegenerate_stdForm2 par11_2⟩,
     (isClosedSuperForm_iff (coordGrading2 par11_2)).mpr fun i j k x y z hx hy hz ↦ ?_⟩
  change koszulSign i k • stdForm2 par11_2 x (lsa2B.bracket y z) +
    koszulSign k j • stdForm2 par11_2 z (lsa2B.bracket x y) +
    koszulSign j i • stdForm2 par11_2 y (lsa2B.bracket z x) = 0
  simp only [lsa2B_bracket_apply, stdForm2_apply, vec2_zero, vec2_one,
    show par11_2 0 = 0 by decide, show par11_2 1 = 1 by decide, koszulSign_smul_real]
  rcases par11_2_elim hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    rcases par11_2_elim hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    rcases par11_2_elim hz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    (simp only [coe_koszulSign, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]; grind)
private lemma isOSQF_abelian2 {p : Fin 2 → ZMod 2} (h : p 0 + p 1 = 0) :
    let _ := abelianLSA2 p; IsOrthosymplecticQuasiFrobenius (coordGrading2 p) (stdForm2 p) := by
  let _ := abelianLSA2 p
  exact (isOrthosymplecticQuasiFrobenius_iff (coordGrading2 p)).mpr
    ⟨isOrthosymplecticForm_iff.mpr ⟨isHomogeneous_stdForm2 h, isSuperSkewBilinForm_superWedge ..,
      nondegenerate_stdForm2 p⟩, isClosed_abelianLSA2 p _⟩
/-- `ℝ^{2|0}`, `ℝ^{1|1}`, and `ℝ^{0|2}` admit homogeneous quasi-Frobenius forms (Table 7). -/
theorem isOrthosymplecticQF_lsa2R20 :
    let _ := lsa2R20; IsOrthosymplecticQuasiFrobenius (coordGrading2 par20_2) (stdForm2 par20_2) :=
  isOSQF_abelian2 (by decide)
theorem isPeriplecticQF_lsa2R11 :
    let _ := lsa2R11; IsPeriplecticQuasiFrobenius (coordGrading2 par11_2) (stdForm2 par11_2) := by
  let _ := lsa2R11
  exact (isPeriplecticQuasiFrobenius_iff (coordGrading2 par11_2)).mpr
    ⟨isPeriplecticForm_iff.mpr ⟨isHomogeneous_stdForm2 (by decide),
      isSuperSkewBilinForm_superWedge .., nondegenerate_stdForm2 par11_2⟩,
     isClosed_abelianLSA2 par11_2 _⟩
theorem isOrthosymplecticQF_lsa2R02 :
    let _ := lsa2R02; IsOrthosymplecticQuasiFrobenius (coordGrading2 par02_2) (stdForm2 par02_2) :=
  isOSQF_abelian2 (by decide)
/-- `A_{1,2}+A` admits no quasi-Frobenius bilinear form (Table 7). -/
theorem not_isQuasiFrobenius_A12PlusA (ω : LinearMap.BilinForm ℝ (Fin 2 → ℝ)) :
    let _ := lsa2A12PlusA
    ¬ IsQuasiFrobenius (coordGrading2 par11_2) ω := by
  intro _ hQF
  have he1 : vec2 1 0 ∈ coordGrading2 par11_2 0 := mem_coordGrading2_iff.mpr fun k hk ↦ by
    rcases fin2_cases k with rfl | rfl; exacts [absurd (by decide) hk, rfl]
  have he2 : vec2 0 1 ∈ coordGrading2 par11_2 1 := mem_coordGrading2_iff.mpr fun k hk ↦ by
    rcases fin2_cases k with rfl | rfl; exacts [rfl, absurd (by decide) hk]
  have h11 : ω (vec2 1 0) (vec2 1 0) = 0 := by
    have h := hQF.isSuperSkew.swap he1 he1; rw [koszulSign_zero_left, one_smul] at h; linarith
  have hbr : lsa2A12PlusA.bracket (vec2 0 1) (vec2 0 1) = vec2 1 0 := by
    funext k; rcases fin2_cases k with rfl | rfl <;> simp
  have h21 : ω (vec2 0 1) (vec2 1 0) = 0 := by
    have h := ((isClosedSuperForm_iff (coordGrading2 par11_2)).mp hQF.isClosed)
      1 1 1 _ _ _ he2 he2 he2
    change koszulSign 1 1 • ω (vec2 0 1) (lsa2A12PlusA.bracket (vec2 0 1) (vec2 0 1)) +
      koszulSign 1 1 • ω (vec2 0 1) (lsa2A12PlusA.bracket (vec2 0 1) (vec2 0 1)) +
      koszulSign 1 1 • ω (vec2 0 1) (lsa2A12PlusA.bracket (vec2 0 1) (vec2 0 1)) = 0 at h
    rw [hbr, koszulSign_one_one, Units.neg_smul, one_smul] at h; linarith
  have h12 : ω (vec2 1 0) (vec2 0 1) = 0 := by
    have h := hQF.isSuperSkew.swap he1 he2; rwa [koszulSign_zero_left, one_smul, h21, neg_zero] at h
  have hv : vec2 1 0 = 0 := hQF.nondegenerate.1 (vec2 1 0) fun y ↦ by
    have hy : y = y 0 • vec2 1 0 + y 1 • vec2 0 1 := by
      funext k; rcases fin2_cases k with rfl | rfl <;> simp
    rw [hy, map_add, map_smul, map_smul, h11, h12, smul_zero, smul_zero, add_zero]
  have h0 := congrFun hv 0; simp at h0

/-! #### Direct sum constructor `directSumLSA22` and `directSumForm22` -/

/-- Parity profile on `Fin 4` of the direct sum of two 2D parity profiles `pL, pM`. -/
def directSumPar (pL pM : Fin 2 → ZMod 2) : Fin 4 → ZMod 2 := ![pL 0, pL 1, pM 0, pM 1]
/-- First 2D coordinate projection `Fin 4 → ℝ` to `Fin 2 → ℝ`. -/
def projL4 (x : Fin 4 → ℝ) : Fin 2 → ℝ := vec2 (x 0) (x 1)
/-- Second 2D coordinate projection `Fin 4 → ℝ` to `Fin 2 → ℝ`. -/
def projR4 (x : Fin 4 → ℝ) : Fin 2 → ℝ := vec2 (x 2) (x 3)
private lemma projL4_add (x y : Fin 4 → ℝ) : projL4 (x + y) = projL4 x + projL4 y := by
  funext k; rcases fin2_cases k with rfl | rfl <;> rfl
private lemma projR4_add (x y : Fin 4 → ℝ) : projR4 (x + y) = projR4 x + projR4 y := by
  funext k; rcases fin2_cases k with rfl | rfl <;> rfl
private lemma projL4_smul (r : ℝ) (x : Fin 4 → ℝ) : projL4 (r • x) = r • projL4 x := by
  funext k; rcases fin2_cases k with rfl | rfl <;> rfl
private lemma projR4_smul (r : ℝ) (x : Fin 4 → ℝ) : projR4 (r • x) = r • projR4 x := by
  funext k; rcases fin2_cases k with rfl | rfl <;> rfl
private lemma projL4_mem {pL pM : Fin 2 → ZMod 2} {i : ZMod 2} {x : Fin 4 → ℝ}
    (hx : x ∈ coordGrading (directSumPar pL pM) i) : projL4 x ∈ coordGrading2 pL i :=
  mem_coordGrading2_iff.mpr fun k hk ↦ by
    rcases fin2_cases k with rfl | rfl; exacts [cg0 hx 0 hk, cg0 hx 1 hk]
private lemma projR4_mem {pL pM : Fin 2 → ZMod 2} {i : ZMod 2} {x : Fin 4 → ℝ}
    (hx : x ∈ coordGrading (directSumPar pL pM) i) : projR4 x ∈ coordGrading2 pM i :=
  mem_coordGrading2_iff.mpr fun k hk ↦ by
    rcases fin2_cases k with rfl | rfl; exacts [cg0 hx 2 hk, cg0 hx 3 hk]

/-- Direct sum `L ⊕ M` of two 2D Lie superalgebras on `Fin 4 → ℝ`. -/
@[instance_reducible]
def directSumLSA22 {pL pM : Fin 2 → ZMod 2}
    (L : LieSuperalgebra ℝ (coordGrading2 pL)) (M : LieSuperalgebra ℝ (coordGrading2 pM)) :
    LieSuperalgebra ℝ (coordGrading (directSumPar pL pM)) :=
  mkLieSuper4Direct (directSumPar pL pM)
    (fun x y ↦ vec4 (L.bracket (projL4 x) (projL4 y) 0) (L.bracket (projL4 x) (projL4 y) 1)
      (M.bracket (projR4 x) (projR4 y) 0) (M.bracket (projR4 x) (projR4 y) 1))
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [projL4_add, projR4_add, map_add])
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [projL4_smul, projR4_smul, map_smul])
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [projL4_add, projR4_add, map_add])
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [projL4_smul, projR4_smul, map_smul])
    (fun _ _ _ _ hx hy ↦ mem_coordGrading_iff.mpr fun k hk ↦ by
      have hL := L.bracket_mem_grading (projL4_mem hx) (projL4_mem hy)
      have hM := M.bracket_mem_grading (projR4_mem hx) (projR4_mem hy)
      rcases fin4_cases k with rfl | rfl | rfl | rfl
      exacts [cg20 hL 0 hk, cg20 hL 1 hk, cg20 hM 0 hk, cg20 hM 1 hk])
    (fun _ _ _ _ hx hy k ↦ by
      have hL := L.bracket_skew (projL4_mem hx) (projL4_mem hy)
      have hM := M.bracket_skew (projR4_mem hx) (projR4_mem hy)
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three, ← koszulSign_smul_real]
      exacts [congrFun hL 0, congrFun hL 1, congrFun hM 0, congrFun hM 1])
    (fun _ _ _ _ z hx hy k ↦ by
      have hL := L.bracket_jacobi (projL4 z) (projL4_mem hx) (projL4_mem hy)
      have hM := M.bracket_jacobi (projR4 z) (projR4_mem hx) (projR4_mem hy)
      have hpL (u w : Fin 2 → ℝ) : projL4 (vec4 (u 0) (u 1) (w 0) (w 1)) = u := by
        funext m; rcases fin2_cases m with rfl | rfl <;> rfl
      have hpR (u w : Fin 2 → ℝ) : projR4 (vec4 (u 0) (u 1) (w 0) (w 1)) = w := by
        funext m; rcases fin2_cases m with rfl | rfl <;> rfl
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three, hpL, hpR, ← koszulSign_smul_real]
      exacts [congrFun hL 0, congrFun hL 1, congrFun hM 0, congrFun hM 1])

/-- Direct sum bilinear form `ω_L ⊕ ω_M` on `Fin 4 → ℝ`. -/
def directSumForm22 (ωL ωM : LinearMap.BilinForm ℝ (Fin 2 → ℝ)) :
    LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ ωL (projL4 x) (projL4 y) + ωM (projR4 x) (projR4 y))
    (fun _ _ _ ↦ by simp only [projL4_add, projR4_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by
      simp only [projL4_smul, projR4_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [projL4_add, projR4_add, map_add]; ring)
    (fun _ _ _ ↦ by simp only [projL4_smul, projR4_smul, map_smul, smul_eq_mul]; ring)
@[simp] theorem directSumForm22_apply (ωL ωM : LinearMap.BilinForm ℝ (Fin 2 → ℝ))
    (x y : Fin 4 → ℝ) :
    directSumForm22 ωL ωM x y = ωL (projL4 x) (projL4 y) + ωM (projR4 x) (projR4 y) := by rfl
/-- Direct sum of two quasi-Frobenius forms is quasi-Frobenius on `L ⊕ M`. -/
theorem isQuasiFrobenius_directSumForm22 {pL pM : Fin 2 → ZMod 2}
    {L : LieSuperalgebra ℝ (coordGrading2 pL)} {M : LieSuperalgebra ℝ (coordGrading2 pM)}
    {ωL ωM : LinearMap.BilinForm ℝ (Fin 2 → ℝ)}
    (hL : let _ := L; IsQuasiFrobenius (coordGrading2 pL) ωL)
    (hM : let _ := M; IsQuasiFrobenius (coordGrading2 pM) ωM) :
    let _ := directSumLSA22 L M
    IsQuasiFrobenius (coordGrading (directSumPar pL pM)) (directSumForm22 ωL ωM) := by
  let _ := directSumLSA22 L M
  have hL4 (u v : Fin 2 → ℝ) : projL4 (vec4 (u 0) (u 1) (v 0) (v 1)) = u := by
    funext k; rcases fin2_cases k with rfl | rfl <;> rfl
  have hR4 (u v : Fin 2 → ℝ) : projR4 (vec4 (u 0) (u 1) (v 0) (v 1)) = v := by
    funext k; rcases fin2_cases k with rfl | rfl <;> rfl
  have hLL (u : Fin 2 → ℝ) : projL4 (vec4 (u 0) (u 1) 0 0) = u := hL4 u 0
  have hLR (u : Fin 2 → ℝ) : projR4 (vec4 (u 0) (u 1) 0 0) = 0 := hR4 u 0
  have hRL (v : Fin 2 → ℝ) : projL4 (vec4 0 0 (v 0) (v 1)) = 0 := hL4 0 v
  have hRR (v : Fin 2 → ℝ) : projR4 (vec4 0 0 (v 0) (v 1)) = v := hR4 0 v
  have hzero4 (x : Fin 4 → ℝ) (h1 : projL4 x = 0) (h2 : projR4 x = 0) : x = 0 := by
    funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl
    exacts [congrFun h1 0, congrFun h1 1, congrFun h2 0, congrFun h2 1]
  refine (isQuasiFrobenius_iff (coordGrading (directSumPar pL pM))).mpr ⟨?_, ?_, ?_⟩
  · exact isSuperSkewBilinForm_iff.mpr fun _ _ _ _ hx hy ↦ by
      rw [directSumForm22_apply, directSumForm22_apply,
        hL.isSuperSkew.swap (projL4_mem hx) (projL4_mem hy),
        hM.isSuperSkew.swap (projR4_mem hx) (projR4_mem hy), smul_add, neg_add]
  · refine ⟨fun x hx ↦ hzero4 x (hL.nondegenerate.1 _ fun u ↦ ?_) (hM.nondegenerate.1 _ fun v ↦ ?_),
      fun y hy ↦ hzero4 y (hL.nondegenerate.2 _ fun u ↦ ?_) (hM.nondegenerate.2 _ fun v ↦ ?_)⟩
    · simpa [hLL, hLR] using hx (vec4 (u 0) (u 1) 0 0)
    · simpa [hRL, hRR] using hx (vec4 0 0 (v 0) (v 1))
    · simpa [hLL, hLR] using hy (vec4 (u 0) (u 1) 0 0)
    · simpa [hRL, hRR] using hy (vec4 0 0 (v 0) (v 1))
  · refine (isClosedSuperForm_iff (coordGrading (directSumPar pL pM))).mpr
      fun i j k x y z hx hy hz ↦ ?_
    change koszulSign i k • directSumForm22 ωL ωM x ((directSumLSA22 L M).bracket y z) +
      koszulSign k j • directSumForm22 ωL ωM z ((directSumLSA22 L M).bracket x y) +
      koszulSign j i • directSumForm22 ωL ωM y ((directSumLSA22 L M).bracket z x) = 0
    have hpL (u v : Fin 4 → ℝ) :
        projL4 ((directSumLSA22 L M).bracket u v) = L.bracket (projL4 u) (projL4 v) := hL4 _ _
    have hpR (u v : Fin 4 → ℝ) :
        projR4 ((directSumLSA22 L M).bracket u v) = M.bracket (projR4 u) (projR4 v) := hR4 _ _
    simp only [directSumForm22_apply, hpL, hpR, smul_add]
    linear_combination
      ((isClosedSuperForm_iff (coordGrading2 pL)).mp hL.isClosed) i j k _ _ _
        (projL4_mem hx) (projL4_mem hy) (projL4_mem hz) +
      ((isClosedSuperForm_iff (coordGrading2 pM)).mp hM.isClosed) i j k _ _ _
        (projR4_mem hx) (projR4_mem hy) (projR4_mem hz)
/-- Direct sum of two homogeneous forms of parity `γ` has parity `γ`. -/
theorem isHomogeneousBilinForm_directSumForm22 {pL pM : Fin 2 → ZMod 2} {γ : ZMod 2}
    {ωL ωM : LinearMap.BilinForm ℝ (Fin 2 → ℝ)}
    (hL : IsHomogeneousBilinForm (coordGrading2 pL) γ ωL)
    (hM : IsHomogeneousBilinForm (coordGrading2 pM) γ ωM) :
    IsHomogeneousBilinForm (coordGrading (directSumPar pL pM)) γ (directSumForm22 ωL ωM) :=
  isHomogeneousBilinForm_iff.mpr fun _ _ _ _ hx hy hne ↦ by
    rw [directSumForm22_apply, hL.apply_eq_zero (projL4_mem hx) (projL4_mem hy) hne,
      hM.apply_eq_zero (projR4_mem hx) (projR4_mem hy) hne, add_zero]
/-- Direct sum of two orthosymplectic (or periplectic) QF forms preserves parity and QF. -/
theorem isOrthosymplecticQF_directSumForm22 {pL pM : Fin 2 → ZMod 2}
    {L : LieSuperalgebra ℝ (coordGrading2 pL)} {M : LieSuperalgebra ℝ (coordGrading2 pM)}
    {ωL ωM : LinearMap.BilinForm ℝ (Fin 2 → ℝ)}
    (hL : let _ := L; IsOrthosymplecticQuasiFrobenius (coordGrading2 pL) ωL)
    (hM : let _ := M; IsOrthosymplecticQuasiFrobenius (coordGrading2 pM) ωM) :
    let _ := directSumLSA22 L M
    IsOrthosymplecticQuasiFrobenius (coordGrading (directSumPar pL pM)) (directSumForm22 ωL ωM) :=
  isOSQF_of_isQF (isQuasiFrobenius_directSumForm22 hL.isQuasiFrobenius hM.isQuasiFrobenius)
    (isHomogeneousBilinForm_directSumForm22 hL.isOrthosymplectic.isHomogeneous
      hM.isOrthosymplectic.isHomogeneous)
theorem isPeriplecticQF_directSumForm22 {pL pM : Fin 2 → ZMod 2}
    {L : LieSuperalgebra ℝ (coordGrading2 pL)} {M : LieSuperalgebra ℝ (coordGrading2 pM)}
    {ωL ωM : LinearMap.BilinForm ℝ (Fin 2 → ℝ)}
    (hL : let _ := L; IsPeriplecticQuasiFrobenius (coordGrading2 pL) ωL)
    (hM : let _ := M; IsPeriplecticQuasiFrobenius (coordGrading2 pM) ωM) :
    let _ := directSumLSA22 L M
    IsPeriplecticQuasiFrobenius (coordGrading (directSumPar pL pM)) (directSumForm22 ωL ωM) :=
  isPeripQF_of_isQF (isQuasiFrobenius_directSumForm22 hL.isQuasiFrobenius hM.isQuasiFrobenius)
    (isHomogeneousBilinForm_directSumForm22 hL.isPeriplectic.isHomogeneous
      hM.isPeriplectic.isHomogeneous)
private lemma not_isQF_of_odd_square_central {p : Fin 4 → ZMod 2}
    [L : LieSuperalgebra ℝ (coordGrading p)] (hp0 : p 0 = 0) (hp1 : p 1 = 1)
    (h22 : L.bracket e2 e2 = e1) (h23 : L.bracket e2 e3 = 0) (h24 : L.bracket e2 e4 = 0)
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) : ¬ IsQuasiFrobenius (coordGrading p) ω := by
  intro hQF
  have hsk := hQF.isSuperSkew
  have hcl := (isClosedSuperForm_iff_bracket_left hsk).mp hQF.isClosed
  have he1 : e1 ∈ coordGrading p 0 := hp0 ▸ e1_mem_cg
  have he2 : e2 ∈ coordGrading p 1 := hp1 ▸ e2_mem_cg
  have hw11 : ω e1 e1 = 0 := by
    have h := hsk.swap he1 he1; rw [koszulSign_zero_left, one_smul] at h; linarith
  have hw12 : ω e1 e2 = 0 := by
    have h := ((isClosedSuperForm_iff (coordGrading p)).mp hQF.isClosed) 1 1 1 _ _ _ he2 he2 he2
    change koszulSign 1 1 • ω e2 (L.bracket e2 e2) + koszulSign 1 1 • ω e2 (L.bracket e2 e2) +
      koszulSign 1 1 • ω e2 (L.bracket e2 e2) = 0 at h
    rw [h22, koszulSign_one_one, Units.neg_smul, one_smul] at h
    have hs := hsk.swap he1 he2
    rwa [koszulSign_zero_left, one_smul, show ω e2 e1 = 0 by linarith, neg_zero] at hs
  have hzero {j : ZMod 2} {v : Fin 4 → ℝ} (hv : v ∈ coordGrading p j) (h2v : L.bracket e2 v = 0) :
      ω e1 v = 0 := by
    have h := hcl he2 he2 hv
    change ω (L.bracket e2 e2) v =
      ω e2 (L.bracket e2 v) - koszulSign 1 1 • ω e2 (L.bracket e2 v) at h
    rwa [h22, h2v, map_zero, smul_zero, sub_zero] at h
  have he10 : e1 = 0 := hQF.nondegenerate.1 e1
    (bilin4_eq_zero_of_basis hw11 hw12 (hzero e3_mem_cg h23) (hzero e4_mem_cg h24))
  have hc := congrFun he10 0; rw [e1_apply, zero4_apply] at hc; norm_num at hc
/-- General obstruction (Section 7.2, item 2): for ANY 2D Lie superalgebra `M`, the direct sum
`(A_{1,2}+A) ⊕ M` admits no quasi-Frobenius bilinear form. -/
theorem not_isQuasiFrobenius_A12PlusA_directSum {pM : Fin 2 → ZMod 2}
    (M : LieSuperalgebra ℝ (coordGrading2 pM)) (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := directSumLSA22 lsa2A12PlusA M
    ¬ IsQuasiFrobenius (coordGrading (directSumPar par11_2 pM)) ω := by
  let _ := directSumLSA22 lsa2A12PlusA M
  have hpR2 : projR4 e2 = 0 := by funext k; rcases fin2_cases k with rfl | rfl <;> simp [projR4]
  have hbr0 (v : Fin 4 → ℝ) (hv : projL4 v = 0) :
      (directSumLSA22 lsa2A12PlusA M).bracket e2 v = 0 := by
    funext k; change vec4 (lsa2A12PlusA.bracket (projL4 e2) (projL4 v) 0)
      (lsa2A12PlusA.bracket (projL4 e2) (projL4 v) 1) (M.bracket (projR4 e2) (projR4 v) 0)
      (M.bracket (projR4 e2) (projR4 v) 1) k = 0
    rw [hv, hpR2, map_zero, map_zero, LinearMap.zero_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;> rfl
  refine not_isQF_of_odd_square_central rfl rfl ?_
    (hbr0 e3 (by funext k; rcases fin2_cases k with rfl | rfl <;> simp [projL4]))
    (hbr0 e4 (by funext k; rcases fin2_cases k with rfl | rfl <;> simp [projL4])) ω
  funext k; change vec4 _ _ (M.bracket (projR4 e2) (projR4 e2) 0)
    (M.bracket (projR4 e2) (projR4 e2) 1) k = e1 k
  rw [hpR2, map_zero]; rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [projL4]

/-! #### All 13 direct-sum classifications of Section 7.2 -/
/-- `B ⊕ ℝ^{2|0}`, `B ⊕ ℝ^{0|2}`, `B ⊕ Al`, and `Al ⊕ ℝ^{1|1}` are NH-QF (Table 7). -/
theorem classification_B_oplus_R20 :
    let _ := directSumLSA22 lsa2B lsa2R20
    IsQuasiFrobenius (coordGrading (directSumPar par11_2 par20_2))
      (directSumForm22 (stdForm2 par11_2) (stdForm2 par20_2)) ∧
    (∀ ω, ¬ IsOrthosymplecticQuasiFrobenius (coordGrading (directSumPar par11_2 par20_2)) ω) ∧
    (∀ ω, ¬ IsPeriplecticQuasiFrobenius (coordGrading (directSumPar par11_2 par20_2)) ω) :=
  nhQF_of_sdim (isQuasiFrobenius_directSumForm22
    (let _ := lsa2B; isPeriplecticQF_lsa2B.isQuasiFrobenius)
    (let _ := lsa2R20; isOrthosymplecticQF_lsa2R20.isQuasiFrobenius)) (by decide) (by decide)
theorem classification_B_oplus_R02 :
    let _ := directSumLSA22 lsa2B lsa2R02
    IsQuasiFrobenius (coordGrading (directSumPar par11_2 par02_2))
      (directSumForm22 (stdForm2 par11_2) (stdForm2 par02_2)) ∧
    (∀ ω, ¬ IsOrthosymplecticQuasiFrobenius (coordGrading (directSumPar par11_2 par02_2)) ω) ∧
    (∀ ω, ¬ IsPeriplecticQuasiFrobenius (coordGrading (directSumPar par11_2 par02_2)) ω) :=
  nhQF_of_sdim (isQuasiFrobenius_directSumForm22
    (let _ := lsa2B; isPeriplecticQF_lsa2B.isQuasiFrobenius)
    (let _ := lsa2R02; isOrthosymplecticQF_lsa2R02.isQuasiFrobenius)) (by decide) (by decide)
theorem classification_B_oplus_Al :
    let _ := directSumLSA22 lsa2B lsa2Al
    IsQuasiFrobenius (coordGrading (directSumPar par11_2 par20_2))
      (directSumForm22 (stdForm2 par11_2) (stdForm2 par20_2)) ∧
    (∀ ω, ¬ IsOrthosymplecticQuasiFrobenius (coordGrading (directSumPar par11_2 par20_2)) ω) ∧
    (∀ ω, ¬ IsPeriplecticQuasiFrobenius (coordGrading (directSumPar par11_2 par20_2)) ω) :=
  nhQF_of_sdim (isQuasiFrobenius_directSumForm22
    (let _ := lsa2B; isPeriplecticQF_lsa2B.isQuasiFrobenius)
    (let _ := lsa2Al; isOrthosymplecticQF_lsa2Al.isQuasiFrobenius)) (by decide) (by decide)
theorem classification_Al_oplus_R11 :
    let _ := directSumLSA22 lsa2Al lsa2R11
    IsQuasiFrobenius (coordGrading (directSumPar par20_2 par11_2))
      (directSumForm22 (stdForm2 par20_2) (stdForm2 par11_2)) ∧
    (∀ ω, ¬ IsOrthosymplecticQuasiFrobenius (coordGrading (directSumPar par20_2 par11_2)) ω) ∧
    (∀ ω, ¬ IsPeriplecticQuasiFrobenius (coordGrading (directSumPar par20_2 par11_2)) ω) :=
  nhQF_of_sdim (isQuasiFrobenius_directSumForm22
    (let _ := lsa2Al; isOrthosymplecticQF_lsa2Al.isQuasiFrobenius)
    (let _ := lsa2R11; isPeriplecticQF_lsa2R11.isQuasiFrobenius)) (by decide) (by decide)
theorem not_isQF_A12PlusA_oplus_R20 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := directSumLSA22 lsa2A12PlusA lsa2R20
    ¬ IsQuasiFrobenius (coordGrading (directSumPar par11_2 par20_2)) ω :=
  not_isQuasiFrobenius_A12PlusA_directSum lsa2R20 ω
theorem not_isQF_A12PlusA_oplus_R02 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := directSumLSA22 lsa2A12PlusA lsa2R02
    ¬ IsQuasiFrobenius (coordGrading (directSumPar par11_2 par02_2)) ω :=
  not_isQuasiFrobenius_A12PlusA_directSum lsa2R02 ω
theorem not_isQF_A12PlusA_oplus_R11 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := directSumLSA22 lsa2A12PlusA lsa2R11
    ¬ IsQuasiFrobenius (coordGrading (directSumPar par11_2 par11_2)) ω :=
  not_isQuasiFrobenius_A12PlusA_directSum lsa2R11 ω
theorem not_isQF_A12PlusA_oplus_Al (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := directSumLSA22 lsa2A12PlusA lsa2Al
    ¬ IsQuasiFrobenius (coordGrading (directSumPar par11_2 par20_2)) ω :=
  not_isQuasiFrobenius_A12PlusA_directSum lsa2Al ω
theorem not_isQF_A12PlusA_oplus_B (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := directSumLSA22 lsa2A12PlusA lsa2B
    ¬ IsQuasiFrobenius (coordGrading (directSumPar par11_2 par11_2)) ω :=
  not_isQuasiFrobenius_A12PlusA_directSum lsa2B ω
theorem not_isQF_A12PlusA_oplus_A12PlusA (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := directSumLSA22 lsa2A12PlusA lsa2A12PlusA
    ¬ IsQuasiFrobenius (coordGrading (directSumPar par11_2 par11_2)) ω :=
  not_isQuasiFrobenius_A12PlusA_directSum lsa2A12PlusA ω
/-- `B ⊕ B`, `B ⊕ ℝ^{1|1}` (odd QF), and `Al ⊕ ℝ^{0|2}` (even QF). -/
theorem isPeriplecticQF_B_oplus_B :
    let _ := directSumLSA22 lsa2B lsa2B
    IsPeriplecticQuasiFrobenius (coordGrading (directSumPar par11_2 par11_2))
      (directSumForm22 (stdForm2 par11_2) (stdForm2 par11_2)) :=
  isPeriplecticQF_directSumForm22 isPeriplecticQF_lsa2B isPeriplecticQF_lsa2B
theorem isPeriplecticQF_B_oplus_R11 :
    let _ := directSumLSA22 lsa2B lsa2R11
    IsPeriplecticQuasiFrobenius (coordGrading (directSumPar par11_2 par11_2))
      (directSumForm22 (stdForm2 par11_2) (stdForm2 par11_2)) :=
  isPeriplecticQF_directSumForm22 isPeriplecticQF_lsa2B isPeriplecticQF_lsa2R11
theorem isOrthosymplecticQF_Al_oplus_R02 :
    let _ := directSumLSA22 lsa2Al lsa2R02
    IsOrthosymplecticQuasiFrobenius (coordGrading (directSumPar par20_2 par02_2))
      (directSumForm22 (stdForm2 par20_2) (stdForm2 par02_2)) :=
  isOrthosymplecticQF_directSumForm22 isOrthosymplecticQF_lsa2Al isOrthosymplecticQF_lsa2R02

/-! ### Section 7.3: Direct sums `L ⊕ ℝ^{1|0}` and `L ⊕ ℝ^{0|1}` (Table 8, all 22 rows) -/

/-- Parity profile for Group A (`e₁, e₂ | e₃` + `X`). -/
def parA (px : ZMod 2) : Fin 4 → ZMod 2 := ![0, 0, 1, px]
/-- Parity profile for Group B (`e₁ | e₃, e₄` + `X`). -/
def parB (px : ZMod 2) : Fin 4 → ZMod 2 := ![0, 1, 1, px]
private lemma parA_elim {px i : ZMod 2} {x : Fin 4 → ℝ} (hx : x ∈ coordGrading (parA px) i) :
    (i = 0 ∧ x 2 = 0) ∨ (i = 1 ∧ x 0 = 0 ∧ x 1 = 0) := by
  have hp0 : parA px 0 = 0 := rfl; have hp1 : parA px 1 = 0 := rfl
  have hp2 : parA px 2 = 1 := rfl
  rcases eq_zero_or_eq_one i with rfl | rfl
  · exact Or.inl ⟨rfl, cg0 hx 2 (by rw [hp2]; decide)⟩
  · exact Or.inr ⟨rfl, cg0 hx 0 (by rw [hp0]; decide), cg0 hx 1 (by rw [hp1]; decide)⟩
private lemma parB_elim {px i : ZMod 2} {x : Fin 4 → ℝ} (hx : x ∈ coordGrading (parB px) i) :
    (i = 0 ∧ x 1 = 0 ∧ x 2 = 0) ∨ (i = 1 ∧ x 0 = 0) := by
  have hp0 : parB px 0 = 0 := rfl; have hp1 : parB px 1 = 1 := rfl
  have hp2 : parB px 2 = 1 := rfl
  rcases eq_zero_or_eq_one i with rfl | rfl
  · exact Or.inl ⟨rfl, cg0 hx 1 (by rw [hp1]; decide), cg0 hx 2 (by rw [hp2]; decide)⟩
  · exact Or.inr ⟨rfl, cg0 hx 0 (by rw [hp0]; decide)⟩
private lemma radical_pair_contradiction {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hnd : ω.Nondegenerate) {u v : Fin 4 → ℝ} (hu2 : u 1 ≠ 0 ∨ u 2 ≠ 0)
    (huu : ω u u = 0) (huv : ω u v = 0) (hvu : ω v u = 0) (hvv : ω v v = 0)
    {w : Fin 4 → ℝ} (huw : ω u w = 0) (hvw : ω v w = 0)
    (hbasis : ∀ z : Fin 4 → ℝ, ω z e1 = 0 → ω z u = 0 → ω z v = 0 → ω z w = 0 →
      ∀ y, ω z y = 0)
    (hlinind : ∀ a b : ℝ, a • u - b • v = 0 → a = 0 ∧ b = 0) : False := by
  let z : Fin 4 → ℝ := ω v e1 • u - ω u e1 • v
  have hc (y : Fin 4 → ℝ) : ω z y = ω v e1 * ω u y - ω u e1 * ω v y := by
    simp only [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have hz0 : z = 0 := hnd.1 z (hbasis z (by rw [hc]; ring) (by rw [hc, huu, hvu]; ring)
    (by rw [hc, huv, hvv]; ring) (by rw [hc, huw, hvw]; ring))
  obtain ⟨_, hu1⟩ := hlinind (ω v e1) (ω u e1) hz0
  have hu0 : u = 0 := hnd.1 u (hbasis u hu1 huu huv huw)
  rcases hu2 with h | h <;> exact h (by rw [hu0, zero4_apply])
/-- Unified constructor for `ad(e₁)`-type 3D + 1D Lie superalgebras on `coordGrading p`
(`p 0 = 0`, `[e₁, e₂] = a e₂ + b e₃`, `[e₁, e₃] = c e₂ + d e₃`, all other brackets zero). -/
@[instance_reducible]
def mkAd1LSA (p : Fin 4 → ZMod 2) (hp0 : p 0 = 0) (a b c d : ℝ)
    (hb : b ≠ 0 → p 1 = p 2) (hc : c ≠ 0 → p 1 = p 2) :
    LieSuperalgebra ℝ (coordGrading p) :=
  mkLieSuper4Direct p
    (fun x y ↦ vec4 0 (a * (x 0 * y 1 - x 1 * y 0) + c * (x 0 * y 2 - x 2 * y 0))
      (b * (x 0 * y 1 - x 1 * y 0) + d * (x 0 * y 2 - x 2 * y 0)) 0)
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, add4_apply] <;> ring)
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, smul4_apply] <;> ring)
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, add4_apply] <;> ring)
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, smul4_apply] <;> ring)
    (fun i j x y hx hy ↦ mem_coordGrading_iff.mpr fun k hk ↦ by
      have hterm (m : Fin 4) (hm : p m ≠ i + j) : x 0 * y m - x m * y 0 = 0 := by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · simp [cg0 hx m (by simpa using hm), cg0 hy m (by simpa using hm)]
        · simp [cg0 hy m (by simpa using hm), cg0 hy 0 (by rw [hp0]; decide)]
        · simp [cg0 hx 0 (by rw [hp0]; decide), cg0 hx m (by simpa using hm)]
        · simp [cg0 hx 0 (by rw [hp0]; decide), cg0 hy 0 (by rw [hp0]; decide)]
      rcases fin4_cases k with rfl | rfl | rfl | rfl
      · rfl
      · simp only [vec4_one, hterm 1 hk, mul_zero, zero_add]
        by_cases hc0 : c = 0; · simp [hc0]
        · rw [hterm 2 (by rw [← hc hc0]; exact hk), mul_zero]
      · simp only [vec4_two, hterm 2 hk, mul_zero, add_zero]
        by_cases hb0 : b = 0; · simp [hb0]
        · rw [hterm 1 (by rw [hb hb0]; exact hk), mul_zero]
      · rfl)
    (fun i j x y hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign, zero_ne_one,
          and_self, and_false, false_and, ↓reduceIte] <;>
        first | ring1 | simp [cg0 hx 0 (by rw [hp0]; decide), cg0 hy 0 (by rw [hp0]; decide)])
    (fun i j x y _ hx hy k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign, zero_ne_one,
          and_self, and_false, false_and, ↓reduceIte] <;>
        first | ring1 | simp [cg0 hx 0 (by rw [hp0]; decide), cg0 hy 0 (by rw [hp0]; decide)])
@[simp] theorem mkAd1LSA_bracket_apply (p : Fin 4 → ZMod 2) (hp0 : p 0 = 0) (a b c d : ℝ)
    (hb : b ≠ 0 → p 1 = p 2) (hc : c ≠ 0 → p 1 = p 2) (x y : Fin 4 → ℝ) :
    (mkAd1LSA p hp0 a b c d hb hc).bracket x y =
      vec4 0 (a * (x 0 * y 1 - x 1 * y 0) + c * (x 0 * y 2 - x 2 * y 0))
        (b * (x 0 * y 1 - x 1 * y 0) + d * (x 0 * y 2 - x 2 * y 0)) 0 := by rfl
private lemma closed_mkAd1LSA_eqs {p : Fin 4 → ZMod 2} {hp0 : p 0 = 0} {a b c d : ℝ}
    {hb : b ≠ 0 → p 1 = p 2} {hc : c ≠ 0 → p 1 = p 2} {ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)}
    (hQF : let _ := mkAd1LSA p hp0 a b c d hb hc; IsQuasiFrobenius (coordGrading p) ω) :
    (a * ω e2 e2 + b * ω e3 e2 = -(a * ω e2 e2 + b * ω e2 e3)) ∧
    (a * ω e2 e3 + b * ω e3 e3 = -(c * ω e2 e2 + d * ω e2 e3)) ∧
    (a * ω e2 e4 + b * ω e3 e4 = 0) ∧
    (c * ω e2 e3 + d * ω e3 e3 = -(c * ω e3 e2 + d * ω e3 e3)) ∧
    (c * ω e2 e4 + d * ω e3 e4 = 0) := by
  let L := mkAd1LSA p hp0 a b c d hb hc
  have hcl := (isClosedSuperForm_iff_bracket_left hQF.isSuperSkew).mp hQF.isClosed
  have hbr (u : Fin 4 → ℝ) (hu0 : u 0 = 0) :
      L.bracket e1 u = (a * u 1 + c * u 2) • e2 + (b * u 1 + d * u 2) • e3 := by
    funext k; rw [mkAd1LSA_bracket_apply]; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [add4_apply, smul4_apply, e1_apply, e2_apply, e3_apply]
  have hzero (u v : Fin 4 → ℝ) (hu : u 0 = 0) (hv : v 0 = 0) : L.bracket u v = 0 := by
    funext k; rw [mkAd1LSA_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [hu, hv]
  have hstep {j k : ZMod 2} {u v : Fin 4 → ℝ} (hu : u ∈ coordGrading p j)
      (hv : v ∈ coordGrading p k) (hu0 : u 0 = 0) (hv0 : v 0 = 0) :
      (a * u 1 + c * u 2) * ω e2 v + (b * u 1 + d * u 2) * ω e3 v =
        -((a * v 1 + c * v 2) * ω u e2 + (b * v 1 + d * v 2) * ω u e3) := by
    have h := hcl (hp0 ▸ (e1_mem_cg (p := p))) hu hv
    change ω (L.bracket e1 u) v = ω e1 (L.bracket u v) - koszulSign 0 j • ω u (L.bracket e1 v) at h
    rw [hzero u v hu0 hv0, hbr u hu0, hbr v hv0, koszulSign_zero_left, one_smul, map_zero,
      zero_sub] at h
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using hstep e2_mem_cg e2_mem_cg (by simp) (by simp)
  · simpa using hstep e2_mem_cg e3_mem_cg (by simp) (by simp)
  · simpa using hstep e2_mem_cg e4_mem_cg (by simp) (by simp)
  · simpa using hstep e3_mem_cg e3_mem_cg (by simp) (by simp)
  · simpa using hstep e3_mem_cg e4_mem_cg (by simp) (by simp)

/-! #### Group A: `C^1_p` and `C^1_{1/2}` `⊕ ℝ^{1|0}` / `ℝ^{0|1}` (Table 8, rows 1–6) -/
/-- `C^1_p ⊕ ℝ^{1|0}` (`px = 0`) and `C^1_p ⊕ ℝ^{0|1}` (`px = 1`) in basis `(e₁, e₂, e₃, X)`:
`[e₁, e₂] = e₂`, `[e₁, e₃] = p e₃`, `X` central. -/
@[instance_reducible]
def lsaC1PlusR (p : ℝ) (px : ZMod 2) : LieSuperalgebra ℝ (coordGrading (parA px)) :=
  mkAd1LSA (parA px) rfl 1 0 0 p (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)
@[simp] theorem lsaC1PlusR_bracket_apply (p : ℝ) (px : ZMod 2) (x y : Fin 4 → ℝ) :
    (lsaC1PlusR p px).bracket x y =
      vec4 0 (x 0 * y 1 - x 1 * y 0) (p * (x 0 * y 2 - x 2 * y 0)) 0 := by
  refine (mkAd1LSA_bracket_apply (parA px) rfl 1 0 0 p _ _ x y).trans ?_
  funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> ring
/-- `C^1_p ⊕ ℝ^{1|0}` and `C^1_p ⊕ ℝ^{0|1}` admit no quasi-Frobenius form for `p ≠ 0, p ≠ -1`
(Table 8, rows 1–2). -/
theorem not_isQuasiFrobenius_C1PlusR {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ -1) (px : ZMod 2)
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := lsaC1PlusR p px
    ¬ IsQuasiFrobenius (coordGrading (parA px)) ω := by
  intro _ hQF
  obtain ⟨_, eq2, eq3, eq4, eq5⟩ := closed_mkAd1LSA_eqs hQF
  have hw22 : ω e2 e2 = 0 := by
    have h := hQF.isSuperSkew.swap (e2_mem_cg (p := parA px)) (e2_mem_cg (p := parA px))
    change ω e2 e2 = -(koszulSign 0 0 • ω e2 e2) at h; rw [koszulSign_zero_left, one_smul] at h
    linarith
  have hw23 : ω e2 e3 = 0 :=
    (mul_eq_zero.mp (by linarith : (1 + p) * ω e2 e3 = 0)).resolve_left (fun h ↦ hp1 (by linarith))
  have hw32 : ω e3 e2 = 0 := by
    have h := hQF.isSuperSkew.swap (e3_mem_cg (p := parA px)) (e2_mem_cg (p := parA px))
    change ω e3 e2 = -(koszulSign 1 0 • ω e2 e3) at h
    rwa [koszulSign_zero_right, one_smul, hw23, neg_zero] at h
  have hw33 : ω e3 e3 = 0 := (mul_eq_zero.mp (by linarith : (2 * p) * ω e3 e3 = 0)).resolve_left
    (mul_ne_zero two_ne_zero hp0)
  have hw34 : ω e3 e4 = 0 := (mul_eq_zero.mp (by linarith : p * ω e3 e4 = 0)).resolve_left hp0
  exact radical_pair_contradiction hQF.nondegenerate (Or.inl (by simp)) hw22 hw23 hw32 hw33
    (by linarith) hw34 (fun _ h1 h2 h3 h4 ↦ bilin4_eq_zero_of_basis h1 h2 h3 h4) linind_e2_e3
private lemma isQF_C1Neg1PlusR_common (px : ZMod 2) :
    let _ := lsaC1PlusR (-1) px
    IsQuasiFrobenius (coordGrading (parA px)) (wedge4 (parA px) 0 3 + wedge4 (parA px) 1 2) := by
  let _ := lsaC1PlusR (-1) px
  refine (isQuasiFrobenius_iff (coordGrading (parA px))).mpr
    ⟨(isSuperSkew_wedge4 (parA px) 0 3).add (isSuperSkew_wedge4 (parA px) 1 2),
     nondeg_wedge4_pair (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     (isClosedSuperForm_iff (coordGrading (parA px))).mpr fun i j k x y z hx hy hz ↦ ?_⟩
  let ω := wedge4 (parA px) 0 3 + wedge4 (parA px) 1 2
  change koszulSign i k • ω x ((lsaC1PlusR (-1) px).bracket y z) +
    koszulSign k j • ω z ((lsaC1PlusR (-1) px).bracket x y) +
    koszulSign j i • ω y ((lsaC1PlusR (-1) px).bracket z x) = 0
  simp only [ω, LinearMap.add_apply, wedge4_apply, lsaC1PlusR_bracket_apply, vec4_zero, vec4_one,
    vec4_two, vec4_three, show parA px 0 = 0 by rfl, show parA px 1 = 0 by rfl,
    show parA px 2 = 1 by rfl, koszulSign_zero_left, one_smul, koszulSign_smul_real]
  rcases parA_elim hx with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;>
    rcases parA_elim hy with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;>
    rcases parA_elim hz with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;>
    (simp only [coe_koszulSign, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]; grind)
/-- `C^1_{-1} ⊕ ℝ^{1|0}` (Table 8, row 3): NH-QF (`e₁* ∧ X* + e₂* ∧ e₃*`, sdim `3|1`). -/
theorem classification_C1Neg1_oplus_R10 :
    let _ := lsaC1PlusR (-1) 0
    IsQuasiFrobenius (coordGrading (parA 0)) (wedge4 (parA 0) 0 3 + wedge4 (parA 0) 1 2) ∧
    (∀ ω, ¬ IsOrthosymplecticQuasiFrobenius (coordGrading (parA 0)) ω) ∧
    (∀ ω, ¬ IsPeriplecticQuasiFrobenius (coordGrading (parA 0)) ω) :=
  nhQF_of_sdim (isQF_C1Neg1PlusR_common 0) (by decide) (by decide)
/-- `C^1_{-1} ⊕ ℝ^{0|1}` (Table 8, row 4): periplectic (odd) QF via `e₁* ∧ X* + e₂* ∧ e₃*`. -/
theorem isPeriplecticQF_C1Neg1_oplus_R01 :
    let _ := lsaC1PlusR (-1) 1
    IsPeriplecticQuasiFrobenius (coordGrading (parA 1))
      (wedge4 (parA 1) 0 3 + wedge4 (parA 1) 1 2) :=
  isPeripQF_of_isQF (isQF_C1Neg1PlusR_common 1)
    ((isHomogeneous_wedge4_eq (by decide)).add (isHomogeneous_wedge4_eq (by decide)))
/-- `C^1_{1/2} ⊕ ℝ^{1|0}` (`px = 0`) / `ℝ^{0|1}` (`px = 1`): `[e₁, e₂] = e₂`,
`[e₁, e₃] = (1/2) e₃`, `[e₃, e₃] = e₂`, `X` central. -/
@[instance_reducible]
def lsaC1HalfPlusR (px : ZMod 2) : LieSuperalgebra ℝ (coordGrading (parA px)) :=
  mkLieSuper4Direct (parA px)
    (fun x y ↦ vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 2 * y 2)
      ((1 / 2 : ℝ) * (x 0 * y 2 - x 2 * y 0)) 0)
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, add4_apply] <;> ring)
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, smul4_apply] <;> ring)
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, add4_apply] <;> ring)
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, smul4_apply] <;> ring)
    (fun _ _ _ _ hx hy ↦ mem_coordGrading_iff.mpr fun k hk ↦ by
      have hp1 : parA px 1 = 0 := rfl; have hp2 : parA px 2 = 1 := rfl
      rcases parA_elim hx with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;>
        rcases parA_elim hy with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        first
        | rfl
        | (exact absurd (by rw [hp1]; decide) hk)
        | (exact absurd (by rw [hp2]; decide) hk)
        | (simp only [vec4_one, vec4_two]; grind))
    (fun _ _ _ _ hx hy k ↦ by
      rcases parA_elim hx with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;>
        rcases parA_elim hy with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        (simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign, zero_ne_one,
          and_self, and_false, false_and, ↓reduceIte]; grind))
    (fun _ _ _ _ _ hx hy k ↦ by
      rcases parA_elim hx with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;>
        rcases parA_elim hy with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        (simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign, zero_ne_one,
          and_self, and_false, false_and, ↓reduceIte]; grind))
@[simp] theorem lsaC1HalfPlusR_bracket_apply (px : ZMod 2) (x y : Fin 4 → ℝ) :
    (lsaC1HalfPlusR px).bracket x y =
      vec4 0 ((x 0 * y 1 - x 1 * y 0) + x 2 * y 2)
        ((1 / 2 : ℝ) * (x 0 * y 2 - x 2 * y 0)) 0 := by rfl
/-- `C^1_{1/2} ⊕ ℝ^{1|0}` admits no quasi-Frobenius form (Table 8, row 5). -/
theorem not_isQuasiFrobenius_C1Half_oplus_R10 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := lsaC1HalfPlusR 0; ¬ IsQuasiFrobenius (coordGrading (parA 0)) ω := by
  intro _ hQF
  have hsk := hQF.isSuperSkew
  have hcl := (isClosedSuperForm_iff_bracket_left hsk).mp hQF.isClosed
  have h12 : (lsaC1HalfPlusR 0).bracket e1 e2 = e2 := by
    funext k; rw [lsaC1HalfPlusR_bracket_apply]; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> grind [e1_apply, e2_apply]
  have h13 : (lsaC1HalfPlusR 0).bracket e1 e3 = (1 / 2 : ℝ) • e3 := by
    funext k; rw [lsaC1HalfPlusR_bracket_apply]; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;>
      grind [smul4_apply, e1_apply, e3_apply]
  have hzero (u v : Fin 4 → ℝ) (h0 : u 0 * v 1 - u 1 * v 0 + u 2 * v 2 = 0)
      (h1 : u 0 * v 2 - u 2 * v 0 = 0) : (lsaC1HalfPlusR 0).bracket u v = 0 := by
    funext k; rw [lsaC1HalfPlusR_bracket_apply]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [h0, h1]
  have h14 : (lsaC1HalfPlusR 0).bracket e1 e4 = 0 := hzero _ _ (by simp) (by simp)
  have hstep {j k : ZMod 2} {u v : Fin 4 → ℝ} (hu : u ∈ coordGrading (parA 0) j)
      (hv : v ∈ coordGrading (parA 0) k) (huv : (lsaC1HalfPlusR 0).bracket u v = 0) :
      ω ((lsaC1HalfPlusR 0).bracket e1 u) v = -ω u ((lsaC1HalfPlusR 0).bracket e1 v) := by
    have h := hcl (e1_mem_cg (p := parA 0)) hu hv
    change ω ((lsaC1HalfPlusR 0).bracket e1 u) v = ω e1 ((lsaC1HalfPlusR 0).bracket u v) -
      koszulSign 0 j • ω u ((lsaC1HalfPlusR 0).bracket e1 v) at h
    rwa [huv, koszulSign_zero_left, one_smul, map_zero, zero_sub] at h
  have hskew0 {j : ZMod 2} {u v : Fin 4 → ℝ} (hu : u ∈ coordGrading (parA 0) 0)
      (hv : v ∈ coordGrading (parA 0) j) : ω u v = -ω v u := by
    have h := hsk.swap hu hv; rwa [koszulSign_zero_left, one_smul] at h
  have hw22 : ω e2 e2 = 0 := by have := hskew0 e2_mem_cg e2_mem_cg; linarith
  have hw44 : ω e4 e4 = 0 := by have := hskew0 e4_mem_cg e4_mem_cg; linarith
  have hw23 : ω e2 e3 = 0 := by
    have h := hstep e2_mem_cg e3_mem_cg (hzero _ _ (by simp) (by simp))
    simp only [h12, h13, map_smul, smul_eq_mul] at h; linarith
  have hw24 : ω e2 e4 = 0 := by
    simpa only [h12, h14, map_zero, neg_zero] using hstep e2_mem_cg e4_mem_cg
      (hzero _ _ (by simp) (by simp))
  have hw42 : ω e4 e2 = 0 := by rw [hskew0 e4_mem_cg e2_mem_cg, hw24, neg_zero]
  have hw34 : ω e3 e4 = 0 := by
    have h := hstep e3_mem_cg e4_mem_cg (hzero _ _ (by simp) (by simp))
    simp only [h13, h14, map_zero, map_smul, LinearMap.smul_apply, smul_eq_mul, neg_zero] at h
    linarith
  have hw43 : ω e4 e3 = 0 := by rw [hskew0 e4_mem_cg e3_mem_cg, hw34, neg_zero]
  exact radical_pair_contradiction hQF.nondegenerate (Or.inl (by simp)) hw22 hw24 hw42 hw44
    hw23 hw43 (fun _ h1 h2 h4 h3 ↦ bilin4_eq_zero_of_basis h1 h2 h3 h4) linind_e2_e4
/-- `C^1_{1/2} ⊕ ℝ^{0|1}` (Table 8, row 6, repaired): even QF via
`e₁* ∧ e₂* - (1/2) e₃* ∧ e₃* - (1/2) X* ∧ X*`. -/
theorem isOrthosymplecticQF_C1Half_oplus_R01 :
    let _ := lsaC1HalfPlusR 1
    IsOrthosymplecticQuasiFrobenius (coordGrading (parA 1))
      (wedge4 (parA 1) 0 1 - (1 / 2 : ℝ) • wedge4 (parA 1) 2 2 -
        (1 / 2 : ℝ) • wedge4 (parA 1) 3 3) := by
  let _ := lsaC1HalfPlusR 1
  refine (isOrthosymplecticQuasiFrobenius_iff (coordGrading (parA 1))).mpr
    ⟨isOrthosymplecticForm_iff.mpr
      ⟨((isHomogeneous_wedge4_eq (by decide)).sub
          ((isHomogeneous_wedge4_eq (by decide)).smul _)).sub
          ((isHomogeneous_wedge4_eq (by decide)).smul _),
       ((isSuperSkew_wedge4 (parA 1) 0 1).sub ((isSuperSkew_wedge4 (parA 1) 2 2).smul _)).sub
         ((isSuperSkew_wedge4 (parA 1) 3 3).smul _), ?_⟩,
     (isClosedSuperForm_iff (coordGrading (parA 1))).mpr fun i j k x y z hx hy hz ↦ ?_⟩
  · refine nondegenerate_of_pair4 (fun x h1 h2 h3 h4 ↦ ?_) (fun y h1 h2 h3 h4 ↦ ?_) <;>
      (simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, wedge4_apply,
        show parA 1 0 = 0 by rfl, show parA 1 1 = 0 by rfl, show parA 1 2 = 1 by rfl,
        show parA 1 3 = 1 by rfl, koszulSign_zero_left, koszulSign_one_one, one_smul,
        Units.neg_smul, e1_apply, e2_apply, e3_apply, e4_apply, Fin.reduceEq, ↓reduceIte]
        at h1 h2 h3 h4;
       exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  · let ω := wedge4 (parA 1) 0 1 - (1 / 2 : ℝ) • wedge4 (parA 1) 2 2 -
      (1 / 2 : ℝ) • wedge4 (parA 1) 3 3
    change koszulSign i k • ω x ((lsaC1HalfPlusR 1).bracket y z) +
      koszulSign k j • ω z ((lsaC1HalfPlusR 1).bracket x y) +
      koszulSign j i • ω y ((lsaC1HalfPlusR 1).bracket z x) = 0
    simp only [ω, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, wedge4_apply,
      lsaC1HalfPlusR_bracket_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
      show parA 1 0 = 0 by rfl, show parA 1 1 = 0 by rfl, show parA 1 2 = 1 by rfl,
      show parA 1 3 = 1 by rfl, koszulSign_zero_left, koszulSign_one_one, one_smul,
      Units.neg_smul, koszulSign_smul_real]
    rcases parA_elim hx with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;>
      rcases parA_elim hy with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;>
      rcases parA_elim hz with ⟨rfl, _⟩ | ⟨rfl, _, _⟩ <;>
      (simp only [coe_koszulSign, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]; grind)

/-! #### Group B: `C^2_p`, `C^3`, `C^4`, `C^5_p`, `(A_{1,1}+2A)^{1,2}` (Table 8, rows 7–22) -/
/-- `C^2_p ⊕ ℝ^{1|0}` (`px = 0`) and `C^2_p ⊕ ℝ^{0|1}` (`px = 1`) in basis `(e₁, e₃, e₄, X)`:
`[e₁, e₃] = e₃`, `[e₁, e₄] = p e₄`, `X` central. -/
@[instance_reducible]
def lsaC2PlusR (p : ℝ) (px : ZMod 2) : LieSuperalgebra ℝ (coordGrading (parB px)) :=
  mkAd1LSA (parB px) rfl 1 0 0 p (fun _ ↦ rfl) (fun _ ↦ rfl)
@[simp] theorem lsaC2PlusR_bracket_apply (p : ℝ) (px : ZMod 2) (x y : Fin 4 → ℝ) :
    (lsaC2PlusR p px).bracket x y =
      vec4 0 (x 0 * y 1 - x 1 * y 0) (p * (x 0 * y 2 - x 2 * y 0)) 0 := by
  refine (mkAd1LSA_bracket_apply (parB px) rfl 1 0 0 p _ _ x y).trans ?_
  funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> ring
/-- `C^2_p ⊕ ℝ^{1|0}` and `C^2_p ⊕ ℝ^{0|1}` admit no quasi-Frobenius form for `p ≠ 0, p ≠ -1`
(Table 8, rows 7–8). -/
theorem not_isQuasiFrobenius_C2PlusR {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ -1) (px : ZMod 2)
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := lsaC2PlusR p px
    ¬ IsQuasiFrobenius (coordGrading (parB px)) ω := by
  intro _ hQF
  obtain ⟨eq1, eq2, eq3, eq4, eq5⟩ := closed_mkAd1LSA_eqs hQF
  have hw23 : ω e2 e3 = 0 :=
    (mul_eq_zero.mp (by linarith : (1 + p) * ω e2 e3 = 0)).resolve_left (fun h ↦ hp1 (by linarith))
  have hw32 : ω e3 e2 = 0 := by
    have h := hQF.isSuperSkew.swap (e3_mem_cg (p := parB px)) (e2_mem_cg (p := parB px))
    change ω e3 e2 = -(koszulSign 1 1 • ω e2 e3) at h
    rwa [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg, hw23] at h
  have hw33 : ω e3 e3 = 0 := (mul_eq_zero.mp (by linarith : (2 * p) * ω e3 e3 = 0)).resolve_left
    (mul_ne_zero two_ne_zero hp0)
  have hw34 : ω e3 e4 = 0 := (mul_eq_zero.mp (by linarith : p * ω e3 e4 = 0)).resolve_left hp0
  exact radical_pair_contradiction hQF.nondegenerate (Or.inl (by simp)) (by linarith) hw23 hw32
    hw33 (by linarith) hw34 (fun _ h1 h2 h3 h4 ↦ bilin4_eq_zero_of_basis h1 h2 h3 h4) linind_e2_e3
private lemma isQF_C2Neg1PlusR_common (px : ZMod 2) :
    let _ := lsaC2PlusR (-1) px
    IsQuasiFrobenius (coordGrading (parB px)) (wedge4 (parB px) 0 3 + wedge4 (parB px) 1 2) := by
  let _ := lsaC2PlusR (-1) px
  refine (isQuasiFrobenius_iff (coordGrading (parB px))).mpr
    ⟨(isSuperSkew_wedge4 (parB px) 0 3).add (isSuperSkew_wedge4 (parB px) 1 2),
     nondeg_wedge4_pair (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     (isClosedSuperForm_iff (coordGrading (parB px))).mpr fun i j k x y z hx hy hz ↦ ?_⟩
  let ω := wedge4 (parB px) 0 3 + wedge4 (parB px) 1 2
  change koszulSign i k • ω x ((lsaC2PlusR (-1) px).bracket y z) +
    koszulSign k j • ω z ((lsaC2PlusR (-1) px).bracket x y) +
    koszulSign j i • ω y ((lsaC2PlusR (-1) px).bracket z x) = 0
  simp only [ω, LinearMap.add_apply, wedge4_apply, lsaC2PlusR_bracket_apply, vec4_zero, vec4_one,
    vec4_two, vec4_three, show parB px 0 = 0 by rfl, show parB px 1 = 1 by rfl,
    show parB px 2 = 1 by rfl, koszulSign_zero_left, koszulSign_one_one, one_smul,
    Units.neg_smul, koszulSign_smul_real]
  rcases parB_elim hx with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
    rcases parB_elim hy with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
    rcases parB_elim hz with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
    (simp only [coe_koszulSign, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]; grind)
/-- `C^2_{-1} ⊕ ℝ^{1|0}` (Table 8, row 9, repaired): orthosymplectic (even) QF via
`e₁* ∧ X* + e₃* ∧ e₄*`. -/
theorem isOrthosymplecticQF_C2Neg1_oplus_R10 :
    let _ := lsaC2PlusR (-1) 0
    IsOrthosymplecticQuasiFrobenius (coordGrading (parB 0))
      (wedge4 (parB 0) 0 3 + wedge4 (parB 0) 1 2) :=
  isOSQF_of_isQF (isQF_C2Neg1PlusR_common 0)
    ((isHomogeneous_wedge4_eq (by decide)).add (isHomogeneous_wedge4_eq (by decide)))
/-- `C^2_{-1} ⊕ ℝ^{1|0}` admits NO periplectic (odd) quasi-Frobenius form (Table 8, row 9). -/
theorem not_isPeriplecticQF_C2Neg1_R10 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := lsaC2PlusR (-1) 0
    ¬ IsPeriplecticQuasiFrobenius (coordGrading (parB 0)) ω := by
  intro _ hP
  have hQF := hP.isQuasiFrobenius
  obtain ⟨_, _, eq3, _, eq5⟩ := closed_mkAd1LSA_eqs hQF
  have hw41 : ω e4 e1 = 0 := hP.isPeriplectic.isHomogeneous.apply_eq_zero e4_mem_cg e1_mem_cg
    (by decide)
  have hw44 : ω e4 e4 = 0 := hP.isPeriplectic.isHomogeneous.apply_eq_zero e4_mem_cg e4_mem_cg
    (by decide)
  have hw42 : ω e4 e2 = 0 := by
    have h := hQF.isSuperSkew.swap (e4_mem_cg (p := parB 0)) (e2_mem_cg (p := parB 0))
    change ω e4 e2 = -(koszulSign 0 1 • ω e2 e4) at h
    rwa [koszulSign_zero_left, one_smul, show ω e2 e4 = 0 by linarith, neg_zero] at h
  have hw43 : ω e4 e3 = 0 := by
    have h := hQF.isSuperSkew.swap (e4_mem_cg (p := parB 0)) (e3_mem_cg (p := parB 0))
    change ω e4 e3 = -(koszulSign 0 1 • ω e3 e4) at h
    rwa [koszulSign_zero_left, one_smul, show ω e3 e4 = 0 by linarith, neg_zero] at h
  have he40 : e4 = 0 := hQF.nondegenerate.1 e4 (bilin4_eq_zero_of_basis hw41 hw42 hw43 hw44)
  have hc := congrFun he40 3; rw [e4_apply, zero4_apply] at hc; norm_num at hc
/-- `C^2_{-1} ⊕ ℝ^{0|1}` (Table 8, row 10): NH-QF. -/
theorem classification_C2Neg1_oplus_R01 :
    let _ := lsaC2PlusR (-1) 1
    IsQuasiFrobenius (coordGrading (parB 1)) (wedge4 (parB 1) 0 3 + wedge4 (parB 1) 1 2) ∧
    (∀ ω, ¬ IsOrthosymplecticQuasiFrobenius (coordGrading (parB 1)) ω) ∧
    (∀ ω, ¬ IsPeriplecticQuasiFrobenius (coordGrading (parB 1)) ω) :=
  nhQF_of_sdim (isQF_C2Neg1PlusR_common 1) (by decide) (by decide)
/-- `C^3 ⊕ ℝ^{1|0}` (`px = 0`) and `C^3 ⊕ ℝ^{0|1}` (`px = 1`) in basis `(e₁, e₃, e₄, X)`:
`[e₁, e₄] = e₃`, `X` central. -/
@[instance_reducible]
def lsaC3PlusR (px : ZMod 2) : LieSuperalgebra ℝ (coordGrading (parB px)) :=
  mkAd1LSA (parB px) rfl 0 0 1 0 (fun _ ↦ rfl) (fun _ ↦ rfl)
@[simp] theorem lsaC3PlusR_bracket_apply (px : ZMod 2) (x y : Fin 4 → ℝ) :
    (lsaC3PlusR px).bracket x y = vec4 0 (x 0 * y 2 - x 2 * y 0) 0 0 := by
  refine (mkAd1LSA_bracket_apply (parB px) rfl 0 0 1 0 _ _ x y).trans ?_
  funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> ring
private lemma isQF_C3PlusR_common (px : ZMod 2) :
    let _ := lsaC3PlusR px
    IsQuasiFrobenius (coordGrading (parB px)) (wedge4 (parB px) 0 1 + wedge4 (parB px) 3 2) := by
  let _ := lsaC3PlusR px
  refine (isQuasiFrobenius_iff (coordGrading (parB px))).mpr
    ⟨(isSuperSkew_wedge4 (parB px) 0 1).add (isSuperSkew_wedge4 (parB px) 3 2),
     nondeg_wedge4_pair (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     (isClosedSuperForm_iff (coordGrading (parB px))).mpr fun i j k x y z hx hy hz ↦ ?_⟩
  let ω := wedge4 (parB px) 0 1 + wedge4 (parB px) 3 2
  change koszulSign i k • ω x ((lsaC3PlusR px).bracket y z) +
    koszulSign k j • ω z ((lsaC3PlusR px).bracket x y) +
    koszulSign j i • ω y ((lsaC3PlusR px).bracket z x) = 0
  simp only [ω, LinearMap.add_apply, wedge4_apply, lsaC3PlusR_bracket_apply, vec4_zero, vec4_one,
    vec4_two, vec4_three, show parB px 0 = 0 by rfl, show parB px 1 = 1 by rfl,
    show parB px 2 = 1 by rfl, koszulSign_zero_left, one_smul, koszulSign_smul_real]
  rcases parB_elim hx with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
    rcases parB_elim hy with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
    rcases parB_elim hz with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
    (simp only [coe_koszulSign, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]; grind)
/-- `C^3 ⊕ ℝ^{1|0}` (Table 8, row 11): periplectic (odd) QF via `e₁* ∧ e₃* + X* ∧ e₄*`. -/
theorem isPeriplecticQF_C3_oplus_R10 :
    let _ := lsaC3PlusR 0
    IsPeriplecticQuasiFrobenius (coordGrading (parB 0))
      (wedge4 (parB 0) 0 1 + wedge4 (parB 0) 3 2) :=
  isPeripQF_of_isQF (isQF_C3PlusR_common 0)
    ((isHomogeneous_wedge4_eq (by decide)).add (isHomogeneous_wedge4_eq (by decide)))
/-- `C^3 ⊕ ℝ^{0|1}` (Table 8, row 12): NH-QF. -/
theorem classification_C3_oplus_R01 :
    let _ := lsaC3PlusR 1
    IsQuasiFrobenius (coordGrading (parB 1)) (wedge4 (parB 1) 0 1 + wedge4 (parB 1) 3 2) ∧
    (∀ ω, ¬ IsOrthosymplecticQuasiFrobenius (coordGrading (parB 1)) ω) ∧
    (∀ ω, ¬ IsPeriplecticQuasiFrobenius (coordGrading (parB 1)) ω) :=
  nhQF_of_sdim (isQF_C3PlusR_common 1) (by decide) (by decide)
/-- `C^4 ⊕ ℝ^{1|0}` (`px = 0`) and `C^4 ⊕ ℝ^{0|1}` (`px = 1`) in basis `(e₁, e₃, e₄, X)`:
`[e₁, e₃] = e₃`, `[e₁, e₄] = e₃ + e₄`, `X` central. -/
@[instance_reducible]
def lsaC4PlusR (px : ZMod 2) : LieSuperalgebra ℝ (coordGrading (parB px)) :=
  mkAd1LSA (parB px) rfl 1 0 1 1 (fun _ ↦ rfl) (fun _ ↦ rfl)
/-- `C^4 ⊕ ℝ^{1|0}` and `C^4 ⊕ ℝ^{0|1}` admit no quasi-Frobenius form (Table 8, rows 13–14). -/
theorem not_isQuasiFrobenius_C4PlusR (px : ZMod 2) (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := lsaC4PlusR px
    ¬ IsQuasiFrobenius (coordGrading (parB px)) ω := by
  intro _ hQF
  obtain ⟨eq1, eq2, eq3, eq4, eq5⟩ := closed_mkAd1LSA_eqs hQF
  have hw23 : ω e2 e3 = 0 := by linarith
  have hw32 : ω e3 e2 = 0 := by
    have h := hQF.isSuperSkew.swap (e3_mem_cg (p := parB px)) (e2_mem_cg (p := parB px))
    change ω e3 e2 = -(koszulSign 1 1 • ω e2 e3) at h
    rwa [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg, hw23] at h
  exact radical_pair_contradiction hQF.nondegenerate (Or.inl (by simp)) (by linarith) hw23 hw32
    (by linarith) (by linarith) (by linarith)
    (fun _ h1 h2 h3 h4 ↦ bilin4_eq_zero_of_basis h1 h2 h3 h4) linind_e2_e3
/-- `C^5_p ⊕ ℝ^{1|0}` (`px = 0`) and `C^5_p ⊕ ℝ^{0|1}` (`px = 1`) in basis `(e₁, e₃, e₄, X)`:
`[e₁, e₃] = p e₃ - e₄`, `[e₁, e₄] = e₃ + p e₄`, `X` central. -/
@[instance_reducible]
def lsaC5PlusR (p : ℝ) (px : ZMod 2) : LieSuperalgebra ℝ (coordGrading (parB px)) :=
  mkAd1LSA (parB px) rfl p (-1) 1 p (fun _ ↦ rfl) (fun _ ↦ rfl)
@[simp] theorem lsaC5PlusR_bracket_apply (p : ℝ) (px : ZMod 2) (x y : Fin 4 → ℝ) :
    (lsaC5PlusR p px).bracket x y =
      vec4 0 (p * (x 0 * y 1 - x 1 * y 0) + (x 0 * y 2 - x 2 * y 0))
        (-(x 0 * y 1 - x 1 * y 0) + p * (x 0 * y 2 - x 2 * y 0)) 0 := by
  refine (mkAd1LSA_bracket_apply (parB px) rfl p (-1) 1 p _ _ x y).trans ?_
  funext k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three] <;> ring
/-- `C^5_p ⊕ ℝ^{1|0}` and `C^5_p ⊕ ℝ^{0|1}` admit no QF form for `p ≠ 0` (Table 8, rows 15–16). -/
theorem not_isQuasiFrobenius_C5PlusR {p : ℝ} (hp : p ≠ 0) (px : ZMod 2)
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := lsaC5PlusR p px; ¬ IsQuasiFrobenius (coordGrading (parB px)) ω := by
  intro _ hQF
  obtain ⟨eq1, eq2, eq3, eq4, eq5⟩ := closed_mkAd1LSA_eqs hQF
  have h32s : ω e3 e2 = ω e2 e3 := by
    have h := hQF.isSuperSkew.swap (e3_mem_cg (p := parB px)) (e2_mem_cg (p := parB px))
    change ω e3 e2 = -(koszulSign 1 1 • ω e2 e3) at h
    rwa [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg] at h
  have hp1 : (1 : ℝ) + p * p ≠ 0 := by nlinarith [mul_self_nonneg p]
  have hw22 : ω e2 e2 = 0 := by
    have h33neg : ω e3 e3 = -ω e2 e2 := by
      have h0 := (mul_eq_zero.mp (by linear_combination (1 / 2 : ℝ) * (eq1 + eq4) :
        p * (ω e2 e2 + ω e3 e3) = 0)).resolve_left hp; linarith
    exact (mul_eq_zero.mp (by linear_combination p * eq1 + eq2 + h33neg + p * h32s :
      (2 * ((1 : ℝ) + p * p)) * ω e2 e2 = 0)).resolve_left (mul_ne_zero two_ne_zero hp1)
  have hw23 : ω e2 e3 = 0 := by rw [hw22, h32s] at eq1; linarith
  have hw32 : ω e3 e2 = 0 := h32s.trans hw23
  have hw33 : ω e3 e3 = 0 := (mul_eq_zero.mp (by rw [hw23, hw32] at eq4; linarith :
    (2 * p) * ω e3 e3 = 0)).resolve_left (mul_ne_zero two_ne_zero hp)
  have hw24 : ω e2 e4 = 0 := (mul_eq_zero.mp (by linear_combination p * eq3 + eq5 :
    ((1 : ℝ) + p * p) * ω e2 e4 = 0)).resolve_left hp1
  have hw34 : ω e3 e4 = 0 := (mul_eq_zero.mp (by linear_combination -eq3 + p * eq5 :
    ((1 : ℝ) + p * p) * ω e3 e4 = 0)).resolve_left hp1
  exact radical_pair_contradiction hQF.nondegenerate (Or.inl (by simp)) hw22 hw23 hw32 hw33
    hw24 hw34 (fun _ h1 h2 h3 h4 ↦ bilin4_eq_zero_of_basis h1 h2 h3 h4) linind_e2_e3
private lemma isQF_C5ZeroPlusR_common (px : ZMod 2) :
    let _ := lsaC5PlusR 0 px
    IsQuasiFrobenius (coordGrading (parB px))
      (wedge4 (parB px) 0 3 + wedge4 (parB px) 1 1 + wedge4 (parB px) 2 2) := by
  let _ := lsaC5PlusR 0 px
  refine (isQuasiFrobenius_iff (coordGrading (parB px))).mpr
    ⟨((isSuperSkew_wedge4 (parB px) 0 3).add (isSuperSkew_wedge4 (parB px) 1 1)).add
       (isSuperSkew_wedge4 (parB px) 2 2), ?_,
     (isClosedSuperForm_iff (coordGrading (parB px))).mpr fun i j k x y z hx hy hz ↦ ?_⟩
  · refine nondegenerate_of_pair4 (fun x h1 h2 h3 h4 ↦ ?_) (fun y h1 h2 h3 h4 ↦ ?_) <;>
      (simp only [LinearMap.add_apply, wedge4_apply, show parB px 0 = 0 by rfl,
        show parB px 1 = 1 by rfl, show parB px 2 = 1 by rfl, koszulSign_zero_left,
        koszulSign_one_one, one_smul, Units.neg_smul, e1_apply, e2_apply, e3_apply, e4_apply,
        Fin.reduceEq, ↓reduceIte] at h1 h2 h3 h4;
       exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  · let ω := wedge4 (parB px) 0 3 + wedge4 (parB px) 1 1 + wedge4 (parB px) 2 2
    change koszulSign i k • ω x ((lsaC5PlusR 0 px).bracket y z) +
      koszulSign k j • ω z ((lsaC5PlusR 0 px).bracket x y) +
      koszulSign j i • ω y ((lsaC5PlusR 0 px).bracket z x) = 0
    simp only [ω, LinearMap.add_apply, wedge4_apply, lsaC5PlusR_bracket_apply, vec4_zero, vec4_one,
      vec4_two, vec4_three, show parB px 0 = 0 by rfl, show parB px 1 = 1 by rfl,
      show parB px 2 = 1 by rfl, koszulSign_zero_left, koszulSign_one_one, one_smul,
      Units.neg_smul, koszulSign_smul_real]
    rcases parB_elim hx with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
      rcases parB_elim hy with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
      rcases parB_elim hz with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
      (simp only [coe_koszulSign, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]; grind)
/-- `C^5_0 ⊕ ℝ^{1|0}` (even QF) and `C^5_0 ⊕ ℝ^{0|1}` (NH-QF; Table 8, rows 17–18, repaired). -/
theorem isOrthosymplecticQF_C5Zero_oplus_R10 :
    let _ := lsaC5PlusR 0 0
    IsOrthosymplecticQuasiFrobenius (coordGrading (parB 0))
      (wedge4 (parB 0) 0 3 + wedge4 (parB 0) 1 1 + wedge4 (parB 0) 2 2) :=
  isOSQF_of_isQF (isQF_C5ZeroPlusR_common 0)
    (((isHomogeneous_wedge4_eq (by decide)).add (isHomogeneous_wedge4_eq (by decide))).add
      (isHomogeneous_wedge4_eq (by decide)))
theorem classification_C5Zero_oplus_R01 :
    let _ := lsaC5PlusR 0 1
    IsQuasiFrobenius (coordGrading (parB 1))
      (wedge4 (parB 1) 0 3 + wedge4 (parB 1) 1 1 + wedge4 (parB 1) 2 2) ∧
    (∀ ω, ¬ IsOrthosymplecticQuasiFrobenius (coordGrading (parB 1)) ω) ∧
    (∀ ω, ¬ IsPeriplecticQuasiFrobenius (coordGrading (parB 1)) ω) :=
  nhQF_of_sdim (isQF_C5ZeroPlusR_common 1) (by decide) (by decide)

/-- `(A_{1,1}+2A)^{1,2} ⊕ ℝ^{1|0}` / `ℝ^{0|1}` (`s = ±1`): `[e₃, e₃] = e₁`, `[e₄, e₄] = s e₁`. -/
@[instance_reducible]
def lsaA11Plus2APlusR (s : ℝ) (px : ZMod 2) : LieSuperalgebra ℝ (coordGrading (parB px)) :=
  mkLieSuper4Direct (parB px) (fun x y ↦ vec4 (x 1 * y 1 + s * (x 2 * y 2)) 0 0 0)
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, add4_apply] <;> ring)
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, smul4_apply] <;> ring)
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, add4_apply] <;> ring)
    (fun _ _ _ k ↦ by rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp only [vec4_zero, vec4_one, vec4_two, vec4_three, smul4_apply] <;> ring)
    (fun _ _ _ _ hx hy ↦ mem_coordGrading_iff.mpr fun k hk ↦ by
      have hp0 : parB px 0 = 0 := rfl
      rcases parB_elim hx with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
        rcases parB_elim hy with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        first | rfl | (exact absurd (by rw [hp0]; decide) hk) | (simp only [vec4_zero]; grind))
    (fun _ _ _ _ hx hy k ↦ by
      rcases parB_elim hx with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
        rcases parB_elim hy with ⟨rfl, _, _⟩ | ⟨rfl, _⟩ <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        (simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign, zero_ne_one,
          and_self, and_false, false_and, ↓reduceIte]; grind))
    (fun i j _ _ _ _ _ k ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        simp only [vec4_zero, vec4_one, vec4_two, vec4_three, coe_koszulSign, zero_mul, mul_zero,
          add_zero])
@[simp] theorem lsaA11Plus2APlusR_bracket_apply (s : ℝ) (px : ZMod 2) (x y : Fin 4 → ℝ) :
    (lsaA11Plus2APlusR s px).bracket x y = vec4 (x 1 * y 1 + s * (x 2 * y 2)) 0 0 0 := by rfl
/-- Shared obstruction (Table 8, rows 19–22): `lsaA11Plus2APlusR s px` admits no QF form. -/
theorem not_isQuasiFrobenius_A11Plus2APlusR (s : ℝ) (px : ZMod 2)
    (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := lsaA11Plus2APlusR s px; ¬ IsQuasiFrobenius (coordGrading (parB px)) ω := by
  let _ := lsaA11Plus2APlusR s px
  refine not_isQF_of_odd_square_central rfl rfl ?_ ?_ ?_ ω <;>
    (funext k; rw [lsaA11Plus2APlusR_bracket_apply]; rcases fin4_cases k with rfl | rfl | rfl | rfl
     <;> simp only [vec4_zero, vec4_one, vec4_two, vec4_three]
     <;> grind [zero4_apply, e1_apply, e2_apply, e3_apply, e4_apply])
theorem not_isQF_A11Plus2A1_oplus_R10 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := lsaA11Plus2APlusR 1 0
    ¬ IsQuasiFrobenius (coordGrading (parB 0)) ω :=
  not_isQuasiFrobenius_A11Plus2APlusR 1 0 ω
theorem not_isQF_A11Plus2A1_oplus_R01 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := lsaA11Plus2APlusR 1 1
    ¬ IsQuasiFrobenius (coordGrading (parB 1)) ω :=
  not_isQuasiFrobenius_A11Plus2APlusR 1 1 ω
theorem not_isQF_A11Plus2A2_oplus_R10 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := lsaA11Plus2APlusR (-1) 0
    ¬ IsQuasiFrobenius (coordGrading (parB 0)) ω :=
  not_isQuasiFrobenius_A11Plus2APlusR (-1) 0 ω
theorem not_isQF_A11Plus2A2_oplus_R01 (ω : LinearMap.BilinForm ℝ (Fin 4 → ℝ)) :
    let _ := lsaA11Plus2APlusR (-1) 1
    ¬ IsQuasiFrobenius (coordGrading (parB 1)) ω :=
  not_isQuasiFrobenius_A11Plus2APlusR (-1) 1 ω

end Papers.arxiv_2410_01520
