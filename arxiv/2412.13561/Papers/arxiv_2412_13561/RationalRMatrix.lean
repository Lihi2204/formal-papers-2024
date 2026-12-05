module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan John Gerrard, Kohei Motegi, Kazumitsu
   Sakai, "Higher rank elliptic partition functions and multisymmetric elliptic functions",
   arXiv:2412.13561 (v1), https://arxiv.org/abs/2412.13561, DOI:
   https://doi.org/10.1016/j.nuclphysb.2025.116805. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13561.LayerRecursions
public import Papers.arxiv_2412_13561.TrainSymmetry
import all Papers.arxiv_2412_13561.TrainSymmetry
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Rational $\mathfrak{gl}_{M+1}$ R-Matrix, Partition Function, and Weight Function

Formalizes the rational $\mathfrak{gl}_{M+1}$ $R$-matrix `rationalR` (Section 2.1, eq. (1)), its
Kronecker expansion, ice rule, color restriction, Yang--Baxter equation (eq. (2)), partition
function `psiRat` with recursions and unconditional symmetry `psiRat_perm_top`, and the extended
rational weight function `W_rat` (Definition 2.2, eq. (8)).
-/

public section

open scoped BigOperators Kronecker
open EllipticDynamicalRMatrix

namespace Papers.arxiv_2412_13561

/-! ### 1. Rational $R$-matrix, Kronecker expansion, and Yang--Baxter equation -/

section RationalR

variable {K : Type*} [CommRing K]

/-- Rational $\mathfrak{gl}_N$ $R$-matrix $R(x, y)$ (eq. (1), `rat-r_matrix-{1,2,3}`), with
`(x - y + 1)` on `(i, i), (i, i)`, `(x - y)` on `(i, j), (i, j)` (`i ≠ j`), `1` on
`(i, j), (j, i)` (`i ≠ j`), and `0` elsewhere; independent of `_lam`. -/
def rationalR {N : ℕ} (x y : K) (_lam : Fin N → K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.of fun p q ↦
    if p = q then if p.1 = p.2 then x - y + 1 else x - y
    else if p = q.swap then 1 else 0

theorem rationalR_def {N : ℕ} (x y : K) (lam : Fin N → K) :
    rationalR x y lam = Matrix.of fun p q ↦
      if p = q then if p.1 = p.2 then x - y + 1 else x - y
      else if p = q.swap then 1 else 0 := by rfl

@[simp, grind =]
theorem rationalR_apply {N : ℕ} (x y : K) (lam : Fin N → K) (p q : Fin N × Fin N) :
    rationalR x y lam p q =
      if p = q then if p.1 = p.2 then x - y + 1 else x - y
      else if p = q.swap then 1 else 0 := by rfl

theorem rationalR_apply_same {N : ℕ} (x y : K) (lam : Fin N → K) (i : Fin N) :
    rationalR x y lam (i, i) (i, i) = x - y + 1 := by simp

theorem rationalR_apply_diag_ne {N : ℕ} (x y : K) (lam : Fin N → K) {i j : Fin N}
    (hij : i ≠ j) : rationalR x y lam (i, j) (i, j) = x - y := by simp [hij]

theorem rationalR_apply_swap_ne {N : ℕ} (x y : K) (lam : Fin N → K) {i j : Fin N}
    (hij : i ≠ j) : rationalR x y lam (i, j) (j, i) = 1 := by
  have hne : (i, j) ≠ (j, i) := fun h ↦ hij (congrArg Prod.fst h)
  simp [hne]

theorem rationalR_apply_eq_zero {N : ℕ} (x y : K) (lam : Fin N → K)
    {p q : Fin N × Fin N} (h1 : p ≠ q) (h2 : p ≠ q.swap) :
    rationalR x y lam p q = 0 := by simp [h1, h2]

theorem rationalR_indep_lam {N : ℕ} (x y : K) (lam₁ lam₂ : Fin N → K) :
    rationalR x y lam₁ = rationalR x y lam₂ := by ext p q; simp only [rationalR_apply]

theorem rationalR_eq_smul_one_add_flipMatrix {N : ℕ} (x y : K) (lam : Fin N → K) :
    rationalR x y lam =
      (x - y) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) + flipMatrix N := by
  ext p q
  simp only [rationalR_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    flipMatrix_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    have hsw : p = p.swap ↔ p.1 = p.2 := ⟨fun h ↦ (Prod.mk.inj h).1, fun h ↦ Prod.ext h h.symm⟩
    by_cases h : p.1 = p.2 <;> simp [h, hsw]
  · by_cases hsw : p = q.swap
    · have hnq : q.swap ≠ q := hsw ▸ hpq
      simp [hsw, hnq]
    · simp [hpq, hsw]

private theorem sum_filter_ne_prod_ite {N : ℕ} (c : K) (P Q : Fin N × Fin N → Prop)
    [DecidablePred P] [DecidablePred Q] (C : Prop) [Decidable C] (x y : Fin N)
    (h : ∀ p, (P p ∧ Q p) ↔ (C ∧ p = (x, y))) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
      c * ((if P p then (1 : K) else 0) * (if Q p then 1 else 0))) =
      if C ∧ x ≠ y then c else 0 := by
  have hterm : ∀ p : Fin N × Fin N, c * ((if P p then (1 : K) else 0) *
      (if Q p then 1 else 0)) = if C ∧ p = (x, y) then c else 0 := fun p ↦ by
    by_cases hp : P p ∧ Q p
    · rw [ite_eq_left hp.1, ite_eq_left hp.2, ite_eq_left ((h p).mp hp), mul_one, mul_one]
    · rw [ite_eq_right (mt (h p).mpr hp)]; split_ifs <;> simp_all
  simp_rw [hterm]
  by_cases hC : C ∧ x ≠ y
  · rw [ite_eq_left hC, Finset.sum_eq_single (x, y) (fun _ _ hp ↦ ite_eq_right fun hc ↦ hp hc.2)
      (fun hm ↦ (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC.2⟩)).elim),
      ite_eq_left ⟨hC.1, rfl⟩]
  · rw [ite_eq_right hC]
    exact Finset.sum_eq_zero fun p hp ↦ ite_eq_right fun ⟨hc1, hc2⟩ ↦ by
      have hpne := (Finset.mem_filter.mp hp).2; rw [hc2] at hpne; exact hC ⟨hc1, hpne⟩

/-- Kronecker matrix-unit expansion of `rationalR` matching eq. (1). -/
theorem rationalR_eq_sum_kronecker {N : ℕ} (x y : K) (lam : Fin N → K) :
    rationalR x y lam =
      (∑ i : Fin N, (x - y + 1) • (Matrix.single i i (1 : K) ⊗ₖ Matrix.single i i (1 : K))) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
          (x - y) • (Matrix.single p.1 p.1 (1 : K) ⊗ₖ Matrix.single p.2 p.2 (1 : K))) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2),
          (Matrix.single p.1 p.2 (1 : K) ⊗ₖ Matrix.single p.2 p.1 (1 : K))) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [rationalR_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
  have h1 : (∑ i : Fin N, (x - y + 1) * ((if i = a ∧ i = c then (1 : K) else 0) *
      (if i = b ∧ i = d then 1 else 0))) =
      if (a, b) = (c, d) ∧ a = b then x - y + 1 else 0 := by
    by_cases hij : (a, b) = (c, d) ∧ a = b
    · rcases hij with ⟨heq, rfl⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, Finset.sum_eq_single a (fun _ _ hi ↦ by simp [hi])
        (fun ha ↦ (ha (Finset.mem_univ _)).elim)]
      simp
    · rw [ite_eq_right hij]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hx hy
      · exact False.elim (hij ⟨Prod.ext (hx.1.symm.trans hx.2) (hy.1.symm.trans hy.2),
          hx.1.symm.trans hy.1⟩)
      all_goals simp
  have h2 := sum_filter_ne_prod_ite (x - y) (fun p ↦ p.1 = a ∧ p.1 = c)
    (fun p ↦ p.2 = b ∧ p.2 = d) ((a, b) = (c, d)) a b fun p ↦
    ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨Prod.ext (h1.symm.trans h2) (h3.symm.trans h4), Prod.ext h1 h3⟩,
      fun ⟨heq, hp⟩ ↦ by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp [hp]⟩
  have h3 := sum_filter_ne_prod_ite (1 : K) (fun p ↦ p.1 = a ∧ p.2 = c)
    (fun p ↦ p.2 = b ∧ p.1 = d) ((a, b) = (d, c)) a b fun p ↦
    ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨Prod.ext (h1.symm.trans h4) (h3.symm.trans h2), Prod.ext h1 h3⟩,
      fun ⟨heq, hp⟩ ↦ by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp [hp]⟩
  simp only [one_mul] at h3; rw [h1, h2, h3]
  by_cases hdiag : (a, b) = (c, d)
  · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩; by_cases hab : a = b <;> simp [hab]
  · by_cases hsw : (a, b) = (d, c)
    · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      have hne : a ≠ b := fun h ↦ hdiag (Prod.ext h h.symm)
      simp [hdiag, hne]
    · simp [hdiag, hsw]

theorem isIceVertex_rationalR (N : ℕ) : IsIceVertex (rationalR (K := K) (N := N)) := by
  rw [isIceVertex_iff]; exact fun _ _ _ _ _ h1 h2 ↦ rationalR_apply_eq_zero _ _ _ h1 h2

@[simp] theorem restrictR_rationalR {N' : ℕ} (lamTop : K) :
    restrictR lamTop (rationalR (K := K) (N := N' + 1)) = rationalR (K := K) (N := N') := by
  funext z w lam; ext p q; simp [restrictR_apply, rationalR_apply, Prod.ext_iff, Fin.castSucc_inj]

section YBE

private theorem embed_one {N : ℕ} :
    embed12 (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = 1 ∧
      embed13 (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = 1 ∧
      embed23 (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = 1 :=
  ⟨by ext ⟨_, _, c⟩ ⟨_, _, f⟩; simp only [embed12_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h : c = f <;> simp [h],
   by ext ⟨_, b, _⟩ ⟨_, e, _⟩; simp only [embed13_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h : b = e <;> simp [h],
   by ext ⟨a, _, _⟩ ⟨d, _, _⟩; simp only [embed23_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h : a = d <;> simp [h]⟩

private theorem embed_add {N : ℕ} (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed12 (A + B) = embed12 A + embed12 B ∧ embed13 (A + B) = embed13 A + embed13 B ∧
      embed23 (A + B) = embed23 A + embed23 B :=
  ⟨by ext p q; simp only [embed12_apply, Matrix.add_apply]; split_ifs <;> simp,
   by ext p q; simp only [embed13_apply, Matrix.add_apply]; split_ifs <;> simp,
   by ext p q; simp only [embed23_apply, Matrix.add_apply]; split_ifs <;> simp⟩

private theorem flip12_mul {N : ℕ} (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (a b c : Fin N) (q : Fin N × Fin N × Fin N) :
    (embed12 (flipMatrix N (K := K)) * M) (a, b, c) q = M (b, a, c) q := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, embed12_apply, flipMatrix_apply]
  rw [Finset.sum_eq_single b (fun _ _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero
      fun _ _ ↦ by split_ifs <;> simp_all) (by simp), Finset.sum_eq_single a (fun _ _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp_all) (by simp),
    Finset.sum_eq_single c (fun _ _ _ ↦ by split_ifs <;> simp_all) (by simp)]
  simp

private theorem flip13_mul {N : ℕ} (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (a b c : Fin N) (q : Fin N × Fin N × Fin N) :
    (embed13 (flipMatrix N (K := K)) * M) (a, b, c) q = M (c, b, a) q := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, embed13_apply, flipMatrix_apply]
  rw [Finset.sum_eq_single c (fun _ _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero
      fun _ _ ↦ by split_ifs <;> simp_all) (by simp), Finset.sum_eq_single b (fun _ _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp_all) (by simp),
    Finset.sum_eq_single a (fun _ _ _ ↦ by split_ifs <;> simp_all) (by simp)]
  simp

private theorem flip23_mul {N : ℕ} (M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (a b c : Fin N) (q : Fin N × Fin N × Fin N) :
    (embed23 (flipMatrix N (K := K)) * M) (a, b, c) q = M (a, c, b) q := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, embed23_apply, flipMatrix_apply]
  rw [Finset.sum_eq_single a (fun _ _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero
      fun _ _ ↦ by split_ifs <;> simp_all) (by simp), Finset.sum_eq_single c (fun _ _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp_all) (by simp),
    Finset.sum_eq_single b (fun _ _ _ ↦ by split_ifs <;> simp_all) (by simp)]
  simp

private theorem ite_ite_one_zero {P Q : Prop} [Decidable P] [Decidable Q] :
    (if P then (if Q then (1 : K) else 0) else 0) = if P ∧ Q then 1 else 0 := by
  by_cases h : P <;> simp [h]

private theorem flip_braid {N : ℕ} :
    let P12 := embed12 (flipMatrix N (K := K)); let P13 := embed13 (flipMatrix N (K := K))
    let P23 := embed23 (flipMatrix N (K := K))
    P12 * P23 = P23 * P13 ∧ P23 * P13 = P13 * P12 ∧ P23 * P12 = P12 * P13 ∧
      P12 * P13 = P13 * P23 ∧ P23 * P23 = 1 ∧ P12 * P12 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext ⟨a, b, c⟩ ⟨d, e, f⟩ <;>
    simp only [flip12_mul, flip13_mul, flip23_mul, embed12_apply, embed13_apply, embed23_apply,
      flipMatrix_apply, Matrix.one_apply, Prod.swap_prod_mk, Prod.mk.injEq, ite_ite_one_zero] <;>
    exact if_congr (by tauto) rfl rfl

/-- Rational Yang--Baxter equation (eq. (2)) over an arbitrary commutative
ring `K` and arbitrary rank `N`. -/
theorem rationalR_ybe {N : ℕ} (x₁ x₂ x₃ : K) (lam : Fin N → K) :
    embed23 (rationalR x₂ x₃ lam) * embed13 (rationalR x₁ x₃ lam) * embed12 (rationalR x₁ x₂ lam) =
      embed12 (rationalR x₁ x₂ lam) * embed13 (rationalR x₁ x₃ lam) *
        embed23 (rationalR x₂ x₃ lam) := by
  let P12 := embed12 (flipMatrix N (K := K)); let P13 := embed13 (flipMatrix N (K := K))
  let P23 := embed23 (flipMatrix N (K := K)); let u := x₁ - x₂; let v := x₂ - x₃
  have h12 : embed12 (rationalR x₁ x₂ lam) = u • 1 + P12 := by
    rw [rationalR_eq_smul_one_add_flipMatrix, (embed_add _ _).1, embed12_smul, embed_one.1]
  have h13 : embed13 (rationalR x₁ x₃ lam) = (u + v) • 1 + P13 := by
    rw [rationalR_eq_smul_one_add_flipMatrix, show x₁ - x₃ = u + v from by dsimp [u, v]; ring,
      (embed_add _ _).2.1, embed13_smul, embed_one.2.1]
  have h23 : embed23 (rationalR x₂ x₃ lam) = v • 1 + P23 := by
    rw [rationalR_eq_smul_one_add_flipMatrix, (embed_add _ _).2.2, embed23_smul, embed_one.2.2]
  obtain ⟨hb1, hb2, hb3, hb4, hs23, hs12⟩ := flip_braid (K := K) (N := N)
  have h3a : P23 * P13 * P12 = P13 := by
    rw [Matrix.mul_assoc, ← hb2, ← Matrix.mul_assoc, hs23, Matrix.one_mul]
  have h3b : P12 * P13 * P23 = P13 := by
    rw [Matrix.mul_assoc, ← hb4, ← Matrix.mul_assoc, hs12, Matrix.one_mul]
  rw [h12, h13, h23]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  change _ = _
  rw [show P23 * P13 * P12 = P13 from h3a, show P12 * P13 * P23 = P13 from h3b,
    show P13 * P12 = P12 * P23 from hb2.symm.trans hb1.symm,
    show P23 * P13 = P12 * P23 from hb1.symm, show P12 * P13 = P23 * P12 from hb3.symm,
    show P13 * P23 = P23 * P12 from hb4.symm.trans hb3.symm]
  simp only [smul_smul, add_smul, smul_add, add_mul]
  rw [show u * (u * v) = v * (u * u) by ring, show u * (v * v) = v * (v * u) by ring,
    show u * v = v * u by ring]
  abel

/-- Unconditional dynamical Yang--Baxter equation for `rationalR` at arbitrary shift `γ`. -/
theorem satisfiesDYBE_rationalR (N : ℕ) (γ : K) :
    SatisfiesDYBE (rationalR (K := K) (N := N)) γ := by
  intro z₁ z₂ z₃ lam
  have hs12 : embed12Shifted (fun μ ↦ rationalR z₁ z₂ (lam - Pi.single μ γ)) =
      embed12 (rationalR z₁ z₂ lam) := by ext p q; simp [embed12Shifted_apply, embed12_apply]
  have hs23 : embed23Shifted (fun μ ↦ rationalR z₂ z₃ (lam - Pi.single μ γ)) =
      embed23 (rationalR z₂ z₃ lam) := by ext p q; simp [embed23Shifted_apply, embed23_apply]
  have hs13 : embed13Shifted (fun μ ↦ rationalR z₁ z₃ (lam - Pi.single μ γ)) =
      embed13 (rationalR z₁ z₃ lam) := by ext p q; simp [embed13Shifted_apply, embed13_apply]
  rw [hs12, hs23, hs13, rationalR_ybe]

end YBE

end RationalR

/-! ### 2. Rational multi-layer partition function `psiRat`, recursions, and train symmetry -/

section PsiRat

variable {K : Type*} [CommRing K]

/-- Rational multi-layer $\mathfrak{gl}_{m+2}$ vertex partition function
(eq. `\eqref{rationalpartitionfunctions}`). -/
def psiRat {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) : K :=
  multiLayerPsi (rationalR (K := K)) 0 k L_I L_II L_top x y_I y_II y_top I 0

theorem psiRat_def {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) :
    psiRat k L_I L_II L_top x y_I y_II y_top I =
      multiLayerPsi (rationalR (K := K)) 0 k L_I L_II L_top x y_I y_II y_top I 0 := by rfl

section Helpers

private theorem topSiteCoord_last_eq_topRightCoord {m : ℕ} (L_I : Fin m → ℕ) (L' : ℕ) :
    topSiteCoord L_I (Fin.last L') = topRightCoord L_I (L' + 1) := by
  rw [topSiteCoord_def, leftOffset_last, topRightCoord_def, Fin.val_last]; omega

private theorem singleCol_rationalR_lam {N : ℕ} : ∀ {K_aux : ℕ} (z : Fin K_aux → K) (w : K)
    (lam₁ lam₂ : Fin N → K) (auxIn : Fin K_aux → Fin N) (bot : Fin N)
    (auxOut : Fin K_aux → Fin N) (top : Fin N),
    singleCol (rationalR (K := K)) 0 z w lam₁ auxIn bot auxOut top =
      singleCol (rationalR (K := K)) 0 z w lam₂ auxIn bot auxOut top
  | 0, _, _, _, _, _, _, _, _ => by simp only [singleCol_zero]
  | _ + 1, _, _, _, _, _, _, _, _ => by
    rw [singleCol_succ, singleCol_succ]; exact Finset.sum_congr rfl fun _ _ ↦ congrArg₂ (· * ·)
      (congrFun (congrFun (rationalR_indep_lam _ _ _ _) _) _) (singleCol_rationalR_lam ..)

private theorem layerGrid_rationalR_lam {N K_aux : ℕ} : ∀ {N_q : ℕ} (z : Fin K_aux → K)
    (w : Fin N_q → K) (lam₁ lam₂ : Fin N → K) (auxIn : Fin K_aux → Fin N) (botIn : Fin N_q → Fin N)
    (auxOut : Fin K_aux → Fin N) (topOut : Fin N_q → Fin N),
    layerGrid (rationalR (K := K)) 0 z w lam₁ auxIn botIn auxOut topOut =
      layerGrid (rationalR (K := K)) 0 z w lam₂ auxIn botIn auxOut topOut
  | 0, _, _, _, _, _, _, _, _ => by simp only [layerGrid_zero]
  | _ + 1, _, _, _, _, _, _, _, _ => by
    rw [layerGrid_succ, layerGrid_succ]; exact Finset.sum_congr rfl fun _ _ ↦ congrArg₂ (· * ·)
      (singleCol_rationalR_lam ..) (layerGrid_rationalR_lam ..)

private theorem lowerLayersWeight_rationalR_lam {N : ℕ} : ∀ (p : ℕ) (k : Fin (p + 1) → ℕ)
    (L_I L_II : Fin p → ℕ) (x : (q : Fin p) → Fin (k q.castSucc) → K)
    (x_top : Fin (k (Fin.last p)) → K) (y_I : (q : Fin p) → Fin (L_I q) → K)
    (y_II : (q : Fin p) → Fin (L_II q) → K) (col_I : (q : Fin p) → Fin (L_I q) → Fin N)
    (col_II : (q : Fin p) → Fin (L_II q) → Fin N) (rowCol : Fin p → Fin N)
    (leftInit : Fin (k 0) → Fin N) (lam₁ lam₂ : Fin N → K) (bendTop : Fin (k (Fin.last p)) → Fin N),
    lowerLayersWeight (rationalR (K := K)) 0 p k L_I L_II x x_top y_I y_II col_I col_II
        rowCol leftInit lam₁ bendTop =
      lowerLayersWeight (rationalR (K := K)) 0 p k L_I L_II x x_top y_I y_II col_I col_II
        rowCol leftInit lam₂ bendTop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp only [lowerLayersWeight_zero]
  | _ + 1, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    rw [lowerLayersWeight_succ, lowerLayersWeight_succ]
    exact Finset.sum_congr rfl fun _ _ ↦ congrArg₂ (· * ·)
      (lowerLayersWeight_rationalR_lam ..) (layerGrid_rationalR_lam ..)

private theorem multiLayerPsi_rationalR_lam {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → K) :
    multiLayerPsi (rationalR (K := K)) 0 k L_I L_II L_top x y_I y_II y_top I lam =
      psiRat k L_I L_II L_top x y_I y_II y_top I := by
  rw [multiLayerPsi_def, psiRat_def, multiLayerPsi_def, multiLayerPsiColor_def,
    multiLayerPsiColor_def]
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg₂ (· * ·)
    (lowerLayersWeight_rationalR_lam ..) (layerGrid_rationalR_lam ..)

private theorem singleCol_map_rationalR {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {N : ℕ} : ∀ {K_aux : ℕ} (z : Fin K_aux → R) (w : R) (lam : Fin N → R)
    (auxIn : Fin K_aux → Fin N) (bot : Fin N) (auxOut : Fin K_aux → Fin N) (top : Fin N),
    f (singleCol (rationalR (K := R)) 0 z w lam auxIn bot auxOut top) =
      singleCol (rationalR (K := S)) 0 (f ∘ z) (f w) (f ∘ lam) auxIn bot auxOut top
  | 0, _, _, _, _, _, _, _ => by simp only [singleCol_zero]; split_ifs <;> simp
  | _ + 1, _, _, _, _, _, _, _ => by
    rw [singleCol_succ, singleCol_succ, map_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [map_mul, singleCol_map_rationalR]; congr 1
    · simp only [rationalR_apply, Function.comp_def]; split_ifs <;> simp
    · simp only [Function.comp_def, Pi.single_zero, sub_zero]

private theorem layerGrid_map_rationalR {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {N K_aux : ℕ} : ∀ {N_q : ℕ} (z : Fin K_aux → R) (w : Fin N_q → R) (lam : Fin N → R)
    (auxIn : Fin K_aux → Fin N) (botIn : Fin N_q → Fin N) (auxOut : Fin K_aux → Fin N)
    (topOut : Fin N_q → Fin N),
    f (layerGrid (rationalR (K := R)) 0 z w lam auxIn botIn auxOut topOut) =
      layerGrid (rationalR (K := S)) 0 (f ∘ z) (f ∘ w) (f ∘ lam) auxIn botIn auxOut topOut
  | 0, _, _, _, _, _, _, _ => by simp only [layerGrid_zero]; split_ifs <;> simp
  | _ + 1, _, _, _, _, _, _, _ => by
    rw [layerGrid_succ, layerGrid_succ, map_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [map_mul, singleCol_map_rationalR, layerGrid_map_rationalR]
    simp only [Function.comp_def, Pi.single_zero, sub_zero]

private theorem lowerLayersWeight_map_rationalR {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {N : ℕ} : ∀ (p : ℕ) (k : Fin (p + 1) → ℕ) (L_I L_II : Fin p → ℕ)
    (x : (q : Fin p) → Fin (k q.castSucc) → R) (x_top : Fin (k (Fin.last p)) → R)
    (y_I : (q : Fin p) → Fin (L_I q) → R) (y_II : (q : Fin p) → Fin (L_II q) → R)
    (col_I : (q : Fin p) → Fin (L_I q) → Fin N) (col_II : (q : Fin p) → Fin (L_II q) → Fin N)
    (rowCol : Fin p → Fin N) (leftInit : Fin (k 0) → Fin N) (lamNext : Fin N → R)
    (bendTop : Fin (k (Fin.last p)) → Fin N),
    f (lowerLayersWeight (rationalR (K := R)) 0 p k L_I L_II x x_top y_I y_II col_I col_II
        rowCol leftInit lamNext bendTop) =
      lowerLayersWeight (rationalR (K := S)) 0 p k L_I L_II
        (fun q a ↦ f (x q a)) (f ∘ x_top) (fun q j ↦ f (y_I q j)) (fun q j ↦ f (y_II q j))
        col_I col_II rowCol leftInit (f ∘ lamNext) bendTop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp only [lowerLayersWeight_zero]; split_ifs <;> simp
  | p' + 1, k, L_I, L_II, x, x_top, y_I, y_II, col_I, col_II, rowCol, leftInit,
      lamNext, bendTop => by
    rw [lowerLayersWeight_succ, lowerLayersWeight_succ, map_sum]
    refine Finset.sum_congr rfl fun bendPrev _ ↦ ?_
    have ih := lowerLayersWeight_map_rationalR f p' (fun q ↦ k q.castSucc)
      (fun q ↦ L_I q.castSucc) (fun q ↦ L_II q.castSucc) (fun q ↦ x q.castSucc)
      (x (Fin.last p')) (fun q ↦ y_I q.castSucc) (fun q ↦ y_II q.castSucc)
      (fun q ↦ col_I q.castSucc) (fun q ↦ col_II q.castSucc) (fun q ↦ rowCol q.castSucc)
      leftInit (lamNext + ∑ j : Fin (L_I (Fin.last p')), Pi.single (col_I (Fin.last p') j) 0)
      bendPrev
    have hlg := layerGrid_map_rationalR f (x (Fin.last p'))
      (mergedVarFin (y_I (Fin.last p')) x_top (y_II (Fin.last p')))
      (lamNext + ∑ j : Fin (L_I (Fin.last p')), Pi.single (col_I (Fin.last p') j) 0)
      bendPrev (fun _ ↦ rowCol (Fin.last p')) (fun _ ↦ rowCol (Fin.last p'))
      (mergedVarFin (col_I (Fin.last p')) bendTop (col_II (Fin.last p')))
    rw [map_mul, ih, hlg]
    simp only [Function.comp_def, Pi.single_zero, Finset.sum_const_zero, add_zero]
    congr 2; ext idx; simp only [mergedVarFin_def]; split_ifs <;> rfl

private theorem perm_fin_induction_rat {n : ℕ} {P : Equiv.Perm (Fin n) → Prop}
    (hone : P 1) (hmul : ∀ τ₁ τ₂, P τ₁ → P τ₂ → P (τ₁ * τ₂))
    (hadj : ∀ (a : Fin n) (ha : a.1 + 1 < n), P (Equiv.swap a ⟨a.1 + 1, ha⟩))
    (σ : Equiv.Perm (Fin n)) : P σ := by
  cases n with
  | zero => rw [Subsingleton.elim σ 1]; exact hone
  | succ n' =>
    have hmem :
        σ ∈ Submonoid.closure (Set.range fun i : Fin n' ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ n']; trivial
    refine Submonoid.closure_induction ?_ hone (fun _ _ _ _ h₁ h₂ ↦ hmul _ _ h₁ h₂) hmem
    rintro _ ⟨i, rfl⟩
    have hi : i.castSucc.1 + 1 < n' + 1 := Nat.succ_lt_succ i.2
    have heq : (⟨i.castSucc.1 + 1, hi⟩ : Fin (n' + 1)) = i.succ := Fin.ext rfl
    dsimp only; rw [← heq]; exact hadj i.castSucc hi

end Helpers

/-- Transport of `psiRat` along any ring homomorphism `f : R →+* S`. -/
theorem psiRat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ}
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → R)
    (y_I : (q : Fin m) → Fin (L_I q) → R) (y_II : (q : Fin m) → Fin (L_II q) → R)
    (y_top : Fin L_top → R) (I : Fin (m + 1) → Finset ℕ) :
    f (psiRat k L_I L_II L_top x y_I y_II y_top I) =
      psiRat k L_I L_II L_top (fun p a ↦ f (x p a)) (fun q j ↦ f (y_I q j))
        (fun q j ↦ f (y_II q j)) (f ∘ y_top) I := by
  rw [psiRat_def, psiRat_def, multiLayerPsi_def, multiLayerPsi_def,
    multiLayerPsiColor_def, multiLayerPsiColor_def, map_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [map_mul, lowerLayersWeight_map_rationalR, layerGrid_map_rationalR]
  have hz : f ∘ (0 : Fin (m + 2) → R) = (0 : Fin (m + 2) → S) := funext fun _ ↦ map_zero f
  rw [hz]; rfl

/-- Case B rightmost-column freezing for `psiRat` (Proposition 2.1 (4)). -/
theorem psiRat_caseB {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hnot : topRightCoord L_I (L' + 1) ∉ I (Fin.last m)) :
    psiRat k L_I L_II (L' + 1) x y_I y_II y_top I =
      (∏ a : Fin (k (Fin.last m)), (x (Fin.last m) a - y_top (Fin.last L') + 1)) *
        psiRat k L_I L_II L' x y_I y_II (Fin.init y_top) (caseBLabel L_I (L' + 1) I) := by
  rw [psiRat_def, multiLayerPsi_caseB (isIceVertex_rationalR (m + 2)) k L_I L_II L' x y_I y_II
    y_top I 0 hI hnot, psiRat_def]
  congr 1; exact Finset.prod_congr rfl fun a _ ↦ rationalR_apply_same _ _ _ _

/-- Case A hook-freezing recursion for `psiRat` with `m = m' + 1` layers (Proposition 2.1 (3)). -/
theorem psiRat_caseA_succ {m' : ℕ} (k : Fin (m' + 2) → ℕ) (k' : ℕ)
    (hk : k (Fin.last (m' + 1)) = k' + 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
    (x : (p : Fin (m' + 2)) → Fin (k p) → K) (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
    (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K) (y_top : Fin (L' + 1) → K)
    (I : Fin (m' + 2) → Finset ℕ) (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)))
    (hy : y_top (Fin.last L') = x (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')) + 1)
    (xNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → K)
    (hxNew_last : ∀ (a : Fin (caseAK k (Fin.last (m' + 1)))) (b : Fin (k (Fin.last (m' + 1)))),
      a.1 = b.1 → xNew (Fin.last (m' + 1)) a = x (Fin.last (m' + 1)) b)
    (hxNew_cast : ∀ (q : Fin (m' + 1)) (a : Fin (caseAK k q.castSucc)) (b : Fin (k q.castSucc)),
      a.1 = b.1 → xNew q.castSucc a = x q.castSucc b)
    (y_IINew : (q : Fin (m' + 1)) → Fin (caseAL_II L_II q) → K)
    (hyII_last : ∀ (idx : Fin (caseAL_II L_II (Fin.last m')))
      (idx' : Fin (L_II (Fin.last m') + 1)), idx.1 = idx'.1 →
      y_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ K)
        (x (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (y_II (Fin.last m')) idx')
    (hyII_cast : ∀ (q : Fin m') (idx : Fin (caseAL_II L_II q.castSucc))
      (idx' : Fin (L_II q.castSucc)), idx.1 = idx'.1 →
      y_IINew q.castSucc idx = y_II q.castSucc idx') :
    let zM : Fin (k' + 1) → K := x (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
    psiRat k L_I L_II (L' + 1) x y_I y_II y_top I =
      (∏ j : Fin L', (zM (Fin.last k') - y_top j.castSucc)) *
        (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k') - 1)) *
        psiRat (caseAK k) L_I (caseAL_II L_II) L' xNew y_I y_IINew (Fin.init y_top)
          (caseALabel L_I (L' + 1) I) := by
  dsimp only
  have hc : colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')) ≠
      Fin.last (m' + 2) := by
    rw [topSiteCoord_last_eq_topRightCoord]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr (not_not.mpr hmem)
  have hvan : ∀ Λ' : Fin (m' + 3) → K,
      rationalR (x (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (y_top (Fin.last L')) Λ'
        (Fin.last (m' + 2), Fin.last (m' + 2)) (Fin.last (m' + 2), Fin.last (m' + 2)) = 0 :=
    fun Λ' ↦ by rw [rationalR_apply_same, hy]; ring
  rw [psiRat_def, multiLayerPsi_caseA_succ (isIceVertex_rationalR (m' + 3)) k k' hk L_I L_II L'
    x y_I y_II y_top I 0 hI hmem hvan xNew hxNew_last hxNew_cast y_IINew hyII_last hyII_cast,
    psiRat_def, rationalR_apply_swap_ne _ _ _ hc.symm, mul_one]
  congr 1; congr 1
  · exact Finset.prod_congr rfl fun j _ ↦ rationalR_apply_diag_ne _ _ _ hc
  · exact Finset.prod_congr rfl fun a _ ↦ by
      rw [rationalR_apply_diag_ne _ _ _ hc.symm, hy]; dsimp [Function.comp_apply]; ring

/-- Case A hook-freezing recursion for `psiRat` with `m = 0` (`1` layer, $\mathfrak{gl}_2$). -/
theorem psiRat_caseA_zero (k : Fin 1 → ℕ) (k' : ℕ) (hk : k 0 = k' + 1) (L' : ℕ)
    (x : (p : Fin 1) → Fin (k p) → K) (y_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I)
    (hmem : L' + 1 ∈ I 0)
    (hy : y_top (Fin.last L') = x 0 (Fin.cast hk.symm (Fin.last k')) + 1)
    (xNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → K)
    (hxNew : ∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)), a.1 = b.1 → xNew 0 a = x 0 b) :
    let zM : Fin (k' + 1) → K := x 0 ∘ Fin.cast hk.symm
    psiRat k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I =
      (∏ j : Fin L', (zM (Fin.last k') - y_top j.castSucc)) *
        (∏ a : Fin k', (zM a.castSucc - zM (Fin.last k') - 1)) *
        psiRat (fun _ ↦ k 0 - 1) (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) L' xNew
          (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (Fin.init y_top)
          (caseALabelZero (L' + 1) I) := by
  dsimp only
  have hmem' : topRightCoord (fun q ↦ Fin.elim0 q) (L' + 1) ∈ I (Fin.last 0) := by
    simpa [topRightCoord_def] using hmem
  have hc : colorOfLabel (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I
      (topSiteCoord (fun q ↦ Fin.elim0 q) (Fin.last L')) ≠ (1 : Fin 2) := by
    rw [topSiteCoord_last_eq_topRightCoord]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr (not_not.mpr hmem')
  have hvan : ∀ Λ' : Fin 2 → K,
      rationalR (N := 2) (x 0 (Fin.cast hk.symm (Fin.last k'))) (y_top (Fin.last L')) Λ'
        (1, 1) (1, 1) = 0 := fun Λ' ↦ by rw [rationalR_apply_same, hy]; ring
  rw [psiRat_def, multiLayerPsi_caseA_zero (isIceVertex_rationalR 2) k k' hk L' x y_top I 0 hI
    hmem hvan xNew hxNew, psiRat_def, rationalR_apply_swap_ne _ _ _ hc.symm, mul_one]
  congr 1; congr 1
  · exact Finset.prod_congr rfl fun j _ ↦ rationalR_apply_diag_ne (K := K) (N := 2) _ _ _ hc
  · exact Finset.prod_congr rfl fun a _ ↦ by
      rw [rationalR_apply_diag_ne (K := K) (N := 2) _ _ _ hc.symm, hy]
      dsimp [Function.comp_apply]; ring

/-- Initial-condition reduction for `psiRat` with `m = m' + 1` layers (Proposition 2.1 (5)). -/
theorem psiRat_initCond {m' : ℕ} (k : Fin (m' + 2) → ℕ) (hk : k (Fin.last (m' + 1)) = 1)
    (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ) (x : (p : Fin (m' + 2)) → Fin (k p) → K)
    (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K) (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K)
    (y_top : Fin (L' + 1) → K) (I : Fin (m' + 2) → Finset ℕ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1))) :
    let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
    psiRat k L_I L_II (L' + 1) x y_I y_II y_top I =
      (∏ j : Fin L', (x (Fin.last (m' + 1)) a0 - y_top j.castSucc)) *
        psiRat (initK k) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
          (fun q a ↦ x q.castSucc (Fin.cast (initK_apply k q) a))
          (fun q j ↦ y_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
          (fun q j ↦ y_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
          (mergedVarFin (y_I (Fin.last m')) (fun _ : Fin 1 ↦ x (Fin.last (m' + 1)) a0)
            (y_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
          (initCondLabel L_I (L' + 1) I) := by
  dsimp only
  have hc : colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')) ≠
      Fin.last (m' + 2) := by
    rw [topSiteCoord_last_eq_topRightCoord]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr (not_not.mpr hmem)
  rw [psiRat_def, multiLayerPsi_initCond (isIceVertex_rationalR (m' + 3)) k hk L_I L_II L' x
    y_I y_II y_top I 0 hI hmem, restrictR_rationalR, multiLayerPsi_rationalR_lam,
    rationalR_apply_swap_ne _ _ _ hc.symm, mul_one]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ rationalR_apply_diag_ne _ _ _ hc

/-- Initial-condition evaluation for `psiRat` with `m = 0` (`1` layer) and `k 0 = 1`. -/
theorem psiRat_zero_initCond (k : Fin 1 → ℕ) (hk : k 0 = 1) (L' : ℕ)
    (x : (p : Fin 1) → Fin (k p) → K) (y_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) I)
    (hmem : L' + 1 ∈ I 0) :
    let a0 : Fin (k 0) := Fin.cast hk.symm 0
    psiRat k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) (L' + 1) x
        (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I =
      ∏ j : Fin L', (x 0 a0 - y_top j.castSucc) := by
  dsimp only
  rw [psiRat_def, multiLayerPsi_zero_initCond (isIceVertex_rationalR 2) k hk L' x y_top I 0 hI hmem,
    rationalR_apply_swap_ne _ _ _ one_ne_zero, mul_one]
  exact Finset.prod_congr rfl fun j _ ↦ rationalR_apply_diag_ne _ _ _ zero_ne_one

/-- Empty-top-layer reduction for `psiRat` with `m = m' + 1` layers and `L_top = 0`. -/
theorem psiRat_topZero {m' : ℕ} (k : Fin (m' + 2) → ℕ) (L_I L_II : Fin (m' + 1) → ℕ)
    (x : (p : Fin (m' + 2)) → Fin (k p) → K) (y_I : (q : Fin (m' + 1)) → Fin (L_I q) → K)
    (y_II : (q : Fin (m' + 1)) → Fin (L_II q) → K) (y_top : Fin 0 → K)
    (I : Fin (m' + 2) → Finset ℕ) (hI : IsFodaManabeLabel k L_I L_II 0 I) :
    psiRat k L_I L_II 0 x y_I y_II y_top I =
      psiRat (initK k) (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
        (fun q a ↦ x q.castSucc (Fin.cast (initK_apply k q) a))
        (fun q j ↦ y_I q.castSucc (Fin.cast (initL_I_apply L_I q) j))
        (fun q j ↦ y_II q.castSucc (Fin.cast (initL_II_apply L_II q) j))
        (mergedVarFin (y_I (Fin.last m')) Fin.elim0 (y_II (Fin.last m')) ∘
          Fin.cast (topZeroL_top_def L_I L_II))
        (topZeroLabel I) := by
  rw [psiRat_def, multiLayerPsi_topZero (isIceVertex_rationalR (m' + 3)) k L_I L_II x y_I y_II
    y_top I 0 hI, restrictR_rationalR, multiLayerPsi_rationalR_lam]

/-- Empty-top-layer evaluation for `psiRat` with `m = 0` (`1` layer) and `L_top = 0`. -/
theorem psiRat_zero_topZero (k : Fin 1 → ℕ) (x : (p : Fin 1) → Fin (k p) → K)
    (y_top : Fin 0 → K) (I : Fin 1 → Finset ℕ)
    (hI : IsFodaManabeLabel k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 I) :
    psiRat k (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) 0 x
      (fun q ↦ Fin.elim0 q) (fun q ↦ Fin.elim0 q) y_top I = 1 := by
  rw [psiRat_def, multiLayerPsi_zero_topZero k x y_top I 0 hI]

/-- Unconditional adjacent transposition symmetry in `x (Fin.last m)` for `psiRat` over any
commutative ring `K` (via monic-linear polynomial cancellation). -/
theorem psiRat_swap_top {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ)
    (a : Fin (k (Fin.last m))) (ha : a.1 + 1 < k (Fin.last m)) :
    let j : Fin (k (Fin.last m)) := ⟨a.1 + 1, ha⟩
    psiRat k L_I L_II L_top (Function.update x (Fin.last m) (x (Fin.last m) ∘ Equiv.swap a j))
        y_I y_II y_top I =
      psiRat k L_I L_II L_top x y_I y_II y_top I := by
  dsimp only; let j : Fin (k (Fin.last m)) := ⟨a.1 + 1, ha⟩
  have haj : a ≠ j := Fin.ne_of_val_ne (by simp [j])
  let xPoly : (p : Fin (m + 1)) → Fin (k p) → Polynomial K :=
    Function.update (fun p i ↦ Polynomial.C (x p i)) (Fin.last m)
      (Function.update (fun i ↦ Polynomial.C (x (Fin.last m) i)) a Polynomial.X)
  let xPolySwapped := Function.update xPoly (Fin.last m) (xPoly (Fin.last m) ∘ Equiv.swap a j)
  have hswap := multiLayerPsi_swap_top (R := rationalR (K := Polynomial K)) (γ := 0)
    (fun z₁ z₂ ↦ z₁ - z₂ + 1) (isIceVertex_rationalR (m + 2))
    ((satisfiesDYBE_rationalR (K := Polynomial K) (m + 2) 0).satisfiesDYBEAt (fun _ ↦ True))
    (fun _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ rationalR_apply_same _ _ _ _) k L_I L_II L_top xPoly
    (fun q idx ↦ Polynomial.C (y_I q idx)) (fun q idx ↦ Polynomial.C (y_II q idx))
    (Polynomial.C ∘ y_top) I 0 trivial a ha
  dsimp only at hswap
  have hlin : xPoly (Fin.last m) a - xPoly (Fin.last m) j + 1 =
      Polynomial.X - Polynomial.C (x (Fin.last m) j - 1) := by
    have hxpa : xPoly (Fin.last m) a = Polynomial.X := by simp [xPoly]
    have hxpj : xPoly (Fin.last m) j = Polynomial.C (x (Fin.last m) j) := by
      simp [xPoly, Function.update_of_ne haj.symm]
    rw [hxpa, hxpj, map_sub, map_one]; ring
  rw [hlin, mul_comm (multiLayerPsi _ _ _ _ _ _ xPolySwapped _ _ _ _ _)] at hswap
  have hpoly : psiRat k L_I L_II L_top xPoly (fun q idx ↦ Polynomial.C (y_I q idx))
        (fun q idx ↦ Polynomial.C (y_II q idx)) (Polynomial.C ∘ y_top) I =
      psiRat k L_I L_II L_top xPolySwapped (fun q idx ↦ Polynomial.C (y_I q idx))
        (fun q idx ↦ Polynomial.C (y_II q idx)) (Polynomial.C ∘ y_top) I :=
    (Polynomial.monic_X_sub_C (x (Fin.last m) j - 1)).isRegular.left hswap
  have hev := congrArg (Polynomial.evalRingHom (x (Fin.last m) a)) hpoly
  rw [psiRat_map, psiRat_map] at hev
  have hx1 : (fun p i ↦ Polynomial.evalRingHom (x (Fin.last m) a) (xPoly p i)) = x := by
    ext p i; by_cases hp : p = Fin.last m
    · subst hp; by_cases hi : i = a <;> simp [xPoly, hi]
    · simp [xPoly, hp]
  have hx2 : (fun p i ↦ Polynomial.evalRingHom (x (Fin.last m) a) (xPolySwapped p i)) =
      Function.update x (Fin.last m) (x (Fin.last m) ∘ Equiv.swap a j) := by
    ext p i; by_cases hp : p = Fin.last m
    · subst hp; simp only [xPolySwapped, Function.update_self, Function.comp_apply]
      by_cases hi : Equiv.swap a j i = a <;> simp [xPoly, hi]
    · simp [xPolySwapped, xPoly, hp]
  have hyI : (fun q idx ↦ Polynomial.evalRingHom (x (Fin.last m) a)
      (Polynomial.C (y_I q idx))) = y_I := funext fun _ ↦ funext fun _ ↦ by simp
  have hyII : (fun q idx ↦ Polynomial.evalRingHom (x (Fin.last m) a)
      (Polynomial.C (y_II q idx))) = y_II := funext fun _ ↦ funext fun _ ↦ by simp
  have hyTop : Polynomial.evalRingHom (x (Fin.last m) a) ∘ (Polynomial.C ∘ y_top) = y_top :=
    funext fun _ ↦ by simp
  rw [hx1, hx2, hyI, hyII, hyTop] at hev
  exact hev.symm

/-- Unconditional permutation symmetry in `x (Fin.last m)` for `psiRat` over any commutative ring
`K` (Proposition 2.1 (2)). -/
theorem psiRat_perm_top {m : ℕ} (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ)
    (σ : Equiv.Perm (Fin (k (Fin.last m)))) :
    psiRat k L_I L_II L_top (Function.update x (Fin.last m) (x (Fin.last m) ∘ σ))
        y_I y_II y_top I =
      psiRat k L_I L_II L_top x y_I y_II y_top I := by
  have hgen : ∀ τ : Equiv.Perm (Fin (k (Fin.last m))), ∀ xTop : Fin (k (Fin.last m)) → K,
      psiRat k L_I L_II L_top (Function.update x (Fin.last m) (xTop ∘ τ)) y_I y_II y_top I =
        psiRat k L_I L_II L_top (Function.update x (Fin.last m) xTop) y_I y_II y_top I := by
    refine perm_fin_induction_rat (fun _ ↦ rfl) (fun τ₁ τ₂ h₁ h₂ xTop ↦ ?_)
      (fun a ha xTop ↦ ?_)
    · exact (h₂ (xTop ∘ τ₁)).trans (h₁ xTop)
    · have hs := psiRat_swap_top k L_I L_II L_top (Function.update x (Fin.last m) xTop)
        y_I y_II y_top I a ha
      dsimp only at hs; rwa [Function.update_self, Function.update_idem] at hs
  simpa [Function.update_eq_self] using hgen σ (x (Fin.last m))

end PsiRat

/-! ### 3. Extended rational weight function $W$ (Definition 2.2, eq. (8)) -/

section WRat

/-- Extended rational weight function $W$ (Definition 2.2, eq. (8)
`\label{4-extended-wavefunction}`).

Formalization note (see `README.md` `## Formalization Notes`): Section 2.2 defines
$\widetilde{\boldsymbol{I}}^{(p)}$ already squeezed into
$\{1, \dots, k_{p+1} + L_p^{\mathrm{I}} + L_p^{\mathrm{II}}\}$ without lower-layer offsets, so
the lower-layer (`q : Fin m`) bounds use `elemTildeI` directly without double-subtracting
`leftOffset L_I q.castSucc`, while the top layer (`Fin.last m`) subtracts
`leftOffset L_I (Fin.last m)`. -/
noncomputable def W_rat {K : Type*} [Field K] {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) : K :=
  ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
    (∏ q : Fin m, (∏ a : Fin (k q.castSucc),
      (∏ i ∈ Finset.univ.filter (fun i : Fin (L_I q + k q.succ + L_II q) ↦
          i.1 + 1 < elemTildeI L_I L_II L_top I q a),
        (x q.castSucc (σ q.castSucc a) -
          mergedVarFin (y_I q) (x q.succ ∘ σ q.succ) (y_II q) i)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin (L_I q + k q.succ + L_II q) ↦
          elemTildeI L_I L_II L_top I q a < i.1 + 1),
        (x q.castSucc (σ q.castSucc a) -
          mergedVarFin (y_I q) (x q.succ ∘ σ q.succ) (y_II q) i + 1))) *
      (∏ a : Fin (k q.castSucc), ∏ b : Fin (k q.castSucc), if a < b then
        (x q.castSucc (σ q.castSucc a) - x q.castSucc (σ q.castSucc b) - 1) /
          (x q.castSucc (σ q.castSucc a) - x q.castSucc (σ q.castSucc b)) else 1)) *
    ((∏ a : Fin (k (Fin.last m)),
      (∏ i ∈ Finset.univ.filter (fun i : Fin L_top ↦
          i.1 + 1 < elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)),
        (x (Fin.last m) (σ (Fin.last m) a) - y_top i)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin L_top ↦
          elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) < i.1 + 1),
        (x (Fin.last m) (σ (Fin.last m) a) - y_top i + 1))) *
      (∏ a : Fin (k (Fin.last m)), ∏ b : Fin (k (Fin.last m)), if a < b then
        (x (Fin.last m) (σ (Fin.last m) a) - x (Fin.last m) (σ (Fin.last m) b) - 1) /
          (x (Fin.last m) (σ (Fin.last m) a) - x (Fin.last m) (σ (Fin.last m) b)) else 1))

theorem W_rat_def {K : Type*} [Field K] {m : ℕ} (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (x : (p : Fin (m + 1)) → Fin (k p) → K)
    (y_I : (q : Fin m) → Fin (L_I q) → K) (y_II : (q : Fin m) → Fin (L_II q) → K)
    (y_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) :
    W_rat k L_I L_II L_top x y_I y_II y_top I =
      ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
        (∏ q : Fin m, (∏ a : Fin (k q.castSucc),
          (∏ i ∈ Finset.univ.filter (fun i : Fin (L_I q + k q.succ + L_II q) ↦
              i.1 + 1 < elemTildeI L_I L_II L_top I q a),
            (x q.castSucc (σ q.castSucc a) -
              mergedVarFin (y_I q) (x q.succ ∘ σ q.succ) (y_II q) i)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (L_I q + k q.succ + L_II q) ↦
              elemTildeI L_I L_II L_top I q a < i.1 + 1),
            (x q.castSucc (σ q.castSucc a) -
              mergedVarFin (y_I q) (x q.succ ∘ σ q.succ) (y_II q) i + 1))) *
          (∏ a : Fin (k q.castSucc), ∏ b : Fin (k q.castSucc), if a < b then
            (x q.castSucc (σ q.castSucc a) - x q.castSucc (σ q.castSucc b) - 1) /
              (x q.castSucc (σ q.castSucc a) - x q.castSucc (σ q.castSucc b)) else 1)) *
        ((∏ a : Fin (k (Fin.last m)),
          (∏ i ∈ Finset.univ.filter (fun i : Fin L_top ↦
              i.1 + 1 < elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)),
            (x (Fin.last m) (σ (Fin.last m) a) - y_top i)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin L_top ↦
              elemI I (Fin.last m) a - leftOffset L_I (Fin.last m) < i.1 + 1),
            (x (Fin.last m) (σ (Fin.last m) a) - y_top i + 1))) *
          (∏ a : Fin (k (Fin.last m)), ∏ b : Fin (k (Fin.last m)), if a < b then
            (x (Fin.last m) (σ (Fin.last m) a) - x (Fin.last m) (σ (Fin.last m) b) - 1) /
              (x (Fin.last m) (σ (Fin.last m) a) - x (Fin.last m) (σ (Fin.last m) b)) else 1)) :=
  by rfl

end WRat

end Papers.arxiv_2412_13561
