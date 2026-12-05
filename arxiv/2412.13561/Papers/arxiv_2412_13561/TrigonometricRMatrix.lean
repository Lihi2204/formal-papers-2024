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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Trigonometric $\mathfrak{gl}_{M+1}$ R-Matrix, Partition Function, and Weight Function

Formalizes the trigonometric $\mathfrak{gl}_{M+1}$ $R$-matrix (Section 2.5, eq. (14)), its
Kronecker matrix-unit expansion, ice rule, color restriction, Yang--Baxter equation, multi-layer
partition function `psiTrig` with its recursions and unconditional top-layer symmetry
`psiTrig_perm_top`, and the extended trigonometric weight function `W_trig` (Definition 2.8,
eq. (19)).

## Main declarations

* `Papers.arxiv_2412_13561.trigR`: trigonometric $\mathfrak{gl}_N$ $R$-matrix $R(u, v)$
  (eq. (14), Figs. `qua-r_matrix-{1,2,3}`), with `trigR_eq_sum_kronecker`, `isIceVertex_trigR`,
  `restrictR_trigR`, `trigR_ybe`, and `satisfiesDYBE_trigR`.
* `Papers.arxiv_2412_13561.psiTrig`: trigonometric multi-layer partition function $\psi$, with
  `psiTrig_caseB`, `psiTrig_caseA_succ`, `psiTrig_caseA_zero`, `psiTrig_initCond`,
  `psiTrig_zero_initCond`, `psiTrig_topZero`, `psiTrig_zero_topZero`, `psiTrig_swap_top`, and
  `psiTrig_perm_top`.
* `Papers.arxiv_2412_13561.trigLayerWeight`, `Papers.arxiv_2412_13561.W_trig`: extended
  trigonometric weight function $W$ (Definition 2.8, eq. (19))
  with corrected squeezed induced bounds `elemTildeI`.
-/

public section

open scoped BigOperators Kronecker
open EllipticDynamicalRMatrix

namespace Papers.arxiv_2412_13561

/-! ### 1. Trigonometric $R$-matrix, Kronecker expansion, and Yang--Baxter equation -/

section TrigR

variable {K : Type*} [CommRing K]

/-- Trigonometric $\mathfrak{gl}_N$ $R$-matrix $R(u, v)$ (Section 2.5, eq. (14),
`qua-r_matrix-{1,2,3}`): `u - q * v` on `(i, i), (i, i)`, `q * (u - v)` on `(i, j), (i, j)`
(`i > j`), `u - v` on `(i, j), (i, j)` (`i < j`), `(1 - q) * u` on `(i, j), (j, i)` (`i > j`),
`(1 - q) * v` on `(i, j), (j, i)` (`i < j`), and `0` elsewhere; independent of `_lam`. -/
def trigR {N : ℕ} (q u v : K) (_lam : Fin N → K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.of fun p r ↦
    if p = r then
      if p.1 = p.2 then u - q * v
      else if p.2 < p.1 then q * (u - v)
      else u - v
    else if p = r.swap then
      if p.2 < p.1 then (1 - q) * u
      else (1 - q) * v
    else 0

theorem trigR_def {N : ℕ} (q u v : K) (lam : Fin N → K) :
    trigR q u v lam = Matrix.of fun p r ↦
      if p = r then
        if p.1 = p.2 then u - q * v
        else if p.2 < p.1 then q * (u - v)
        else u - v
      else if p = r.swap then
        if p.2 < p.1 then (1 - q) * u
        else (1 - q) * v
      else 0 := by rfl

@[simp, grind =]
theorem trigR_apply {N : ℕ} (q u v : K) (lam : Fin N → K) (p r : Fin N × Fin N) :
    trigR q u v lam p r =
      if p = r then
        if p.1 = p.2 then u - q * v
        else if p.2 < p.1 then q * (u - v)
        else u - v
      else if p = r.swap then
        if p.2 < p.1 then (1 - q) * u
        else (1 - q) * v
      else 0 := by rfl

theorem trigR_apply_same {N : ℕ} (q u v : K) (lam : Fin N → K) (i : Fin N) :
    trigR q u v lam (i, i) (i, i) = u - q * v := by simp

theorem trigR_apply_diag_gt {N : ℕ} (q u v : K) (lam : Fin N → K) {i j : Fin N} (hij : j < i) :
    trigR q u v lam (i, j) (i, j) = q * (u - v) := by
  simp [hij, hij.ne.symm]

theorem trigR_apply_diag_lt {N : ℕ} (q u v : K) (lam : Fin N → K) {i j : Fin N} (hij : i < j) :
    trigR q u v lam (i, j) (i, j) = u - v := by
  simp [hij.ne, not_lt_of_gt hij]

theorem trigR_apply_swap_gt {N : ℕ} (q u v : K) (lam : Fin N → K) {i j : Fin N} (hij : j < i) :
    trigR q u v lam (i, j) (j, i) = (1 - q) * u := by
  have hne : (i, j) ≠ (j, i) := fun h ↦ hij.ne.symm (congrArg Prod.fst h)
  simp [hne, hij]

theorem trigR_apply_swap_lt {N : ℕ} (q u v : K) (lam : Fin N → K) {i j : Fin N} (hij : i < j) :
    trigR q u v lam (i, j) (j, i) = (1 - q) * v := by
  have hne : (i, j) ≠ (j, i) := fun h ↦ hij.ne (congrArg Prod.fst h)
  simp [hne, not_lt_of_gt hij]

theorem trigR_apply_eq_zero {N : ℕ} (q u v : K) (lam : Fin N → K)
    {p r : Fin N × Fin N} (h1 : p ≠ r) (h2 : p ≠ r.swap) :
    trigR q u v lam p r = 0 := by simp [h1, h2]

theorem trigR_indep_lam {N : ℕ} (q u v : K) (lam₁ lam₂ : Fin N → K) :
    trigR q u v lam₁ = trigR q u v lam₂ := by
  ext p r; simp only [trigR_apply]

private theorem sum_filter_eq_single_ite {N : ℕ} (w : K)
    (P Q : Fin N × Fin N → Prop) [DecidablePred P] [DecidablePred Q]
    (x y : Fin N) (C : Prop) [Decidable C] (h : ∀ p, Q p ↔ C ∧ p = (x, y)) :
    (∑ p ∈ Finset.univ.filter P, if Q p then w else 0) =
      if C ∧ P (x, y) then w else 0 := by
  have h1 : ∀ p, (if Q p then w else 0) = if C ∧ p = (x, y) then w else 0 := fun p ↦ by
    simp only [h p]
  simp_rw [h1]
  by_cases hC : C ∧ P (x, y)
  · rw [ite_eq_left hC, Finset.sum_eq_single (x, y)
      (fun _ _ hp ↦ ite_eq_right fun hc ↦ hp hc.2)
      (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC.2⟩) hm),
      ite_eq_left ⟨hC.1, rfl⟩]
  · rw [ite_eq_right hC]
    exact Finset.sum_eq_zero fun p hp ↦ by
      split_ifs with hc
      · exact absurd ⟨hc.1, hc.2 ▸ (Finset.mem_filter.mp hp).2⟩ hC
      · rfl

private theorem mul_ite_one_zero (w : K) (A B : Prop) [Decidable A] [Decidable B] :
    w * ((if A then (1 : K) else 0) * (if B then 1 else 0)) = if A ∧ B then w else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

private theorem sum_diag_kronecker {N : ℕ} (w : K)
    (P : Fin N × Fin N → Prop) [DecidablePred P] (a b c d : Fin N) :
    (∑ p ∈ Finset.univ.filter P, w *
      ((if p.1 = a ∧ p.1 = c then (1 : K) else 0) * (if p.2 = b ∧ p.2 = d then 1 else 0))) =
      if (a, b) = (c, d) ∧ P (a, b) then w else 0 := by
  simp_rw [fun p : Fin N × Fin N ↦ mul_ite_one_zero w (p.1 = a ∧ p.1 = c) (p.2 = b ∧ p.2 = d)]
  exact sum_filter_eq_single_ite w P _ a b ((a, b) = (c, d)) fun p ↦
    ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨Prod.ext (h1.symm.trans h2) (h3.symm.trans h4), Prod.ext h1 h3⟩,
      fun ⟨he, hp⟩ ↦ by rcases Prod.mk.inj he with ⟨rfl, rfl⟩; simp [hp]⟩

private theorem sum_swap_kronecker {N : ℕ} (w : K)
    (P : Fin N × Fin N → Prop) [DecidablePred P] (a b c d : Fin N) :
    (∑ p ∈ Finset.univ.filter P, w *
      ((if p.1 = a ∧ p.2 = c then (1 : K) else 0) * (if p.2 = b ∧ p.1 = d then 1 else 0))) =
      if (a, b) = (d, c) ∧ P (a, b) then w else 0 := by
  simp_rw [fun p : Fin N × Fin N ↦ mul_ite_one_zero w (p.1 = a ∧ p.2 = c) (p.2 = b ∧ p.1 = d)]
  exact sum_filter_eq_single_ite w P _ a b ((a, b) = (d, c)) fun p ↦
    ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨Prod.ext (h1.symm.trans h4) (h3.symm.trans h2), Prod.ext h1 h3⟩,
      fun ⟨he, hp⟩ ↦ by rcases Prod.mk.inj he with ⟨rfl, rfl⟩; simp [hp]⟩

/-- Kronecker matrix-unit expansion of `trigR` matching eq. (14). -/
theorem trigR_eq_sum_kronecker {N : ℕ} (q u v : K) (lam : Fin N → K) :
    trigR q u v lam =
      (∑ i : Fin N, (u - q * v) • (Matrix.single i i (1 : K) ⊗ₖ Matrix.single i i (1 : K))) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1),
          (q * (u - v)) • (Matrix.single p.1 p.1 (1 : K) ⊗ₖ Matrix.single p.2 p.2 (1 : K))) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          (u - v) • (Matrix.single p.1 p.1 (1 : K) ⊗ₖ Matrix.single p.2 p.2 (1 : K))) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.2 < p.1),
          ((1 - q) * u) • (Matrix.single p.1 p.2 (1 : K) ⊗ₖ Matrix.single p.2 p.1 (1 : K))) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          ((1 - q) * v) • (Matrix.single p.1 p.2 (1 : K) ⊗ₖ Matrix.single p.2 p.1 (1 : K))) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [trigR_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
  have h1 : (∑ i : Fin N, (u - q * v) *
      ((if i = a ∧ i = c then (1 : K) else 0) * (if i = b ∧ i = d then 1 else 0))) =
      if (a, b) = (c, d) ∧ a = b then u - q * v else 0 := by
    by_cases hij : (a, b) = (c, d) ∧ a = b
    · rcases hij with ⟨he, rfl⟩; rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, Finset.sum_eq_single a (fun i _ hi ↦ by simp [hi])
        (fun ha ↦ (ha (Finset.mem_univ _)).elim)]
      simp
    · rw [ite_eq_right hij]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hx : i = a ∧ i = c
      · have hy : ¬ (i = b ∧ i = d) := fun hy ↦ hij
          ⟨Prod.ext (hx.1.symm.trans hx.2) (hy.1.symm.trans hy.2), hx.1.symm.trans hy.1⟩
        rw [ite_eq_right hy, mul_zero, mul_zero]
      · rw [ite_eq_right hx, zero_mul, mul_zero]
  rw [h1, sum_diag_kronecker, sum_diag_kronecker, sum_swap_kronecker, sum_swap_kronecker]
  by_cases hdiag : (a, b) = (c, d)
  · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [hab, hab.ne, hab.ne.symm, not_lt_of_gt hab]
    · simp
    · simp [hab, hab.ne, hab.ne.symm, not_lt_of_gt hab]
  · by_cases hsw : (a, b) = (d, c)
    · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      have hne : a ≠ b := fun h ↦ hdiag (Prod.ext h h.symm)
      rcases lt_trichotomy a b with hab | hEq | hab
      · simp [hdiag, hab, not_lt_of_gt hab]
      · exact absurd hEq hne
      · simp [hdiag, hab, not_lt_of_gt hab]
    · simp [hdiag, hsw]

theorem isIceVertex_trigR (N : ℕ) (q : K) : IsIceVertex (trigR (K := K) (N := N) q) := by
  rw [isIceVertex_iff]; exact fun _ _ _ _ _ h1 h2 ↦ trigR_apply_eq_zero _ _ _ _ h1 h2

@[simp]
theorem restrictR_trigR {N' : ℕ} (lamTop q : K) :
    restrictR lamTop (trigR (K := K) (N := N' + 1) q) = trigR (K := K) (N := N') q := by
  funext u v lam; ext p r
  simp [restrictR_apply, trigR_apply, Prod.ext_iff, Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff]

section YBE

private theorem multiset_eq_of_ice13 {N : ℕ} {M : Matrix (Fin N × Fin N) (Fin N × Fin N) K}
    (hM : ∀ p r, p ≠ r → p ≠ r.swap → M p r = 0) {p r : Fin N × Fin N × Fin N}
    (h : embed13 M p r ≠ 0) : tripleMultiset p = tripleMultiset r := by
  rcases p with ⟨a, b, c⟩; rcases r with ⟨d, e, f⟩
  simp only [embed13_apply] at h; split_ifs at h with hbe
  · subst hbe
    by_cases h1 : (a, c) = (d, f)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rfl
    · by_cases h2 : (a, c) = (f, d)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ((tripleMultiset_swap23 a b c).trans (tripleMultiset_swap12 a c b)).trans
          (tripleMultiset_swap23 c a b)
      · exact (h (hM _ _ h1 h2)).elim
  · exact (h rfl).elim

private theorem multiset_eq_of_ice23_const {N : ℕ} {M : Matrix (Fin N × Fin N) (Fin N × Fin N) K}
    (hM : ∀ p r, p ≠ r → p ≠ r.swap → M p r = 0) {p r : Fin N × Fin N × Fin N}
    (h : embed23 M p r ≠ 0) : tripleMultiset p = tripleMultiset r :=
  multiset_eq_of_ice23 (fun _ ↦ hM) (by simpa [embed23_def, embed23Shifted_def] using h)

private theorem sum_ice_pair_entry {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (hM : ∀ p r, p ≠ r → p ≠ r.swap → M p r = 0) (i j : Fin N) (g : Fin N → Fin N → K) :
    (∑ x : Fin N, ∑ y : Fin N, M (i, j) (x, y) * g x y) =
      if i = j then M (i, i) (i, i) * g i i
      else M (i, j) (i, j) * g i j + M (i, j) (j, i) * g j i := by
  have hz : ∀ x y : Fin N, (x, y) ≠ (i, j) → (x, y) ≠ (j, i) → M (i, j) (x, y) * g x y = 0 :=
    fun x y h1 h2 ↦ by
      rw [hM (i, j) (x, y) (Ne.symm h1) (fun h ↦ h2 (by rw [← Prod.swap_swap (x, y), ← h]; rfl)),
        zero_mul]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · intro y _ hy; exact hz i y (fun h ↦ hy (congrArg Prod.snd h))
          (fun h ↦ hy (congrArg Prod.snd h))
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦
        hz x y (fun h ↦ hx (congrArg Prod.fst h)) (fun h ↦ hx (congrArg Prod.fst h))
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hij, Finset.sum_eq_add i j hij]
    · congr 1
      · rw [Finset.sum_eq_single j]
        · intro y _ hy; exact hz i y (fun h ↦ hy (congrArg Prod.snd h))
            (fun h ↦ hij (congrArg Prod.fst h))
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single i]
        · intro y _ hy; exact hz j y (fun h ↦ hij (congrArg Prod.fst h).symm)
            (fun h ↦ hy (congrArg Prod.snd h))
        · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; exact Finset.sum_eq_zero fun y _ ↦
        hz x y (fun h ↦ hx.1 (congrArg Prod.fst h)) (fun h ↦ hx.2 (congrArg Prod.fst h))
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim

private theorem sum_ice_snd_entry {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (hM : ∀ p r, p ≠ r → p ≠ r.swap → M p r = 0) (i j k : Fin N) (g : Fin N → K) :
    (∑ y : Fin N, M (i, j) (k, y) * g y) =
      if k = i then M (i, j) (i, j) * g j
      else if k = j then M (i, j) (j, i) * g i
      else 0 := by
  by_cases hki : k = i
  · subst hki; rw [ite_eq_left rfl, Finset.sum_eq_single j]
    · intro y _ hy
      rw [hM _ _ (fun h ↦ hy (congrArg Prod.snd h).symm)
        (fun h ↦ hy (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hki]; by_cases hkj : k = j
    · subst hkj; rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · intro y _ hy
        rw [hM (i, k) (k, y) (fun h ↦ hki (Prod.mk.inj h).1.symm)
          (fun h ↦ hy (Prod.mk.inj h).1.symm), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right hkj]; refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [hM (i, j) (k, y) (fun h ↦ hki (Prod.mk.inj h).1.symm)
        (fun h ↦ hkj (Prod.mk.inj h).2.symm), zero_mul]

private theorem sum_ice_fst_entry {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (hM : ∀ p r, p ≠ r → p ≠ r.swap → M p r = 0) (i j l : Fin N) (g : Fin N → K) :
    (∑ x : Fin N, M (i, j) (x, l) * g x) =
      if l = j then M (i, j) (i, j) * g i
      else if l = i then M (i, j) (j, i) * g j
      else 0 := by
  by_cases hlj : l = j
  · subst hlj; rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · intro x _ hx
      rw [hM _ _ (fun h ↦ hx (congrArg Prod.fst h).symm)
        (fun h ↦ hx (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hlj]; by_cases hli : l = i
    · subst hli; rw [ite_eq_left rfl, Finset.sum_eq_single j]
      · intro x _ hx
        rw [hM (l, j) (x, l) (fun h ↦ hlj (Prod.mk.inj h).2.symm)
          (fun h ↦ hx (Prod.mk.inj h).2.symm), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right hli]; refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hM (i, j) (x, l) (fun h ↦ hlj (Prod.mk.inj h).2.symm)
        (fun h ↦ hli (Prod.mk.inj h).1.symm), zero_mul]

private def trigYBELhs {N : ℕ} (A B C : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (a b c d e f : Fin N) : K :=
  let g : Fin N → Fin N → K := fun p₂ p₃ ↦
    if f = p₃ then B (a, p₃) (a, p₃) * C (a, p₂) (d, e)
    else if f = a then B (a, p₃) (p₃, a) * C (p₃, p₂) (d, e)
    else 0
  if b = c then A (b, b) (b, b) * g b b
  else A (b, c) (b, c) * g b c + A (b, c) (c, b) * g c b

private def trigYBERhs {N : ℕ} (A B C : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (a b c d e f : Fin N) : K :=
  let g : Fin N → Fin N → K := fun p₁ p₂ ↦
    if d = p₁ then B (p₁, c) (p₁, c) * A (p₂, c) (e, f)
    else if d = c then B (p₁, c) (c, p₁) * A (p₂, p₁) (e, f)
    else 0
  if a = b then C (a, a) (a, a) * g a a
  else C (a, b) (a, b) * g a b + C (a, b) (b, a) * g b a

private theorem mul_23_13_12_collapse {N : ℕ}
    (A B C : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (hA : ∀ p r, p ≠ r → p ≠ r.swap → A p r = 0)
    (hB : ∀ p r, p ≠ r → p ≠ r.swap → B p r = 0) (a b c d e f : Fin N) :
    (embed23 A * embed13 B * embed12 C) (a, b, c) (d, e, f) = trigYBELhs A B C a b c d e f := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  have hq : ∀ q₁ q₂ : Fin N,
      (∑ q₃ : Fin N, (∑ p₁ : Fin N, ∑ p₂ : Fin N, ∑ p₃ : Fin N,
        embed23 A (a, b, c) (p₁, p₂, p₃) * embed13 B (p₁, p₂, p₃) (q₁, q₂, q₃)) *
          embed12 C (q₁, q₂, q₃) (d, e, f)) =
      ∑ p₃ : Fin N, A (b, c) (q₂, p₃) * (B (a, p₃) (q₁, f) * C (q₁, q₂) (d, e)) := by
    intro q₁ q₂
    rw [Finset.sum_eq_single f (fun _ _ h ↦ by simp [embed12_apply, h]) (by simp),
      Finset.sum_eq_single a (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        by simp [embed23_apply, h.symm]) (by simp),
      Finset.sum_eq_single q₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        by simp [embed13_apply, h]) (by simp)]
    simp only [embed23_apply, embed13_apply, embed12_apply, ↓reduceIte, Finset.sum_mul, mul_assoc]
  simp_rw [hq]; rw [Finset.sum_comm]
  have hre : (∑ q₂ : Fin N, ∑ q₁ : Fin N, ∑ p₃ : Fin N,
        A (b, c) (q₂, p₃) * (B (a, p₃) (q₁, f) * C (q₁, q₂) (d, e))) =
      ∑ p₂ : Fin N, ∑ p₃ : Fin N, A (b, c) (p₂, p₃) *
        ∑ q₁ : Fin N, B (a, p₃) (q₁, f) * C (q₁, p₂) (d, e) := by
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hre]
  simp_rw [sum_ice_fst_entry B hB]
  rw [sum_ice_pair_entry A hA]
  simp only [trigYBELhs]

private theorem mul_12_13_23_collapse {N : ℕ}
    (A B C : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (hB : ∀ p r, p ≠ r → p ≠ r.swap → B p r = 0)
    (hC : ∀ p r, p ≠ r → p ≠ r.swap → C p r = 0) (a b c d e f : Fin N) :
    (embed12 C * embed13 B * embed23 A) (a, b, c) (d, e, f) = trigYBERhs A B C a b c d e f := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single d (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
    by simp [embed23_apply, h]) (by simp)]
  have hq : ∀ q₂ q₃ : Fin N,
      (∑ p₁ : Fin N, ∑ p₂ : Fin N, ∑ p₃ : Fin N,
        embed12 C (a, b, c) (p₁, p₂, p₃) * embed13 B (p₁, p₂, p₃) (d, q₂, q₃)) *
          embed23 A (d, q₂, q₃) (d, e, f) =
      ∑ p₁ : Fin N, C (a, b) (p₁, q₂) * (B (p₁, c) (d, q₃) * A (q₂, q₃) (e, f)) := by
    intro q₂ q₃
    simp_rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_eq_single q₂ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
        by simp [embed13_apply, h]) (by simp),
      Finset.sum_eq_single c (fun _ _ h ↦ by simp [embed12_apply, h.symm]) (by simp)]
    simp only [embed12_apply, embed13_apply, embed23_apply, ↓reduceIte, mul_assoc]
  simp_rw [hq]
  have hre : (∑ q₂ : Fin N, ∑ q₃ : Fin N, ∑ p₁ : Fin N,
        C (a, b) (p₁, q₂) * (B (p₁, c) (d, q₃) * A (q₂, q₃) (e, f))) =
      ∑ p₁ : Fin N, ∑ p₂ : Fin N, C (a, b) (p₁, p₂) *
        ∑ q₃ : Fin N, B (p₁, c) (d, q₃) * A (p₂, q₃) (e, f) := by
    calc _ = ∑ q₂, ∑ p₁, ∑ q₃, C (a, b) (p₁, q₂) * (B (p₁, c) (d, q₃) * A (q₂, q₃) (e, f)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p₁, ∑ p₂, ∑ q₃, C (a, b) (p₁, p₂) * (B (p₁, c) (d, q₃) * A (p₂, q₃) (e, f)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          (Finset.mul_sum _ _ _).symm
  rw [hre]
  simp_rw [sum_ice_snd_entry B hB]
  rw [sum_ice_pair_entry C hC]
  simp only [trigYBERhs]

private theorem trigR_orderEmb {k N : ℕ} (emb : Fin k ↪o Fin N) (q u v : K)
    (lam : Fin N → K) (x y z w : Fin k) :
    trigR q u v lam (emb x, emb y) (emb z, emb w) = trigR q u v 0 (x, y) (z, w) := by
  simp [trigR_apply, Prod.ext_iff, emb.injective.eq_iff, emb.lt_iff_lt]

private theorem trigYBE_pullback {k N : ℕ} (emb : Fin k ↪o Fin N) (q u₁ u₂ u₃ : K)
    (lam : Fin N → K) (a' b' c' d' e' f' : Fin k) :
    trigYBELhs (trigR q u₂ u₃ lam) (trigR q u₁ u₃ lam) (trigR q u₁ u₂ lam)
        (emb a') (emb b') (emb c') (emb d') (emb e') (emb f') =
      trigYBELhs (trigR q u₂ u₃ 0) (trigR q u₁ u₃ 0) (trigR q u₁ u₂ 0) a' b' c' d' e' f' ∧
    trigYBERhs (trigR q u₂ u₃ lam) (trigR q u₁ u₃ lam) (trigR q u₁ u₂ lam)
        (emb a') (emb b') (emb c') (emb d') (emb e') (emb f') =
      trigYBERhs (trigR q u₂ u₃ 0) (trigR q u₁ u₃ 0) (trigR q u₁ u₂ 0) a' b' c' d' e' f' := by
  constructor
  · simp only [trigYBELhs, emb.injective.eq_iff, trigR_orderEmb]
  · simp only [trigYBERhs, emb.injective.eq_iff, trigR_orderEmb]

private theorem trigR_ybe_fin2 (q u₁ u₂ u₃ : K) (a b c d e f : Fin 2)
    (hfib : tripleMultiset (a, b, c) = tripleMultiset (d, e, f)) :
    trigYBELhs (trigR q u₂ u₃ 0) (trigR q u₁ u₃ 0) (trigR q u₁ u₂ 0) a b c d e f =
      trigYBERhs (trigR q u₂ u₃ 0) (trigR q u₁ u₃ 0) (trigR q u₁ u₂ 0) a b c d e f := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  · rcases tripleMultiset_eq_same hfib with ⟨rfl, rfl, rfl⟩
    simp [trigYBELhs, trigYBERhs]; ring
  · rcases tripleMultiset_eq_two (by decide : (0 : Fin 2) ≠ 1) hfib with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [trigYBELhs, trigYBERhs] <;> ring
  · have hfib' : tripleMultiset (0, 0, (1 : Fin 2)) = tripleMultiset (d, e, f) :=
      (tripleMultiset_swap23 0 0 1).trans hfib
    rcases tripleMultiset_eq_two (by decide : (0 : Fin 2) ≠ 1) hfib' with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [trigYBELhs, trigYBERhs] <;> ring
  · have hfib' : tripleMultiset (1, 1, (0 : Fin 2)) = tripleMultiset (d, e, f) :=
      ((tripleMultiset_swap23 1 1 0).trans (tripleMultiset_swap12 1 0 1)).trans hfib
    rcases tripleMultiset_eq_two (by decide : (1 : Fin 2) ≠ 0) hfib' with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [trigYBELhs, trigYBERhs] <;> ring
  · have hfib' : tripleMultiset (0, 0, (1 : Fin 2)) = tripleMultiset (d, e, f) :=
      ((tripleMultiset_swap23 0 0 1).trans (tripleMultiset_swap12 0 1 0)).trans hfib
    rcases tripleMultiset_eq_two (by decide : (0 : Fin 2) ≠ 1) hfib' with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [trigYBELhs, trigYBERhs] <;> ring
  · have hfib' : tripleMultiset (1, 1, (0 : Fin 2)) = tripleMultiset (d, e, f) :=
      (tripleMultiset_swap23 1 1 0).trans hfib
    rcases tripleMultiset_eq_two (by decide : (1 : Fin 2) ≠ 0) hfib' with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [trigYBELhs, trigYBERhs] <;> ring
  · rcases tripleMultiset_eq_two (by decide : (1 : Fin 2) ≠ 0) hfib with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [trigYBELhs, trigYBERhs] <;> ring
  · rcases tripleMultiset_eq_same hfib with ⟨rfl, rfl, rfl⟩
    simp [trigYBELhs, trigYBERhs]; ring

private theorem trigR_ybe_fin3 (q u₁ u₂ u₃ : K) (a b c d e f : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfib : tripleMultiset (a, b, c) = tripleMultiset (d, e, f)) :
    trigYBELhs (trigR q u₂ u₃ 0) (trigR q u₁ u₃ 0) (trigR q u₁ u₂ 0) a b c d e f =
      trigYBERhs (trigR q u₂ u₃ 0) (trigR q u₁ u₃ 0) (trigR q u₁ u₂ 0) a b c d e f := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> try contradiction
  all_goals
    rcases tripleMultiset_eq_three hab hac hbc hfib with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [trigYBELhs, trigYBERhs] <;> ring

/-- Trigonometric Yang--Baxter equation (Section 2.5) over an arbitrary commutative ring `K` and
arbitrary rank `N`. -/
theorem trigR_ybe {N : ℕ} (q u₁ u₂ u₃ : K) (lam : Fin N → K) :
    embed23 (trigR q u₂ u₃ lam) * embed13 (trigR q u₁ u₃ lam) *
        embed12 (trigR q u₁ u₂ lam) =
      embed12 (trigR q u₁ u₂ lam) * embed13 (trigR q u₁ u₃ lam) *
        embed23 (trigR q u₂ u₃ lam) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  by_cases hfib : tripleMultiset (a, b, c) = tripleMultiset (d, e, f)
  · rw [mul_23_13_12_collapse _ _ _ (fun _ _ ↦ trigR_apply_eq_zero q _ _ _)
        (fun _ _ ↦ trigR_apply_eq_zero q _ _ _),
      mul_12_13_23_collapse _ _ _ (fun _ _ ↦ trigR_apply_eq_zero q _ _ _)
        (fun _ _ ↦ trigR_apply_eq_zero q _ _ _)]
    let S : Finset (Fin N) := {a, b, c}
    have hScard : S.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
    have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨a, by simp [S]⟩
    have memS : ∀ z : Fin N, z ∈ tripleMultiset (d, e, f) → z ∈ S := fun z hz ↦ by
      rw [← hfib, tripleMultiset_mem_iff] at hz
      rcases hz with rfl | rfl | rfl <;> simp [S]
    rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3) with h1 | h2 | h3
    · have hb_eq : b = a := (Finset.card_le_one.mp h1.le) b (by simp [S]) a (by simp [S])
      have hc_eq : c = a := (Finset.card_le_one.mp h1.le) c (by simp [S]) a (by simp [S])
      have hd_eq : d = a := (Finset.card_le_one.mp h1.le) d (memS d (by simp)) a (by simp [S])
      have he_eq : e = a := (Finset.card_le_one.mp h1.le) e (memS e (by simp)) a (by simp [S])
      have hf_eq : f = a := (Finset.card_le_one.mp h1.le) f (memS f (by simp)) a (by simp [S])
      subst hb_eq hc_eq hd_eq he_eq hf_eq
      simp [trigYBELhs, trigYBERhs]; ring
    · let emb : Fin 2 ↪o Fin N := S.orderEmbOfFin h2
      have pull : ∀ x ∈ S, ∃ x' : Fin 2, emb x' = x := fun x hx ↦ by
        have : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
        exact this
      obtain ⟨a', ha'⟩ := pull a (by simp [S])
      obtain ⟨b', hb'⟩ := pull b (by simp [S])
      obtain ⟨c', hc'⟩ := pull c (by simp [S])
      obtain ⟨d', hd'⟩ := pull d (memS d (by simp))
      obtain ⟨e', he'⟩ := pull e (memS e (by simp))
      obtain ⟨f', hf'⟩ := pull f (memS f (by simp))
      obtain ⟨hL, hR⟩ := trigYBE_pullback emb q u₁ u₂ u₃ lam a' b' c' d' e' f'
      rw [ha', hb', hc', hd', he', hf'] at hL hR
      rw [hL, hR]
      have hfib' : tripleMultiset (a', b', c') = tripleMultiset (d', e', f') := by
        have hfib_emb : Multiset.map ⇑emb (tripleMultiset (a', b', c')) =
            Multiset.map ⇑emb (tripleMultiset (d', e', f')) := by
          simpa [tripleMultiset_def, ha', hb', hc', hd', he', hf'] using hfib
        exact Multiset.map_injective emb.injective hfib_emb
      exact trigR_ybe_fin2 q u₁ u₂ u₃ a' b' c' d' e' f' hfib'
    · let emb : Fin 3 ↪o Fin N := S.orderEmbOfFin h3
      have pull : ∀ x ∈ S, ∃ x' : Fin 3, emb x' = x := fun x hx ↦ by
        have : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx
        exact this
      obtain ⟨a', ha'⟩ := pull a (by simp [S])
      obtain ⟨b', hb'⟩ := pull b (by simp [S])
      obtain ⟨c', hc'⟩ := pull c (by simp [S])
      obtain ⟨d', hd'⟩ := pull d (memS d (by simp))
      obtain ⟨e', he'⟩ := pull e (memS e (by simp))
      obtain ⟨f', hf'⟩ := pull f (memS f (by simp))
      obtain ⟨hL, hR⟩ := trigYBE_pullback emb q u₁ u₂ u₃ lam a' b' c' d' e' f'
      rw [ha', hb', hc', hd', he', hf'] at hL hR
      rw [hL, hR]
      have hfib' : tripleMultiset (a', b', c') = tripleMultiset (d', e', f') := by
        have hfib_emb : Multiset.map ⇑emb (tripleMultiset (a', b', c')) =
            Multiset.map ⇑emb (tripleMultiset (d', e', f')) := by
          simpa [tripleMultiset_def, ha', hb', hc', hd', he', hf'] using hfib
        exact Multiset.map_injective emb.injective hfib_emb
      have hne_ab : a' ≠ b' := fun h ↦ by
        have : S = {emb b', emb c'} := by simp [S, ← ha', ← hb', ← hc', h]
        have := this ▸ Finset.card_le_two (a := emb b') (b := emb c'); omega
      have hne_ac : a' ≠ c' := fun h ↦ by
        have : S = {emb b', emb c'} := by simp [S, ← ha', ← hb', ← hc', h]
        have := this ▸ Finset.card_le_two (a := emb b') (b := emb c'); omega
      have hne_bc : b' ≠ c' := fun h ↦ by
        have : S = {emb a', emb c'} := by simp [S, ← ha', ← hb', ← hc', h]
        have := this ▸ Finset.card_le_two (a := emb a') (b := emb c'); omega
      exact trigR_ybe_fin3 q u₁ u₂ u₃ a' b' c' d' e' f' hne_ab hne_ac hne_bc hfib'
  · rw [triple_mul_eq_zero_of_ne_multiset (embed23 (trigR q u₂ u₃ lam))
          (embed13 (trigR q u₁ u₃ lam)) (embed12 (trigR q u₁ u₂ lam))
        (fun _ _ h ↦ multiset_eq_of_ice23_const (fun _ _ ↦ trigR_apply_eq_zero q _ _ _) h)
        (fun _ _ h ↦ multiset_eq_of_ice13 (fun _ _ ↦ trigR_apply_eq_zero q _ _ _) h)
        (fun _ _ h ↦ multiset_eq_of_ice12 (fun _ _ ↦ trigR_apply_eq_zero q _ _ _) h) hfib,
      triple_mul_eq_zero_of_ne_multiset (embed12 (trigR q u₁ u₂ lam))
          (embed13 (trigR q u₁ u₃ lam)) (embed23 (trigR q u₂ u₃ lam))
        (fun _ _ h ↦ multiset_eq_of_ice12 (fun _ _ ↦ trigR_apply_eq_zero q _ _ _) h)
        (fun _ _ h ↦ multiset_eq_of_ice13 (fun _ _ ↦ trigR_apply_eq_zero q _ _ _) h)
        (fun _ _ h ↦ multiset_eq_of_ice23_const (fun _ _ ↦ trigR_apply_eq_zero q _ _ _) h) hfib]

/-- Unconditional dynamical Yang--Baxter equation for `trigR` at arbitrary shift `γ`. -/
theorem satisfiesDYBE_trigR (N : ℕ) (q γ : K) :
    SatisfiesDYBE (trigR (K := K) (N := N) q) γ := by
  intro z₁ z₂ z₃ lam
  have hs12 : embed12Shifted (fun μ ↦ trigR q z₁ z₂ (lam - Pi.single μ γ)) =
      embed12 (trigR q z₁ z₂ lam) := by ext p r; simp [embed12Shifted_apply, embed12_apply]
  have hs23 : embed23Shifted (fun μ ↦ trigR q z₂ z₃ (lam - Pi.single μ γ)) =
      embed23 (trigR q z₂ z₃ lam) := by ext p r; simp [embed23Shifted_apply, embed23_apply]
  have hs13 : embed13Shifted (fun μ ↦ trigR q z₁ z₃ (lam - Pi.single μ γ)) =
      embed13 (trigR q z₁ z₃ lam) := by ext p r; simp [embed13Shifted_apply, embed13_apply]
  rw [hs12, hs23, hs13, trigR_ybe]

end YBE

end TrigR

/-! ### 2. Trigonometric multi-layer partition function `psiTrig`, recursions, and symmetry -/

section PsiTrig

variable {K : Type*} [CommRing K]

/-- Trigonometric multi-layer $\mathfrak{gl}_{m+2}$ vertex partition function
(Section 2.5, eq. `\eqref{trigonometricpartitionfunctions}`). -/
def psiTrig {m : ℕ} (q : K) (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) : K :=
  multiLayerPsi (trigR (K := K) q) 0 k L_I L_II L_top u v_I v_II v_top I 0

theorem psiTrig_def {m : ℕ} (q : K) (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) :
    psiTrig q k L_I L_II L_top u v_I v_II v_top I =
      multiLayerPsi (trigR (K := K) q) 0 k L_I L_II L_top u v_I v_II v_top I 0 := by rfl

section Helpers

private theorem topSiteCoord_last_eq_topRightCoord_trig {m : ℕ} (L_I : Fin m → ℕ) (L' : ℕ) :
    topSiteCoord L_I (Fin.last L') = topRightCoord L_I (L' + 1) := by
  rw [topSiteCoord_def, leftOffset_last, topRightCoord_def, Fin.val_last]; omega

private theorem singleCol_trigR_lam {N : ℕ} (q : K) :
    ∀ {K_aux : ℕ} (z : Fin K_aux → K) (w : K) (lam₁ lam₂ : Fin N → K)
    (auxIn : Fin K_aux → Fin N) (bot : Fin N) (auxOut : Fin K_aux → Fin N) (top : Fin N),
    singleCol (trigR (K := K) q) 0 z w lam₁ auxIn bot auxOut top =
      singleCol (trigR (K := K) q) 0 z w lam₂ auxIn bot auxOut top
  | 0, _, _, _, _, _, _, _, _ => by simp only [singleCol_zero]
  | _ + 1, z, w, lam₁, lam₂, auxIn, bot, auxOut, top => by
    rw [singleCol_succ, singleCol_succ]
    refine Finset.sum_congr rfl fun _ _ ↦ congrArg₂ (· * ·)
      (congrFun (congrFun (trigR_indep_lam _ _ _ _ _) _) _)
      (singleCol_trigR_lam _ _ _ _ _ _ _ _ _)

private theorem layerGrid_trigR_lam {N K_aux : ℕ} (q : K) :
    ∀ {N_q : ℕ} (z : Fin K_aux → K) (w : Fin N_q → K) (lam₁ lam₂ : Fin N → K)
    (auxIn : Fin K_aux → Fin N) (botIn : Fin N_q → Fin N)
    (auxOut : Fin K_aux → Fin N) (topOut : Fin N_q → Fin N),
    layerGrid (trigR (K := K) q) 0 z w lam₁ auxIn botIn auxOut topOut =
      layerGrid (trigR (K := K) q) 0 z w lam₂ auxIn botIn auxOut topOut
  | 0, _, _, _, _, _, _, _, _ => by simp only [layerGrid_zero]
  | _ + 1, z, w, lam₁, lam₂, auxIn, botIn, auxOut, topOut => by
    rw [layerGrid_succ, layerGrid_succ]
    refine Finset.sum_congr rfl fun _ _ ↦ congrArg₂ (· * ·)
      (singleCol_trigR_lam _ _ _ _ _ _ _ _ _) (layerGrid_trigR_lam _ _ _ _ _ _ _ _ _)

private theorem lowerLayersWeight_trigR_lam {N : ℕ} (q : K) :
    ∀ (p : ℕ) (k : Fin (p + 1) → ℕ) (L_I L_II : Fin p → ℕ)
    (u : (r : Fin p) → Fin (k r.castSucc) → K) (u_top : Fin (k (Fin.last p)) → K)
    (v_I : (r : Fin p) → Fin (L_I r) → K) (v_II : (r : Fin p) → Fin (L_II r) → K)
    (col_I : (r : Fin p) → Fin (L_I r) → Fin N) (col_II : (r : Fin p) → Fin (L_II r) → Fin N)
    (rowCol : Fin p → Fin N) (leftInit : Fin (k 0) → Fin N)
    (lam₁ lam₂ : Fin N → K) (bendTop : Fin (k (Fin.last p)) → Fin N),
    lowerLayersWeight (trigR (K := K) q) 0 p k L_I L_II u u_top v_I v_II col_I col_II
        rowCol leftInit lam₁ bendTop =
      lowerLayersWeight (trigR (K := K) q) 0 p k L_I L_II u u_top v_I v_II col_I col_II
        rowCol leftInit lam₂ bendTop
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp only [lowerLayersWeight_zero]
  | _ + 1, k, L_I, L_II, u, u_top, v_I, v_II, col_I, col_II, rowCol, leftInit,
      lam₁, lam₂, bendTop => by
    rw [lowerLayersWeight_succ, lowerLayersWeight_succ]
    refine Finset.sum_congr rfl fun _ _ ↦ congrArg₂ (· * ·)
      (lowerLayersWeight_trigR_lam _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (layerGrid_trigR_lam _ _ _ _ _ _ _ _ _)

private theorem map_trigR_entry {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {N : ℕ} (q z w : R) (lam : Fin N → R) (p r : Fin N × Fin N) :
    f (trigR q z w lam p r) = trigR (f q) (f z) (f w) (f ∘ lam) p r := by
  simp only [trigR_apply]; split_ifs <;> simp

private theorem singleCol_map_trigR {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {N : ℕ} (q : R) :
    ∀ {K_aux : ℕ} (z : Fin K_aux → R) (w : R) (lam : Fin N → R)
    (auxIn : Fin K_aux → Fin N) (bot : Fin N) (auxOut : Fin K_aux → Fin N) (top : Fin N),
    f (singleCol (trigR (K := R) q) 0 z w lam auxIn bot auxOut top) =
      singleCol (trigR (K := S) (f q)) 0 (f ∘ z) (f w) (f ∘ lam) auxIn bot auxOut top
  | 0, _, _, _, _, bot, _, top => by simp only [singleCol_zero]; split_ifs <;> simp
  | _ + 1, z, w, lam, auxIn, bot, auxOut, top => by
    rw [singleCol_succ, singleCol_succ, map_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [map_mul, map_trigR_entry, singleCol_map_trigR]
    simp only [Function.comp_def, Pi.single_zero, sub_zero]

private theorem layerGrid_map_trigR {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {N K_aux : ℕ} (q : R) :
    ∀ {N_q : ℕ} (z : Fin K_aux → R) (w : Fin N_q → R) (lam : Fin N → R)
    (auxIn : Fin K_aux → Fin N) (botIn : Fin N_q → Fin N)
    (auxOut : Fin K_aux → Fin N) (topOut : Fin N_q → Fin N),
    f (layerGrid (trigR (K := R) q) 0 z w lam auxIn botIn auxOut topOut) =
      layerGrid (trigR (K := S) (f q)) 0 (f ∘ z) (f ∘ w) (f ∘ lam) auxIn botIn auxOut topOut
  | 0, _, _, _, auxIn, _, auxOut, _ => by simp only [layerGrid_zero]; split_ifs <;> simp
  | _ + 1, z, w, lam, auxIn, botIn, auxOut, topOut => by
    rw [layerGrid_succ, layerGrid_succ, map_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [map_mul, singleCol_map_trigR, layerGrid_map_trigR]
    simp only [Function.comp_def, Pi.single_zero, sub_zero]

private theorem lowerLayersWeight_map_trigR {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {N : ℕ} (q : R) :
    ∀ (p : ℕ) (k : Fin (p + 1) → ℕ) (L_I L_II : Fin p → ℕ)
    (u : (r : Fin p) → Fin (k r.castSucc) → R) (u_top : Fin (k (Fin.last p)) → R)
    (v_I : (r : Fin p) → Fin (L_I r) → R) (v_II : (r : Fin p) → Fin (L_II r) → R)
    (col_I : (r : Fin p) → Fin (L_I r) → Fin N) (col_II : (r : Fin p) → Fin (L_II r) → Fin N)
    (rowCol : Fin p → Fin N) (leftInit : Fin (k 0) → Fin N) (lamNext : Fin N → R)
    (bendTop : Fin (k (Fin.last p)) → Fin N),
    f (lowerLayersWeight (trigR (K := R) q) 0 p k L_I L_II u u_top v_I v_II col_I col_II
        rowCol leftInit lamNext bendTop) =
      lowerLayersWeight (trigR (K := S) (f q)) 0 p k L_I L_II
        (fun r a ↦ f (u r a)) (f ∘ u_top) (fun r j ↦ f (v_I r j)) (fun r j ↦ f (v_II r j))
        col_I col_II rowCol leftInit (f ∘ lamNext) bendTop
  | 0, _, _, _, _, _, _, _, _, _, _, leftInit, _, bendTop => by
    simp only [lowerLayersWeight_zero]; split_ifs <;> simp
  | p' + 1, k, L_I, L_II, u, u_top, v_I, v_II, col_I, col_II, rowCol, leftInit,
      lamNext, bendTop => by
    rw [lowerLayersWeight_succ, lowerLayersWeight_succ, map_sum]
    refine Finset.sum_congr rfl fun bendPrev _ ↦ ?_
    have ih := lowerLayersWeight_map_trigR f q p' (fun r ↦ k r.castSucc)
      (fun r ↦ L_I r.castSucc) (fun r ↦ L_II r.castSucc) (fun r ↦ u r.castSucc)
      (u (Fin.last p')) (fun r ↦ v_I r.castSucc) (fun r ↦ v_II r.castSucc)
      (fun r ↦ col_I r.castSucc) (fun r ↦ col_II r.castSucc) (fun r ↦ rowCol r.castSucc)
      leftInit (lamNext + ∑ j : Fin (L_I (Fin.last p')), Pi.single (col_I (Fin.last p') j) 0)
      bendPrev
    have hlg := layerGrid_map_trigR f q (u (Fin.last p'))
      (mergedVarFin (v_I (Fin.last p')) u_top (v_II (Fin.last p')))
      (lamNext + ∑ j : Fin (L_I (Fin.last p')), Pi.single (col_I (Fin.last p') j) 0)
      bendPrev (fun _ ↦ rowCol (Fin.last p')) (fun _ ↦ rowCol (Fin.last p'))
      (mergedVarFin (col_I (Fin.last p')) bendTop (col_II (Fin.last p')))
    rw [map_mul, ih, hlg]
    simp only [Function.comp_def, Pi.single_zero, Finset.sum_const_zero, add_zero]
    congr 2; ext idx; simp only [mergedVarFin_def]; split_ifs <;> rfl

private theorem perm_fin_induction_trig {n : ℕ} {P : Equiv.Perm (Fin n) → Prop}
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

theorem psiTrig_lam_indep {m : ℕ} (q : K) (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) (lam : Fin (m + 2) → K) :
    multiLayerPsi (trigR (K := K) q) 0 k L_I L_II L_top u v_I v_II v_top I lam =
      psiTrig q k L_I L_II L_top u v_I v_II v_top I := by
  rw [multiLayerPsi_def, psiTrig_def, multiLayerPsi_def, multiLayerPsiColor_def,
    multiLayerPsiColor_def]
  refine Finset.sum_congr rfl fun _ _ ↦ congrArg₂ (· * ·)
    (lowerLayersWeight_trigR_lam _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (layerGrid_trigR_lam _ _ _ _ _ _ _ _ _)

/-- Transport of `psiTrig` along any ring homomorphism `f : R →+* S`. -/
theorem psiTrig_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (q : R)
    (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L_top : ℕ)
    (u : (p : Fin (m + 1)) → Fin (k p) → R)
    (v_I : (r : Fin m) → Fin (L_I r) → R) (v_II : (r : Fin m) → Fin (L_II r) → R)
    (v_top : Fin L_top → R) (I : Fin (m + 1) → Finset ℕ) :
    f (psiTrig q k L_I L_II L_top u v_I v_II v_top I) =
      psiTrig (f q) k L_I L_II L_top (fun p a ↦ f (u p a)) (fun r j ↦ f (v_I r j))
        (fun r j ↦ f (v_II r j)) (f ∘ v_top) I := by
  rw [psiTrig_def, psiTrig_def, multiLayerPsi_def, multiLayerPsi_def,
    multiLayerPsiColor_def, multiLayerPsiColor_def, map_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [map_mul, lowerLayersWeight_map_trigR, layerGrid_map_trigR]
  have hz : f ∘ (0 : Fin (m + 2) → R) = (0 : Fin (m + 2) → S) := funext fun _ ↦ map_zero f
  rw [hz]; rfl

/-- Case B rightmost-column freezing for `psiTrig` (Proposition 2.7 (4)). -/
theorem psiTrig_caseB {m : ℕ} (q : K) (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ) (L' : ℕ)
    (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin (L' + 1) → K) (I : Fin (m + 1) → Finset ℕ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hnot : topRightCoord L_I (L' + 1) ∉ I (Fin.last m)) :
    psiTrig q k L_I L_II (L' + 1) u v_I v_II v_top I =
      (∏ a : Fin (k (Fin.last m)), (u (Fin.last m) a - q * v_top (Fin.last L'))) *
        psiTrig q k L_I L_II L' u v_I v_II (Fin.init v_top) (caseBLabel L_I (L' + 1) I) := by
  rw [psiTrig_def, multiLayerPsi_caseB (isIceVertex_trigR (m + 2) q) k L_I L_II L' u v_I v_II
    v_top I 0 hI hnot, psiTrig_def]
  congr 1; exact Finset.prod_congr rfl fun _ _ ↦ trigR_apply_same _ _ _ _ _

/-- Case A hook-freezing recursion for `psiTrig` with `m = m' + 1` layers (Proposition 2.7 (3)). -/
theorem psiTrig_caseA_succ {m' : ℕ} (q : K) (k : Fin (m' + 2) → ℕ) (k' : ℕ)
    (hk : k (Fin.last (m' + 1)) = k' + 1) (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ)
    (u : (p : Fin (m' + 2)) → Fin (k p) → K) (v_I : (r : Fin (m' + 1)) → Fin (L_I r) → K)
    (v_II : (r : Fin (m' + 1)) → Fin (L_II r) → K) (v_top : Fin (L' + 1) → K)
    (I : Fin (m' + 2) → Finset ℕ) (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1)))
    (hv : q * v_top (Fin.last L') = u (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')))
    (uNew : (p : Fin (m' + 2)) → Fin (caseAK k p) → K)
    (huNew_last : ∀ (a : Fin (caseAK k (Fin.last (m' + 1))))
      (b : Fin (k (Fin.last (m' + 1)))),
      a.1 = b.1 → uNew (Fin.last (m' + 1)) a = u (Fin.last (m' + 1)) b)
    (huNew_cast : ∀ (r : Fin (m' + 1)) (a : Fin (caseAK k r.castSucc)) (b : Fin (k r.castSucc)),
      a.1 = b.1 → uNew r.castSucc a = u r.castSucc b)
    (v_IINew : (r : Fin (m' + 1)) → Fin (caseAL_II L_II r) → K)
    (hvII_last : ∀ (idx : Fin (caseAL_II L_II (Fin.last m')))
      (idx' : Fin (L_II (Fin.last m') + 1)), idx.1 = idx'.1 →
      v_IINew (Fin.last m') idx = Fin.cons (α := fun _ ↦ K)
        (u (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) (v_II (Fin.last m')) idx')
    (hvII_cast : ∀ (r : Fin m') (idx : Fin (caseAL_II L_II r.castSucc))
      (idx' : Fin (L_II r.castSucc)), idx.1 = idx'.1 →
      v_IINew r.castSucc idx = v_II r.castSucc idx') :
    let zM : Fin (k' + 1) → K := u (Fin.last (m' + 1)) ∘ Fin.cast hk.symm
    psiTrig q k L_I L_II (L' + 1) u v_I v_II v_top I =
      (1 - q) * zM (Fin.last k') *
        (∏ j : Fin L', (zM (Fin.last k') - v_top j.castSucc)) *
        (∏ a : Fin k', (q * zM a.castSucc - zM (Fin.last k'))) *
        psiTrig q (caseAK k) L_I (caseAL_II L_II) L' uNew v_I v_IINew (Fin.init v_top)
          (caseALabel L_I (L' + 1) I) := by
  dsimp only
  have hc : colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')) ≠
      Fin.last (m' + 2) := by
    rw [topSiteCoord_last_eq_topRightCoord_trig]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr (not_not.mpr hmem)
  have hlt : colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')) <
      Fin.last (m' + 2) := lt_of_le_of_ne (Fin.le_last _) hc
  have hvan : ∀ Λ' : Fin (m' + 3) → K,
      trigR q (u (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k')))
        (v_top (Fin.last L')) Λ' (Fin.last (m' + 2), Fin.last (m' + 2))
        (Fin.last (m' + 2), Fin.last (m' + 2)) = 0 := fun _ ↦ by
    rw [trigR_apply_same, ← hv, sub_self]
  rw [psiTrig_def, multiLayerPsi_caseA_succ (isIceVertex_trigR (m' + 3) q) k k' hk L_I L_II L'
    u v_I v_II v_top I 0 hI hmem hvan uNew huNew_last huNew_cast v_IINew hvII_last hvII_cast,
    psiTrig_def, trigR_apply_swap_gt _ _ _ _ hlt]
  simp_rw [trigR_apply_diag_lt q _ _ _ hlt, trigR_apply_diag_gt q _ _ _ hlt]
  dsimp [Function.comp_apply]
  have hP2 : (∏ a : Fin k', q * (u (Fin.last (m' + 1)) (Fin.cast hk.symm a.castSucc) -
      v_top (Fin.last L'))) =
      ∏ a : Fin k', (q * u (Fin.last (m' + 1)) (Fin.cast hk.symm a.castSucc) -
        u (Fin.last (m' + 1)) (Fin.cast hk.symm (Fin.last k'))) :=
    Finset.prod_congr rfl fun _ _ ↦ by rw [mul_sub, hv]
  rw [hP2]; ring

/-- Case A hook-freezing recursion for `psiTrig` with `m = 0` (`1` layer, $\mathfrak{gl}_2$). -/
theorem psiTrig_caseA_zero (q : K) (k : Fin 1 → ℕ) (k' : ℕ) (hk : k 0 = k' + 1) (L' : ℕ)
    (u : (p : Fin 1) → Fin (k p) → K) (v_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ)
    (hI : IsFodaManabeLabel k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) I)
    (hmem : L' + 1 ∈ I 0)
    (hv : q * v_top (Fin.last L') = u 0 (Fin.cast hk.symm (Fin.last k')))
    (uNew : (p : Fin 1) → Fin ((fun _ : Fin 1 ↦ k 0 - 1) p) → K)
    (huNew : ∀ (a : Fin (k 0 - 1)) (b : Fin (k 0)), a.1 = b.1 → uNew 0 a = u 0 b) :
    let zM : Fin (k' + 1) → K := u 0 ∘ Fin.cast hk.symm
    psiTrig q k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) u
        (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) v_top I =
      (1 - q) * zM (Fin.last k') *
        (∏ j : Fin L', (zM (Fin.last k') - v_top j.castSucc)) *
        (∏ a : Fin k', (q * zM a.castSucc - zM (Fin.last k'))) *
        psiTrig q (fun _ ↦ k 0 - 1) (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) L' uNew
          (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (Fin.init v_top)
          (caseALabelZero (L' + 1) I) := by
  dsimp only
  have hmem' : topRightCoord (fun r ↦ Fin.elim0 r) (L' + 1) ∈ I (Fin.last 0) := by
    simpa [topRightCoord_def] using hmem
  have hc : colorOfLabel (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) I
      (topSiteCoord (fun r ↦ Fin.elim0 r) (Fin.last L')) ≠ (1 : Fin 2) := by
    rw [topSiteCoord_last_eq_topRightCoord_trig]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr (not_not.mpr hmem')
  have hlt : colorOfLabel (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) I
      (topSiteCoord (fun r ↦ Fin.elim0 r) (Fin.last L')) < (1 : Fin 2) :=
    lt_of_le_of_ne (Fin.le_last _) hc
  have hvan : ∀ Λ' : Fin 2 → K, trigR q (u 0 (Fin.cast hk.symm (Fin.last k')))
      (v_top (Fin.last L')) Λ' (1, 1) (1, 1) = 0 := fun _ ↦ by
    rw [trigR_apply_same, ← hv, sub_self]
  rw [psiTrig_def, multiLayerPsi_caseA_zero (isIceVertex_trigR 2 q) k k' hk L' u v_top I 0 hI
    hmem hvan uNew huNew, psiTrig_def, trigR_apply_swap_gt _ _ _ _ hlt]
  simp_rw [trigR_apply_diag_lt (N := 2) q _ _ _ hlt, trigR_apply_diag_gt (N := 2) q _ _ _ hlt]
  dsimp [Function.comp_apply]
  have hP2 : (∏ a : Fin k', q * (u 0 (Fin.cast hk.symm a.castSucc) - v_top (Fin.last L'))) =
      ∏ a : Fin k', (q * u 0 (Fin.cast hk.symm a.castSucc) -
        u 0 (Fin.cast hk.symm (Fin.last k'))) :=
    Finset.prod_congr rfl fun _ _ ↦ by rw [mul_sub, hv]
  rw [hP2]; ring

/-- Initial-condition reduction for `psiTrig` with `m = m' + 1` layers (Proposition 2.7 (5)). -/
theorem psiTrig_initCond {m' : ℕ} (q : K) (k : Fin (m' + 2) → ℕ) (hk : k (Fin.last (m' + 1)) = 1)
    (L_I L_II : Fin (m' + 1) → ℕ) (L' : ℕ) (u : (p : Fin (m' + 2)) → Fin (k p) → K)
    (v_I : (r : Fin (m' + 1)) → Fin (L_I r) → K) (v_II : (r : Fin (m' + 1)) → Fin (L_II r) → K)
    (v_top : Fin (L' + 1) → K) (I : Fin (m' + 2) → Finset ℕ)
    (hI : IsFodaManabeLabel k L_I L_II (L' + 1) I)
    (hmem : topRightCoord L_I (L' + 1) ∈ I (Fin.last (m' + 1))) :
    let a0 : Fin (k (Fin.last (m' + 1))) := Fin.cast hk.symm 0
    psiTrig q k L_I L_II (L' + 1) u v_I v_II v_top I =
      (1 - q) * u (Fin.last (m' + 1)) a0 *
        (∏ j : Fin L', (u (Fin.last (m' + 1)) a0 - v_top j.castSucc)) *
        psiTrig q (initK k) (initL_I L_I) (initL_II L_II) (initL_top L_I L_II)
          (fun r a ↦ u r.castSucc (Fin.cast (initK_apply k r) a))
          (fun r j ↦ v_I r.castSucc (Fin.cast (initL_I_apply L_I r) j))
          (fun r j ↦ v_II r.castSucc (Fin.cast (initL_II_apply L_II r) j))
          (mergedVarFin (v_I (Fin.last m')) (fun _ : Fin 1 ↦ u (Fin.last (m' + 1)) a0)
            (v_II (Fin.last m')) ∘ Fin.cast (initL_top_def L_I L_II))
          (initCondLabel L_I (L' + 1) I) := by
  dsimp only
  have hc : colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')) ≠
      Fin.last (m' + 2) := by
    rw [topSiteCoord_last_eq_topRightCoord_trig]
    exact (colorOfLabel_topRightCoord_eq_last_iff (Nat.succ_pos L') hI).not.mpr (not_not.mpr hmem)
  have hlt : colorOfLabel L_I L_II (L' + 1) I (topSiteCoord L_I (Fin.last L')) <
      Fin.last (m' + 2) := lt_of_le_of_ne (Fin.le_last _) hc
  rw [psiTrig_def, multiLayerPsi_initCond (isIceVertex_trigR (m' + 3) q) k hk L_I L_II L' u
    v_I v_II v_top I 0 hI hmem, restrictR_trigR, psiTrig_lam_indep,
    trigR_apply_swap_gt _ _ _ _ hlt]
  simp_rw [trigR_apply_diag_lt q _ _ _ hlt]; ring

/-- Initial-condition evaluation for `psiTrig` with `m = 0` (`1` layer) and `k 0 = 1`. -/
theorem psiTrig_zero_initCond (q : K) (k : Fin 1 → ℕ) (hk : k 0 = 1) (L' : ℕ)
    (u : (p : Fin 1) → Fin (k p) → K) (v_top : Fin (L' + 1) → K) (I : Fin 1 → Finset ℕ)
    (hI : IsFodaManabeLabel k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) I)
    (hmem : L' + 1 ∈ I 0) :
    let a0 : Fin (k 0) := Fin.cast hk.symm 0
    psiTrig q k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (L' + 1) u
        (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) v_top I =
      (1 - q) * u 0 a0 * ∏ j : Fin L', (u 0 a0 - v_top j.castSucc) := by
  dsimp only
  rw [psiTrig_def, multiLayerPsi_zero_initCond (isIceVertex_trigR 2 q) k hk L' u v_top I 0 hI hmem,
    trigR_apply_swap_gt _ _ _ _ Fin.zero_lt_one]
  simp_rw [trigR_apply_diag_lt (N := 2) q _ _ _ Fin.zero_lt_one]; ring

/-- Empty-top-layer reduction for `psiTrig` with `m = m' + 1` layers and `L_top = 0`. -/
theorem psiTrig_topZero {m' : ℕ} (q : K) (k : Fin (m' + 2) → ℕ) (L_I L_II : Fin (m' + 1) → ℕ)
    (u : (p : Fin (m' + 2)) → Fin (k p) → K) (v_I : (r : Fin (m' + 1)) → Fin (L_I r) → K)
    (v_II : (r : Fin (m' + 1)) → Fin (L_II r) → K) (v_top : Fin 0 → K)
    (I : Fin (m' + 2) → Finset ℕ) (hI : IsFodaManabeLabel k L_I L_II 0 I) :
    psiTrig q k L_I L_II 0 u v_I v_II v_top I =
      psiTrig q (initK k) (initL_I L_I) (initL_II L_II) (topZeroL_top L_I L_II)
        (fun r a ↦ u r.castSucc (Fin.cast (initK_apply k r) a))
        (fun r j ↦ v_I r.castSucc (Fin.cast (initL_I_apply L_I r) j))
        (fun r j ↦ v_II r.castSucc (Fin.cast (initL_II_apply L_II r) j))
        (mergedVarFin (v_I (Fin.last m')) Fin.elim0 (v_II (Fin.last m')) ∘
          Fin.cast (topZeroL_top_def L_I L_II))
        (topZeroLabel I) := by
  rw [psiTrig_def, multiLayerPsi_topZero (isIceVertex_trigR (m' + 3) q) k L_I L_II u v_I v_II
    v_top I 0 hI, restrictR_trigR, psiTrig_lam_indep]

/-- Empty-top-layer evaluation for `psiTrig` with `m = 0` (`1` layer) and `L_top = 0`. -/
theorem psiTrig_zero_topZero (q : K) (k : Fin 1 → ℕ) (u : (p : Fin 1) → Fin (k p) → K)
    (v_top : Fin 0 → K) (I : Fin 1 → Finset ℕ)
    (hI : IsFodaManabeLabel k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) 0 I) :
    psiTrig q k (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) 0 u
      (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) v_top I = 1 := by
  rw [psiTrig_def, multiLayerPsi_zero_topZero k u v_top I 0 hI]

/-- Unconditional adjacent transposition symmetry in `u (Fin.last m)` for `psiTrig` over any
commutative ring `K` (proved via the monic-linear polynomial cancellation trick). -/
theorem psiTrig_swap_top {m : ℕ} (q : K) (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L_top : ℕ) (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ)
    (a : Fin (k (Fin.last m))) (ha : a.1 + 1 < k (Fin.last m)) :
    let j : Fin (k (Fin.last m)) := ⟨a.1 + 1, ha⟩
    psiTrig q k L_I L_II L_top (Function.update u (Fin.last m) (u (Fin.last m) ∘ Equiv.swap a j))
        v_I v_II v_top I =
      psiTrig q k L_I L_II L_top u v_I v_II v_top I := by
  dsimp only
  let j : Fin (k (Fin.last m)) := ⟨a.1 + 1, ha⟩
  have haj : a ≠ j := Fin.ne_of_val_ne (by simp [j])
  let uPoly : (p : Fin (m + 1)) → Fin (k p) → Polynomial K :=
    Function.update (fun p i ↦ Polynomial.C (u p i)) (Fin.last m)
      (Function.update (fun i ↦ Polynomial.C (u (Fin.last m) i)) a Polynomial.X)
  let uPolySwapped :=
    Function.update uPoly (Fin.last m) (uPoly (Fin.last m) ∘ Equiv.swap a j)
  have hswap := multiLayerPsi_swap_top (R := trigR (K := Polynomial K) (Polynomial.C q)) (γ := 0)
    (fun z₁ z₂ ↦ z₁ - Polynomial.C q * z₂) (isIceVertex_trigR (m + 2) (Polynomial.C q))
    ((satisfiesDYBE_trigR (K := Polynomial K) (m + 2) (Polynomial.C q) 0).satisfiesDYBEAt
      (fun _ ↦ True))
    (fun _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trigR_apply_same _ _ _ _ _) k L_I L_II L_top uPoly
    (fun r idx ↦ Polynomial.C (v_I r idx)) (fun r idx ↦ Polynomial.C (v_II r idx))
    (Polynomial.C ∘ v_top) I 0 trivial a ha
  dsimp only at hswap
  have hlin : uPoly (Fin.last m) a - Polynomial.C q * uPoly (Fin.last m) j =
      Polynomial.X - Polynomial.C (q * u (Fin.last m) j) := by
    have hupa : uPoly (Fin.last m) a = Polynomial.X := by simp [uPoly]
    have hupj : uPoly (Fin.last m) j = Polynomial.C (u (Fin.last m) j) := by
      simp [uPoly, Function.update_of_ne haj.symm]
    rw [hupa, hupj, map_mul]
  rw [hlin, mul_comm (multiLayerPsi _ _ _ _ _ _ uPolySwapped _ _ _ _ _)] at hswap
  have hpoly : psiTrig (Polynomial.C q) k L_I L_II L_top uPoly
        (fun r idx ↦ Polynomial.C (v_I r idx)) (fun r idx ↦ Polynomial.C (v_II r idx))
        (Polynomial.C ∘ v_top) I =
      psiTrig (Polynomial.C q) k L_I L_II L_top uPolySwapped
        (fun r idx ↦ Polynomial.C (v_I r idx)) (fun r idx ↦ Polynomial.C (v_II r idx))
        (Polynomial.C ∘ v_top) I :=
    (Polynomial.monic_X_sub_C (q * u (Fin.last m) j)).isRegular.left hswap
  have hev := congrArg (Polynomial.evalRingHom (u (Fin.last m) a)) hpoly
  rw [psiTrig_map, psiTrig_map] at hev
  have hu1 : (fun p i ↦ Polynomial.evalRingHom (u (Fin.last m) a) (uPoly p i)) = u := by
    ext p i; by_cases hp : p = Fin.last m
    · subst hp; by_cases hi : i = a <;> simp [uPoly, hi]
    · simp [uPoly, hp]
  have hu2 : (fun p i ↦ Polynomial.evalRingHom (u (Fin.last m) a) (uPolySwapped p i)) =
      Function.update u (Fin.last m) (u (Fin.last m) ∘ Equiv.swap a j) := by
    ext p i; by_cases hp : p = Fin.last m
    · subst hp
      simp only [uPolySwapped, Function.update_self, Function.comp_apply,
        Polynomial.coe_evalRingHom]
      by_cases hi : Equiv.swap a j i = a <;> simp [uPoly, hi]
    · simp [uPolySwapped, uPoly, hp]
  have hvI : (fun r idx ↦ Polynomial.evalRingHom (u (Fin.last m) a) (Polynomial.C (v_I r idx))) =
      v_I := funext fun r ↦ funext fun idx ↦ by simp
  have hvII : (fun r idx ↦ Polynomial.evalRingHom (u (Fin.last m) a)
      (Polynomial.C (v_II r idx))) = v_II := funext fun r ↦ funext fun idx ↦ by simp
  have hvTop : Polynomial.evalRingHom (u (Fin.last m) a) ∘ (Polynomial.C ∘ v_top) = v_top :=
    funext fun idx ↦ by simp
  have hq : Polynomial.evalRingHom (u (Fin.last m) a) (Polynomial.C q) = q := by simp
  rw [hq, hu1, hu2, hvI, hvII, hvTop] at hev; exact hev.symm

/-- Unconditional permutation symmetry in `u (Fin.last m)` for `psiTrig` over any commutative
ring `K` (Proposition 2.7 (2)). -/
theorem psiTrig_perm_top {m : ℕ} (q : K) (k : Fin (m + 1) → ℕ) (L_I L_II : Fin m → ℕ)
    (L_top : ℕ) (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ)
    (σ : Equiv.Perm (Fin (k (Fin.last m)))) :
    psiTrig q k L_I L_II L_top (Function.update u (Fin.last m) (u (Fin.last m) ∘ σ))
        v_I v_II v_top I =
      psiTrig q k L_I L_II L_top u v_I v_II v_top I := by
  have hgen : ∀ τ : Equiv.Perm (Fin (k (Fin.last m))), ∀ uTop : Fin (k (Fin.last m)) → K,
      psiTrig q k L_I L_II L_top (Function.update u (Fin.last m) (uTop ∘ τ)) v_I v_II v_top I =
        psiTrig q k L_I L_II L_top (Function.update u (Fin.last m) uTop) v_I v_II v_top I := by
    refine perm_fin_induction_trig (fun _ ↦ rfl) (fun τ₁ τ₂ h₁ h₂ uTop ↦ ?_)
      (fun a ha uTop ↦ ?_)
    · exact (h₂ (uTop ∘ τ₁)).trans (h₁ uTop)
    · have hs := psiTrig_swap_top q k L_I L_II L_top (Function.update u (Fin.last m) uTop)
        v_I v_II v_top I a ha
      dsimp only at hs; rwa [Function.update_self, Function.update_idem] at hs
  simpa [Function.update_eq_self] using hgen σ (u (Fin.last m))

end PsiTrig

/-! ### 3. Extended trigonometric weight function $W$ (Definition 2.8, eq. (19)) -/

section WTrig

/-- Single-layer trigonometric factor of the extended weight function (Definition 2.8, eq. (19)),
evaluated for a permuted layer vector `u_p : Fin k_p → K`, vertical spectral vector
`y_p : Fin L_p → K`, and 1-indexed split positions `pos : Fin k_p → ℕ`. -/
def trigLayerWeight {K : Type*} [Field K] (q : K) {k_p L_p : ℕ}
    (u_p : Fin k_p → K) (y_p : Fin L_p → K) (pos : Fin k_p → ℕ) : K :=
  (∏ a : Fin k_p,
    (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ i.1 + 1 < pos a), (u_p a - y_p i)) *
      ((1 - q) * u_p a) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ pos a < i.1 + 1), (u_p a - q * y_p i))) *
  (∏ a : Fin k_p, ∏ b : Fin k_p,
    if a < b then (q * u_p a - u_p b) / (u_p a - u_p b) else 1)

theorem trigLayerWeight_def {K : Type*} [Field K] (q : K) {k_p L_p : ℕ}
    (u_p : Fin k_p → K) (y_p : Fin L_p → K) (pos : Fin k_p → ℕ) :
    trigLayerWeight q u_p y_p pos =
      (∏ a : Fin k_p,
        (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ i.1 + 1 < pos a), (u_p a - y_p i)) *
          ((1 - q) * u_p a) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin L_p ↦ pos a < i.1 + 1), (u_p a - q * y_p i))) *
      (∏ a : Fin k_p, ∏ b : Fin k_p,
        if a < b then (q * u_p a - u_p b) / (u_p a - u_p b) else 1) := by rfl

/-- Extended trigonometric weight function $W$ (Definition 2.8, eq. (19)).

Formalization note on source conventions (see `README.md` `## Formalization Notes`): Section 2.2
defines $\widetilde{\boldsymbol{I}}^{(p)}$ already squeezed into
$\{1, \dots, k_{p+1} + L_p^{\mathrm{I}} + L_p^{\mathrm{II}}\}$ without lower-layer offsets, so
the lower-layer (`r : Fin m`) bounds use `elemTildeI` directly without double-subtracting
`leftOffset L_I r.castSucc`, while the top layer (`Fin.last m`) subtracts
`leftOffset L_I (Fin.last m)`. In addition, `(1 - q) * u^{(r)}_{\sigma_r(a)}` at line 1161 is a
single factor per `a` outside the `i`-product, matching line 1175 on the top layer. -/
noncomputable def W_trig {K : Type*} [Field K] {m : ℕ} (q : K) (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) : K :=
  ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
    (∏ r : Fin m,
      trigLayerWeight q (u r.castSucc ∘ σ r.castSucc)
        (mergedVarFin (v_I r) (u r.succ ∘ σ r.succ) (v_II r))
        (elemTildeI L_I L_II L_top I r)) *
    trigLayerWeight q (u (Fin.last m) ∘ σ (Fin.last m)) v_top
      (fun a ↦ elemI I (Fin.last m) a - leftOffset L_I (Fin.last m))

theorem W_trig_def {K : Type*} [Field K] {m : ℕ} (q : K) (k : Fin (m + 1) → ℕ)
    (L_I L_II : Fin m → ℕ) (L_top : ℕ) (u : (p : Fin (m + 1)) → Fin (k p) → K)
    (v_I : (r : Fin m) → Fin (L_I r) → K) (v_II : (r : Fin m) → Fin (L_II r) → K)
    (v_top : Fin L_top → K) (I : Fin (m + 1) → Finset ℕ) :
    W_trig q k L_I L_II L_top u v_I v_II v_top I =
      ∑ σ : (p : Fin (m + 1)) → Equiv.Perm (Fin (k p)),
        (∏ r : Fin m,
          trigLayerWeight q (u r.castSucc ∘ σ r.castSucc)
            (mergedVarFin (v_I r) (u r.succ ∘ σ r.succ) (v_II r))
            (elemTildeI L_I L_II L_top I r)) *
        trigLayerWeight q (u (Fin.last m) ∘ σ (Fin.last m)) v_top
          (fun a ↦ elemI I (Fin.last m) a - leftOffset L_I (Fin.last m)) := by rfl

end WTrig

end Papers.arxiv_2412_13561
