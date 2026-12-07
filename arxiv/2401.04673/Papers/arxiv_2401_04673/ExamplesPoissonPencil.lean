module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Blaszak, Krzysztof Marciniak,
   "Algebraic curves as a source of separable multi-Hamiltonian systems", arXiv:2401.04673 (v2),
   https://arxiv.org/abs/2401.04673, DOI: https://doi.org/10.46298/ocnmp.12861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04673.ExampleFour

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Poisson Compatibility and Pencils for Examples 3 and 4

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Jacobi identity and mutual Poisson compatibility (Poisson pencil property) for the Section 5
Stäckel examples in Błaszak–Marciniak (`arXiv:2401.04673v2`), covering Example 3
and Example 4.

## Main declarations

- **Example 3 Poisson pencil**:
  `ex3_pencil_isPoissonOperatorField`, `ex3Pi1_isPoissonOperatorField`,
  `ex3Pi2_isPoissonOperatorField`.
- **Example 4 Poisson pencil**:
  `ex4_pencil_jacobiator_eq_zero`, `ex4Pi1_jacobiator_eq_zero`.

## Source correspondence

From `main.tex` (`arXiv:2401.04673v2`):
- Section 5, Example 3: every linear combination
  $c_0 \pi_0 + c_1 \pi_1 + c_2 \pi_2$ is a Poisson operator field on $\mathbb{R}^6$, so
  $(\pi_0, \pi_1, \pi_2)$ form a compatible Poisson pencil.
- Section 5, Example 4: every linear combination $c_0 \pi_0 + c_1 \pi_1$ satisfies
  the Jacobi identity away from $x_1 = 0$, so $(\pi_0, \pi_1)$ form a compatible Poisson pencil on
  $\{\xi \in \mathbb{R}^6 \mid x_1 \neq 0\}$.
-/

public section

namespace Papers.arxiv_2401_04673

open Dynamics

/-! ### Private polynomial and rational partial-derivative helpers on `Fin n → ℝ` -/

section PolyDerivHelpers

private lemma partialDeriv_coord_eq_ite {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, partialDeriv_coord_self]
  · simp only [hij, ↓reduceIte, partialDeriv_coord_of_ne hij]

private lemma partialDeriv_coord_sq {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ (y j) ^ 2) x = if i = j then 2 * x j else 0 := by
  have hfn : (fun y : Fin n → ℝ ↦ (y j) ^ 2) = fun y ↦ y j * y j := funext fun y ↦ sq (y j)
  rw [hfn, partialDeriv_mul i (by fun_prop) (by fun_prop), partialDeriv_coord_eq_ite]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; ring
  · simp only [hij, ↓reduceIte, zero_mul, mul_zero, add_zero]

private lemma partialDeriv_coord_cube {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ (y j) ^ 3) x =
      if i = j then 3 * (x j) ^ 2 else 0 := by
  have hfn : (fun y : Fin n → ℝ ↦ (y j) ^ 3) = fun y ↦ y j * (y j) ^ 2 :=
    funext fun y ↦ by ring
  rw [hfn, partialDeriv_mul i (by fun_prop) (by fun_prop), partialDeriv_coord_eq_ite,
    partialDeriv_coord_sq]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; ring
  · simp only [hij, ↓reduceIte, zero_mul, mul_zero, add_zero]

private lemma partialDeriv_coord_pow4 {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv i (fun y : Fin n → ℝ ↦ (y j) ^ 4) x =
      if i = j then 4 * (x j) ^ 3 else 0 := by
  have hfn : (fun y : Fin n → ℝ ↦ (y j) ^ 4) = fun y ↦ y j * (y j) ^ 3 :=
    funext fun y ↦ by ring
  rw [hfn, partialDeriv_mul i (by fun_prop) (by fun_prop), partialDeriv_coord_eq_ite,
    partialDeriv_coord_cube]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; ring
  · simp only [hij, ↓reduceIte, zero_mul, mul_zero, add_zero]

private lemma partialDeriv_div_coord0 {n : ℕ} [NeZero n] {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (i : Fin n) (hf : DifferentiableAt ℝ f x) (hx₀ : x 0 ≠ 0) :
    partialDeriv i (fun y : Fin n → ℝ ↦ f y / y 0) x =
      (partialDeriv i f x * x 0 - f x * if i = 0 then 1 else 0) / (x 0) ^ 2 := by
  rw [partialDeriv_div i hf (by fun_prop) hx₀, partialDeriv_coord_eq_ite]

private lemma differentiableAt_fun_div {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  simpa only [div_eq_mul_inv] using DifferentiableAt.fun_mul hf (DifferentiableAt.fun_inv hg hgx)

private lemma differentiableAt_div_coord0 {n : ℕ} [NeZero n] {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) (hx₀ : x 0 ≠ 0) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ f y / y 0) x :=
  differentiableAt_fun_div hf (by fun_prop) hx₀

private lemma differentiableAt_div_sq0 {n : ℕ} [NeZero n] {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) (hx₀ : x 0 ≠ 0) :
    DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ f y / (y 0) ^ 2) x :=
  differentiableAt_fun_div hf (by fun_prop) (pow_ne_zero 2 hx₀)

private lemma partialDeriv_div_sq0 {n : ℕ} [NeZero n] {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (i : Fin n) (hf : DifferentiableAt ℝ f x) (hx₀ : x 0 ≠ 0) :
    partialDeriv i (fun y : Fin n → ℝ ↦ f y / (y 0) ^ 2) x =
      (partialDeriv i f x * (x 0) ^ 2 - f x * if i = 0 then 2 * x 0 else 0) / (x 0) ^ 4 := by
  rw [partialDeriv_div i hf (by fun_prop) (pow_ne_zero 2 hx₀), partialDeriv_coord_sq, ← pow_mul]

end PolyDerivHelpers

/-! ### Jacobi identity and Poisson compatibility for Examples 3 and 4 -/

section PoissonCompatibility

private noncomputable def schoutenEntry {d : ℕ}
    (J : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (i j k : Fin d) : ℝ :=
  ∑ l : Fin d,
    (J x i l * partialDeriv l (fun y ↦ J y j k) x +
      J x j l * partialDeriv l (fun y ↦ J y k i) x +
      J x k l * partialDeriv l (fun y ↦ J y i j) x)

private lemma schoutenEntry_cyclic {d : ℕ} (J : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) (i j k : Fin d) :
    schoutenEntry J x i j k = schoutenEntry J x j k i := by
  refine Finset.sum_congr rfl fun l _ ↦ by ring

private lemma schoutenEntry_swap12 {d : ℕ} {J : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hskew : ∀ y, (J y).transpose = -J y) (x : Fin d → ℝ) (i j k : Fin d) :
    schoutenEntry J x j i k = -schoutenEntry J x i j k := by
  have hanti : ∀ y a b, J y b a = -J y a b := fun y a b ↦ by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun (hskew y) a) b
  have hderiv : ∀ l a b, partialDeriv l (fun y ↦ J y b a) x =
      -partialDeriv l (fun y ↦ J y a b) x := fun l a b ↦ by
    rw [show (fun y ↦ J y b a) = fun y ↦ -J y a b from funext fun y ↦ hanti y a b,
      partialDeriv_neg]
  simp only [schoutenEntry, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hderiv l k i, hderiv l j k, hderiv l i j]
  ring

private lemma schoutenEntry_eq_zero_of_lt {d : ℕ} {J : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hskew : ∀ y, (J y).transpose = -J y) {x : Fin d → ℝ}
    (hlt : ∀ a b c : Fin d, a < b → b < c → schoutenEntry J x a b c = 0)
    (i j k : Fin d) : schoutenEntry J x i j k = 0 := by
  have hdiag : ∀ a b : Fin d, schoutenEntry J x a a b = 0 := fun a b ↦ by
    have hs := schoutenEntry_swap12 hskew x a a b; linarith
  by_cases hij : i = j
  · subst hij; exact hdiag i k
  · by_cases hjk : j = k
    · subst hjk; rw [schoutenEntry_cyclic]; exact hdiag j i
    · by_cases hik : i = k
      · subst hik; rw [schoutenEntry_cyclic, schoutenEntry_cyclic]; exact hdiag i j
      · rcases lt_or_gt_of_ne hij with hij_lt | hji_lt <;>
          rcases lt_or_gt_of_ne hjk with hjk_lt | hkj_lt <;>
          rcases lt_or_gt_of_ne hik with hik_lt | hki_lt
        · exact hlt i j k hij_lt hjk_lt
        · exact False.elim (lt_asymm (lt_trans hij_lt hjk_lt) hki_lt)
        · rw [schoutenEntry_cyclic, schoutenEntry_cyclic]
          have hs := schoutenEntry_swap12 hskew x i k j
          rw [hlt i k j hik_lt hkj_lt] at hs; linarith
        · rw [schoutenEntry_cyclic, schoutenEntry_cyclic]; exact hlt k i j hki_lt hij_lt
        · have hs := schoutenEntry_swap12 hskew x j i k
          rw [hlt j i k hji_lt hik_lt] at hs; linarith
        · rw [schoutenEntry_cyclic]; exact hlt j k i hjk_lt hki_lt
        · exact False.elim (lt_asymm (lt_trans hkj_lt hji_lt) hik_lt)
        · have hs := schoutenEntry_swap12 hskew x j i k
          rw [schoutenEntry_cyclic J x j i k, schoutenEntry_cyclic J x i k j,
            hlt k j i hkj_lt hji_lt] at hs
          linarith

private lemma noncanonicalBracket_nest_sub_const {d : ℕ}
    (J : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ)
    (hdiff : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ J y i j) x)
    {a b c : (Fin d → ℝ) → ℝ} (hb : ContDiff ℝ 2 b) (hc : ContDiff ℝ 2 c) :
    noncanonicalBracket J a (noncanonicalBracket J b c) x -
      noncanonicalBracket (fun _ ↦ J x) a (noncanonicalBracket (fun _ ↦ J x) b c) x =
      ∑ m : Fin d, ∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d,
        partialDeriv m a x * J x m l * partialDeriv l (fun y ↦ J y i j) x *
          partialDeriv i b x * partialDeriv j c x := by
  have hfn : ∀ K : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ,
      noncanonicalBracket K b c =
        fun y ↦ ∑ i : Fin d, ∑ j : Fin d, K y i j * (partialDeriv i b y * partialDeriv j c y) :=
    fun K ↦ funext fun y ↦ by
      simp only [noncanonicalBracket_apply, dotProduct, Matrix.mulVec, grad_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff_pd : ∀ (K : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
      (hK : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ K y i j) x) (l : Fin d),
      partialDeriv l (noncanonicalBracket K b c) x =
        ∑ i : Fin d, ∑ j : Fin d,
          (partialDeriv l (fun y ↦ K y i j) x * (partialDeriv i b x * partialDeriv j c x) +
            K x i j * (partialDeriv l (partialDeriv i b) x * partialDeriv j c x +
              partialDeriv i b x * partialDeriv l (partialDeriv j c) x)) := by
    intro K hK l
    have hterm : ∀ i j : Fin d, DifferentiableAt ℝ
        (fun y ↦ K y i j * (partialDeriv i b y * partialDeriv j c y)) x := fun i j ↦
      DifferentiableAt.fun_mul (hK i j)
        (DifferentiableAt.fun_mul (differentiableAt_partialDeriv hb.contDiffAt i)
          (differentiableAt_partialDeriv hc.contDiffAt j))
    rw [hfn K, partialDeriv_finset_sum Finset.univ l fun i _ ↦
      DifferentiableAt.fun_sum fun j _ ↦ hterm i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_finset_sum Finset.univ l fun j _ ↦ hterm i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDeriv_mul l (hK i j)
        (DifferentiableAt.fun_mul (differentiableAt_partialDeriv hb.contDiffAt i)
          (differentiableAt_partialDeriv hc.contDiffAt j)),
      partialDeriv_mul l (differentiableAt_partialDeriv hb.contDiffAt i)
        (differentiableAt_partialDeriv hc.contDiffAt j)]
  have hsub_pd : ∀ l : Fin d,
      partialDeriv l (noncanonicalBracket J b c) x -
        partialDeriv l (noncanonicalBracket (fun _ ↦ J x) b c) x =
        ∑ i : Fin d, ∑ j : Fin d,
          partialDeriv l (fun y ↦ J y i j) x * (partialDeriv i b x * partialDeriv j c x) := by
    intro l
    rw [hdiff_pd J hdiff l, hdiff_pd (fun _ ↦ J x) (fun _ _ ↦ differentiableAt_const _) l]
    simp only [partialDeriv_const, zero_mul, zero_add, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [noncanonicalBracket_apply, dotProduct, Matrix.mulVec, grad_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← mul_sub, ← mul_sub, hsub_pd l, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma jacobiator_eq_zero_of_schouten_lt {d : ℕ}
    {J : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {x : Fin d → ℝ}
    (hskew : ∀ y, (J y).transpose = -J y)
    (hdiff : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ J y i j) x)
    (hlt : ∀ a b c : Fin d, a < b → b < c → schoutenEntry J x a b c = 0)
    {f g h : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    jacobiator J f g h x = 0 := by
  have hconst := satisfiesJacobiIdentity_const_of_transpose_eq_neg (hskew x) f g h hf hg hh x
  have h1 := noncanonicalBracket_nest_sub_const J x hdiff hg hh (a := f)
  have h2 := noncanonicalBracket_nest_sub_const J x hdiff hh hf (a := g)
  have h3 := noncanonicalBracket_nest_sub_const J x hdiff hf hg (a := h)
  have hj : jacobiator J f g h x - jacobiator (fun _ ↦ J x) f g h x =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        partialDeriv i f x * partialDeriv j g x * partialDeriv k h x * schoutenEntry J x i j k := by
    have hdiff_eq : jacobiator J f g h x - jacobiator (fun _ ↦ J x) f g h x =
        (noncanonicalBracket J f (noncanonicalBracket J g h) x -
          noncanonicalBracket (fun _ ↦ J x) f (noncanonicalBracket (fun _ ↦ J x) g h) x) +
        (noncanonicalBracket J g (noncanonicalBracket J h f) x -
          noncanonicalBracket (fun _ ↦ J x) g (noncanonicalBracket (fun _ ↦ J x) h f) x) +
        (noncanonicalBracket J h (noncanonicalBracket J f g) x -
          noncanonicalBracket (fun _ ↦ J x) h (noncanonicalBracket (fun _ ↦ J x) f g) x) := by
      rw [jacobiator_apply, jacobiator_apply]; ring
    rw [hdiff_eq, h1, h2, h3]
    have hr1 : ∀ F : Fin d → Fin d → Fin d → Fin d → ℝ,
        (∑ m, ∑ l, ∑ i, ∑ j, F m l i j) = ∑ m, ∑ i, ∑ j, ∑ l, F m l i j := fun F ↦
      Finset.sum_congr rfl fun _ _ ↦
        (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
    have hr2 : ∀ F : Fin d → Fin d → Fin d → Fin d → ℝ,
        (∑ m, ∑ l, ∑ i, ∑ j, F m l i j) = ∑ j, ∑ m, ∑ i, ∑ l, F m l i j := fun F ↦
      (hr1 F).trans ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm)
    have hr3 : ∀ F : Fin d → Fin d → Fin d → Fin d → ℝ,
        (∑ m, ∑ l, ∑ i, ∑ j, F m l i j) = ∑ i, ∑ j, ∑ m, ∑ l, F m l i j := fun F ↦
      (hr1 F).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
    rw [hr1 (fun m l i j ↦ partialDeriv m f x * J x m l *
        partialDeriv l (fun y ↦ J y i j) x * partialDeriv i g x * partialDeriv j h x),
      hr2 (fun m l i j ↦ partialDeriv m g x * J x m l *
        partialDeriv l (fun y ↦ J y i j) x * partialDeriv i h x * partialDeriv j f x),
      hr3 (fun m l i j ↦ partialDeriv m h x * J x m l *
        partialDeriv l (fun y ↦ J y i j) x * partialDeriv i f x * partialDeriv j g x)]
    simp only [schoutenEntry, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hconst, sub_zero] at hj
  rw [hj]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun k _ ↦ by rw [schoutenEntry_eq_zero_of_lt hskew hlt i j k, mul_zero]

private lemma forall_fin6 {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i := by
  intro i; fin_cases i <;> assumption

private lemma forall_fin6_lt_lt {P : Fin 6 → Fin 6 → Fin 6 → Prop}
    (h012 : P 0 1 2) (h013 : P 0 1 3) (h014 : P 0 1 4) (h015 : P 0 1 5)
    (h023 : P 0 2 3) (h024 : P 0 2 4) (h025 : P 0 2 5)
    (h034 : P 0 3 4) (h035 : P 0 3 5) (h045 : P 0 4 5)
    (h123 : P 1 2 3) (h124 : P 1 2 4) (h125 : P 1 2 5)
    (h134 : P 1 3 4) (h135 : P 1 3 5) (h145 : P 1 4 5)
    (h234 : P 2 3 4) (h235 : P 2 3 5) (h245 : P 2 4 5)
    (h345 : P 3 4 5) :
    ∀ a b c : Fin 6, a < b → b < c → P a b c := by
  intro a b c hab hbc
  fin_cases a <;>
    (fin_cases b <;> first | exact absurd hab (by decide) |
      (fin_cases c <;> first | exact absurd hbc (by decide) | assumption))

private lemma ex3Vec1_0 (ξ : Fin 6 → ℝ) : ex3Vec1 ξ 0 = ξ 2 := by rw [ex3Vec1_apply]; rfl
private lemma ex3Vec1_1 (ξ : Fin 6 → ℝ) : ex3Vec1 ξ 1 = ξ 3 := by rw [ex3Vec1_apply]; rfl
private lemma ex3Vec1_2 (ξ : Fin 6 → ℝ) :
    ex3Vec1 ξ 2 = -3 * (ξ 0) ^ 2 - 1 / 2 * (ξ 1) ^ 2 + 2 * ξ 5 * ξ 0 + ξ 4 := by
  rw [ex3Vec1_apply]; rfl
private lemma ex3Vec1_3 (ξ : Fin 6 → ℝ) :
    ex3Vec1 ξ 3 = -ξ 0 * ξ 1 + 1 / 2 * ξ 5 * ξ 1 := by
  rw [ex3Vec1_apply]; rfl
private lemma ex3Vec1_4 (ξ : Fin 6 → ℝ) : ex3Vec1 ξ 4 = 0 := by rw [ex3Vec1_apply]; rfl
private lemma ex3Vec1_5 (ξ : Fin 6 → ℝ) : ex3Vec1 ξ 5 = 0 := by rw [ex3Vec1_apply]; rfl

private lemma ex3Vec2_0 (ξ : Fin 6 → ℝ) : ex3Vec2 ξ 0 = 1 / 2 * ξ 1 * ξ 3 := by
  rw [ex3Vec2_apply]; rfl
private lemma ex3Vec2_1 (ξ : Fin 6 → ℝ) : ex3Vec2 ξ 1 = 1 / 2 * ξ 1 * ξ 2 - ξ 0 * ξ 3 := by
  rw [ex3Vec2_apply]; rfl
private lemma ex3Vec2_2 (ξ : Fin 6 → ℝ) :
    ex3Vec2 ξ 2 = 1 / 2 * (ξ 3) ^ 2 - 1 / 2 * ξ 0 * (ξ 1) ^ 2 + 1 / 4 * ξ 5 * (ξ 1) ^ 2 := by
  rw [ex3Vec2_apply]; rfl
private lemma ex3Vec2_3 (ξ : Fin 6 → ℝ) :
    ex3Vec2 ξ 3 = -1 / 2 * ξ 2 * ξ 3 - 1 / 2 * (ξ 0) ^ 2 * ξ 1 - 1 / 4 * (ξ 1) ^ 3 +
      1 / 2 * ξ 5 * ξ 0 * ξ 1 + 1 / 2 * ξ 4 * ξ 1 := by
  rw [ex3Vec2_apply]; rfl
private lemma ex3Vec2_4 (ξ : Fin 6 → ℝ) : ex3Vec2 ξ 4 = 0 := by rw [ex3Vec2_apply]; rfl
private lemma ex3Vec2_5 (ξ : Fin 6 → ℝ) : ex3Vec2 ξ 5 = 0 := by rw [ex3Vec2_apply]; rfl

private noncomputable def ex3Vec1Partial (l : Fin 6) (ξ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![if l = 2 then 1 else 0,
    if l = 3 then 1 else 0,
    (if l = 0 then -6 * ξ 0 + 2 * ξ 5 else 0) + (if l = 1 then -ξ 1 else 0) +
      (if l = 4 then 1 else 0) + (if l = 5 then 2 * ξ 0 else 0),
    (if l = 0 then -ξ 1 else 0) + (if l = 1 then -ξ 0 + 1 / 2 * ξ 5 else 0) +
      (if l = 5 then 1 / 2 * ξ 1 else 0),
    0, 0]

private lemma ex3Vec1Partial_0 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex3Vec1Partial l ξ 0 = if l = 2 then 1 else 0 := rfl
private lemma ex3Vec1Partial_1 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex3Vec1Partial l ξ 1 = if l = 3 then 1 else 0 := rfl
private lemma ex3Vec1Partial_2 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex3Vec1Partial l ξ 2 =
      (if l = 0 then -6 * ξ 0 + 2 * ξ 5 else 0) + (if l = 1 then -ξ 1 else 0) +
        (if l = 4 then 1 else 0) + (if l = 5 then 2 * ξ 0 else 0) := rfl
private lemma ex3Vec1Partial_3 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex3Vec1Partial l ξ 3 =
      (if l = 0 then -ξ 1 else 0) + (if l = 1 then -ξ 0 + 1 / 2 * ξ 5 else 0) +
        (if l = 5 then 1 / 2 * ξ 1 else 0) := rfl
private lemma ex3Vec1Partial_4 (l : Fin 6) (ξ : Fin 6 → ℝ) : ex3Vec1Partial l ξ 4 = 0 := rfl
private lemma ex3Vec1Partial_5 (l : Fin 6) (ξ : Fin 6 → ℝ) : ex3Vec1Partial l ξ 5 = 0 := rfl

private noncomputable def ex3Vec2Partial (l : Fin 6) (ξ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![(if l = 1 then 1 / 2 * ξ 3 else 0) + (if l = 3 then 1 / 2 * ξ 1 else 0),
    (if l = 0 then -ξ 3 else 0) + (if l = 1 then 1 / 2 * ξ 2 else 0) +
      (if l = 2 then 1 / 2 * ξ 1 else 0) + (if l = 3 then -ξ 0 else 0),
    (if l = 0 then -1 / 2 * (ξ 1) ^ 2 else 0) +
      (if l = 1 then -ξ 0 * ξ 1 + 1 / 2 * ξ 5 * ξ 1 else 0) +
      (if l = 3 then ξ 3 else 0) + (if l = 5 then 1 / 4 * (ξ 1) ^ 2 else 0),
    (if l = 0 then -ξ 0 * ξ 1 + 1 / 2 * ξ 5 * ξ 1 else 0) +
      (if l = 1 then -1 / 2 * (ξ 0) ^ 2 - 3 / 4 * (ξ 1) ^ 2 +
        1 / 2 * ξ 5 * ξ 0 + 1 / 2 * ξ 4 else 0) +
      (if l = 2 then -1 / 2 * ξ 3 else 0) + (if l = 3 then -1 / 2 * ξ 2 else 0) +
      (if l = 4 then 1 / 2 * ξ 1 else 0) + (if l = 5 then 1 / 2 * ξ 0 * ξ 1 else 0),
    0, 0]

private lemma ex3Vec2Partial_0 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex3Vec2Partial l ξ 0 =
      (if l = 1 then 1 / 2 * ξ 3 else 0) + (if l = 3 then 1 / 2 * ξ 1 else 0) := rfl
private lemma ex3Vec2Partial_1 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex3Vec2Partial l ξ 1 =
      (if l = 0 then -ξ 3 else 0) + (if l = 1 then 1 / 2 * ξ 2 else 0) +
        (if l = 2 then 1 / 2 * ξ 1 else 0) + (if l = 3 then -ξ 0 else 0) := rfl
private lemma ex3Vec2Partial_2 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex3Vec2Partial l ξ 2 =
      (if l = 0 then -1 / 2 * (ξ 1) ^ 2 else 0) +
        (if l = 1 then -ξ 0 * ξ 1 + 1 / 2 * ξ 5 * ξ 1 else 0) +
        (if l = 3 then ξ 3 else 0) + (if l = 5 then 1 / 4 * (ξ 1) ^ 2 else 0) := rfl
private lemma ex3Vec2Partial_3 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex3Vec2Partial l ξ 3 =
      (if l = 0 then -ξ 0 * ξ 1 + 1 / 2 * ξ 5 * ξ 1 else 0) +
        (if l = 1 then -1 / 2 * (ξ 0) ^ 2 - 3 / 4 * (ξ 1) ^ 2 +
          1 / 2 * ξ 5 * ξ 0 + 1 / 2 * ξ 4 else 0) +
        (if l = 2 then -1 / 2 * ξ 3 else 0) + (if l = 3 then -1 / 2 * ξ 2 else 0) +
        (if l = 4 then 1 / 2 * ξ 1 else 0) + (if l = 5 then 1 / 2 * ξ 0 * ξ 1 else 0) := rfl
private lemma ex3Vec2Partial_4 (l : Fin 6) (ξ : Fin 6 → ℝ) : ex3Vec2Partial l ξ 4 = 0 := rfl
private lemma ex3Vec2Partial_5 (l : Fin 6) (ξ : Fin 6 → ℝ) : ex3Vec2Partial l ξ 5 = 0 := rfl

private lemma differentiableAt_ex3Vec1 (ξ : Fin 6 → ℝ) (i : Fin 6) :
    DifferentiableAt ℝ (fun y ↦ ex3Vec1 y i) ξ := by
  revert i; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [ex3Vec1_0]; fun_prop
  · simp only [ex3Vec1_1]; fun_prop
  · simp only [ex3Vec1_2]; fun_prop
  · simp only [ex3Vec1_3]; fun_prop
  · simp only [ex3Vec1_4]; fun_prop
  · simp only [ex3Vec1_5]; fun_prop

private lemma differentiableAt_ex3Vec2 (ξ : Fin 6 → ℝ) (i : Fin 6) :
    DifferentiableAt ℝ (fun y ↦ ex3Vec2 y i) ξ := by
  revert i; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [ex3Vec2_0]; fun_prop
  · simp only [ex3Vec2_1]; fun_prop
  · simp only [ex3Vec2_2]; fun_prop
  · simp only [ex3Vec2_3]; fun_prop
  · simp only [ex3Vec2_4]; fun_prop
  · simp only [ex3Vec2_5]; fun_prop

private lemma partialDeriv_ex3Vec1 (l i : Fin 6) (ξ : Fin 6 → ℝ) :
    partialDeriv l (fun y ↦ ex3Vec1 y i) ξ = ex3Vec1Partial l ξ i := by
  revert i; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [ex3Vec1_0, ex3Vec1Partial_0]; exact partialDeriv_coord_eq_ite l 2 ξ
  · simp only [ex3Vec1_1, ex3Vec1Partial_1]; exact partialDeriv_coord_eq_ite l 3 ξ
  · simp only [ex3Vec1_2, ex3Vec1Partial_2]
    repeat first
      | rw [partialDeriv_add l (by fun_prop) (by fun_prop)]
      | rw [partialDeriv_sub l (by fun_prop) (by fun_prop)]
      | rw [partialDeriv_mul l (by fun_prop) (by fun_prop)]
      | rw [partialDeriv_neg l]
    simp only [partialDeriv_const, partialDeriv_coord_sq, partialDeriv_coord_eq_ite]
    fin_cases l <;> simp; ring
  · simp only [ex3Vec1_3, ex3Vec1Partial_3]
    repeat first
      | rw [partialDeriv_add l (by fun_prop) (by fun_prop)]
      | rw [partialDeriv_mul l (by fun_prop) (by fun_prop)]
      | rw [partialDeriv_neg l]
    simp only [partialDeriv_const, partialDeriv_coord_eq_ite]
    fin_cases l <;> simp
  · simp only [ex3Vec1_4, ex3Vec1Partial_4]; exact partialDeriv_const l 0 ξ
  · simp only [ex3Vec1_5, ex3Vec1Partial_5]; exact partialDeriv_const l 0 ξ

private lemma partialDeriv_ex3Vec2 (l i : Fin 6) (ξ : Fin 6 → ℝ) :
    partialDeriv l (fun y ↦ ex3Vec2 y i) ξ = ex3Vec2Partial l ξ i := by
  revert i; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [ex3Vec2_0, ex3Vec2Partial_0]
    repeat first
      | rw [partialDeriv_mul l (by fun_prop) (by fun_prop)]
    simp only [partialDeriv_const, partialDeriv_coord_eq_ite]; fin_cases l <;> simp
  · simp only [ex3Vec2_1, ex3Vec2Partial_1]
    repeat first
      | rw [partialDeriv_sub l (by fun_prop) (by fun_prop)]
      | rw [partialDeriv_mul l (by fun_prop) (by fun_prop)]
    simp only [partialDeriv_const, partialDeriv_coord_eq_ite]; fin_cases l <;> simp
  · simp only [ex3Vec2_2, ex3Vec2Partial_2]
    repeat first
      | rw [partialDeriv_add l (by fun_prop) (by fun_prop)]
      | rw [partialDeriv_sub l (by fun_prop) (by fun_prop)]
      | rw [partialDeriv_mul l (by fun_prop) (by fun_prop)]
    simp only [partialDeriv_const, partialDeriv_coord_sq, partialDeriv_coord_eq_ite]
    fin_cases l <;> simp <;> ring
  · simp only [ex3Vec2_3, ex3Vec2Partial_3]
    repeat first
      | rw [partialDeriv_add l (by fun_prop) (by fun_prop)]
      | rw [partialDeriv_sub l (by fun_prop) (by fun_prop)]
      | rw [partialDeriv_mul l (by fun_prop) (by fun_prop)]
    simp only [partialDeriv_const, partialDeriv_coord_sq, partialDeriv_coord_cube,
      partialDeriv_coord_eq_ite]
    fin_cases l <;> simp; ring
  · simp only [ex3Vec2_4, ex3Vec2Partial_4]; exact partialDeriv_const l 0 ξ
  · simp only [ex3Vec2_5, ex3Vec2Partial_5]; exact partialDeriv_const l 0 ξ

private noncomputable def ex3Pi1Deriv (l : Fin 6) (ξ : Fin 6 → ℝ) (i j : Fin 6) : ℝ :=
  if i = 0 ∧ j = 2 then (if l = 0 then 1 else 0)
  else if i = 2 ∧ j = 0 then -(if l = 0 then 1 else 0)
  else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then if l = 1 then 1 / 2 else 0
  else if (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -(if l = 1 then 1 / 2 else 0)
  else if i = 2 ∧ j = 3 then if l = 3 then 1 / 2 else 0
  else if i = 3 ∧ j = 2 then -(if l = 3 then 1 / 2 else 0)
  else if j = 4 then ex3Vec1Partial l ξ i
  else if i = 4 then -ex3Vec1Partial l ξ j
  else 0

private noncomputable def ex3Pi2Deriv (l : Fin 6) (ξ : Fin 6 → ℝ) (i j : Fin 6) : ℝ :=
  if i = 0 ∧ j = 2 then
    (if l = 0 then 2 * ξ 0 else 0) + (if l = 1 then 1 / 2 * ξ 1 else 0)
  else if i = 2 ∧ j = 0 then
    -((if l = 0 then 2 * ξ 0 else 0) + (if l = 1 then 1 / 2 * ξ 1 else 0))
  else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then
    (if l = 0 then 1 / 2 * ξ 1 else 0) + (if l = 1 then 1 / 2 * ξ 0 else 0)
  else if (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then
    -((if l = 0 then 1 / 2 * ξ 1 else 0) + (if l = 1 then 1 / 2 * ξ 0 else 0))
  else if i = 1 ∧ j = 3 then if l = 1 then 1 / 2 * ξ 1 else 0
  else if i = 3 ∧ j = 1 then -(if l = 1 then 1 / 2 * ξ 1 else 0)
  else if i = 2 ∧ j = 3 then
    (if l = 0 then 1 / 2 * ξ 3 else 0) + (if l = 3 then 1 / 2 * ξ 0 else 0)
  else if i = 3 ∧ j = 2 then
    -((if l = 0 then 1 / 2 * ξ 3 else 0) + (if l = 3 then 1 / 2 * ξ 0 else 0))
  else if j = 4 then ex3Vec2Partial l ξ i
  else if i = 4 then -ex3Vec2Partial l ξ j
  else if j = 5 then ex3Vec1Partial l ξ i
  else if i = 5 then -ex3Vec1Partial l ξ j
  else 0

private lemma differentiableAt_ite {P : Prop} [Decidable P] {f g : (Fin 6 → ℝ) → ℝ}
    {x : Fin 6 → ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ if P then f y else g y) x := by
  by_cases h : P <;> simp [h, hf, hg]

private lemma partialDeriv_ite_eq {P : Prop} [Decidable P] (l : Fin 6)
    (f g : (Fin 6 → ℝ) → ℝ) (x : Fin 6 → ℝ) (a b : ℝ)
    (ha : P → partialDeriv l f x = a) (hb : ¬P → partialDeriv l g x = b) :
    partialDeriv l (fun y ↦ if P then f y else g y) x = if P then a else b := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

private lemma differentiableAt_ex3Pi1 (ξ : Fin 6 → ℝ) (i j : Fin 6) :
    DifferentiableAt ℝ (fun y ↦ ex3Pi1 y i j) ξ := by
  simp only [ex3Pi1_apply]
  repeat (any_goals refine differentiableAt_ite ?_ ?_)
  all_goals first
    | exact differentiableAt_ex3Vec1 ξ _
    | exact DifferentiableAt.fun_neg (differentiableAt_ex3Vec1 ξ _)
    | fun_prop

private lemma differentiableAt_ex3Pi2 (ξ : Fin 6 → ℝ) (i j : Fin 6) :
    DifferentiableAt ℝ (fun y ↦ ex3Pi2 y i j) ξ := by
  simp only [ex3Pi2_apply]
  repeat (any_goals refine differentiableAt_ite ?_ ?_)
  all_goals first
    | exact differentiableAt_ex3Vec1 ξ _
    | exact DifferentiableAt.fun_neg (differentiableAt_ex3Vec1 ξ _)
    | exact differentiableAt_ex3Vec2 ξ _
    | exact DifferentiableAt.fun_neg (differentiableAt_ex3Vec2 ξ _)
    | fun_prop

private lemma partialDeriv_ex3Pi1 (l : Fin 6) (ξ : Fin 6 → ℝ) (i j : Fin 6) :
    partialDeriv l (fun y ↦ ex3Pi1 y i j) ξ = ex3Pi1Deriv l ξ i j := by
  simp only [ex3Pi1_apply, ex3Pi1Deriv]
  repeat (any_goals refine partialDeriv_ite_eq l _ _ ξ _ _ (fun _ ↦ ?_) (fun _ ↦ ?_))
  · exact partialDeriv_coord_eq_ite l 0 ξ
  · rw [partialDeriv_neg, partialDeriv_coord_eq_ite]
  · rw [partialDeriv_const_mul, partialDeriv_coord_eq_ite]; split_ifs <;> ring
  · rw [partialDeriv_neg, partialDeriv_const_mul, partialDeriv_coord_eq_ite]; split_ifs <;> ring
  · rw [partialDeriv_const_mul, partialDeriv_coord_eq_ite]; split_ifs <;> ring
  · rw [partialDeriv_neg, partialDeriv_const_mul, partialDeriv_coord_eq_ite]; split_ifs <;> ring
  · exact partialDeriv_ex3Vec1 l i ξ
  · rw [partialDeriv_neg, partialDeriv_ex3Vec1]
  · exact partialDeriv_const l 0 ξ

private lemma partialDeriv_ex3Pi2 (l : Fin 6) (ξ : Fin 6 → ℝ) (i j : Fin 6) :
    partialDeriv l (fun y ↦ ex3Pi2 y i j) ξ = ex3Pi2Deriv l ξ i j := by
  simp only [ex3Pi2_apply, ex3Pi2Deriv]
  repeat (any_goals refine partialDeriv_ite_eq l _ _ ξ _ _ (fun _ ↦ ?_) (fun _ ↦ ?_))
  · rw [partialDeriv_add l (by fun_prop) (by fun_prop), partialDeriv_const_mul,
      partialDeriv_coord_sq, partialDeriv_coord_sq]
    fin_cases l <;> simp; ring
  · rw [partialDeriv_neg, partialDeriv_add l (by fun_prop) (by fun_prop), partialDeriv_const_mul,
      partialDeriv_coord_sq, partialDeriv_coord_sq]
    fin_cases l <;> simp; ring
  · rw [partialDeriv_mul l (by fun_prop) (by fun_prop), partialDeriv_const_mul,
      partialDeriv_coord_eq_ite, partialDeriv_coord_eq_ite]
    fin_cases l <;> simp
  · rw [partialDeriv_neg, partialDeriv_mul l (by fun_prop) (by fun_prop), partialDeriv_const_mul,
      partialDeriv_coord_eq_ite, partialDeriv_coord_eq_ite]
    fin_cases l <;> simp
  · rw [partialDeriv_const_mul, partialDeriv_coord_sq]; fin_cases l <;> simp; ring
  · rw [partialDeriv_neg, partialDeriv_const_mul, partialDeriv_coord_sq]
    fin_cases l <;> simp; ring
  · rw [partialDeriv_mul l (by fun_prop) (by fun_prop), partialDeriv_const_mul,
      partialDeriv_coord_eq_ite, partialDeriv_coord_eq_ite]
    fin_cases l <;> simp
  · rw [partialDeriv_neg, partialDeriv_mul l (by fun_prop) (by fun_prop), partialDeriv_const_mul,
      partialDeriv_coord_eq_ite, partialDeriv_coord_eq_ite]
    fin_cases l <;> simp
  · exact partialDeriv_ex3Vec2 l i ξ
  · rw [partialDeriv_neg, partialDeriv_ex3Vec2]
  · exact partialDeriv_ex3Vec1 l i ξ
  · rw [partialDeriv_neg, partialDeriv_ex3Vec1]
  · exact partialDeriv_const l 0 ξ

/-- Any linear combination $c_0 \pi_0 + c_1 \pi_1 + c_2 \pi_2$ in Example 3 is a
Poisson operator field on `Fin 6 → ℝ` (mutually compatible Poisson pencil). -/
theorem ex3_pencil_isPoissonOperatorField (c₀ c₁ c₂ : ℝ) :
    IsPoissonOperatorField (fun ξ ↦ c₀ • ex3Pi0 ξ + c₁ • ex3Pi1 ξ + c₂ • ex3Pi2 ξ) := by
  have hskew : IsSkewSymmetricOperatorField
      (fun ξ ↦ c₀ • ex3Pi0 ξ + c₁ • ex3Pi1 ξ + c₂ • ex3Pi2 ξ) := fun ξ ↦ by
    rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_smul, ex3Pi0_isSkewSymmetric ξ,
      ex3Pi1_isSkewSymmetric ξ, ex3Pi2_isSkewSymmetric ξ]
    simp only [smul_neg, neg_add_rev]
    abel
  refine ⟨hskew, fun f g h hf hg hh ξ ↦ ?_⟩
  have hdiff : ∀ i j : Fin 6, DifferentiableAt ℝ
      (fun y ↦ (c₀ • ex3Pi0 y + c₁ • ex3Pi1 y + c₂ • ex3Pi2 y) i j) ξ := fun i j ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ex3Pi0_apply]
    exact DifferentiableAt.fun_add
      (DifferentiableAt.fun_add
        (DifferentiableAt.const_mul (differentiableAt_const _) _)
        (DifferentiableAt.const_mul (differentiableAt_ex3Pi1 ξ i j) _))
      (DifferentiableAt.const_mul (differentiableAt_ex3Pi2 ξ i j) _)
  refine jacobiator_eq_zero_of_schouten_lt hskew hdiff ?_ hf hg hh
  have hderiv : ∀ l i j : Fin 6, partialDeriv l
      (fun y ↦ (c₀ • ex3Pi0 y + c₁ • ex3Pi1 y + c₂ • ex3Pi2 y) i j) ξ =
      c₁ * ex3Pi1Deriv l ξ i j + c₂ * ex3Pi2Deriv l ξ i j := fun l i j ↦ by
    have hfn : (fun y ↦ (c₀ • ex3Pi0 y + c₁ • ex3Pi1 y + c₂ • ex3Pi2 y) i j) =
        fun y ↦ c₀ * ex3Pi0 ξ i j + (c₁ * ex3Pi1 y i j + c₂ * ex3Pi2 y i j) := by
      funext y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ex3Pi0_apply]; ring
    rw [hfn, partialDeriv_add l (differentiableAt_const _)
        (DifferentiableAt.fun_add
          (DifferentiableAt.const_mul (differentiableAt_ex3Pi1 ξ i j) _)
          (DifferentiableAt.const_mul (differentiableAt_ex3Pi2 ξ i j) _)),
      partialDeriv_const, zero_add,
      partialDeriv_add l
        (DifferentiableAt.const_mul (differentiableAt_ex3Pi1 ξ i j) _)
        (DifferentiableAt.const_mul (differentiableAt_ex3Pi2 ξ i j) _),
      partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_ex3Pi1, partialDeriv_ex3Pi2]
  simp only [schoutenEntry, hderiv]
  simp only [Fin.sum_univ_six, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine forall_fin6_lt_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [ex3Pi0_apply, ex3Pi1_apply, ex3Pi2_apply, ex3Pi1Deriv, ex3Pi2Deriv,
      ex3Vec1_0, ex3Vec1_1, ex3Vec1_2, ex3Vec1_3, ex3Vec1_4, ex3Vec1_5,
      ex3Vec2_0, ex3Vec2_1, ex3Vec2_2, ex3Vec2_3, ex3Vec2_4, ex3Vec2_5,
      ex3Vec1Partial_0, ex3Vec1Partial_1, ex3Vec1Partial_2, ex3Vec1Partial_3, ex3Vec1Partial_5,
      ex3Vec2Partial_0, ex3Vec2Partial_1, ex3Vec2Partial_2, ex3Vec2Partial_3, ex3Vec2Partial_5,
      Fin.reduceEq, and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte]
    ring

/-- `ex3Pi1` is a Poisson operator field on `Fin 6 → ℝ`. -/
theorem ex3Pi1_isPoissonOperatorField : IsPoissonOperatorField ex3Pi1 := by
  simpa using ex3_pencil_isPoissonOperatorField 0 1 0

/-- `ex3Pi2` is a Poisson operator field on `Fin 6 → ℝ`. -/
theorem ex3Pi2_isPoissonOperatorField : IsPoissonOperatorField ex3Pi2 := by
  simpa using ex3_pencil_isPoissonOperatorField 0 0 1

private lemma ex4Vec1_0 (ξ : Fin 6 → ℝ) : ex4Vec1 ξ 0 = ξ 2 / ξ 0 := by
  rw [ex4Vec1_apply]; rfl
private lemma ex4Vec1_1 (ξ : Fin 6 → ℝ) : ex4Vec1 ξ 1 = ξ 3 / ξ 0 := by
  rw [ex4Vec1_apply]; rfl
private lemma ex4Vec1_2 (ξ : Fin 6 → ℝ) :
    ex4Vec1 ξ 2 = 1 / (2 * (ξ 0) ^ 2) * (ξ 2) ^ 2 + 1 / (2 * (ξ 0) ^ 2) * (ξ 3) ^ 2 -
      2 * ξ 0 + ξ 4 * (1 - (ξ 1) ^ 2 / (4 * (ξ 0) ^ 2)) - ξ 5 / (ξ 0) ^ 2 := by
  rw [ex4Vec1_apply]; rfl
private lemma ex4Vec1_3 (ξ : Fin 6 → ℝ) :
    ex4Vec1 ξ 3 = -ξ 1 + 1 / 2 * ξ 4 * (ξ 1 / ξ 0) := by
  rw [ex4Vec1_apply]; rfl
private lemma ex4Vec1_4 (ξ : Fin 6 → ℝ) : ex4Vec1 ξ 4 = 0 := by rw [ex4Vec1_apply]; rfl
private lemma ex4Vec1_5 (ξ : Fin 6 → ℝ) : ex4Vec1 ξ 5 = 0 := by rw [ex4Vec1_apply]; rfl

private lemma ex4Vec2_0 (ξ : Fin 6 → ℝ) :
    ex4Vec2 ξ 0 = -1 / 4 * ((ξ 1) ^ 2 / ξ 0) * ξ 2 + 1 / 2 * ξ 1 * ξ 3 := by
  rw [ex4Vec2_apply]; rfl
private lemma ex4Vec2_1 (ξ : Fin 6 → ℝ) :
    ex4Vec2 ξ 1 = -(ξ 0 + 1 / 4 * ((ξ 1) ^ 2 / ξ 0)) * ξ 3 + 1 / 2 * ξ 1 * ξ 2 := by
  rw [ex4Vec2_apply]; rfl
private lemma ex4Vec2_2 (ξ : Fin 6 → ℝ) :
    ex4Vec2 ξ 2 = -1 / 8 * ((ξ 1) ^ 2 / (ξ 0) ^ 2) * (ξ 2) ^ 2 -
      (-1 / 2 + 1 / 8 * ((ξ 1) ^ 2 / (ξ 0) ^ 2)) * (ξ 3) ^ 2 +
      1 / 16 * ξ 4 * ((ξ 1) ^ 4 / (ξ 0) ^ 2) + 1 / 4 * ξ 5 * ((ξ 1) ^ 2 / (ξ 0) ^ 2) := by
  rw [ex4Vec2_apply]; rfl
private lemma ex4Vec2_3 (ξ : Fin 6 → ℝ) :
    ex4Vec2 ξ 3 = 1 / 4 * (ξ 1 / ξ 0) * ((ξ 2) ^ 2 + (ξ 3) ^ 2) - 1 / 2 * ξ 2 * ξ 3 +
      1 / 4 * (ξ 1) ^ 3 - 1 / 4 * ξ 4 * ((ξ 1) ^ 3 / ξ 0) - 1 / 2 * ξ 5 * (ξ 1 / ξ 0) := by
  rw [ex4Vec2_apply]; rfl
private lemma ex4Vec2_4 (ξ : Fin 6 → ℝ) : ex4Vec2 ξ 4 = 0 := by rw [ex4Vec2_apply]; rfl
private lemma ex4Vec2_5 (ξ : Fin 6 → ℝ) : ex4Vec2 ξ 5 = 0 := by rw [ex4Vec2_apply]; rfl

private noncomputable def ex4Vec1Partial (l : Fin 6) (ξ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![(if l = 0 then -(ξ 2) / (ξ 0) ^ 2 else 0) + (if l = 2 then 1 / ξ 0 else 0),
    (if l = 0 then -(ξ 3) / (ξ 0) ^ 2 else 0) + (if l = 3 then 1 / ξ 0 else 0),
    (if l = 0 then -((ξ 2) ^ 2 + (ξ 3) ^ 2) / (ξ 0) ^ 3 - 2 +
        ξ 4 * (ξ 1) ^ 2 / (2 * (ξ 0) ^ 3) + 2 * ξ 5 / (ξ 0) ^ 3 else 0) +
      (if l = 1 then -ξ 4 * ξ 1 / (2 * (ξ 0) ^ 2) else 0) +
      (if l = 2 then ξ 2 / (ξ 0) ^ 2 else 0) + (if l = 3 then ξ 3 / (ξ 0) ^ 2 else 0) +
      (if l = 4 then 1 - (ξ 1) ^ 2 / (4 * (ξ 0) ^ 2) else 0) +
      (if l = 5 then -1 / (ξ 0) ^ 2 else 0),
    (if l = 0 then -1 / 2 * ξ 4 * ξ 1 / (ξ 0) ^ 2 else 0) +
      (if l = 1 then -1 + 1 / 2 * ξ 4 / ξ 0 else 0) +
      (if l = 4 then 1 / 2 * (ξ 1 / ξ 0) else 0),
    0, 0]

private lemma ex4Vec1Partial_0 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex4Vec1Partial l ξ 0 =
      (if l = 0 then -(ξ 2) / (ξ 0) ^ 2 else 0) + (if l = 2 then 1 / ξ 0 else 0) := rfl
private lemma ex4Vec1Partial_1 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex4Vec1Partial l ξ 1 =
      (if l = 0 then -(ξ 3) / (ξ 0) ^ 2 else 0) + (if l = 3 then 1 / ξ 0 else 0) := rfl
private lemma ex4Vec1Partial_2 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex4Vec1Partial l ξ 2 =
      (if l = 0 then -((ξ 2) ^ 2 + (ξ 3) ^ 2) / (ξ 0) ^ 3 - 2 +
          ξ 4 * (ξ 1) ^ 2 / (2 * (ξ 0) ^ 3) + 2 * ξ 5 / (ξ 0) ^ 3 else 0) +
        (if l = 1 then -ξ 4 * ξ 1 / (2 * (ξ 0) ^ 2) else 0) +
        (if l = 2 then ξ 2 / (ξ 0) ^ 2 else 0) + (if l = 3 then ξ 3 / (ξ 0) ^ 2 else 0) +
        (if l = 4 then 1 - (ξ 1) ^ 2 / (4 * (ξ 0) ^ 2) else 0) +
        (if l = 5 then -1 / (ξ 0) ^ 2 else 0) := rfl
private lemma ex4Vec1Partial_3 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex4Vec1Partial l ξ 3 =
      (if l = 0 then -1 / 2 * ξ 4 * ξ 1 / (ξ 0) ^ 2 else 0) +
        (if l = 1 then -1 + 1 / 2 * ξ 4 / ξ 0 else 0) +
        (if l = 4 then 1 / 2 * (ξ 1 / ξ 0) else 0) := rfl
private lemma ex4Vec1Partial_4 (l : Fin 6) (ξ : Fin 6 → ℝ) : ex4Vec1Partial l ξ 4 = 0 := rfl
private lemma ex4Vec1Partial_5 (l : Fin 6) (ξ : Fin 6 → ℝ) : ex4Vec1Partial l ξ 5 = 0 := rfl

private noncomputable def ex4Vec2Partial (l : Fin 6) (ξ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![(if l = 0 then 1 / 4 * ((ξ 1) ^ 2 / (ξ 0) ^ 2) * ξ 2 else 0) +
      (if l = 1 then -1 / 2 * (ξ 1 / ξ 0) * ξ 2 + 1 / 2 * ξ 3 else 0) +
      (if l = 2 then -1 / 4 * ((ξ 1) ^ 2 / ξ 0) else 0) + (if l = 3 then 1 / 2 * ξ 1 else 0),
    (if l = 0 then (-1 + 1 / 4 * ((ξ 1) ^ 2 / (ξ 0) ^ 2)) * ξ 3 else 0) +
      (if l = 1 then -1 / 2 * (ξ 1 / ξ 0) * ξ 3 + 1 / 2 * ξ 2 else 0) +
      (if l = 2 then 1 / 2 * ξ 1 else 0) +
      (if l = 3 then -(ξ 0 + 1 / 4 * ((ξ 1) ^ 2 / ξ 0)) else 0),
    (if l = 0 then 1 / 4 * ((ξ 1) ^ 2 / (ξ 0) ^ 3) * ((ξ 2) ^ 2 + (ξ 3) ^ 2) -
        1 / 8 * ξ 4 * ((ξ 1) ^ 4 / (ξ 0) ^ 3) - 1 / 2 * ξ 5 * ((ξ 1) ^ 2 / (ξ 0) ^ 3) else 0) +
      (if l = 1 then -1 / 4 * (ξ 1 / (ξ 0) ^ 2) * ((ξ 2) ^ 2 + (ξ 3) ^ 2) +
        1 / 4 * ξ 4 * ((ξ 1) ^ 3 / (ξ 0) ^ 2) + 1 / 2 * ξ 5 * (ξ 1 / (ξ 0) ^ 2) else 0) +
      (if l = 2 then -1 / 4 * ((ξ 1) ^ 2 / (ξ 0) ^ 2) * ξ 2 else 0) +
      (if l = 3 then (1 - 1 / 4 * ((ξ 1) ^ 2 / (ξ 0) ^ 2)) * ξ 3 else 0) +
      (if l = 4 then 1 / 16 * ((ξ 1) ^ 4 / (ξ 0) ^ 2) else 0) +
      (if l = 5 then 1 / 4 * ((ξ 1) ^ 2 / (ξ 0) ^ 2) else 0),
    (if l = 0 then -1 / 4 * (ξ 1 / (ξ 0) ^ 2) * ((ξ 2) ^ 2 + (ξ 3) ^ 2) +
        1 / 4 * ξ 4 * ((ξ 1) ^ 3 / (ξ 0) ^ 2) + 1 / 2 * ξ 5 * (ξ 1 / (ξ 0) ^ 2) else 0) +
      (if l = 1 then 1 / 4 / ξ 0 * ((ξ 2) ^ 2 + (ξ 3) ^ 2) + 3 / 4 * (ξ 1) ^ 2 -
        3 / 4 * ξ 4 * ((ξ 1) ^ 2 / ξ 0) - 1 / 2 * ξ 5 / ξ 0 else 0) +
      (if l = 2 then 1 / 2 * (ξ 1 / ξ 0) * ξ 2 - 1 / 2 * ξ 3 else 0) +
      (if l = 3 then 1 / 2 * (ξ 1 / ξ 0) * ξ 3 - 1 / 2 * ξ 2 else 0) +
      (if l = 4 then -1 / 4 * ((ξ 1) ^ 3 / ξ 0) else 0) +
      (if l = 5 then -1 / 2 * (ξ 1 / ξ 0) else 0),
    0, 0]

private lemma ex4Vec2Partial_0 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex4Vec2Partial l ξ 0 =
      (if l = 0 then 1 / 4 * ((ξ 1) ^ 2 / (ξ 0) ^ 2) * ξ 2 else 0) +
        (if l = 1 then -1 / 2 * (ξ 1 / ξ 0) * ξ 2 + 1 / 2 * ξ 3 else 0) +
        (if l = 2 then -1 / 4 * ((ξ 1) ^ 2 / ξ 0) else 0) +
        (if l = 3 then 1 / 2 * ξ 1 else 0) := rfl
private lemma ex4Vec2Partial_1 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex4Vec2Partial l ξ 1 =
      (if l = 0 then (-1 + 1 / 4 * ((ξ 1) ^ 2 / (ξ 0) ^ 2)) * ξ 3 else 0) +
        (if l = 1 then -1 / 2 * (ξ 1 / ξ 0) * ξ 3 + 1 / 2 * ξ 2 else 0) +
        (if l = 2 then 1 / 2 * ξ 1 else 0) +
        (if l = 3 then -(ξ 0 + 1 / 4 * ((ξ 1) ^ 2 / ξ 0)) else 0) := rfl
private lemma ex4Vec2Partial_2 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex4Vec2Partial l ξ 2 =
      (if l = 0 then 1 / 4 * ((ξ 1) ^ 2 / (ξ 0) ^ 3) * ((ξ 2) ^ 2 + (ξ 3) ^ 2) -
          1 / 8 * ξ 4 * ((ξ 1) ^ 4 / (ξ 0) ^ 3) -
          1 / 2 * ξ 5 * ((ξ 1) ^ 2 / (ξ 0) ^ 3) else 0) +
        (if l = 1 then -1 / 4 * (ξ 1 / (ξ 0) ^ 2) * ((ξ 2) ^ 2 + (ξ 3) ^ 2) +
          1 / 4 * ξ 4 * ((ξ 1) ^ 3 / (ξ 0) ^ 2) + 1 / 2 * ξ 5 * (ξ 1 / (ξ 0) ^ 2) else 0) +
        (if l = 2 then -1 / 4 * ((ξ 1) ^ 2 / (ξ 0) ^ 2) * ξ 2 else 0) +
        (if l = 3 then (1 - 1 / 4 * ((ξ 1) ^ 2 / (ξ 0) ^ 2)) * ξ 3 else 0) +
        (if l = 4 then 1 / 16 * ((ξ 1) ^ 4 / (ξ 0) ^ 2) else 0) +
        (if l = 5 then 1 / 4 * ((ξ 1) ^ 2 / (ξ 0) ^ 2) else 0) := rfl
private lemma ex4Vec2Partial_3 (l : Fin 6) (ξ : Fin 6 → ℝ) :
    ex4Vec2Partial l ξ 3 =
      (if l = 0 then -1 / 4 * (ξ 1 / (ξ 0) ^ 2) * ((ξ 2) ^ 2 + (ξ 3) ^ 2) +
          1 / 4 * ξ 4 * ((ξ 1) ^ 3 / (ξ 0) ^ 2) + 1 / 2 * ξ 5 * (ξ 1 / (ξ 0) ^ 2) else 0) +
        (if l = 1 then 1 / 4 / ξ 0 * ((ξ 2) ^ 2 + (ξ 3) ^ 2) + 3 / 4 * (ξ 1) ^ 2 -
          3 / 4 * ξ 4 * ((ξ 1) ^ 2 / ξ 0) - 1 / 2 * ξ 5 / ξ 0 else 0) +
        (if l = 2 then 1 / 2 * (ξ 1 / ξ 0) * ξ 2 - 1 / 2 * ξ 3 else 0) +
        (if l = 3 then 1 / 2 * (ξ 1 / ξ 0) * ξ 3 - 1 / 2 * ξ 2 else 0) +
        (if l = 4 then -1 / 4 * ((ξ 1) ^ 3 / ξ 0) else 0) +
        (if l = 5 then -1 / 2 * (ξ 1 / ξ 0) else 0) := rfl
private lemma ex4Vec2Partial_4 (l : Fin 6) (ξ : Fin 6 → ℝ) : ex4Vec2Partial l ξ 4 = 0 := rfl
private lemma ex4Vec2Partial_5 (l : Fin 6) (ξ : Fin 6 → ℝ) : ex4Vec2Partial l ξ 5 = 0 := rfl

private lemma differentiableAt_ex4Vec1 {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) (i : Fin 6) :
    DifferentiableAt ℝ (fun y ↦ ex4Vec1 y i) ξ := by
  have hx2 : 2 * (ξ 0) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hx₁)
  have hx4 : 4 * (ξ 0) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hx₁)
  revert i; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [ex4Vec1_0]; exact differentiableAt_div_coord0 (by fun_prop) hx₁
  · simp only [ex4Vec1_1]; exact differentiableAt_div_coord0 (by fun_prop) hx₁
  · simp only [ex4Vec1_2]
    have h1 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 / (2 * (y 0) ^ 2)) ξ :=
      differentiableAt_fun_div (differentiableAt_const 1) (by fun_prop) hx2
    have h12 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 / (2 * (y 0) ^ 2) * (y 2) ^ 2) ξ :=
      DifferentiableAt.fun_mul h1 (by fun_prop)
    have h13 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 / (2 * (y 0) ^ 2) * (y 3) ^ 2) ξ :=
      DifferentiableAt.fun_mul h1 (by fun_prop)
    have h4 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ y 4 * (1 - (y 1) ^ 2 / (4 * (y 0) ^ 2))) ξ :=
      DifferentiableAt.fun_mul (by fun_prop)
        (DifferentiableAt.fun_sub (differentiableAt_const 1)
          (differentiableAt_fun_div (by fun_prop) (by fun_prop) hx4))
    exact DifferentiableAt.fun_sub
      (DifferentiableAt.fun_add
        (DifferentiableAt.fun_sub (DifferentiableAt.fun_add h12 h13) (by fun_prop)) h4)
      (differentiableAt_div_sq0 (by fun_prop) hx₁)
  · simp only [ex4Vec1_3]
    exact DifferentiableAt.fun_add (by fun_prop)
      (DifferentiableAt.fun_mul (by fun_prop) (differentiableAt_div_coord0 (by fun_prop) hx₁))
  · simp only [ex4Vec1_4]; fun_prop
  · simp only [ex4Vec1_5]; fun_prop

private lemma differentiableAt_ex4Vec2 {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) (i : Fin 6) :
    DifferentiableAt ℝ (fun y ↦ ex4Vec2 y i) ξ := by
  have hdiv1 : ∀ {f : (Fin 6 → ℝ) → ℝ}, DifferentiableAt ℝ f ξ →
      DifferentiableAt ℝ (fun y ↦ f y / y 0) ξ := fun hf ↦ differentiableAt_div_coord0 hf hx₁
  have hdiv2 : ∀ {f : (Fin 6 → ℝ) → ℝ}, DifferentiableAt ℝ f ξ →
      DifferentiableAt ℝ (fun y ↦ f y / (y 0) ^ 2) ξ := fun hf ↦ differentiableAt_div_sq0 hf hx₁
  revert i; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [ex4Vec2_0]
    exact DifferentiableAt.fun_add
      (DifferentiableAt.fun_mul (DifferentiableAt.const_mul (hdiv1 (by fun_prop)) (-1 / 4))
        (by fun_prop))
      (by fun_prop)
  · simp only [ex4Vec2_1]
    have hq : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ y 0 + 1 / 4 * ((y 1) ^ 2 / y 0)) ξ :=
      DifferentiableAt.fun_add (by fun_prop)
        (DifferentiableAt.const_mul (hdiv1 (by fun_prop)) (1 / 4))
    exact DifferentiableAt.fun_add
      (DifferentiableAt.fun_mul (DifferentiableAt.fun_neg hq) (by fun_prop))
      (by fun_prop)
  · simp only [ex4Vec2_2]
    have hq : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ (y 1) ^ 2 / (y 0) ^ 2) ξ :=
      hdiv2 (by fun_prop)
    have ht1 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ -1 / 8 * ((y 1) ^ 2 / (y 0) ^ 2) *
        (y 2) ^ 2) ξ :=
      DifferentiableAt.fun_mul (DifferentiableAt.const_mul hq (-1 / 8)) (by fun_prop)
    have ht2 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦
        (-1 / 2 + 1 / 8 * ((y 1) ^ 2 / (y 0) ^ 2)) * (y 3) ^ 2) ξ :=
      DifferentiableAt.fun_mul
        (DifferentiableAt.fun_add (differentiableAt_const (-1 / 2 : ℝ))
          (DifferentiableAt.const_mul hq (1 / 8)))
        (by fun_prop)
    have ht3 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦
        1 / 16 * y 4 * ((y 1) ^ 4 / (y 0) ^ 2)) ξ :=
      DifferentiableAt.fun_mul (by fun_prop) (hdiv2 (by fun_prop))
    have ht4 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦
        1 / 4 * y 5 * ((y 1) ^ 2 / (y 0) ^ 2)) ξ :=
      DifferentiableAt.fun_mul (by fun_prop) hq
    exact DifferentiableAt.fun_add
      (DifferentiableAt.fun_add (DifferentiableAt.fun_sub ht1 ht2) ht3) ht4
  · simp only [ex4Vec2_3]
    have ht1 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 / 4 * (y 1 / y 0) *
        ((y 2) ^ 2 + (y 3) ^ 2)) ξ :=
      DifferentiableAt.fun_mul (DifferentiableAt.const_mul (hdiv1 (by fun_prop)) (1 / 4))
        (by fun_prop)
    have ht4 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 / 4 * y 4 * ((y 1) ^ 3 / y 0)) ξ :=
      DifferentiableAt.fun_mul (by fun_prop) (hdiv1 (by fun_prop))
    have ht5 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 / 2 * y 5 * (y 1 / y 0)) ξ :=
      DifferentiableAt.fun_mul (by fun_prop) (hdiv1 (by fun_prop))
    exact DifferentiableAt.fun_sub
      (DifferentiableAt.fun_sub
        (DifferentiableAt.fun_add (DifferentiableAt.fun_sub ht1 (by fun_prop)) (by fun_prop)) ht4)
      ht5
  · simp only [ex4Vec2_4]; fun_prop
  · simp only [ex4Vec2_5]; fun_prop

private lemma partialDeriv_ex4Vec1 {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) (l i : Fin 6) :
    partialDeriv l (fun y ↦ ex4Vec1 y i) ξ = ex4Vec1Partial l ξ i := by
  have hdiv1 : ∀ {f : (Fin 6 → ℝ) → ℝ}, DifferentiableAt ℝ f ξ →
      DifferentiableAt ℝ (fun y ↦ f y / y 0) ξ := fun hf ↦ differentiableAt_div_coord0 hf hx₁
  have hdiv2 : ∀ {f : (Fin 6 → ℝ) → ℝ}, DifferentiableAt ℝ f ξ →
      DifferentiableAt ℝ (fun y ↦ f y / (y 0) ^ 2) ξ := fun hf ↦ differentiableAt_div_sq0 hf hx₁
  have hx2 : 2 * (ξ 0) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hx₁)
  have hx4 : 4 * (ξ 0) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hx₁)
  revert i; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [ex4Vec1_0, ex4Vec1Partial_0]
    rw [partialDeriv_div_coord0 l (by fun_prop) hx₁, partialDeriv_coord_eq_ite]
    fin_cases l <;> simp; field_simp [hx₁]
  · simp only [ex4Vec1_1, ex4Vec1Partial_1]
    rw [partialDeriv_div_coord0 l (by fun_prop) hx₁, partialDeriv_coord_eq_ite]
    fin_cases l <;> simp; field_simp [hx₁]
  · simp only [ex4Vec1_2, ex4Vec1Partial_2]
    have h1 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 / (2 * (y 0) ^ 2)) ξ :=
      differentiableAt_fun_div (differentiableAt_const 1) (by fun_prop) hx2
    have h12 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 / (2 * (y 0) ^ 2) * (y 2) ^ 2) ξ :=
      DifferentiableAt.fun_mul h1 (by fun_prop)
    have h13 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 / (2 * (y 0) ^ 2) * (y 3) ^ 2) ξ :=
      DifferentiableAt.fun_mul h1 (by fun_prop)
    have h4b : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 - (y 1) ^ 2 / (4 * (y 0) ^ 2)) ξ :=
      DifferentiableAt.fun_sub (differentiableAt_const 1)
        (differentiableAt_fun_div (by fun_prop) (by fun_prop) hx4)
    have h4 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ y 4 * (1 - (y 1) ^ 2 / (4 * (y 0) ^ 2))) ξ :=
      DifferentiableAt.fun_mul (by fun_prop) h4b
    rw [partialDeriv_sub l
        (DifferentiableAt.fun_add
          (DifferentiableAt.fun_sub (DifferentiableAt.fun_add h12 h13) (by fun_prop)) h4)
        (hdiv2 (by fun_prop)),
      partialDeriv_add l
        (DifferentiableAt.fun_sub (DifferentiableAt.fun_add h12 h13) (by fun_prop)) h4,
      partialDeriv_sub l (DifferentiableAt.fun_add h12 h13) (by fun_prop),
      partialDeriv_add l h12 h13,
      partialDeriv_mul l h1 (by fun_prop),
      partialDeriv_mul l h1 (by fun_prop),
      partialDeriv_mul l (by fun_prop) h4b,
      partialDeriv_sub l (by fun_prop) (differentiableAt_fun_div (by fun_prop) (by fun_prop) hx4),
      partialDeriv_div l (by fun_prop) (by fun_prop) hx2,
      partialDeriv_div l (by fun_prop) (by fun_prop) hx4,
      partialDeriv_div_sq0 l (by fun_prop) hx₁,
      partialDeriv_const_mul l 2, partialDeriv_const_mul l 4,
      partialDeriv_const_mul l 2]
    simp only [partialDeriv_const, partialDeriv_coord_sq, partialDeriv_coord_eq_ite]
    fin_cases l <;> simp <;> field_simp [hx₁] <;> ring
  · simp only [ex4Vec1_3, ex4Vec1Partial_3]
    rw [partialDeriv_add l (by fun_prop)
        (DifferentiableAt.fun_mul (by fun_prop) (hdiv1 (by fun_prop))),
      partialDeriv_neg l,
      partialDeriv_mul l (by fun_prop) (hdiv1 (by fun_prop)),
      partialDeriv_const_mul l (1 / 2),
      partialDeriv_div_coord0 l (by fun_prop) hx₁]
    simp only [partialDeriv_coord_eq_ite]
    fin_cases l <;> simp <;> field_simp [hx₁]
  · simp only [ex4Vec1_4, ex4Vec1Partial_4]; exact partialDeriv_const l 0 ξ
  · simp only [ex4Vec1_5, ex4Vec1Partial_5]; exact partialDeriv_const l 0 ξ

private lemma partialDeriv_ex4Vec2 {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) (l i : Fin 6) :
    partialDeriv l (fun y ↦ ex4Vec2 y i) ξ = ex4Vec2Partial l ξ i := by
  have hdiv1 : ∀ {f : (Fin 6 → ℝ) → ℝ}, DifferentiableAt ℝ f ξ →
      DifferentiableAt ℝ (fun y ↦ f y / y 0) ξ := fun hf ↦ differentiableAt_div_coord0 hf hx₁
  have hdiv2 : ∀ {f : (Fin 6 → ℝ) → ℝ}, DifferentiableAt ℝ f ξ →
      DifferentiableAt ℝ (fun y ↦ f y / (y 0) ^ 2) ξ := fun hf ↦ differentiableAt_div_sq0 hf hx₁
  revert i; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [ex4Vec2_0, ex4Vec2Partial_0]
    have hq : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ (y 1) ^ 2 / y 0) ξ := hdiv1 (by fun_prop)
    rw [partialDeriv_add l
        (DifferentiableAt.fun_mul (DifferentiableAt.const_mul hq (-1 / 4)) (by fun_prop))
        (by fun_prop),
      partialDeriv_mul l (DifferentiableAt.const_mul hq (-1 / 4)) (by fun_prop),
      partialDeriv_const_mul l (-1 / 4),
      partialDeriv_div_coord0 l (by fun_prop) hx₁,
      partialDeriv_mul l (by fun_prop) (by fun_prop),
      partialDeriv_const_mul l (1 / 2)]
    simp only [partialDeriv_coord_sq, partialDeriv_coord_eq_ite]
    revert l; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [Fin.reduceEq, ↓reduceIte]
    all_goals field_simp [hx₁]
    all_goals ring
  · simp only [ex4Vec2_1, ex4Vec2Partial_1]
    have hq : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ y 0 + 1 / 4 * ((y 1) ^ 2 / y 0)) ξ :=
      DifferentiableAt.fun_add (by fun_prop)
        (DifferentiableAt.const_mul (hdiv1 (by fun_prop)) (1 / 4))
    rw [partialDeriv_add l
        (DifferentiableAt.fun_mul (DifferentiableAt.fun_neg hq) (by fun_prop))
        (by fun_prop),
      partialDeriv_mul l (DifferentiableAt.fun_neg hq) (by fun_prop),
      partialDeriv_neg l,
      partialDeriv_add l (by fun_prop) (DifferentiableAt.const_mul (hdiv1 (by fun_prop)) (1 / 4)),
      partialDeriv_const_mul l (1 / 4),
      partialDeriv_div_coord0 l (by fun_prop) hx₁,
      partialDeriv_mul l (by fun_prop) (by fun_prop),
      partialDeriv_const_mul l (1 / 2)]
    simp only [partialDeriv_coord_sq, partialDeriv_coord_eq_ite]
    revert l; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [Fin.reduceEq, ↓reduceIte]
    all_goals field_simp [hx₁]
    all_goals ring
  · simp only [ex4Vec2_2, ex4Vec2Partial_2]
    have hq : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ (y 1) ^ 2 / (y 0) ^ 2) ξ :=
      hdiv2 (by fun_prop)
    have ht1 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ -1 / 8 * ((y 1) ^ 2 / (y 0) ^ 2) *
        (y 2) ^ 2) ξ :=
      DifferentiableAt.fun_mul (DifferentiableAt.const_mul hq (-1 / 8)) (by fun_prop)
    have ht2 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦
        (-1 / 2 + 1 / 8 * ((y 1) ^ 2 / (y 0) ^ 2)) * (y 3) ^ 2) ξ :=
      DifferentiableAt.fun_mul
        (DifferentiableAt.fun_add (differentiableAt_const (-1 / 2 : ℝ))
          (DifferentiableAt.const_mul hq (1 / 8)))
        (by fun_prop)
    have ht3 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦
        1 / 16 * y 4 * ((y 1) ^ 4 / (y 0) ^ 2)) ξ :=
      DifferentiableAt.fun_mul (by fun_prop) (hdiv2 (by fun_prop))
    have ht4 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦
        1 / 4 * y 5 * ((y 1) ^ 2 / (y 0) ^ 2)) ξ :=
      DifferentiableAt.fun_mul (by fun_prop) hq
    rw [partialDeriv_add l
        (DifferentiableAt.fun_add (DifferentiableAt.fun_sub ht1 ht2) ht3) ht4,
      partialDeriv_add l (DifferentiableAt.fun_sub ht1 ht2) ht3,
      partialDeriv_sub l ht1 ht2,
      partialDeriv_mul l (DifferentiableAt.const_mul hq (-1 / 8)) (by fun_prop),
      partialDeriv_mul l
        (DifferentiableAt.fun_add (differentiableAt_const (-1 / 2 : ℝ))
          (DifferentiableAt.const_mul hq (1 / 8)))
        (by fun_prop),
      partialDeriv_mul l (show DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 / 16 * y 4) ξ by
        fun_prop) (hdiv2 (by fun_prop)),
      partialDeriv_const_mul l (-1 / 8),
      partialDeriv_mul l (show DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 / 4 * y 5) ξ by
        fun_prop) hq,
      partialDeriv_add l (by fun_prop) (DifferentiableAt.const_mul hq (1 / 8)),
      partialDeriv_const_mul l (1 / 8),
      partialDeriv_const_mul l (1 / 16), partialDeriv_const_mul l (1 / 4),
      partialDeriv_div_sq0 l (by fun_prop) hx₁,
      partialDeriv_div_sq0 l (by fun_prop) hx₁]
    simp only [partialDeriv_const, partialDeriv_coord_sq, partialDeriv_coord_pow4,
      partialDeriv_coord_eq_ite]
    revert l; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [Fin.reduceEq, ↓reduceIte]
    all_goals field_simp [hx₁]
    all_goals ring
  · simp only [ex4Vec2_3, ex4Vec2Partial_3]
    have ht1 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 / 4 * (y 1 / y 0) *
        ((y 2) ^ 2 + (y 3) ^ 2)) ξ :=
      DifferentiableAt.fun_mul (DifferentiableAt.const_mul (hdiv1 (by fun_prop)) (1 / 4))
        (by fun_prop)
    have ht4 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 / 4 * y 4 * ((y 1) ^ 3 / y 0)) ξ :=
      DifferentiableAt.fun_mul (by fun_prop) (hdiv1 (by fun_prop))
    have ht5 : DifferentiableAt ℝ (fun y : Fin 6 → ℝ ↦ 1 / 2 * y 5 * (y 1 / y 0)) ξ :=
      DifferentiableAt.fun_mul (by fun_prop) (hdiv1 (by fun_prop))
    rw [partialDeriv_sub l
        (DifferentiableAt.fun_sub
          (DifferentiableAt.fun_add (DifferentiableAt.fun_sub ht1 (by fun_prop)) (by fun_prop))
          ht4)
        ht5,
      partialDeriv_sub l
        (DifferentiableAt.fun_add (DifferentiableAt.fun_sub ht1 (by fun_prop)) (by fun_prop))
        ht4,
      partialDeriv_add l (DifferentiableAt.fun_sub ht1 (by fun_prop)) (by fun_prop),
      partialDeriv_sub l ht1 (by fun_prop),
      partialDeriv_mul l (DifferentiableAt.const_mul (hdiv1 (by fun_prop)) (1 / 4)) (by fun_prop),
      partialDeriv_const_mul l (1 / 4),
      partialDeriv_add l (by fun_prop) (by fun_prop),
      partialDeriv_mul l (by fun_prop) (by fun_prop),
      partialDeriv_mul l (by fun_prop) (hdiv1 (by fun_prop)),
      partialDeriv_mul l (by fun_prop) (hdiv1 (by fun_prop)),
      partialDeriv_const_mul l (1 / 2),
      partialDeriv_const_mul l (1 / 4), partialDeriv_const_mul l (1 / 4),
      partialDeriv_const_mul l (1 / 2),
      partialDeriv_div_coord0 l (by fun_prop) hx₁,
      partialDeriv_div_coord0 l (by fun_prop) hx₁]
    simp only [partialDeriv_coord_sq, partialDeriv_coord_cube, partialDeriv_coord_eq_ite]
    revert l; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [Fin.reduceEq, ↓reduceIte]
    all_goals field_simp [hx₁]
    all_goals ring
  · simp only [ex4Vec2_4, ex4Vec2Partial_4]; exact partialDeriv_const l 0 ξ
  · simp only [ex4Vec2_5, ex4Vec2Partial_5]; exact partialDeriv_const l 0 ξ

private noncomputable def ex4Pi1Deriv (l : Fin 6) (ξ : Fin 6 → ℝ) (i j : Fin 6) : ℝ :=
  if i = 0 ∧ j = 2 then (if l = 0 then 1 else 0)
  else if i = 2 ∧ j = 0 then -(if l = 0 then 1 else 0)
  else if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then if l = 1 then 1 / 2 else 0
  else if (i = 3 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then -(if l = 1 then 1 / 2 else 0)
  else if i = 2 ∧ j = 3 then if l = 3 then 1 / 2 else 0
  else if i = 3 ∧ j = 2 then -(if l = 3 then 1 / 2 else 0)
  else if j = 4 then ex4Vec1Partial l ξ i
  else if i = 4 then -ex4Vec1Partial l ξ j
  else if j = 5 then ex4Vec2Partial l ξ i
  else if i = 5 then -ex4Vec2Partial l ξ j
  else 0

private lemma differentiableAt_ex4Pi1 {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) (i j : Fin 6) :
    DifferentiableAt ℝ (fun y ↦ ex4Pi1 y i j) ξ := by
  simp only [ex4Pi1_apply]
  repeat (any_goals refine differentiableAt_ite ?_ ?_)
  all_goals first
    | exact differentiableAt_ex4Vec1 hx₁ _
    | exact DifferentiableAt.fun_neg (differentiableAt_ex4Vec1 hx₁ _)
    | exact differentiableAt_ex4Vec2 hx₁ _
    | exact DifferentiableAt.fun_neg (differentiableAt_ex4Vec2 hx₁ _)
    | fun_prop

private lemma partialDeriv_ex4Pi1 {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0) (l i j : Fin 6) :
    partialDeriv l (fun y ↦ ex4Pi1 y i j) ξ = ex4Pi1Deriv l ξ i j := by
  simp only [ex4Pi1_apply, ex4Pi1Deriv]
  repeat (any_goals refine partialDeriv_ite_eq l _ _ ξ _ _ (fun _ ↦ ?_) (fun _ ↦ ?_))
  · exact partialDeriv_coord_eq_ite l 0 ξ
  · rw [partialDeriv_neg, partialDeriv_coord_eq_ite]
  · rw [partialDeriv_const_mul, partialDeriv_coord_eq_ite]; split_ifs <;> ring
  · rw [partialDeriv_neg, partialDeriv_const_mul, partialDeriv_coord_eq_ite]; split_ifs <;> ring
  · rw [partialDeriv_const_mul, partialDeriv_coord_eq_ite]; split_ifs <;> ring
  · rw [partialDeriv_neg, partialDeriv_const_mul, partialDeriv_coord_eq_ite]; split_ifs <;> ring
  · exact partialDeriv_ex4Vec1 hx₁ l i
  · rw [partialDeriv_neg, partialDeriv_ex4Vec1 hx₁]
  · exact partialDeriv_ex4Vec2 hx₁ l i
  · rw [partialDeriv_neg, partialDeriv_ex4Vec2 hx₁]
  · exact partialDeriv_const l 0 ξ

/-- Any linear combination $c_0 \pi_0 + c_1 \pi_1$ in Example 4 satisfies the
Jacobi identity on `{ξ | ξ 0 ≠ 0}` (compatible Poisson pencil away from $x_1 = 0$). -/
theorem ex4_pencil_jacobiator_eq_zero (c₀ c₁ : ℝ) {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0)
    {f g h : (Fin 6 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    jacobiator (fun z ↦ c₀ • ex4Pi0 z + c₁ • ex4Pi1 z) f g h ξ = 0 := by
  have hskew : IsSkewSymmetricOperatorField (fun z ↦ c₀ • ex4Pi0 z + c₁ • ex4Pi1 z) := fun z ↦ by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      ex4Pi0_isSkewSymmetric z, ex4Pi1_isSkewSymmetric z]
    simp only [smul_neg, neg_add_rev]; abel
  have hdiff : ∀ i j : Fin 6, DifferentiableAt ℝ
      (fun y ↦ (c₀ • ex4Pi0 y + c₁ • ex4Pi1 y) i j) ξ := fun i j ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ex4Pi0_apply, ex3Pi0_apply]
    exact DifferentiableAt.fun_add
      (DifferentiableAt.const_mul (differentiableAt_const _) _)
      (DifferentiableAt.const_mul (differentiableAt_ex4Pi1 hx₁ i j) _)
  refine jacobiator_eq_zero_of_schouten_lt hskew hdiff ?_ hf hg hh
  have hderiv : ∀ l i j : Fin 6, partialDeriv l
      (fun y ↦ (c₀ • ex4Pi0 y + c₁ • ex4Pi1 y) i j) ξ = c₁ * ex4Pi1Deriv l ξ i j := fun l i j ↦ by
    have hfn : (fun y ↦ (c₀ • ex4Pi0 y + c₁ • ex4Pi1 y) i j) =
        fun y ↦ c₀ * ex4Pi0 ξ i j + c₁ * ex4Pi1 y i j := by
      funext y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ex4Pi0_apply, ex3Pi0_apply]
    rw [hfn, partialDeriv_add l (differentiableAt_const _)
        (DifferentiableAt.const_mul (differentiableAt_ex4Pi1 hx₁ i j) _),
      partialDeriv_const, zero_add, partialDeriv_const_mul, partialDeriv_ex4Pi1 hx₁]
  simp only [schoutenEntry, hderiv]
  simp only [Fin.sum_univ_six, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine forall_fin6_lt_lt ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [ex4Pi0_apply, ex3Pi0_apply, ex4Pi1_apply, ex4Pi1Deriv,
      ex4Vec1_0, ex4Vec1_1, ex4Vec1_2, ex4Vec1_3, ex4Vec1_4, ex4Vec1_5,
      ex4Vec2_0, ex4Vec2_1, ex4Vec2_2, ex4Vec2_3, ex4Vec2_5,
      ex4Vec1Partial_0, ex4Vec1Partial_1, ex4Vec1Partial_2, ex4Vec1Partial_3, ex4Vec1Partial_5,
      ex4Vec2Partial_0, ex4Vec2Partial_1, ex4Vec2Partial_2, ex4Vec2Partial_3,
      Fin.reduceEq, and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, neg_zero]
  all_goals field_simp [hx₁]
  all_goals ring

/-- `ex4Pi1` satisfies the Jacobi identity at every point with $x_1 \neq 0$. -/
theorem ex4Pi1_jacobiator_eq_zero {ξ : Fin 6 → ℝ} (hx₁ : ξ 0 ≠ 0)
    {f g h : (Fin 6 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) :
    jacobiator ex4Pi1 f g h ξ = 0 := by
  simpa using ex4_pencil_jacobiator_eq_zero 0 1 hx₁ hf hg hh

end PoissonCompatibility

end Papers.arxiv_2401_04673
