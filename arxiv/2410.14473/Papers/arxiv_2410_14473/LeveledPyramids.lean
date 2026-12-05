module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu,
   "Super-regular polytopes in cyclotomic hypercubes", arXiv:2410.14473 (arXiv:2410.14473v1),
   https://arxiv.org/abs/2410.14473. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14473.SelfVisiblePolytopes

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leveled Pyramids and Super-Regular Self-Visible Polytopes in Cyclotomic Hypercubes

This module computes the exact average squared normalized distance across pairs of points in the
symmetric cyclotomic hypercube $\mathscr{B}(p, N)$, bounds the second moment about the mean by
$O(p^{-1})$, proves that almost all $K$-tuples in $\mathscr{B}(p, N)^K$ have pairwise normalized
distances concentrated around $1 / \sqrt{6}$, and establishes Theorem 4: almost all self-visible
$K$-polytopes in $\Omega_K(p, N)$ are super-regular with pairwise normalized distances near
$1 / \sqrt{6}$.

## Main declarations

- `Papers.«arxiv-2410.14473».avgSqDistBox`,
  `Papers.«arxiv-2410.14473».avgSqDistBox_def`,
  `Papers.«arxiv-2410.14473».avgSqDistBox_eq`: average squared normalized distance on
  $\mathscr{B}(p, N)^2$ and its exact formula
  $\frac{N + 1}{6 N}(1 - p^{-1} - p^{-2})$.
- `Papers.«arxiv-2410.14473».secondMomentBox`,
  `Papers.«arxiv-2410.14473».secondMomentBox_def`,
  `Papers.«arxiv-2410.14473».secondMomentBox_nonneg`,
  `Papers.«arxiv-2410.14473».secondMomentBox_le`: second moment about the mean of squared
  normalized distances on $\mathscr{B}(p, N)^2$, nonnegativity, and its $8 / p$ upper bound.
- `Papers.«arxiv-2410.14473».almost_all_box_polytopes_superRegular`: concentration of $K$-tuples in
  $\mathscr{B}(p, N)^K$ with pairwise normalized distances within $\varepsilon$ of $1 / \sqrt{6}$.
- `Papers.«arxiv-2410.14473».almost_all_selfVisible_polytopes_superRegular`: concentration of
  self-visible $K$-polytopes in $\Omega_K(p, N)$ with pairwise normalized distances within
  $\varepsilon$ of $1 / \sqrt{6}$ (together with nonemptiness of $\Omega_K(p, N)$).

## Source correspondence

Formalizes Subsection 1.2 ("Pyramids with leveled heights", `\label{TheoremKVisibilityeps}`) of
`arXiv:2410.14473v1`.
-/

public section

namespace Papers.arxiv_2410_14473

open scoped BigOperators

/-! ### Exact first moment on $\mathscr{B}(p, N)^2$ -/

/-- The average of the squared normalized distance $(\mathfrak{d}_{p, N}(\alpha, \beta))^2$
over all pairs $(\alpha, \beta) \in \mathscr{B}(p, N)^2$. -/
noncomputable def avgSqDistBox {p : ℕ} (hp : p.Prime) (N : ℕ) : ℝ :=
  (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ *
    ∑ α ∈ cyclotomicBox p N, ∑ β ∈ cyclotomicBox p N, (normalizedDist hp N α β) ^ 2

/-- Definitional unfolding lemma for `avgSqDistBox`. -/
theorem avgSqDistBox_def {p : ℕ} (hp : p.Prime) (N : ℕ) :
    avgSqDistBox hp N =
      (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ *
        ∑ α ∈ cyclotomicBox p N, ∑ β ∈ cyclotomicBox p N, (normalizedDist hp N α β) ^ 2 := by rfl

private def boxInterval (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

private lemma card_boxInterval (N : ℕ) : (boxInterval N).card = 2 * N + 1 := by
  rw [boxInterval, Int.card_Icc]; omega

private lemma sum_piFinset_one_coord {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) (j : ι) (f : α → ℝ) :
    (S.card : ℝ) * ∑ a ∈ Fintype.piFinset (fun _ : ι ↦ S), f (a j) =
      ((Fintype.piFinset fun _ : ι ↦ S).card : ℝ) * ∑ x ∈ S, f x := by
  classical
  let rest := Fintype.piFinset fun _ : {i : ι // i ≠ j} ↦ S
  let fwd : (ι → α) → α × ({i : ι // i ≠ j} → α) := fun a ↦ (a j, fun m ↦ a m.1)
  let bwd : α × ({i : ι // i ≠ j} → α) → (ι → α) :=
    fun x m ↦ if h : m = j then x.1 else x.2 ⟨m, h⟩
  have hmem_fwd : ∀ a ∈ Fintype.piFinset (fun _ : ι ↦ S), fwd a ∈ S ×ˢ rest := by
    intro a ha
    rw [Fintype.mem_piFinset] at ha
    rw [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨ha j, fun m ↦ ha m.1⟩
  have hmem_bwd : ∀ x ∈ S ×ˢ rest, bwd x ∈ Fintype.piFinset (fun _ : ι ↦ S) := by
    intro x hx
    rw [Finset.mem_product, Fintype.mem_piFinset] at hx
    rw [Fintype.mem_piFinset]
    intro m; dsimp only [bwd]; split_ifs
    · exact hx.1
    · exact hx.2 _
  have hleft : ∀ a ∈ Fintype.piFinset (fun _ : ι ↦ S), bwd (fwd a) = a :=
    fun a _ ↦ by
      ext m; dsimp only [fwd, bwd]; split_ifs with hm
      · rw [hm]
      · rfl
  have hright : ∀ x ∈ S ×ˢ rest, fwd (bwd x) = x := fun x _ ↦ by
    ext1
    · dsimp only [fwd, bwd]; simp
    · ext m; dsimp only [fwd, bwd]; simp [m.2]
  have hcard : (Fintype.piFinset fun _ : ι ↦ S).card = S.card * rest.card := by
    rw [← Finset.card_product]
    exact Finset.card_nbij' fwd bwd
      (fun a ha ↦ Finset.mem_coe.mpr (hmem_fwd a (Finset.mem_coe.mp ha)))
      (fun x hx ↦ Finset.mem_coe.mpr (hmem_bwd x (Finset.mem_coe.mp hx)))
      (fun a ha ↦ hleft a (Finset.mem_coe.mp ha))
      (fun x hx ↦ hright x (Finset.mem_coe.mp hx))
  have hsum : ∑ a ∈ Fintype.piFinset (fun _ : ι ↦ S), f (a j) =
      (rest.card : ℝ) * ∑ x ∈ S, f x := by
    have hnb : ∑ a ∈ Fintype.piFinset (fun _ : ι ↦ S), f (a j) = ∑ x ∈ S ×ˢ rest, f x.1 :=
      Finset.sum_nbij' fwd bwd hmem_fwd hmem_bwd hleft hright (fun _ _ ↦ rfl)
    rw [hnb, Finset.sum_product]
    simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum, hcard]
  push_cast
  ring

private lemma sum_piFinset_two_coords_fun {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) {j k : ι} (hjk : j ≠ k) (F : α → α → ℝ) :
    (S.card : ℝ) ^ 2 * ∑ a ∈ Fintype.piFinset (fun _ : ι ↦ S), F (a j) (a k) =
      ((Fintype.piFinset fun _ : ι ↦ S).card : ℝ) * ∑ xy ∈ S ×ˢ S, F xy.1 xy.2 := by
  classical
  let rest := Fintype.piFinset fun _ : {i : ι // i ≠ j ∧ i ≠ k} ↦ S
  let fwd : (ι → α) → (α × α) × ({i : ι // i ≠ j ∧ i ≠ k} → α) :=
    fun a ↦ ((a j, a k), fun m ↦ a m.1)
  let bwd : (α × α) × ({i : ι // i ≠ j ∧ i ≠ k} → α) → (ι → α) :=
    fun x m ↦ if h1 : m = j then x.1.1 else if h2 : m = k then x.1.2 else x.2 ⟨m, h1, h2⟩
  have hmem_fwd : ∀ a ∈ Fintype.piFinset (fun _ : ι ↦ S), fwd a ∈ (S ×ˢ S) ×ˢ rest := by
    intro a ha
    rw [Fintype.mem_piFinset] at ha
    rw [Finset.mem_product, Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨⟨ha j, ha k⟩, fun m ↦ ha m.1⟩
  have hmem_bwd : ∀ x ∈ (S ×ˢ S) ×ˢ rest, bwd x ∈ Fintype.piFinset (fun _ : ι ↦ S) := by
    intro x hx
    rw [Finset.mem_product, Finset.mem_product, Fintype.mem_piFinset] at hx
    rw [Fintype.mem_piFinset]
    intro m; dsimp only [bwd]; split_ifs
    · exact hx.1.1
    · exact hx.1.2
    · exact hx.2 _
  have hleft : ∀ a ∈ Fintype.piFinset (fun _ : ι ↦ S), bwd (fwd a) = a :=
    fun a _ ↦ by
      ext m; dsimp only [fwd, bwd]; split_ifs with hm1 hm2
      · rw [hm1]
      · rw [hm2]
      · rfl
  have hright : ∀ x ∈ (S ×ˢ S) ×ˢ rest, fwd (bwd x) = x := fun x _ ↦ by
    ext1
    · dsimp only [fwd, bwd]; simp [hjk.symm]
    · ext m; dsimp only [fwd, bwd]; simp [m.2.1, m.2.2]
  have hcard : (Fintype.piFinset fun _ : ι ↦ S).card = S.card ^ 2 * rest.card := by
    rw [sq, ← Finset.card_product, ← Finset.card_product]
    exact Finset.card_nbij' fwd bwd
      (fun a ha ↦ Finset.mem_coe.mpr (hmem_fwd a (Finset.mem_coe.mp ha)))
      (fun x hx ↦ Finset.mem_coe.mpr (hmem_bwd x (Finset.mem_coe.mp hx)))
      (fun a ha ↦ hleft a (Finset.mem_coe.mp ha))
      (fun x hx ↦ hright x (Finset.mem_coe.mp hx))
  have hsum : ∑ a ∈ Fintype.piFinset (fun _ : ι ↦ S), F (a j) (a k) =
      (rest.card : ℝ) * ∑ xy ∈ S ×ˢ S, F xy.1 xy.2 := by
    have hnb : ∑ a ∈ Fintype.piFinset (fun _ : ι ↦ S), F (a j) (a k) =
        ∑ x ∈ (S ×ˢ S) ×ˢ rest, F x.1.1 x.1.2 :=
      Finset.sum_nbij' fwd bwd hmem_fwd hmem_bwd hleft hright (fun _ _ ↦ rfl)
    rw [hnb, Finset.sum_product]
    simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum, hcard]
  push_cast
  ring

private lemma sum_piFinset_two_coords {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) {j k : ι} (hjk : j ≠ k) (f g : α → ℝ) :
    (S.card : ℝ) ^ 2 * ∑ a ∈ Fintype.piFinset (fun _ : ι ↦ S), f (a j) * g (a k) =
      ((Fintype.piFinset fun _ : ι ↦ S).card : ℝ) * (∑ x ∈ S, f x) * (∑ y ∈ S, g y) := by
  have h := sum_piFinset_two_coords_fun S hjk (fun x y ↦ f x * g y)
  rw [Finset.sum_product] at h
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul] at h
  linarith

private lemma sum_boxCoords_pair_eq_piFinset (p N : ℕ) (f : (Fin (p - 1) → ℤ × ℤ) → ℝ) :
    ∑ a ∈ boxCoords p N, ∑ b ∈ boxCoords p N, f (fun j ↦ (a j, b j)) =
      ∑ ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N), f ab := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun ab j ↦ (ab.1 j, ab.2 j))
    (fun c ↦ (fun j ↦ (c j).1, fun j ↦ (c j).2)) ?_ ?_ ?_ ?_ ?_
  · intro ab hab
    rw [Finset.mem_product, boxCoords_def, Fintype.mem_piFinset, Fintype.mem_piFinset] at hab
    rw [Fintype.mem_piFinset]
    exact fun j ↦ Finset.mem_product.mpr ⟨hab.1 j, hab.2 j⟩
  · intro c hc
    rw [Fintype.mem_piFinset] at hc
    rw [Finset.mem_product, boxCoords_def, Fintype.mem_piFinset, Fintype.mem_piFinset]
    exact ⟨fun j ↦ (Finset.mem_product.mp (hc j)).1, fun j ↦ (Finset.mem_product.mp (hc j)).2⟩
  · intro ab _; ext <;> rfl
  · intro c _; rfl
  · intro ab _; rfl

private lemma sum_boxInterval_self (N : ℕ) : ∑ k ∈ boxInterval N, (k : ℝ) = 0 := by
  have hneg : ∑ k ∈ boxInterval N, ((-k : ℤ) : ℝ) = ∑ k ∈ boxInterval N, (k : ℝ) := by
    refine Finset.sum_nbij (fun k ↦ -k) ?_ ?_ ?_ ?_
    · intro k hk; rw [boxInterval, Finset.mem_Icc] at hk ⊢; omega
    · intro _ _ _ _ h; exact neg_inj.mp h
    · intro k hk
      rw [Finset.mem_coe, boxInterval, Finset.mem_Icc] at hk
      exact ⟨-k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), neg_neg k⟩
    · intro _ _; rfl
  simp only [Int.cast_neg, Finset.sum_neg_distrib] at hneg
  linarith

private lemma sum_boxInterval_sq (N : ℕ) :
    ∑ k ∈ boxInterval N, (k : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) / 3 := by
  induction N with
  | zero =>
    have h0 : boxInterval 0 = {0} := by
      ext k; simp only [boxInterval, Finset.mem_Icc, Finset.mem_singleton, Nat.cast_zero, neg_zero]
      omega
    rw [h0, Finset.sum_singleton]; norm_num
  | succ N ih =>
    have hstep : boxInterval (N + 1) =
        insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (boxInterval N)) := by
      ext k; simp only [boxInterval, Finset.mem_Icc, Finset.mem_insert]; omega
    have h1 : (-((N + 1 : ℕ) : ℤ)) ∉ insert ((N + 1 : ℕ) : ℤ) (boxInterval N) := by
      simp only [boxInterval, Finset.mem_insert, Finset.mem_Icc]; omega
    have h2 : ((N + 1 : ℕ) : ℤ) ∉ boxInterval N := by
      simp only [boxInterval, Finset.mem_Icc]; omega
    rw [hstep, Finset.sum_insert h1, Finset.sum_insert h2, ih]; push_cast; ring

private lemma sum_boxInterval_pair_diff_sq (N : ℕ) :
    ∑ xy ∈ boxInterval N ×ˢ boxInterval N, ((xy.2 - xy.1 : ℤ) : ℝ) ^ 2 =
      ((boxInterval N).card : ℝ) ^ 2 * (2 * (N : ℝ) * ((N : ℝ) + 1) / 3) := by
  rw [Finset.sum_product]
  have hinner : ∀ x : ℤ, ∑ y ∈ boxInterval N, ((y - x : ℤ) : ℝ) ^ 2 =
      (N : ℝ) * ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) / 3 +
        ((boxInterval N).card : ℝ) * (x : ℝ) ^ 2 := fun x ↦ by
    have hexp : ∀ y : ℤ, ((y - x : ℤ) : ℝ) ^ 2 =
        (y : ℝ) ^ 2 - 2 * (x : ℝ) * (y : ℝ) + (x : ℝ) ^ 2 := fun y ↦ by push_cast; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, sum_boxInterval_self, sum_boxInterval_sq]
    ring
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    sum_boxInterval_sq, card_boxInterval]
  push_cast; ring

private lemma sum_piFinset_pair_flip_eq {p N : ℕ} (j : Fin (p - 1))
    (F : (Fin (p - 1) → ℤ × ℤ) → ℝ) :
    ∑ ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N),
        F (Function.update ab j (-((ab j).1), -((ab j).2))) =
      ∑ ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N), F ab := by
  let inv : (Fin (p - 1) → ℤ × ℤ) → (Fin (p - 1) → ℤ × ℤ) :=
    fun ab ↦ Function.update ab j (-((ab j).1), -((ab j).2))
  have hmem : ∀ ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N),
      inv ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N) := by
    intro ab hab
    rw [Fintype.mem_piFinset] at hab ⊢
    intro i; dsimp only [inv]
    by_cases hij : i = j
    · subst hij
      have hij0 := Finset.mem_product.mp (hab i)
      rw [Function.update_self, Finset.mem_product]
      simp only [boxInterval, Finset.mem_Icc] at hij0 ⊢
      exact ⟨by omega, by omega⟩
    · rw [Function.update_of_ne hij]; exact hab i
  have hinv_invol : ∀ ab, inv (inv ab) = ab := fun ab ↦ by
    ext i : 1; dsimp only [inv]
    by_cases hij : i = j
    · subst hij; rw [Function.update_self, Function.update_self]
      exact Prod.ext (neg_neg _) (neg_neg _)
    · rw [Function.update_of_ne hij, Function.update_of_ne hij]
  exact Finset.sum_nbij' inv inv hmem hmem (fun ab _ ↦ hinv_invol ab) (fun ab _ ↦ hinv_invol ab)
    (fun _ _ ↦ rfl)

private lemma sum_piFinset_pair_odd_eq_zero {p N : ℕ} (j : Fin (p - 1))
    (F : (Fin (p - 1) → ℤ × ℤ) → ℝ)
    (hodd : ∀ ab, F (Function.update ab j (-((ab j).1), -((ab j).2))) = -F ab) :
    ∑ ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N), F ab = 0 := by
  have h1 := sum_piFinset_pair_flip_eq (p := p) (N := N) j F
  simp_rw [hodd, Finset.sum_neg_distrib] at h1
  linarith

private lemma card_piFinset_boxInterval_pair {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ((Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N)).card : ℝ) =
      ((cyclotomicBox p N).card : ℝ) ^ 2 := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_product, ← sq, card_boxInterval, card_cyclotomicBox hp N]
  push_cast; rw [← pow_mul, ← pow_mul, mul_comm 2 (p - 1)]

private lemma avg_sq_diff_coord {p : ℕ} (hp : p.Prime) (N : ℕ) (j : Fin (p - 1)) :
    (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ *
      ∑ ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N),
        (((ab j).2 - (ab j).1 : ℤ) : ℝ) ^ 2 =
      2 * (N : ℝ) * ((N : ℝ) + 1) / 3 := by
  have h1 := sum_piFinset_one_coord (boxInterval N ×ˢ boxInterval N) j
    (fun xy ↦ ((xy.2 - xy.1 : ℤ) : ℝ) ^ 2)
  rw [sum_boxInterval_pair_diff_sq, Finset.card_product, ← sq,
    card_piFinset_boxInterval_pair hp N] at h1
  have hcard_pos : (0 : ℝ) < ((boxInterval N).card : ℝ) ^ 2 := by
    rw [card_boxInterval]; positivity
  have hbox_pos : (0 : ℝ) < ((cyclotomicBox p N).card : ℝ) ^ 2 := by
    rw [card_cyclotomicBox hp N]; positivity
  have hsum_eq :
      ∑ ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N),
        (((ab j).2 - (ab j).1 : ℤ) : ℝ) ^ 2 =
      ((cyclotomicBox p N).card : ℝ) ^ 2 * (2 * (N : ℝ) * ((N : ℝ) + 1) / 3) := by
    rw [Nat.cast_pow] at h1
    exact mul_left_cancel₀ hcard_pos.ne' (by linarith)
  rw [hsum_eq, inv_mul_cancel_left₀ hbox_pos.ne']

private lemma norm_sq_coords_boxCoords {p : ℕ} (hp : p.Prime) (N : ℕ)
    (a b : Fin (p - 1) → ℤ) :
    (normalizedDist hp N (fromIntCoords p a) (fromIntCoords p b)) ^ 2 =
      ((p : ℝ) ^ 2 * (∑ j : Fin (p - 1), ((b j - a j : ℤ) : ℝ) ^ 2) -
        ((p : ℝ) + 1) * (∑ j : Fin (p - 1), ((b j - a j : ℤ) : ℝ)) ^ 2) /
      (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
  rw [normalizedDist_sq_eq_coords hp N]
  have hE : (euclideanNorm hp (fromIntCoords p b - fromIntCoords p a)) ^ 2 =
      ∑ j : Fin (p - 1), ((b j - a j : ℤ) : ℝ) ^ 2 := by
    rw [euclideanNorm_sq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coords_sub, Pi.sub_apply, coords_fromIntCoords hp, coords_fromIntCoords hp]
    push_cast; rfl
  have hT : (Algebra.trace ℚ (cyclotomicSubfield p)
      (fromIntCoords p b - fromIntCoords p a) : ℝ) ^ 2 =
      (∑ j : Fin (p - 1), ((b j - a j : ℤ) : ℝ)) ^ 2 := by
    rw [trace_eq_neg_sum_coords hp]
    have hsum : (∑ j : Fin (p - 1),
        coords hp (fromIntCoords p b - fromIntCoords p a) j : ℝ) =
        ∑ j : Fin (p - 1), ((b j - a j : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coords_sub, Pi.sub_apply, coords_fromIntCoords hp, coords_fromIntCoords hp]
      push_cast; rfl
    rw [Rat.cast_neg, neg_sq, Rat.cast_sum, hsum]
  rw [hE, hT]

private lemma sum_piFinset_pair_diff_prod_eq_zero {p : ℕ} (N : ℕ) {j k : Fin (p - 1)}
    (hjk : j ≠ k) :
    ∑ ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N),
        (((ab j).2 - (ab j).1 : ℤ) : ℝ) * (((ab k).2 - (ab k).1 : ℤ) : ℝ) = 0 := by
  refine sum_piFinset_pair_odd_eq_zero j _ fun ab ↦ ?_
  rw [Function.update_self, Function.update_of_ne hjk.symm]
  push_cast; ring

private lemma sum_piFinset_pair_trace_sq_eq {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N),
        (∑ j : Fin (p - 1), (((ab j).2 - (ab j).1 : ℤ) : ℝ)) ^ 2 =
      ((cyclotomicBox p N).card : ℝ) ^ 2 *
        (((p : ℝ) - 1) * (2 * (N : ℝ) * ((N : ℝ) + 1) / 3)) := by
  have hexp : ∀ ab : Fin (p - 1) → ℤ × ℤ,
      (∑ j : Fin (p - 1), (((ab j).2 - (ab j).1 : ℤ) : ℝ)) ^ 2 =
        ∑ j : Fin (p - 1), ∑ k : Fin (p - 1),
          (((ab j).2 - (ab j).1 : ℤ) : ℝ) * (((ab k).2 - (ab k).1 : ℤ) : ℝ) := fun ab ↦ by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin (p - 1),
      ∑ ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N),
          ∑ k : Fin (p - 1),
            (((ab j).2 - (ab j).1 : ℤ) : ℝ) * (((ab k).2 - (ab k).1 : ℤ) : ℝ) =
        ((cyclotomicBox p N).card : ℝ) ^ 2 * (2 * (N : ℝ) * ((N : ℝ) + 1) / 3) := fun j ↦ by
    rw [Finset.sum_comm]
    have hdiag : ∀ k : Fin (p - 1),
        ∑ ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N),
            (((ab j).2 - (ab j).1 : ℤ) : ℝ) * (((ab k).2 - (ab k).1 : ℤ) : ℝ) =
          if k = j then
            ((cyclotomicBox p N).card : ℝ) ^ 2 * (2 * (N : ℝ) * ((N : ℝ) + 1) / 3)
          else 0 := fun k ↦ by
      split_ifs with hkj
      · subst hkj
        have havg := avg_sq_diff_coord hp N k
        have hbox_pos : (0 : ℝ) < ((cyclotomicBox p N).card : ℝ) ^ 2 := by
          rw [card_cyclotomicBox hp N]; positivity
        have hsq : ∀ ab : Fin (p - 1) → ℤ × ℤ,
            (((ab k).2 - (ab k).1 : ℤ) : ℝ) * (((ab k).2 - (ab k).1 : ℤ) : ℝ) =
              (((ab k).2 - (ab k).1 : ℤ) : ℝ) ^ 2 := fun _ ↦ (sq _).symm
        simp_rw [hsq]
        rw [← havg, mul_inv_cancel_left₀ hbox_pos.ne']
      · exact sum_piFinset_pair_diff_prod_eq_zero N (Ne.symm hkj)
    simp_rw [hdiag, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc ∑ j : Fin (p - 1), ∑ ab ∈ Fintype.piFinset
          (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N),
          ∑ k : Fin (p - 1), (((ab j).2 - (ab j).1 : ℤ) : ℝ) * (((ab k).2 - (ab k).1 : ℤ) : ℝ)
      = ∑ _j : Fin (p - 1),
          ((cyclotomicBox p N).card : ℝ) ^ 2 * (2 * (N : ℝ) * ((N : ℝ) + 1) / 3) :=
        Finset.sum_congr rfl fun j _ ↦ hinner j
    _ = ((cyclotomicBox p N).card : ℝ) ^ 2 *
          (((p : ℝ) - 1) * (2 * (N : ℝ) * ((N : ℝ) + 1) / 3)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub hp.pos, Nat.cast_one]
        ring

/-- Exact formula for the average squared normalized distance across $\mathscr{B}(p, N)$:
$A_{p, N}(\mathscr{B}, \mathscr{B}) = \frac{N + 1}{6 N}\bigl(1 - p^{-1} - p^{-2}\bigr)$. -/
theorem avgSqDistBox_eq {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) :
    avgSqDistBox hp N =
      ((N : ℝ) + 1) / (6 * (N : ℝ)) * (1 - 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) := by
  rw [avgSqDistBox_def, sum_cyclotomicBox hp N]
  simp_rw [sum_cyclotomicBox hp N, norm_sq_coords_boxCoords hp N]
  have hpi := sum_boxCoords_pair_eq_piFinset p N (fun ab ↦
    ((p : ℝ) ^ 2 * (∑ j : Fin (p - 1), (((ab j).2 - (ab j).1 : ℤ) : ℝ) ^ 2) -
      ((p : ℝ) + 1) * (∑ j : Fin (p - 1), (((ab j).2 - (ab j).1 : ℤ) : ℝ)) ^ 2) /
    (4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)))
  rw [hpi]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hbox_pos : (0 : ℝ) < ((cyclotomicBox p N).card : ℝ) ^ 2 := by
    rw [card_cyclotomicBox hp N]; positivity
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hE :
      ∑ ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N),
          ∑ j : Fin (p - 1), (((ab j).2 - (ab j).1 : ℤ) : ℝ) ^ 2 =
        ((cyclotomicBox p N).card : ℝ) ^ 2 *
          (((p : ℝ) - 1) * (2 * (N : ℝ) * ((N : ℝ) + 1) / 3)) := by
    rw [Finset.sum_comm]
    have hcoord : ∀ j : Fin (p - 1),
        ∑ ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N),
            (((ab j).2 - (ab j).1 : ℤ) : ℝ) ^ 2 =
          ((cyclotomicBox p N).card : ℝ) ^ 2 * (2 * (N : ℝ) * ((N : ℝ) + 1) / 3) := fun j ↦ by
      rw [← avg_sq_diff_coord hp N j, mul_inv_cancel_left₀ hbox_pos.ne']
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hp.pos, Nat.cast_one]
    ring
  rw [hE, sum_piFinset_pair_trace_sq_eq hp N]
  have hBc : ((cyclotomicBox p N).card : ℝ) ≠ 0 := by
    rw [card_cyclotomicBox hp N]; positivity
  field_simp [hBc, hNpos.ne', hppos.ne', hp1.ne']
  ring

/-! ### Second moment bound on $\mathscr{B}(p, N)^2$ -/

/-- The second moment (variance) of the squared normalized distance on $\mathscr{B}(p, N)$ about
its mean `avgSqDistBox hp N`. -/
noncomputable def secondMomentBox {p : ℕ} (hp : p.Prime) (N : ℕ) : ℝ :=
  (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ *
    ∑ α ∈ cyclotomicBox p N, ∑ β ∈ cyclotomicBox p N,
      ((normalizedDist hp N α β) ^ 2 - avgSqDistBox hp N) ^ 2

/-- Definitional unfolding lemma for `secondMomentBox`. -/
theorem secondMomentBox_def {p : ℕ} (hp : p.Prime) (N : ℕ) :
    secondMomentBox hp N =
      (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ *
        ∑ α ∈ cyclotomicBox p N, ∑ β ∈ cyclotomicBox p N,
          ((normalizedDist hp N α β) ^ 2 - avgSqDistBox hp N) ^ 2 := by rfl

/-- Nonnegativity of `secondMomentBox`. -/
theorem secondMomentBox_nonneg {p : ℕ} (hp : p.Prime) (N : ℕ) :
    0 ≤ secondMomentBox hp N := by
  rw [secondMomentBox_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma exists_odd_coord_of_not_paired {ι : Type*} [DecidableEq ι] {j k m n : ι}
    (heven : ¬ ((j = k ∧ m = n) ∨ (j = m ∧ k = n) ∨ (j = n ∧ k = m))) :
    ∃ i : ι, Odd ((if j = i then 1 else 0) + (if k = i then 1 else 0) +
      (if m = i then 1 else 0) + (if n = i then 1 else 0)) := by
  by_contra h
  have hev : ∀ i : ι, Even ((if j = i then 1 else 0) + (if k = i then 1 else 0) +
      (if m = i then 1 else 0) + (if n = i then 1 else 0)) :=
    fun i ↦ Nat.not_odd_iff_even.mp (fun ho ↦ h ⟨i, ho⟩)
  obtain ⟨aj, haj⟩ := hev j
  obtain ⟨ak, hak⟩ := hev k
  obtain ⟨am, ham⟩ := hev m
  by_cases hjk : j = k
  · subst hjk
    by_cases hjm : j = m
    · subst hjm
      by_cases hjn : j = n
      · exact heven (Or.inl ⟨rfl, hjn⟩)
      · simp only [↓reduceIte, Ne.symm hjn] at haj; omega
    · by_cases hjn : j = n
      · subst hjn; simp only [↓reduceIte, Ne.symm hjm] at haj; omega
      · by_cases hmn : m = n
        · exact heven (Or.inl ⟨rfl, hmn⟩)
        · simp only [↓reduceIte, hjm, Ne.symm hmn] at ham; omega
  · by_cases hjm : j = m
    · subst hjm
      by_cases hjn : j = n
      · subst hjn; simp only [↓reduceIte, Ne.symm hjk] at haj; omega
      · by_cases hkn : k = n
        · exact heven (Or.inr (Or.inl ⟨rfl, hkn⟩))
        · simp only [↓reduceIte, hjk, Ne.symm hkn] at hak; omega
    · by_cases hjn : j = n
      · subst hjn
        by_cases hkm : k = m
        · exact heven (Or.inr (Or.inr ⟨rfl, hkm⟩))
        · simp only [↓reduceIte, hjk, Ne.symm hkm] at hak; omega
      · simp only [↓reduceIte, Ne.symm hjk, Ne.symm hjm, Ne.symm hjn] at haj
        omega

private lemma sum_piFinset_pair_quad_odd_eq_zero {p : ℕ} (N : ℕ) {j k m n : Fin (p - 1)}
    (heven : ¬ ((j = k ∧ m = n) ∨ (j = m ∧ k = n) ∨ (j = n ∧ k = m))) :
    ∑ ab ∈ Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N),
        (((ab j).2 - (ab j).1 : ℤ) : ℝ) * (((ab k).2 - (ab k).1 : ℤ) : ℝ) *
          (((ab m).2 - (ab m).1 : ℤ) : ℝ) * (((ab n).2 - (ab n).1 : ℤ) : ℝ) = 0 := by
  obtain ⟨i, hi⟩ := exists_odd_coord_of_not_paired heven
  refine sum_piFinset_pair_odd_eq_zero i _ fun ab ↦ ?_
  let f : Fin (p - 1) → ℝ := fun l ↦ (((ab l).2 - (ab l).1 : ℤ) : ℝ)
  have hupd : ∀ l : Fin (p - 1),
      (((Function.update ab i (-((ab i).1), -((ab i).2)) l).2 -
          (Function.update ab i (-((ab i).1), -((ab i).2)) l).1 : ℤ) : ℝ) =
        (-1 : ℝ) ^ (if l = i then 1 else 0) * f l := fun l ↦ by
    by_cases hli : l = i
    · subst hli; rw [Function.update_self]
      simp only [ite_true, pow_one, f]; push_cast; ring
    · rw [Function.update_of_ne hli]; simp [hli, f]
  simp_rw [hupd]
  calc (((-1 : ℝ) ^ (if j = i then 1 else 0) * f j) *
          ((-1 : ℝ) ^ (if k = i then 1 else 0) * f k) *
          ((-1 : ℝ) ^ (if m = i then 1 else 0) * f m) *
          ((-1 : ℝ) ^ (if n = i then 1 else 0) * f n))
      = (-1 : ℝ) ^ ((if j = i then 1 else 0) + (if k = i then 1 else 0) +
          (if m = i then 1 else 0) + (if n = i then 1 else 0)) *
          (f j * f k * f m * f n) := by
        rw [pow_add, pow_add, pow_add]; ring
    _ = -(f j * f k * f m * f n) := by rw [hi.neg_one_pow, neg_one_mul]

private lemma boxInterval_pair_diff_abs_le {N : ℕ} {x y : ℤ}
    (hx : x ∈ boxInterval N) (hy : y ∈ boxInterval N) :
    |((y - x : ℤ) : ℝ)| ≤ 2 * (N : ℝ) := by
  simp only [boxInterval, Finset.mem_Icc] at hx hy
  have hxR : -(N : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hx
  have hyR : -(N : ℝ) ≤ (y : ℝ) ∧ (y : ℝ) ≤ (N : ℝ) := by exact_mod_cast hy
  rw [abs_le]; push_cast; constructor <;> linarith

private lemma secondMomentBox_E_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {N : ℕ} (hN : 1 ≤ N) :
    let B2 := Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N)
    let D : ℝ := 4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)
    let m2 : ℝ := 2 * (N : ℝ) * ((N : ℝ) + 1) / 3
    let XE : (Fin (p - 1) → ℤ × ℤ) → ℝ :=
      fun ab ↦ (p : ℝ) ^ 2 * (∑ j : Fin (p - 1), (((ab j).2 - (ab j).1 : ℤ) : ℝ) ^ 2) / D
    let muE : ℝ := (p : ℝ) ^ 2 * ((p : ℝ) - 1) * m2 / D
    (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ * ∑ ab ∈ B2, (XE ab - muE) ^ 2 ≤ 3 / (2 * (p : ℝ)) := by
  classical
  set B2 := Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N)
  set D : ℝ := 4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)
  set m2 : ℝ := 2 * (N : ℝ) * ((N : ℝ) + 1) / 3
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hBc : ((cyclotomicBox p N).card : ℝ) ≠ 0 := by
    rw [card_cyclotomicBox hp N]; positivity
  let Z : (Fin (p - 1) → ℤ × ℤ) → Fin (p - 1) → ℝ :=
    fun ab j ↦ (((ab j).2 - (ab j).1 : ℤ) : ℝ) ^ 2 - m2
  have hXE_diff : ∀ ab,
      ((p : ℝ) ^ 2 * (∑ j : Fin (p - 1), (((ab j).2 - (ab j).1 : ℤ) : ℝ) ^ 2) / D -
        (p : ℝ) ^ 2 * ((p : ℝ) - 1) * m2 / D) =
        (p : ℝ) ^ 2 / D * ∑ j : Fin (p - 1), Z ab j := by
    intro ab; dsimp only [Z]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hp.pos, Nat.cast_one]
    ring
  have hZ_sum_sq : ∑ ab ∈ B2, (∑ j : Fin (p - 1), Z ab j) ^ 2 =
      ∑ j : Fin (p - 1), ∑ ab ∈ B2, (Z ab j) ^ 2 := by
    have hexp : ∀ ab, (∑ j : Fin (p - 1), Z ab j) ^ 2 =
        ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), Z ab j * Z ab k := fun ab ↦ by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hexp]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    have hcross : ∀ k : Fin (p - 1),
        ∑ ab ∈ B2, Z ab j * Z ab k = if k = j then ∑ ab ∈ B2, (Z ab j) ^ 2 else 0 := fun k ↦ by
      split_ifs with hkj
      · subst hkj; exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
      · have htwo := sum_piFinset_two_coords (boxInterval N ×ˢ boxInterval N) (Ne.symm hkj)
          (fun xy ↦ ((xy.2 - xy.1 : ℤ) : ℝ) ^ 2 - m2)
          (fun xy ↦ ((xy.2 - xy.1 : ℤ) : ℝ) ^ 2 - m2)
        have hS0 : ∑ xy ∈ boxInterval N ×ˢ boxInterval N,
            (((xy.2 - xy.1 : ℤ) : ℝ) ^ 2 - m2) = 0 := by
          rw [Finset.sum_sub_distrib, sum_boxInterval_pair_diff_sq, Finset.sum_const,
            Finset.card_product, ← sq, nsmul_eq_mul]
          dsimp only [m2]; push_cast; ring
        rw [hS0, mul_zero] at htwo
        have hcardS : ((boxInterval N ×ˢ boxInterval N).card : ℝ) ^ 2 ≠ 0 := by
          rw [Finset.card_product, card_boxInterval]; positivity
        exact (mul_eq_zero.mp htwo).resolve_left hcardS
    simp_rw [hcross, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hZ_bound : ∀ ab ∈ B2, ∀ j : Fin (p - 1), (Z ab j) ^ 2 ≤ 16 * (N : ℝ) ^ 4 := by
    intro ab hab j
    have habj := Finset.mem_product.mp (Fintype.mem_piFinset.mp hab j)
    have hdiff_abs := boxInterval_pair_diff_abs_le habj.1 habj.2
    have hu2_le : (((ab j).2 - (ab j).1 : ℤ) : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (((ab j).2 - (ab j).1 : ℤ) : ℝ)]
    have hm2_nonneg : 0 ≤ m2 := by dsimp only [m2]; positivity
    have hm2_le : m2 ≤ 4 * (N : ℝ) ^ 2 := by
      dsimp only [m2]; have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have hZ_abs : |Z ab j| ≤ 4 * (N : ℝ) ^ 2 := by
      dsimp only [Z]; rw [abs_le]
      constructor <;> linarith [sq_nonneg (((ab j).2 - (ab j).1 : ℤ) : ℝ)]
    rw [← sq_abs (Z ab j)]; nlinarith [abs_nonneg (Z ab j)]
  have hsum_Z_le : ∑ j : Fin (p - 1), ∑ ab ∈ B2, (Z ab j) ^ 2 ≤
      ((p : ℝ) - 1) * (((cyclotomicBox p N).card : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4)) := by
    have hinner : ∀ j ∈ (Finset.univ : Finset (Fin (p - 1))),
        ∑ ab ∈ B2, (Z ab j) ^ 2 ≤ ((cyclotomicBox p N).card : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4) := by
      intro j _
      calc ∑ ab ∈ B2, (Z ab j) ^ 2
          ≤ ∑ _ab ∈ B2, (16 * (N : ℝ) ^ 4) := Finset.sum_le_sum fun ab hab ↦ hZ_bound ab hab j
        _ = (B2.card : ℝ) * (16 * (N : ℝ) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((cyclotomicBox p N).card : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4) := by
            rw [card_piFinset_boxInterval_pair hp N]
    calc ∑ j : Fin (p - 1), ∑ ab ∈ B2, (Z ab j) ^ 2
        ≤ ∑ _j : Fin (p - 1), ((cyclotomicBox p N).card : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4) :=
          Finset.sum_le_sum hinner
      _ = ((p : ℝ) - 1) * (((cyclotomicBox p N).card : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub hp.pos, Nat.cast_one]
  simp_rw [hXE_diff, mul_pow, ← Finset.mul_sum]
  rw [hZ_sum_sq]
  calc (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ *
        (((p : ℝ) ^ 2 / D) ^ 2 * ∑ j : Fin (p - 1), ∑ ab ∈ B2, (Z ab j) ^ 2)
      ≤ (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ *
          (((p : ℝ) ^ 2 / D) ^ 2 *
            (((p : ℝ) - 1) * (((cyclotomicBox p N).card : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4)))) := by
        gcongr
    _ = 1 / ((p : ℝ) - 1) := by
        dsimp only [D]; field_simp [hBc, hNpos.ne', hppos.ne', hp1.ne']; ring
    _ ≤ 3 / (2 * (p : ℝ)) := by rw [div_le_div_iff₀ hp1 (by positivity)]; linarith

private lemma secondMomentBox_T_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {N : ℕ} (hN : 1 ≤ N) :
    let B2 := Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N)
    let D : ℝ := 4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)
    let m2 : ℝ := 2 * (N : ℝ) * ((N : ℝ) + 1) / 3
    let XT : (Fin (p - 1) → ℤ × ℤ) → ℝ :=
      fun ab ↦ ((p : ℝ) + 1) * (∑ j : Fin (p - 1), (((ab j).2 - (ab j).1 : ℤ) : ℝ)) ^ 2 / D
    let muT : ℝ := ((p : ℝ) + 1) * ((p : ℝ) - 1) * m2 / D
    (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ * ∑ ab ∈ B2, (XT ab - muT) ^ 2 ≤ 5 / (2 * (p : ℝ)) := by
  classical
  set B2 := Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N)
  set D : ℝ := 4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)
  set m2 : ℝ := 2 * (N : ℝ) * ((N : ℝ) + 1) / 3
  set XT : (Fin (p - 1) → ℤ × ℤ) → ℝ :=
    fun ab ↦ ((p : ℝ) + 1) * (∑ j : Fin (p - 1), (((ab j).2 - (ab j).1 : ℤ) : ℝ)) ^ 2 / D
  set muT : ℝ := ((p : ℝ) + 1) * ((p : ℝ) - 1) * m2 / D
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hBc : ((cyclotomicBox p N).card : ℝ) ≠ 0 := by
    rw [card_cyclotomicBox hp N]; positivity
  have hXT_mean : ∑ ab ∈ B2, XT ab = ((cyclotomicBox p N).card : ℝ) ^ 2 * muT := by
    dsimp only [XT, muT]
    rw [← Finset.sum_div, ← Finset.mul_sum, sum_piFinset_pair_trace_sq_eq hp N,
      show ((p : ℝ) + 1) * (((cyclotomicBox p N).card : ℝ) ^ 2 * (((p : ℝ) - 1) * m2)) =
        ((cyclotomicBox p N).card : ℝ) ^ 2 * (((p : ℝ) + 1) * ((p : ℝ) - 1) * m2) by ring,
      mul_div_assoc]
  have hvar_le_second : ∑ ab ∈ B2, (XT ab - muT) ^ 2 ≤ ∑ ab ∈ B2, (XT ab) ^ 2 := by
    have hterm : ∀ ab, (XT ab - muT) ^ 2 = (XT ab) ^ 2 - 2 * muT * XT ab + muT ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    rw [hXT_mean, card_piFinset_boxInterval_pair hp N]
    nlinarith [sq_nonneg (((cyclotomicBox p N).card : ℝ) * muT)]
  let u : (Fin (p - 1) → ℤ × ℤ) → Fin (p - 1) → ℝ :=
    fun ab i ↦ (((ab i).2 - (ab i).1 : ℤ) : ℝ)
  have hXT_sq : ∑ ab ∈ B2, (XT ab) ^ 2 =
      (((p : ℝ) + 1) / D) ^ 2 *
        ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), ∑ m : Fin (p - 1), ∑ n : Fin (p - 1),
          ∑ ab ∈ B2, u ab j * u ab k * u ab m * u ab n := by
    have hterm : ∀ ab, (XT ab) ^ 2 = (((p : ℝ) + 1) / D) ^ 2 *
        ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), ∑ m : Fin (p - 1), ∑ n : Fin (p - 1),
          u ab j * u ab k * u ab m * u ab n := fun ab ↦ by
      dsimp only [XT]
      have hpow4 : ((p : ℝ) + 1) ^ 2 * ((∑ j : Fin (p - 1), u ab j) ^ 2) ^ 2 / D ^ 2 =
          (((p : ℝ) + 1) / D) ^ 2 *
            ((∑ j : Fin (p - 1), u ab j * ∑ k : Fin (p - 1), u ab k) *
              (∑ m : Fin (p - 1), u ab m * ∑ n : Fin (p - 1), u ab n)) := by
        have hsum_sq : (∑ j : Fin (p - 1), u ab j * ∑ k : Fin (p - 1), u ab k) =
            (∑ j : Fin (p - 1), u ab j) ^ 2 := by
          rw [← Finset.sum_mul, sq]
        rw [hsum_sq, div_pow]
        ring
      rw [div_pow, mul_pow, hpow4]
      congr 1
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
  let S4 : Finset (((Fin (p - 1) × Fin (p - 1)) × Fin (p - 1)) × Fin (p - 1)) :=
    Finset.univ.filter (fun t ↦
      (t.1.1.1 = t.1.1.2 ∧ t.1.2 = t.2) ∨ (t.1.1.1 = t.1.2 ∧ t.1.1.2 = t.2) ∨
        (t.1.1.1 = t.2 ∧ t.1.1.2 = t.1.2))
  have hS4_card : (S4.card : ℝ) ≤ 3 * ((p : ℝ) - 1) ^ 2 := by
    let U := (Finset.univ : Finset (Fin (p - 1) × Fin (p - 1)))
    have hsub : S4 ⊆ U.image (fun xy ↦ (((xy.1, xy.1), xy.2), xy.2)) ∪
        U.image (fun xy ↦ (((xy.1, xy.2), xy.1), xy.2)) ∪
        U.image (fun xy ↦ (((xy.1, xy.2), xy.2), xy.1)) := by
      intro ⟨⟨⟨j, k⟩, m⟩, n⟩ ht
      rw [Finset.mem_filter] at ht
      dsimp only at ht
      rw [Finset.mem_union, Finset.mem_union]
      rcases ht.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; left; exact Finset.mem_image.mpr ⟨(j, m), Finset.mem_univ _, rfl⟩
      · left; right; exact Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩
      · right; exact Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩
    have hcard_nat : S4.card ≤ 3 * (p - 1) ^ 2 := by
      calc S4.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ U.card + U.card + U.card :=
            Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
              Finset.card_image_le
        _ = 3 * (p - 1) ^ 2 := by
            rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    have := (Nat.cast_le (α := ℝ)).mpr hcard_nat
    push_cast [Nat.cast_sub hp.pos] at this
    exact this
  have hu_bound : ∀ ab ∈ B2, ∀ j k m n : Fin (p - 1),
      u ab j * u ab k * u ab m * u ab n ≤ 16 * (N : ℝ) ^ 4 := by
    intro ab hab j k m n
    have hub : ∀ i : Fin (p - 1), |u ab i| ≤ 2 * (N : ℝ) := fun i ↦ by
      have habi := Finset.mem_product.mp (Fintype.mem_piFinset.mp hab i)
      exact boxInterval_pair_diff_abs_le habi.1 habi.2
    calc u ab j * u ab k * u ab m * u ab n
        ≤ |u ab j * u ab k * u ab m * u ab n| := le_abs_self _
      _ = |u ab j| * |u ab k| * |u ab m| * |u ab n| := by simp [abs_mul]
      _ ≤ (2 * (N : ℝ)) * (2 * (N : ℝ)) * (2 * (N : ℝ)) * (2 * (N : ℝ)) := by
          gcongr <;> exact hub _
      _ = 16 * (N : ℝ) ^ 4 := by ring
  have h4sum_le :
      ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), ∑ m : Fin (p - 1), ∑ n : Fin (p - 1),
          ∑ ab ∈ B2, u ab j * u ab k * u ab m * u ab n ≤
        3 * ((p : ℝ) - 1) ^ 2 *
          (((cyclotomicBox p N).card : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4)) := by
    let G : ((Fin (p - 1) × Fin (p - 1)) × Fin (p - 1)) × Fin (p - 1) → ℝ :=
      fun t ↦ ∑ ab ∈ B2, u ab t.1.1.1 * u ab t.1.1.2 * u ab t.1.2 * u ab t.2
    have hflat :
        ∑ j : Fin (p - 1), ∑ k : Fin (p - 1), ∑ m : Fin (p - 1), ∑ n : Fin (p - 1),
            ∑ ab ∈ B2, u ab j * u ab k * u ab m * u ab n = ∑ t ∈ S4, G t := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      symm
      refine Finset.sum_subset (Finset.subset_univ S4) fun t _ ht ↦ ?_
      rw [Finset.mem_filter, not_and] at ht
      exact sum_piFinset_pair_quad_odd_eq_zero N (ht (Finset.mem_univ t))
    rw [hflat]
    have hG_le : ∀ t ∈ S4,
        G t ≤ ((cyclotomicBox p N).card : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4) := by
      intro t _
      calc G t
          ≤ ∑ _ab ∈ B2, (16 * (N : ℝ) ^ 4) :=
            Finset.sum_le_sum fun ab hab ↦ hu_bound ab hab t.1.1.1 t.1.1.2 t.1.2 t.2
        _ = (B2.card : ℝ) * (16 * (N : ℝ) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((cyclotomicBox p N).card : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4) := by
            rw [card_piFinset_boxInterval_pair hp N]
    calc ∑ t ∈ S4, G t
        ≤ (S4.card : ℝ) * (((cyclotomicBox p N).card : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4)) := by
          simpa [nsmul_eq_mul] using
            Finset.sum_le_card_nsmul S4 G
              (((cyclotomicBox p N).card : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4)) hG_le
      _ ≤ 3 * ((p : ℝ) - 1) ^ 2 *
            (((cyclotomicBox p N).card : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_right hS4_card (by positivity)
  calc (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ * ∑ ab ∈ B2, (XT ab - muT) ^ 2
      ≤ (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ * ∑ ab ∈ B2, (XT ab) ^ 2 := by gcongr
    _ ≤ (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ * ((((p : ℝ) + 1) / D) ^ 2 *
          (3 * ((p : ℝ) - 1) ^ 2 *
            (((cyclotomicBox p N).card : ℝ) ^ 2 * (16 * (N : ℝ) ^ 4)))) := by
        rw [hXT_sq]; gcongr
    _ = 3 * ((p : ℝ) + 1) ^ 2 / (p : ℝ) ^ 4 := by
        dsimp only [D]; field_simp [hBc, hNpos.ne', hppos.ne', hp1.ne']; ring
    _ ≤ 5 / (2 * (p : ℝ)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Upper bound on the second moment of squared normalized distances on $\mathscr{B}(p, N)$:
for primes $p \ge 3$ and $N \ge 1$, `secondMomentBox hp N ≤ 8 / (p : ℝ)`. -/
theorem secondMomentBox_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {N : ℕ} (hN : 1 ≤ N) :
    secondMomentBox hp N ≤ 8 / (p : ℝ) := by
  classical
  set B2 := Fintype.piFinset (fun _ : Fin (p - 1) ↦ boxInterval N ×ˢ boxInterval N)
  set D : ℝ := 4 * (N : ℝ) ^ 2 * (p : ℝ) ^ 2 * ((p : ℝ) - 1)
  set m2 : ℝ := 2 * (N : ℝ) * ((N : ℝ) + 1) / 3
  set XE : (Fin (p - 1) → ℤ × ℤ) → ℝ :=
    fun ab ↦ (p : ℝ) ^ 2 * (∑ j : Fin (p - 1), (((ab j).2 - (ab j).1 : ℤ) : ℝ) ^ 2) / D
  set XT : (Fin (p - 1) → ℤ × ℤ) → ℝ :=
    fun ab ↦ ((p : ℝ) + 1) * (∑ j : Fin (p - 1), (((ab j).2 - (ab j).1 : ℤ) : ℝ)) ^ 2 / D
  set muE : ℝ := (p : ℝ) ^ 2 * ((p : ℝ) - 1) * m2 / D
  set muT : ℝ := ((p : ℝ) + 1) * ((p : ℝ) - 1) * m2 / D
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hmu_eq : avgSqDistBox hp N = muE - muT := by
    rw [avgSqDistBox_eq hp hN]
    dsimp only [muE, muT, m2, D]; field_simp [hNpos.ne', hppos.ne', hp1.ne']; ring
  have h_sum_eq :
      ∑ α ∈ cyclotomicBox p N, ∑ β ∈ cyclotomicBox p N,
          ((normalizedDist hp N α β) ^ 2 - avgSqDistBox hp N) ^ 2 =
        ∑ ab ∈ B2, ((XE ab - muE) - (XT ab - muT)) ^ 2 := by
    rw [sum_cyclotomicBox hp N]
    simp_rw [sum_cyclotomicBox hp N, norm_sq_coords_boxCoords hp N]
    have hpi := sum_boxCoords_pair_eq_piFinset p N (fun ab ↦
      (((p : ℝ) ^ 2 * (∑ j : Fin (p - 1), (((ab j).2 - (ab j).1 : ℤ) : ℝ) ^ 2) -
        ((p : ℝ) + 1) * (∑ j : Fin (p - 1), (((ab j).2 - (ab j).1 : ℤ) : ℝ)) ^ 2) / D -
        avgSqDistBox hp N) ^ 2)
    rw [hpi]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [hmu_eq]
    dsimp only [XE, XT, D]; ring
  have h_le_split :
      ∑ ab ∈ B2, ((XE ab - muE) - (XT ab - muT)) ^ 2 ≤
        2 * (∑ ab ∈ B2, (XE ab - muE) ^ 2) + 2 * (∑ ab ∈ B2, (XT ab - muT) ^ 2) := by
    have hterm : ∀ ab ∈ B2, ((XE ab - muE) - (XT ab - muT)) ^ 2 ≤
        2 * (XE ab - muE) ^ 2 + 2 * (XT ab - muT) ^ 2 := fun ab _ ↦ by
      nlinarith [sq_nonneg ((XE ab - muE) + (XT ab - muT))]
    calc ∑ ab ∈ B2, ((XE ab - muE) - (XT ab - muT)) ^ 2
        ≤ ∑ ab ∈ B2, (2 * (XE ab - muE) ^ 2 + 2 * (XT ab - muT) ^ 2) := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hvarE := secondMomentBox_E_le hp hp3 hN
  have hvarT := secondMomentBox_T_le hp hp3 hN
  rw [secondMomentBox_def, h_sum_eq]
  calc (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ *
        ∑ ab ∈ B2, ((XE ab - muE) - (XT ab - muT)) ^ 2
      ≤ (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ *
          (2 * (∑ ab ∈ B2, (XE ab - muE) ^ 2) + 2 * (∑ ab ∈ B2, (XT ab - muT) ^ 2)) := by gcongr
    _ = 2 * ((((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ * ∑ ab ∈ B2, (XE ab - muE) ^ 2) +
          2 * ((((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ * ∑ ab ∈ B2, (XT ab - muT) ^ 2) := by ring
    _ ≤ 2 * (3 / (2 * (p : ℝ))) + 2 * (5 / (2 * (p : ℝ))) := add_le_add
          (mul_le_mul_of_nonneg_left hvarE (by norm_num))
          (mul_le_mul_of_nonneg_left hvarT (by norm_num))
    _ = 8 / (p : ℝ) := by ring

/-! ### Concentration of leveled pyramids and self-visible $K$-polytopes -/

private lemma card_piFinset_filter_pair {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset α) {j k : ι} (hjk : j ≠ k) (P : α → α → Prop)
    [∀ x y, Decidable (P x y)] :
    ((Fintype.piFinset fun _ : ι ↦ S).filter (fun a ↦ P (a j) (a k))).card * S.card ^ 2 =
      ((S ×ˢ S).filter (fun xy ↦ P xy.1 xy.2)).card *
        (Fintype.piFinset fun _ : ι ↦ S).card := by
  have h := sum_piFinset_two_coords_fun S hjk (fun x y ↦ if P x y then (1 : ℝ) else 0)
  rw [Finset.sum_boole, Finset.sum_boole] at h
  have hR : (((Fintype.piFinset fun _ : ι ↦ S).filter (fun a ↦ P (a j) (a k))).card : ℝ) *
      (S.card : ℝ) ^ 2 =
      (((S ×ˢ S).filter (fun xy ↦ P xy.1 xy.2)).card : ℝ) *
        ((Fintype.piFinset fun _ : ι ↦ S).card : ℝ) := by
    linarith
  exact_mod_cast hR

private lemma piFinset_union_pair_bound {K : ℕ} {α : Type*} [DecidableEq α]
    (S : Finset α) (P : α → α → Prop) [∀ x y, Decidable (P x y)] (c : ℝ)
    (hc : (((S ×ˢ S).filter (fun xy ↦ ¬ P xy.1 xy.2)).card : ℝ) ≤ c * (S.card : ℝ) ^ 2) :
    (((Fintype.piFinset fun _ : Fin K ↦ S) \
        (Fintype.piFinset fun _ : Fin K ↦ S).filter
          (fun a ↦ ∀ j k : Fin K, j < k → P (a j) (a k))).card : ℝ) ≤
      (K : ℝ) ^ 2 * c * (S.card : ℝ) ^ K := by
  by_cases hK0 : K = 0
  · subst hK0
    set BK := Fintype.piFinset fun _ : Fin 0 ↦ S
    have hgood : BK.filter (fun a ↦ ∀ j k : Fin 0, j < k → P (a j) (a k)) = BK := by
      rw [Finset.filter_eq_self]
      intro _ _ j; exact Fin.elim0 j
    rw [hgood, Finset.sdiff_self, Finset.card_empty]
    simp
  · by_cases hS0 : S.card = 0
    · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
      subst hSe
      have hBKe : (Fintype.piFinset fun _ : Fin K ↦ (∅ : Finset α)) = ∅ := by
        ext a
        simp only [Fintype.mem_piFinset, Finset.notMem_empty, iff_false]
        intro h; exact h ⟨0, Nat.pos_of_ne_zero hK0⟩
      rw [hBKe, Finset.filter_empty, Finset.sdiff_self, Finset.card_empty, Finset.card_empty]
      simp [hK0]
    · set BK := Fintype.piFinset fun _ : Fin K ↦ S
      set good := BK.filter (fun a ↦ ∀ j k : Fin K, j < k → P (a j) (a k))
      set pairs : Finset (Fin K × Fin K) :=
        (Finset.univ : Finset (Fin K × Fin K)).filter (fun jk ↦ jk.1 < jk.2)
      have hsub : BK \ good ⊆
          pairs.biUnion (fun jk ↦ BK.filter (fun a ↦ ¬ P (a jk.1) (a jk.2))) := by
        intro a ha
        rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at ha
        have hnot : ¬ ∀ j k : Fin K, j < k → P (a j) (a k) := ha.2 ha.1
        push Not at hnot
        rcases hnot with ⟨j, k, hjk, hP⟩
        exact Finset.mem_biUnion.mpr ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩,
          Finset.mem_filter.mpr ⟨ha.1, hP⟩⟩
      have hBK_card : (BK.card : ℝ) = (S.card : ℝ) ^ K := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast; rfl
      have hSpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by
        have : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
        positivity
      have hc0 : 0 ≤ c := by
        have h0 : 0 ≤ (((S ×ˢ S).filter (fun xy ↦ ¬ P xy.1 xy.2)).card : ℝ) := by positivity
        nlinarith
      have hterm : ∀ jk ∈ pairs,
          ((BK.filter (fun a ↦ ¬ P (a jk.1) (a jk.2))).card : ℝ) ≤ c * (S.card : ℝ) ^ K := by
        intro jk hjk
        rw [Finset.mem_filter] at hjk
        have hcard_eq :
            ((BK.filter (fun a ↦ ¬ P (a jk.1) (a jk.2))).card : ℝ) * (S.card : ℝ) ^ 2 =
              (((S ×ˢ S).filter (fun xy ↦ ¬ P xy.1 xy.2)).card : ℝ) * (S.card : ℝ) ^ K := by
          rw [← hBK_card]
          exact_mod_cast card_piFinset_filter_pair S hjk.2.ne (fun x y ↦ ¬ P x y)
        have hmul : ((BK.filter (fun a ↦ ¬ P (a jk.1) (a jk.2))).card : ℝ) * (S.card : ℝ) ^ 2 ≤
            c * (S.card : ℝ) ^ K * (S.card : ℝ) ^ 2 := by
          rw [hcard_eq]
          have h1 : (((S ×ˢ S).filter (fun xy ↦ ¬ P xy.1 xy.2)).card : ℝ) * (S.card : ℝ) ^ K ≤
              (c * (S.card : ℝ) ^ 2) * (S.card : ℝ) ^ K :=
            mul_le_mul_of_nonneg_right hc (by positivity)
          linarith
        exact le_of_mul_le_mul_right hmul hSpos
      have hpairs_le : (pairs.card : ℝ) ≤ (K : ℝ) ^ 2 := by
        have hle : pairs.card ≤ (Finset.univ : Finset (Fin K × Fin K)).card :=
          Finset.card_filter_le _ _
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hle
        exact_mod_cast hle
      have hsum : ((BK \ good).card : ℝ) ≤
          ∑ jk ∈ pairs, ((BK.filter (fun a ↦ ¬ P (a jk.1) (a jk.2))).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hsum2 : ∑ jk ∈ pairs, ((BK.filter (fun a ↦ ¬ P (a jk.1) (a jk.2))).card : ℝ) ≤
          (pairs.card : ℝ) * (c * (S.card : ℝ) ^ K) := by
        simpa [nsmul_eq_mul] using
          Finset.sum_le_card_nsmul pairs _ (c * (S.card : ℝ) ^ K) hterm
      calc ((BK \ good).card : ℝ)
          ≤ (pairs.card : ℝ) * (c * (S.card : ℝ) ^ K) := hsum.trans hsum2
        _ ≤ (K : ℝ) ^ 2 * (c * (S.card : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_right hpairs_le (by positivity)
        _ = (K : ℝ) ^ 2 * c * (S.card : ℝ) ^ K := by ring

private lemma boxPairs_bad_ratio_le {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ C : ℝ, 3 ≤ C ∧
      ∀ {p : ℕ} (hp : p.Prime), C < (p : ℝ) → ∀ {N : ℕ}, 1 ≤ N → C ≤ (N : ℝ) →
        ∀ [DecidablePred (fun xy : cyclotomicSubfield p × cyclotomicSubfield p ↦
          |normalizedDist hp N xy.1 xy.2 - 1 / Real.sqrt 6| ≤ δ)],
        (((cyclotomicBox p N ×ˢ cyclotomicBox p N).filter (fun xy ↦
            ¬ |normalizedDist hp N xy.1 xy.2 - 1 / Real.sqrt 6| ≤ δ)).card : ℝ) ≤
          η * ((cyclotomicBox p N).card : ℝ) ^ 2 := by
  set s6 : ℝ := Real.sqrt 6
  have hs6_pos : 0 < s6 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_sq : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  let C : ℝ := max 3 (max (4 * s6 / δ) (192 / (η * δ ^ 2)))
  refine ⟨C, le_max_left _ _, fun {p} hp hpC {N} hN hNC _ ↦ ?_⟩
  have hp3 : 3 ≤ p := by
    have : (3 : ℝ) < (p : ℝ) := lt_of_le_of_lt (le_max_left _ _) hpC
    exact_mod_cast this.le
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1R : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hC1 : 4 * s6 / δ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : 192 / (η * δ ^ 2) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hmean : |avgSqDistBox hp N - 1 / 6| ≤ δ / (2 * s6) := by
    rw [avgSqDistBox_eq hp hN]
    have hdiff : ((N : ℝ) + 1) / (6 * (N : ℝ)) * (1 - 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) - 1 / 6 =
        1 / (6 * (N : ℝ)) -
          ((N : ℝ) + 1) / (6 * (N : ℝ)) * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
      field_simp [hNpos.ne', hppos.ne']
      ring
    rw [hdiff]
    have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
    have hfac : ((N : ℝ) + 1) / (6 * (N : ℝ)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hp_term : 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 ≤ 2 / (p : ℝ) := by
      have hp2_le : 1 / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hppos]
        nlinarith
      calc 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2
          ≤ 1 / (p : ℝ) + 1 / (p : ℝ) := add_le_add_right hp2_le _
        _ = 2 / (p : ℝ) := by ring
    have habs_le : |1 / (6 * (N : ℝ)) -
          ((N : ℝ) + 1) / (6 * (N : ℝ)) * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)| ≤
        1 / (6 * (N : ℝ)) + 2 / (3 * (p : ℝ)) := by
      calc |1 / (6 * (N : ℝ)) -
            ((N : ℝ) + 1) / (6 * (N : ℝ)) * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)|
          ≤ |1 / (6 * (N : ℝ))| +
              |((N : ℝ) + 1) / (6 * (N : ℝ)) * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)| := abs_sub _ _
        _ = 1 / (6 * (N : ℝ)) +
              ((N : ℝ) + 1) / (6 * (N : ℝ)) * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) := by
            rw [abs_of_nonneg (show 0 ≤ 1 / (6 * (N : ℝ)) by positivity),
              abs_of_nonneg (show 0 ≤ ((N : ℝ) + 1) / (6 * (N : ℝ)) *
                (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2) by positivity)]
        _ ≤ 1 / (6 * (N : ℝ)) + (1 / 3) * (2 / (p : ℝ)) := by
            gcongr
        _ = 1 / (6 * (N : ℝ)) + 2 / (3 * (p : ℝ)) := by ring
    have hN_bound : 1 / (6 * (N : ℝ)) ≤ δ / (4 * s6) := by
      have h4 : 4 * s6 / δ ≤ (N : ℝ) := hC1.trans hNC
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 4 * s6 ≤ (N : ℝ) * δ := (div_le_iff₀ hδ).mp h4
      nlinarith
    have hp_bound : 2 / (3 * (p : ℝ)) ≤ δ / (4 * s6) := by
      have h4 : 4 * s6 / δ ≤ (p : ℝ) := hC1.trans hpC.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 4 * s6 ≤ (p : ℝ) * δ := (div_le_iff₀ hδ).mp h4
      nlinarith
    calc |1 / (6 * (N : ℝ)) -
          ((N : ℝ) + 1) / (6 * (N : ℝ)) * (1 / (p : ℝ) + 1 / (p : ℝ) ^ 2)|
        ≤ 1 / (6 * (N : ℝ)) + 2 / (3 * (p : ℝ)) := habs_le
      _ ≤ δ / (4 * s6) + δ / (4 * s6) := add_le_add hN_bound hp_bound
      _ = δ / (2 * s6) := by ring
  classical
  set bad := (cyclotomicBox p N ×ˢ cyclotomicBox p N).filter
    (fun xy ↦ ¬ |normalizedDist hp N xy.1 xy.2 - 1 / s6| ≤ δ)
  have hbad_prop : ∀ xy ∈ bad,
      δ / (2 * s6) ≤ |(normalizedDist hp N xy.1 xy.2) ^ 2 - avgSqDistBox hp N| := by
    intro xy hxy
    rw [Finset.mem_filter] at hxy
    have hnot : δ < |normalizedDist hp N xy.1 xy.2 - 1 / s6| := lt_of_not_ge hxy.2
    have hnonneg : 0 ≤ normalizedDist hp N xy.1 xy.2 := normalizedDist_nonneg hp N xy.1 xy.2
    have hfac :
        |normalizedDist hp N xy.1 xy.2 - 1 / s6| * (normalizedDist hp N xy.1 xy.2 + 1 / s6) =
          |(normalizedDist hp N xy.1 xy.2) ^ 2 - 1 / 6| := by
      have hpos_sum : 0 ≤ normalizedDist hp N xy.1 xy.2 + 1 / s6 := by positivity
      calc |normalizedDist hp N xy.1 xy.2 - 1 / s6| * (normalizedDist hp N xy.1 xy.2 + 1 / s6)
          = |normalizedDist hp N xy.1 xy.2 - 1 / s6| *
              |normalizedDist hp N xy.1 xy.2 + 1 / s6| := by
            rw [abs_of_nonneg hpos_sum]
        _ = |(normalizedDist hp N xy.1 xy.2 - 1 / s6) *
              (normalizedDist hp N xy.1 xy.2 + 1 / s6)| := (abs_mul _ _).symm
        _ = |(normalizedDist hp N xy.1 xy.2) ^ 2 - 1 / 6| := by
            congr 1
            rw [show (1 : ℝ) / 6 = (1 / s6) ^ 2 by rw [div_pow, one_pow, hs6_sq]]
            ring
    have hge_sq : δ / s6 < |(normalizedDist hp N xy.1 xy.2) ^ 2 - 1 / 6| := by
      calc δ / s6
          = δ * (1 / s6) := by ring
        _ < |normalizedDist hp N xy.1 xy.2 - 1 / s6| *
              (normalizedDist hp N xy.1 xy.2 + 1 / s6) := by
            nlinarith [show 0 < 1 / s6 by positivity]
        _ = |(normalizedDist hp N xy.1 xy.2) ^ 2 - 1 / 6| := hfac
    have htri : |(normalizedDist hp N xy.1 xy.2) ^ 2 - 1 / 6| ≤
        |(normalizedDist hp N xy.1 xy.2) ^ 2 - avgSqDistBox hp N| +
          |avgSqDistBox hp N - 1 / 6| := by
      simpa using abs_sub_le ((normalizedDist hp N xy.1 xy.2) ^ 2) (avgSqDistBox hp N) (1 / 6)
    have hhalf : δ / (2 * s6) + δ / (2 * s6) = δ / s6 := by ring
    linarith
  have hsum_bad :
      (bad.card : ℝ) * (δ / (2 * s6)) ^ 2 ≤
        ∑ xy ∈ cyclotomicBox p N ×ˢ cyclotomicBox p N,
          ((normalizedDist hp N xy.1 xy.2) ^ 2 - avgSqDistBox hp N) ^ 2 := by
    calc (bad.card : ℝ) * (δ / (2 * s6)) ^ 2
        = ∑ _xy ∈ bad, (δ / (2 * s6)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ xy ∈ bad, ((normalizedDist hp N xy.1 xy.2) ^ 2 - avgSqDistBox hp N) ^ 2 := by
          refine Finset.sum_le_sum fun xy hxy ↦ ?_
          rw [← sq_abs ((normalizedDist hp N xy.1 xy.2) ^ 2 - avgSqDistBox hp N)]
          exact sq_le_sq' (by linarith [hbad_prop xy hxy, show 0 ≤ δ / (2 * s6) by positivity])
            (hbad_prop xy hxy)
      _ ≤ ∑ xy ∈ cyclotomicBox p N ×ˢ cyclotomicBox p N,
            ((normalizedDist hp N xy.1 xy.2) ^ 2 - avgSqDistBox hp N) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hmom := secondMomentBox_le hp hp3 hN
  have hmom_eq :
      (((cyclotomicBox p N).card : ℝ) ^ 2)⁻¹ *
        ∑ xy ∈ cyclotomicBox p N ×ˢ cyclotomicBox p N,
          ((normalizedDist hp N xy.1 xy.2) ^ 2 - avgSqDistBox hp N) ^ 2 =
        secondMomentBox hp N := by
    rw [secondMomentBox_def, Finset.sum_product]
  have hcheb : (bad.card : ℝ) * (δ / (2 * s6)) ^ 2 ≤
      (8 / (p : ℝ)) * ((cyclotomicBox p N).card : ℝ) ^ 2 := by
    have hbox_pos : (0 : ℝ) < ((cyclotomicBox p N).card : ℝ) ^ 2 := by
      rw [card_cyclotomicBox hp N]; positivity
    have h1 : (bad.card : ℝ) * (δ / (2 * s6)) ^ 2 ≤
        secondMomentBox hp N * ((cyclotomicBox p N).card : ℝ) ^ 2 := by
      rw [← hmom_eq, mul_comm _ (((cyclotomicBox p N).card : ℝ) ^ 2),
        mul_inv_cancel_left₀ hbox_pos.ne']
      exact hsum_bad
    exact h1.trans (mul_le_mul_of_nonneg_right hmom (by positivity))
  have hdiv_sq : (δ / (2 * s6)) ^ 2 = δ ^ 2 / 24 := by
    rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 * s6 ^ 2 = 24 by rw [hs6_sq]; norm_num]
  rw [hdiv_sq] at hcheb
  have hrate : (8 / (p : ℝ)) ≤ η * (δ ^ 2 / 24) := by
    have hp_ge : 192 / (η * δ ^ 2) ≤ (p : ℝ) := hC2.trans hpC.le
    have h1 : 192 ≤ (p : ℝ) * (η * δ ^ 2) := (div_le_iff₀ (by positivity)).mp hp_ge
    rw [div_le_iff₀ hppos]
    linarith
  have hfin : (bad.card : ℝ) * (δ ^ 2 / 24) ≤
      (η * ((cyclotomicBox p N).card : ℝ) ^ 2) * (δ ^ 2 / 24) := by
    calc (bad.card : ℝ) * (δ ^ 2 / 24)
        ≤ (8 / (p : ℝ)) * ((cyclotomicBox p N).card : ℝ) ^ 2 := hcheb
      _ ≤ (η * (δ ^ 2 / 24)) * ((cyclotomicBox p N).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hrate (by positivity)
      _ = (η * ((cyclotomicBox p N).card : ℝ) ^ 2) * (δ ^ 2 / 24) := by ring
  have hd24 : 0 < δ ^ 2 / 24 := by positivity
  convert le_of_mul_le_mul_right hfin hd24

/-- Concentration of leveled-height polytopes in $\mathscr{B}(p, N)$: for any $\varepsilon > 0$
and $K \ge 2$, almost all $K$-tuples in $\mathscr{B}(p, N)^K$ have all pairwise normalized
distances within $\varepsilon$ of $1 / \sqrt{6}$ once $p$ and $N$ are sufficiently large. -/
theorem almost_all_box_polytopes_superRegular {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 2 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} (hp : p.Prime), C < (p : ℝ) → ∀ {N : ℕ}, 1 ≤ N → C ≤ (N : ℝ) →
        1 - ε ≤
          (((Fintype.piFinset fun _ : Fin K ↦ cyclotomicBox p N).filter (fun α ↦
            ∀ j k : Fin K, j < k →
              |normalizedDist hp N (α j) (α k) - 1 / Real.sqrt 6| ≤ ε)).card : ℝ) /
            ((cyclotomicBox p N).card : ℝ) ^ K := by
  classical
  have hKpos : (0 : ℝ) < (K : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    positivity
  obtain ⟨C, hC3, hpairs⟩ := boxPairs_bad_ratio_le hε (by positivity : 0 < ε / (K : ℝ) ^ 2)
  refine ⟨C, by linarith, fun {p} hp hpC {N} hN hNC ↦ ?_⟩
  set B := cyclotomicBox p N
  set BK := Fintype.piFinset fun _ : Fin K ↦ B
  set good := BK.filter (fun α ↦ ∀ j k : Fin K, j < k →
    |normalizedDist hp N (α j) (α k) - 1 / Real.sqrt 6| ≤ ε)
  have hBK_card : (BK.card : ℝ) = (B.card : ℝ) ^ K := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  have hBpos : 0 < (B.card : ℝ) ^ K := by
    rw [card_cyclotomicBox hp N]; positivity
  have hsdiff_le : ((BK \ good).card : ℝ) ≤ ε * (B.card : ℝ) ^ K := by
    have h1 := piFinset_union_pair_bound (K := K) B
      (fun x y ↦ |normalizedDist hp N x y - 1 / Real.sqrt 6| ≤ ε) (ε / (K : ℝ) ^ 2)
      (hpairs hp hpC hN hNC)
    have hK_eq : (K : ℝ) ^ 2 * (ε / (K : ℝ) ^ 2) = ε := by
      field_simp [hKpos.ne']
    rw [hK_eq] at h1
    exact h1
  have hsub : good ⊆ BK := Finset.filter_subset _ _
  have hsdiff_eq : ((BK \ good).card : ℝ) = (B.card : ℝ) ^ K - (good.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), hBK_card]
  rw [hsdiff_eq] at hsdiff_le
  rw [le_div_iff₀ hBpos]
  linarith

/-- Super-regularity of self-visible $K$-polytopes: for any $\varepsilon > 0$ and any integer
$K \ge 2$, there exists a constant $C_{\varepsilon, K} > 0$ such that for every prime
$p > C_{\varepsilon, K}$ and every positive integer $N$ with $N / p \ge C_{\varepsilon, K}$,
$\Omega_K(p, N)$ is nonempty and at least a $(1 - \varepsilon)$-proportion of self-visible
$K$-polytopes in $\Omega_K(p, N)$ have all pairwise normalized distances within $\varepsilon$
of $1 / \sqrt{6}$. -/
theorem almost_all_selfVisible_polytopes_superRegular {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (hK : 2 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : ℕ} (hp : p.Prime), C < (p : ℝ) → ∀ {N : ℕ}, 1 ≤ N → C ≤ (N : ℝ) / (p : ℝ) →
        (selfVisiblePolytopes hp N K).Nonempty ∧
          1 - ε ≤
            (((selfVisiblePolytopes hp N K).filter (fun α ↦
              ∀ j k : Fin K, j < k →
                |normalizedDist hp N (α j) (α k) - 1 / Real.sqrt 6| ≤ ε)).card : ℝ) /
              ((selfVisiblePolytopes hp N K).card : ℝ) := by
  classical
  obtain ⟨C₁, hC₁, hbox⟩ :=
    almost_all_box_polytopes_superRegular (show 0 < ε / 2 by positivity) hK
  obtain ⟨p₀, hp₀_prime, hdens⟩ := selfVisiblePolytopes_density_ge hK
  have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_prime.pos
  let C : ℝ := max 1 (max C₁ (p₀ : ℝ))
  refine ⟨C, by positivity, fun {p} hp hpC {N} hN hNp ↦ ?_⟩
  have hp1 : (1 : ℝ) < (p : ℝ) := lt_of_le_of_lt (le_max_left _ _) hpC
  have hpC₁ : C₁ < (p : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hpC
  have hpp₀ : p₀ ≤ p := by
    have : (p₀ : ℝ) < (p : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hpC
    exact_mod_cast this.le
  have hNC₁ : C₁ ≤ (N : ℝ) := by
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h1 : C * (p : ℝ) ≤ (N : ℝ) := (le_div_iff₀ hppos).mp hNp
    have h2 : C ≤ C * (p : ℝ) := le_mul_of_one_le_right (by positivity) hp1.le
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (h2.trans h1)
  set B := cyclotomicBox p N
  set BK := Fintype.piFinset fun _ : Fin K ↦ B
  set Ω := selfVisiblePolytopes hp N K
  let P : (Fin K → cyclotomicSubfield p) → Prop :=
    fun α ↦ ∀ j k : Fin K, j < k → |normalizedDist hp N (α j) (α k) - 1 / Real.sqrt 6| ≤ ε
  let P2 : (Fin K → cyclotomicSubfield p) → Prop :=
    fun α ↦ ∀ j k : Fin K, j < k → |normalizedDist hp N (α j) (α k) - 1 / Real.sqrt 6| ≤ ε / 2
  have hBpos : 0 < (B.card : ℝ) ^ K := by
    rw [card_cyclotomicBox hp N]; positivity
  have hdens_p := hdens hp hpp₀ hN
  have hΩpos : 0 < (Ω.card : ℝ) := lt_of_lt_of_le (by positivity) hdens_p
  have hΩ_nonempty : Ω.Nonempty := Finset.card_pos.mp (by exact_mod_cast hΩpos)
  refine ⟨hΩ_nonempty, ?_⟩
  have hbox_p := hbox hp hpC₁ hN hNC₁
  have hBK_card : (BK.card : ℝ) = (B.card : ℝ) ^ K := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  have hbox_sdiff : ((BK \ BK.filter P2).card : ℝ) ≤ (ε / 2) * (B.card : ℝ) ^ K := by
    have hsub2 : BK.filter P2 ⊆ BK := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub2, Nat.cast_sub (Finset.card_le_card hsub2), hBK_card]
    have hmul := (le_div_iff₀ hBpos).mp hbox_p
    linarith
  have hΩ_sub_BK : Ω ⊆ BK := by
    intro α hα
    rw [mem_selfVisiblePolytopes_iff] at hα
    exact Fintype.mem_piFinset.mpr hα.1
  have hsdiff_sub : Ω \ Ω.filter P ⊆ BK \ BK.filter P2 := by
    intro α hα
    rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hα ⊢
    refine ⟨hΩ_sub_BK hα.1, fun _ hP2 ↦ hα.2 hα.1 fun j k hjk ↦ ?_⟩
    linarith [hP2 j k hjk]
  have hΩ_sdiff : ((Ω \ Ω.filter P).card : ℝ) ≤ ε * (Ω.card : ℝ) := by
    have hcard_le : ((Ω \ Ω.filter P).card : ℝ) ≤ ((BK \ BK.filter P2).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsdiff_sub)
    calc ((Ω \ Ω.filter P).card : ℝ)
        ≤ ((BK \ BK.filter P2).card : ℝ) := hcard_le
      _ ≤ (ε / 2) * (B.card : ℝ) ^ K := hbox_sdiff
      _ ≤ (ε / 2) * (2 * (Ω.card : ℝ)) := by nlinarith [hdens_p]
      _ = ε * (Ω.card : ℝ) := by ring
  have hΩ_sub_good : Ω.filter P ⊆ Ω := Finset.filter_subset _ _
  have hsdiff_Ω_eq : ((Ω \ Ω.filter P).card : ℝ) = (Ω.card : ℝ) - ((Ω.filter P).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hΩ_sub_good, Nat.cast_sub (Finset.card_le_card hΩ_sub_good)]
  rw [hsdiff_Ω_eq] at hΩ_sdiff
  have hgood_eq : Ω.filter P =
      (selfVisiblePolytopes hp N K).filter (fun α ↦
        ∀ j k : Fin K, j < k →
          |normalizedDist hp N (α j) (α k) - 1 / Real.sqrt 6| ≤ ε) := by
    convert rfl
  rw [← hgood_eq, le_div_iff₀ hΩpos]
  linarith

end Papers.arxiv_2410_14473
