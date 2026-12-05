module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rostyslav Kozhan, Marcus Vaktnäs,
   "Angelesco and AT systems on the Unit Circle", arXiv:2410.12094,
   https://arxiv.org/abs/2410.12094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2410_12094.Defs
public import Papers.arxiv_2410_12094.Determinants
public import Papers.arxiv_2410_12094.Normality

import Mathlib.Data.Fin.Rev

/-!
# Multi-Block Vandermonde Products and Moment Determinant Formula

Under standard Lean axioms, this module establishes the general multi-block Andréief moment
determinant representation for tuples of finite Borel measures on `Circle`, the block
decomposition of Vandermonde difference products into inter-block bipartite products and
intra-block Vandermonde products, blockwise node-permutation invariance of the centered
Vandermonde integrand, and measure-permutation invariance of Type II Laurent multiple
orthogonality (`IsMonicPhi` and `IsPhiNormal`).

## Main declarations

* Sign and phase exponents: `angelescoSignExp`, `angelescoPhaseExp`, `angelescoSignExp_comp_perm`,
  `angelescoPhaseExp_comp_perm`.
* Vandermonde and bipartite difference products: `vandermondeDiffProd`, `bipartiteDiffProd`,
  `angelescoChordIntegrand`, `vandermondeDiffProd_eq_det_vandermonde`,
  `norm_vandermondeDiffProd_comp_perm`, `norm_bipartiteDiffProd_comp_perm`,
  `vandermondeDiffProd_blockStack`.
* General moment-matrix determinant integral: `det_momentMatrix_eq`,
  `det_momentMatrix_eq_restrict`, `angelescoVandermondeIntegrand_comp_perm`.
* Measure-permutation invariance: `multiIndexNorm_comp_perm`, `isMonicPhi_comp_perm_iff`,
  `isPhiNormal_comp_perm_iff`.

## Source correspondence

`main.tex` (`arXiv:2410.12094`, Section `\label{ss:Angelesco}`,
lines 885–945):
* `\label{eq:angelesco determinant}`, and Remark (lines 943–945):
  `angelescoSignExp`, `det_momentMatrix_eq`, `det_momentMatrix_eq_restrict`.
* `\label{eq:big vandermonde permutation}` and `\label{eq:small vandermonde permutation}`:
  `angelescoVandermondeIntegrand_comp_perm`.
* `\label{eq:int}` and `\label{eq:ln}` integrand carriers: `angelescoPhaseExp`,
  `vandermondeDiffProd`, `bipartiteDiffProd`, `angelescoChordIntegrand`,
  `vandermondeDiffProd_blockStack`.
* Permutation of measure order (lines 867–868): `multiIndexNorm_comp_perm`,
  `isMonicPhi_comp_perm_iff`, `isPhiNormal_comp_perm_iff`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set
open scoped BigOperators Real Topology

namespace Papers.arxiv_2410_12094

/-! ### Section 1: Sign and Phase Exponents -/

/-- Sign exponent `k_n = ∑ j, n_j (n_j - 1) / 2` arising from row reversal in the multi-block
Andréief formula for `(momentMatrix t₀ μ n).det`. -/
def angelescoSignExp {r : ℕ} (n : Fin r → ℕ) : ℕ :=
  ∑ j : Fin r, n j * (n j - 1) / 2

theorem angelescoSignExp_def {r : ℕ} (n : Fin r → ℕ) :
    angelescoSignExp n = ∑ j : Fin r, n j * (n j - 1) / 2 :=
  rfl

@[simp, grind =]
theorem angelescoSignExp_zero {r : ℕ} : angelescoSignExp (0 : Fin r → ℕ) = 0 := by
  simp [angelescoSignExp]

/-- `angelescoSignExp` is invariant under permuting the components of `n`. -/
@[simp, grind =]
theorem angelescoSignExp_comp_perm {r : ℕ} (n : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    angelescoSignExp (n ∘ σ) = angelescoSignExp n := by
  simp only [angelescoSignExp_def, Function.comp_apply]
  exact Equiv.sum_comp σ fun j ↦ n j * (n j - 1) / 2

/-- Phase exponent `l_n = |n| (|n| - 1) / 2 + ∑ j, n_j (n_j - 1) / 2` of `i^{l_n}` in the
chord-modulus representation of the Angelesco Vandermonde integral. -/
def angelescoPhaseExp {r : ℕ} (n : Fin r → ℕ) : ℕ :=
  multiIndexNorm n * (multiIndexNorm n - 1) / 2 + angelescoSignExp n

theorem angelescoPhaseExp_def {r : ℕ} (n : Fin r → ℕ) :
    angelescoPhaseExp n =
      multiIndexNorm n * (multiIndexNorm n - 1) / 2 + angelescoSignExp n :=
  rfl

@[simp, grind =]
theorem angelescoPhaseExp_zero {r : ℕ} : angelescoPhaseExp (0 : Fin r → ℕ) = 0 := by
  simp [angelescoPhaseExp]

/-- Total weight `multiIndexNorm` is invariant under permuting the components of `n`. -/
@[simp, grind =]
theorem multiIndexNorm_comp_perm {r : ℕ} (n : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    multiIndexNorm (n ∘ σ) = multiIndexNorm n := by
  simp only [multiIndexNorm_def, Function.comp_apply]
  exact Equiv.sum_comp σ n

/-- `angelescoPhaseExp` is invariant under permuting the components of `n`. -/
@[simp, grind =]
theorem angelescoPhaseExp_comp_perm {r : ℕ} (n : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    angelescoPhaseExp (n ∘ σ) = angelescoPhaseExp n := by
  simp [angelescoPhaseExp_def]

/-! ### Section 2: Vandermonde and Bipartite Difference Products -/

/-- Ordinary Vandermonde difference product `Δ(z) = ∏_{j < k} (z_k - z_j)`. -/
def vandermondeDiffProd {m : ℕ} (z : Fin m → ℂ) : ℂ :=
  ∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (z k - z j)

theorem vandermondeDiffProd_def {m : ℕ} (z : Fin m → ℂ) :
    vandermondeDiffProd z = ∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (z k - z j) :=
  rfl

@[simp, grind =]
theorem vandermondeDiffProd_zero (z : Fin 0 → ℂ) : vandermondeDiffProd z = 1 := by
  simp [vandermondeDiffProd]

@[simp, grind =]
theorem vandermondeDiffProd_one (z : Fin 1 → ℂ) : vandermondeDiffProd z = 1 := by
  simp [vandermondeDiffProd]

/-- Bipartite difference product `Δ(z; y) = ∏_{j, k} (z_k - y_j)`. -/
def bipartiteDiffProd {m₁ m₂ : ℕ} (z : Fin m₂ → ℂ) (y : Fin m₁ → ℂ) : ℂ :=
  ∏ j : Fin m₁, ∏ k : Fin m₂, (z k - y j)

theorem bipartiteDiffProd_def {m₁ m₂ : ℕ} (z : Fin m₂ → ℂ) (y : Fin m₁ → ℂ) :
    bipartiteDiffProd z y = ∏ j : Fin m₁, ∏ k : Fin m₂, (z k - y j) :=
  rfl

@[simp, grind =]
theorem bipartiteDiffProd_zero_left {m₁ : ℕ} (z : Fin 0 → ℂ) (y : Fin m₁ → ℂ) :
    bipartiteDiffProd z y = 1 := by
  simp [bipartiteDiffProd]

@[simp, grind =]
theorem bipartiteDiffProd_zero_right {m₂ : ℕ} (z : Fin m₂ → ℂ) (y : Fin 0 → ℂ) :
    bipartiteDiffProd z y = 1 := by
  simp [bipartiteDiffProd]

/-- Non-negative chord-modulus integrand
`(∏_{j < k} ‖Δ(z_k; z_j)‖) * (∏_j ‖Δ(z_j)‖ ^ 2)` on `Circle^{n_1} × ⋯ × Circle^{n_r}`. -/
def angelescoChordIntegrand {r : ℕ} {n : Fin r → ℕ} (z : ∀ j : Fin r, Fin (n j) → Circle) : ℝ :=
  (∏ j : Fin r, ∏ k ∈ Finset.Ioi j,
      ‖bipartiteDiffProd (fun b ↦ (z k b : ℂ)) (fun a ↦ (z j a : ℂ))‖) *
    (∏ j : Fin r, ‖vandermondeDiffProd (fun a ↦ (z j a : ℂ))‖ ^ 2)

theorem angelescoChordIntegrand_def {r : ℕ} {n : Fin r → ℕ}
    (z : ∀ j : Fin r, Fin (n j) → Circle) :
    angelescoChordIntegrand z =
      (∏ j : Fin r, ∏ k ∈ Finset.Ioi j,
          ‖bipartiteDiffProd (fun b ↦ (z k b : ℂ)) (fun a ↦ (z j a : ℂ))‖) *
        (∏ j : Fin r, ‖vandermondeDiffProd (fun a ↦ (z j a : ℂ))‖ ^ 2) :=
  rfl

@[simp, grind =]
theorem angelescoChordIntegrand_zero {r : ℕ} (z : ∀ j : Fin r, Fin ((0 : Fin r → ℕ) j) → Circle) :
    angelescoChordIntegrand z = 1 := by
  simp [angelescoChordIntegrand, bipartiteDiffProd, vandermondeDiffProd]

/-- Pointwise non-negativity of `angelescoChordIntegrand`. -/
theorem angelescoChordIntegrand_nonneg {r : ℕ} {n : Fin r → ℕ}
    (z : ∀ j : Fin r, Fin (n j) → Circle) :
    0 ≤ angelescoChordIntegrand z :=
  mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)

/-- Continuity of `angelescoChordIntegrand` on the product space `∀ j, Fin (n j) → Circle`. -/
theorem continuous_angelescoChordIntegrand {r : ℕ} {n : Fin r → ℕ} :
    Continuous (angelescoChordIntegrand (r := r) (n := n)) := by
  unfold angelescoChordIntegrand bipartiteDiffProd vandermondeDiffProd
  fun_prop

/-- `vandermondeDiffProd` coincides with `det (Matrix.vandermonde z)`. -/
theorem vandermondeDiffProd_eq_det_vandermonde {m : ℕ} (z : Fin m → ℂ) :
    vandermondeDiffProd z = (Matrix.vandermonde z).det :=
  (Matrix.det_vandermonde z).symm

/-- Permutation invariance of `‖vandermondeDiffProd z‖`. -/
@[simp, grind =]
theorem norm_vandermondeDiffProd_comp_perm {m : ℕ} (z : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) :
    ‖vandermondeDiffProd (z ∘ σ)‖ = ‖vandermondeDiffProd z‖ := by
  have hsub : Matrix.vandermonde (z ∘ σ) = (Matrix.vandermonde z).submatrix σ id := by
    ext i j; simp [Matrix.vandermonde_apply]
  rw [vandermondeDiffProd_eq_det_vandermonde, vandermondeDiffProd_eq_det_vandermonde, hsub,
    Matrix.det_permute, norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Exact permutation invariance of `bipartiteDiffProd z y`. -/
theorem bipartiteDiffProd_comp_perm {m₁ m₂ : ℕ} (z : Fin m₂ → ℂ) (y : Fin m₁ → ℂ)
    (σ₂ : Equiv.Perm (Fin m₂)) (σ₁ : Equiv.Perm (Fin m₁)) :
    bipartiteDiffProd (z ∘ σ₂) (y ∘ σ₁) = bipartiteDiffProd z y :=
  Fintype.prod_equiv σ₁ _ _ fun _ ↦ Fintype.prod_equiv σ₂ _ _ fun _ ↦ rfl

/-- Permutation invariance of `‖bipartiteDiffProd z y‖`. -/
@[simp, grind =]
theorem norm_bipartiteDiffProd_comp_perm {m₁ m₂ : ℕ} (z : Fin m₂ → ℂ) (y : Fin m₁ → ℂ)
    (σ₂ : Equiv.Perm (Fin m₂)) (σ₁ : Equiv.Perm (Fin m₁)) :
    ‖bipartiteDiffProd (z ∘ σ₂) (y ∘ σ₁)‖ = ‖bipartiteDiffProd z y‖ := by
  rw [bipartiteDiffProd_comp_perm]

/-- Blockwise node-permutation invariance of `angelescoChordIntegrand`. -/
theorem angelescoChordIntegrand_comp_block_perm {r : ℕ} {n : Fin r → ℕ}
    (z : ∀ j : Fin r, Fin (n j) → Circle) (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) :
    angelescoChordIntegrand (fun j s ↦ z j (σ j s)) = angelescoChordIntegrand z := by
  rw [angelescoChordIntegrand_def, angelescoChordIntegrand_def]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    exact norm_bipartiteDiffProd_comp_perm (fun b ↦ (z k b : ℂ)) (fun a ↦ (z j a : ℂ)) (σ k) (σ j)
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcomp : (fun a ↦ (z j (σ j a) : ℂ)) = (fun a ↦ (z j a : ℂ)) ∘ σ j := rfl
    rw [hcomp, norm_vandermondeDiffProd_comp_perm]

/-- Number of strictly ordered pairs `(a, b)` in `Fin m` with `a < b` equals `m * (m - 1) / 2`. -/
theorem sum_card_Ioi_fin (m : ℕ) :
    (∑ a : Fin m, (Finset.Ioi a).card) = m * (m - 1) / 2 := by
  have hset : (∑ a : Fin m, (Finset.Ioi a).card) =
      (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ by simpa using hp)
      (fun p _ q _ hpq ↦ by
        rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
        simp only [Prod.mk.injEq] at hpq
        exact Sigma.ext hpq.1 (heq_of_eq hpq.2))
      (fun p hp ↦ ⟨⟨p.1, p.2⟩, by simpa using hp, rfl⟩)
  have hdisj :
      Disjoint (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2)
        (Finset.univ.filter fun p : Fin m × Fin m ↦ p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hunion :
      (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2) ∪
        (Finset.univ.filter fun p : Fin m × Fin m ↦ p.2 < p.1) =
        Finset.offDiag (Finset.univ : Finset (Fin m)) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ne_iff_lt_or_gt.symm
  have hswap :
      (Finset.univ.filter fun p : Fin m × Fin m ↦ p.2 < p.1).card =
        (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).card :=
    Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ by simpa using hp)
      (fun _ _ _ _ hpq ↦ Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq))
      (fun p hp ↦ ⟨(p.2, p.1), by simpa using hp, rfl⟩)
  have hoff := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, hswap, ← two_mul, Finset.offDiag_card,
    Finset.card_fin] at hoff
  have hdiv : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).card =
      (m * m - m) / 2 := by omega
  rw [hset, hdiv]
  cases m with
  | zero => simp
  | succ k =>
    have hmul : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
      have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      omega
    rw [hmul, Nat.add_sub_cancel]

private lemma prefix_sum_eq_filter {r : ℕ} (n : Fin r → ℕ) (k : Fin r) :
    (∑ i : Fin k, n (Fin.castLE k.2.le i)) = ∑ x ∈ Finset.univ.filter (· < k), n x := by
  refine Finset.sum_bij (fun (i : Fin k) _ ↦ Fin.castLE k.2.le i)
    (fun i _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 i.isLt⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hx
  exact ⟨⟨x.1, hx⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- Lexicographic order characterization of `finSigmaFinEquiv` on `(Σ j : Fin r, Fin (n j))`. -/
theorem finSigmaFinEquiv_lt_iff {r : ℕ} {n : Fin r → ℕ}
    (p q : Σ j : Fin r, Fin (n j)) :
    finSigmaFinEquiv p < finSigmaFinEquiv q ↔
      p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.1 < q.2.1) := by
  have hbound : ∀ u v : Fin r, u < v →
      (∑ i : Fin u, n (Fin.castLE u.2.le i)) + n u ≤
        ∑ i : Fin v, n (Fin.castLE v.2.le i) := by
    intro u v huv
    rw [prefix_sum_eq_filter n u, prefix_sum_eq_filter n v, add_comm]
    have hnot : u ∉ Finset.univ.filter (· < u) := by simp
    rw [← Finset.sum_insert hnot]
    refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with rfl | hxu
    · exact huv
    · exact hxu.trans huv
  rw [Fin.lt_def, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · refine iff_of_true ?_ (Or.inl hlt)
    have hb := hbound p.1 q.1 hlt
    have hp2 := p.2.isLt
    omega
  · rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    dsimp only at heq ⊢
    subst heq
    simp
  · refine iff_of_false ?_ ?_
    · have hb := hbound q.1 p.1 hgt
      have hq2 := q.2.isLt
      omega
    · rintro (h | ⟨h, _⟩)
      · exact lt_asymm hgt h
      · exact hgt.ne' h

/-- Block decomposition of `vandermondeDiffProd` into inter-block bipartite products and
intra-block Vandermonde products. -/
theorem vandermondeDiffProd_blockStack {r : ℕ} {n : Fin r → ℕ}
    (z : ∀ j : Fin r, Fin (n j) → ℂ) :
    vandermondeDiffProd (fun p ↦ z (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) =
      (∏ j : Fin r, ∏ k ∈ Finset.Ioi j, bipartiteDiffProd (z k) (z j)) *
        (∏ j : Fin r, vandermondeDiffProd (z j)) := by
  let W : Fin (∑ j : Fin r, n j) → ℂ :=
    fun p ↦ z (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2
  change vandermondeDiffProd W = _
  rw [vandermondeDiffProd_def, ← finSigmaFinEquiv.prod_comp, Fintype.prod_sigma]
  have hinner (j : Fin r) (a : Fin (n j)) :
      (∏ q ∈ Finset.Ioi (finSigmaFinEquiv ⟨j, a⟩), (W q - W (finSigmaFinEquiv ⟨j, a⟩))) =
        (∏ k ∈ Finset.Ioi j, ∏ b : Fin (n k), (z k b - z j a)) *
          (∏ b ∈ Finset.Ioi a, (z j b - z j a)) := by
    have h1 : (∏ q ∈ Finset.Ioi (finSigmaFinEquiv ⟨j, a⟩),
        (W q - W (finSigmaFinEquiv ⟨j, a⟩))) =
        ∏ q : Fin (∑ l, n l),
          if finSigmaFinEquiv ⟨j, a⟩ < q then W q - W (finSigmaFinEquiv ⟨j, a⟩) else 1 := by
      rw [← Finset.prod_filter]
      congr 1; ext q; simp
    rw [h1, ← finSigmaFinEquiv.prod_comp, Fintype.prod_sigma]
    have hsplit :
        (∏ k : Fin r, ∏ b : Fin (n k),
            if finSigmaFinEquiv ⟨j, a⟩ < finSigmaFinEquiv ⟨k, b⟩ then
              W (finSigmaFinEquiv ⟨k, b⟩) - W (finSigmaFinEquiv ⟨j, a⟩) else 1) =
          (∏ b : Fin (n j),
            if finSigmaFinEquiv ⟨j, a⟩ < finSigmaFinEquiv ⟨j, b⟩ then
              W (finSigmaFinEquiv ⟨j, b⟩) - W (finSigmaFinEquiv ⟨j, a⟩) else 1) *
            ∏ k ∈ Finset.univ.erase j, ∏ b : Fin (n k),
              if finSigmaFinEquiv ⟨j, a⟩ < finSigmaFinEquiv ⟨k, b⟩ then
                W (finSigmaFinEquiv ⟨k, b⟩) - W (finSigmaFinEquiv ⟨j, a⟩) else 1 :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
    rw [hsplit, mul_comm]
    congr 1
    · have hsub : Finset.Ioi j ⊆ Finset.univ.erase j := fun k hk ↦
        Finset.mem_erase.2 ⟨(Finset.mem_Ioi.1 hk).ne', Finset.mem_univ k⟩
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun k hk ↦ Finset.prod_congr rfl fun b _ ↦ ?_
        have hlt : finSigmaFinEquiv ⟨j, a⟩ < finSigmaFinEquiv ⟨k, b⟩ :=
          (finSigmaFinEquiv_lt_iff _ _).2 (Or.inl (Finset.mem_Ioi.1 hk))
        simp only [hlt, ↓reduceIte, W]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      · intro k hk hnot
        have hle_j : k ≤ j := not_lt.1 (fun hlt ↦ hnot (Finset.mem_Ioi.2 hlt))
        have hklt : k < j := lt_of_le_of_ne hle_j (Finset.mem_erase.1 hk).1
        refine Finset.prod_eq_one fun b _ ↦ ?_
        have hnlt : ¬ finSigmaFinEquiv ⟨j, a⟩ < finSigmaFinEquiv ⟨k, b⟩ := by
          rw [finSigmaFinEquiv_lt_iff]
          rintro (h | ⟨h, _⟩)
          · exact lt_asymm hklt h
          · exact hklt.ne' h
        simp [hnlt]
    · rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun b _ ↦ by
        dsimp only [W]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi]
      change finSigmaFinEquiv ⟨j, a⟩ < finSigmaFinEquiv ⟨j, b⟩ ↔ a < b
      rw [finSigmaFinEquiv_lt_iff]
      constructor
      · rintro (hlt | ⟨_, hlt⟩)
        · exact (lt_irrefl j hlt).elim
        · exact Fin.lt_def.2 hlt
      · intro hlt
        exact Or.inr ⟨rfl, Fin.lt_def.1 hlt⟩
  simp_rw [hinner, Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_comm]
  rfl

/-! ### Section 3: General Multi-Block Moment Determinant Formula -/

/-- Reversing `a : Fin m` maps the odd-centered exponent `(m - 1) - 2 * a.rev` to
`-(m - 1) + 2 * a`. -/
theorem fin_rev_odd_exp {m : ℕ} (a : Fin m) :
    ((m : ℤ) - 1) - 2 * ((a.rev : Fin m) : ℤ) = -((m : ℤ) - 1) + 2 * (a : ℤ) := by
  have hrev : (a.rev : ℕ) = m - ((a : ℕ) + 1) := Fin.val_rev a
  change ((m : ℤ) - 1) - 2 * ((a.rev : ℕ) : ℤ) = -((m : ℤ) - 1) + 2 * ((a : ℕ) : ℤ)
  rw [hrev, Nat.cast_sub a.isLt]; push_cast; ring

/-- Multi-block Andréief representation of `(momentMatrix t₀ μ n).det` in terms of centered
unit-circle Vandermonde determinants, valid for any tuple of finite Borel measures on `Circle`. -/
theorem det_momentMatrix_eq (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ) :
    (momentMatrix t₀ μ n).det =
      ((-1 : ℂ) ^ angelescoSignExp n) * (∏ j : Fin r, ((n j).factorial : ℂ))⁻¹ *
        ∫ z : ∀ j : Fin r, Fin (n j) → Circle,
          centeredVandermonde (branchSqrt t₀) (multiIndexNorm n)
              (fun p ↦ (z ((blockIndexEquiv n).symm p).1 ((blockIndexEquiv n).symm p).2 : ℂ)) *
            (∏ j : Fin r, centeredVandermonde (branchSqrt t₀) (n j) (fun s ↦ (z j s : ℂ)))
          ∂(Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ μ j) := by
  let f : ∀ l : Fin r, Fin (n l) → Circle → ℂ := fun l s z ↦
    halfPow t₀ (z : ℂ) (((n l : ℤ) - 1) - 2 * (s : ℤ))
  let g : Fin (∑ l : Fin r, n l) → Circle → ℂ := fun k z ↦
    halfPow t₀ (z : ℂ) (-((multiIndexNorm n : ℤ) - 1) + 2 * (k : ℤ))
  have hfg (l : Fin r) (s : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) :
      Integrable (fun z : Circle ↦ f l s z * g k z) (μ l) := by
    have heq : (fun z : Circle ↦ f l s z * g k z) = fun z : Circle ↦
        halfPow t₀ (z : ℂ)
          ((((n l : ℤ) - 1) - 2 * (s : ℤ)) + (-((multiIndexNorm n : ℤ) - 1) + 2 * (k : ℤ))) := by
      ext z; dsimp only [f, g]; rw [← halfPow_add_circle]
    rw [heq]
    exact integrable_halfPow_circle t₀ (μ l) _
  have hM : momentMatrix t₀ μ n =
      multiBlockMatrix fun l ↦
        Matrix.of fun (s : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
          ∫ z : Circle, f l s z * g k z ∂(μ l) := by
    ext row col
    rw [momentMatrix_apply]
    have hmb : (multiBlockMatrix fun l ↦
        Matrix.of fun (s : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
          ∫ z : Circle, f l s z * g k z ∂(μ l)) row col =
        ∫ z : Circle, f ((blockIndexEquiv n).symm row).1 ((blockIndexEquiv n).symm row).2 z *
          g col z ∂(μ ((blockIndexEquiv n).symm row).1) := rfl
    rw [hmb, momentBlock_apply_odd_form]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [f, g]
    exact mul_comm _ _
  have hdet_eq := det_multiBlockMatrix_integral_rev_eq (n := n) (μ := μ) (f := f) (g := g) hfg
  change (momentMatrix t₀ μ n).det = _
  rw [show (momentMatrix t₀ μ n).det =
      (multiBlockMatrix fun l ↦
        Matrix.of fun (s : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
          ∫ z : Circle, f l s z * g k z ∂(μ l)).det from congrArg Matrix.det hM]
  change (multiBlockMatrix fun l ↦
      Matrix.of fun (j : Fin (n l)) (k : Fin (∑ l : Fin r, n l)) ↦
        ∫ x : Circle, f l j x * g k x ∂(μ l)).det = _
  rw [hdet_eq]
  refine congrArg (((-1 : ℂ) ^ angelescoSignExp n * (∏ j : Fin r, ((n j).factorial : ℂ))⁻¹) * ·) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [centeredVandermonde_def]
    refine congrArg Matrix.det ?_
    ext row col
    simp only [multiBlockMatrix_apply, Matrix.of_apply, g, halfPow_def, blockIndexEquiv_def]
    rfl
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    have htr : (Matrix.of fun (a b : Fin (n l)) ↦ f l (Fin.rev a) (z l b)) =
        (centeredVandermondeMatrix (branchSqrt t₀) (n l) (fun b ↦ (z l b : ℂ))).transpose := by
      ext a b
      simp only [Matrix.of_apply, Matrix.transpose_apply, centeredVandermondeMatrix_apply, f,
        halfPow_def, fin_rev_odd_exp]
    rw [htr, Matrix.det_transpose, centeredVandermonde_def]

/-- Arc-restricted form of `det_momentMatrix_eq`: when `(μ j).support ⊆ Γ j`, restricting each
measure `μ j` to `Γ j` leaves every `μ j` unchanged (`(μ j).restrict (Γ j) = μ j`) and yields the
integral over `Γ_1^{n_1} × ⋯ × Γ_r^{n_r}`. -/
theorem det_momentMatrix_eq_restrict (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle)
    [∀ j, IsFiniteMeasure (μ j)] (n : Fin r → ℕ) {Γ : Fin r → Set Circle}
    (hsupp : ∀ j : Fin r, (μ j).support ⊆ Γ j) :
    (momentMatrix t₀ μ n).det =
      ((-1 : ℂ) ^ angelescoSignExp n) * (∏ j : Fin r, ((n j).factorial : ℂ))⁻¹ *
        ∫ z : ∀ j : Fin r, Fin (n j) → Circle,
          centeredVandermonde (branchSqrt t₀) (multiIndexNorm n)
              (fun p ↦ (z ((blockIndexEquiv n).symm p).1 ((blockIndexEquiv n).symm p).2 : ℂ)) *
            (∏ j : Fin r, centeredVandermonde (branchSqrt t₀) (n j) (fun s ↦ (z j s : ℂ)))
          ∂(Measure.pi fun j : Fin r ↦ Measure.pi fun _ : Fin (n j) ↦ (μ j).restrict (Γ j)) := by
  have hrest (j : Fin r) : (μ j).restrict (Γ j) = μ j := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact Filter.mem_of_superset Measure.support_mem_ae (hsupp j)
  simp_rw [hrest]
  exact det_momentMatrix_eq t₀ μ n

/-- Blockwise node-permutation invariance of the Vandermonde integrand
`V_{|n|}(z) * ∏ j, V_{n_j}(z j)`. -/
theorem angelescoVandermondeIntegrand_comp_perm (s : ℂ → ℂ) {r : ℕ} {n : Fin r → ℕ}
    (z : ∀ j : Fin r, Fin (n j) → ℂ) (σ : ∀ j : Fin r, Equiv.Perm (Fin (n j))) :
    centeredVandermonde s (multiIndexNorm n)
        (fun p ↦ z ((blockIndexEquiv n).symm p).1 (σ _ ((blockIndexEquiv n).symm p).2)) *
      (∏ j : Fin r, centeredVandermonde s (n j) (z j ∘ σ j)) =
    centeredVandermonde s (multiIndexNorm n)
        (fun p ↦ z ((blockIndexEquiv n).symm p).1 ((blockIndexEquiv n).symm p).2) *
      (∏ j : Fin r, centeredVandermonde s (n j) (z j)) := by
  have hbig := centeredVandermonde_sigmaPerm s z σ
  have hsmall (j : Fin r) : centeredVandermonde s (n j) (z j ∘ σ j) =
      ((Equiv.Perm.sign (σ j) : ℤ) : ℂ) * centeredVandermonde s (n j) (z j) :=
    centeredVandermonde_comp_perm s (n j) (z j) (σ j)
  change centeredVandermonde s (∑ l, n l)
      (fun p ↦ let q := finSigmaFinEquiv.symm p; z q.1 (σ q.1 q.2)) *
    (∏ j : Fin r, centeredVandermonde s (n j) (z j ∘ σ j)) = _
  rw [hbig]
  simp_rw [hsmall, Finset.prod_mul_distrib]
  have hsq : (∏ j : Fin r, ((Equiv.Perm.sign (σ j) : ℤ) : ℂ)) *
      (∏ j : Fin r, ((Equiv.Perm.sign (σ j) : ℤ) : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign (σ j)) with h | h <;> simp [h]
  calc ((∏ l : Fin r, ((Equiv.Perm.sign (σ l) : ℤ) : ℂ)) *
        centeredVandermonde s (∑ l : Fin r, n l)
          (fun p ↦ let q := finSigmaFinEquiv.symm p; z q.1 q.2)) *
        ((∏ j : Fin r, ((Equiv.Perm.sign (σ j) : ℤ) : ℂ)) *
          ∏ j : Fin r, centeredVandermonde s (n j) (z j))
      = ((∏ j : Fin r, ((Equiv.Perm.sign (σ j) : ℤ) : ℂ)) *
          (∏ j : Fin r, ((Equiv.Perm.sign (σ j) : ℤ) : ℂ))) *
        (centeredVandermonde s (∑ l : Fin r, n l)
          (fun p ↦ let q := finSigmaFinEquiv.symm p; z q.1 q.2) *
          ∏ j : Fin r, centeredVandermonde s (n j) (z j)) := by ring
    _ = _ := by rw [hsq, one_mul]; rfl

/-! ### Section 4: Permutation Invariance of `IsMonicPhi` and `IsPhiNormal` -/

/-- Permuting the measures `μ` and multi-index components `n` simultaneously by
`σ : Equiv.Perm (Fin r)` preserves `IsMonicPhi`. -/
theorem isMonicPhi_comp_perm_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (σ : Equiv.Perm (Fin r)) (φ : ℂ → ℂ) :
    IsMonicPhi t₀ (μ ∘ σ) (n ∘ σ) φ ↔ IsMonicPhi t₀ μ n φ := by
  rw [isMonicPhi_def, isMonicPhi_def, multiIndexNorm_comp_perm]
  refine and_congr_right' ⟨fun h k s ↦ ?_, fun h j s ↦ h (σ j) s⟩
  obtain ⟨j, rfl⟩ := σ.surjective k
  exact h j s

/-- Permuting the measures `μ` and multi-index components `n` simultaneously by
`σ : Equiv.Perm (Fin r)` preserves `IsPhiNormal`. -/
theorem isPhiNormal_comp_perm_iff (t₀ : ℝ) {r : ℕ} (μ : Fin r → Measure Circle) (n : Fin r → ℕ)
    (σ : Equiv.Perm (Fin r)) :
    IsPhiNormal t₀ (μ ∘ σ) (n ∘ σ) ↔ IsPhiNormal t₀ μ n := by
  simp only [isPhiNormal_def, isMonicPhi_comp_perm_iff]

end Papers.arxiv_2410_12094
