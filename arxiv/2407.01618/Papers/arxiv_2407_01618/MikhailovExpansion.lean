module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siu A. Chin, "Simple proof that there is no
   sign problem in Path Integral Monte Carlo simulations of fermions in one dimension",
   arXiv:2407.01618 (v1), https://arxiv.org/abs/2407.01618. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2407_01618.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Mikhailov's Mixed-Variable Exponential Determinant Expansion

This module formalizes Mikhailov's expansion of the mixed-variable exponential determinant
$\det(\exp(x_i s_j))_{i,j \in \mathrm{Fin}\ N}$ into separated-variable determinants and derives
its leading-order Vandermonde behavior in the small-parameter regime for $N = 2$, $N = 3$, and
general $N$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_01618.OrderedIndexTuple`: Strictly increasing $N$-tuples of natural-number
  exponents $n_0 < n_1 < \dots < n_{N-1}$.
* `Papers.arxiv_2407_01618.hasSum_det_exp_mul`: Unrestricted $N$-fold series expansion of
  $\det(\exp(x_i s_j))$ into separated monomial determinants in $x$.
* `Papers.arxiv_2407_01618.hasSum_det_exp_mul_strictMono`: Mikhailov's ordered expansion over
  strictly increasing exponent tuples into products of separated determinants in $s$ and $x$.
* `Papers.arxiv_2407_01618.hasSum_det_exp_mul_two`,
  `Papers.arxiv_2407_01618.det_exp_mul_three_laplace`,
  `Papers.arxiv_2407_01618.hasSum_det_exp_mul_three`: Explicit $2 \times 2$ and $3 \times 3$
  expansions and Laplace expansion along the third column.
* `Papers.arxiv_2407_01618.leadingIndexTuple`,
  `Papers.arxiv_2407_01618.mikhailov_leading_two`,
  `Papers.arxiv_2407_01618.mikhailov_leading_three`,
  `Papers.arxiv_2407_01618.mikhailov_leading_term`,
  `Papers.arxiv_2407_01618.tendsto_det_exp_mul_rescaled`: Leading-order Vandermonde product
  terms at $n_k = k$ and the rescaled $t \to 0$ limit.

## Source correspondence

* `main.tex` (`arXiv:2407.01618v1`), Section 4 (`\la{twofer}`),
  Eqs. `(\ref{tfdet})`, `(\ref{detp})`, `(\ref{tmat})`, lines 318–391.
* `main.tex` (`arXiv:2407.01618v1`), Section 5 (`\la{threefer}`),
  Eqs. `(5.1)`, `(5.2)`, `(\ref{three})`, `(\ref{thmat})`, lines 397–484.
* `main.tex` (`arXiv:2407.01618v1`), Section 6 (`\la{nfer}`),
  Eqs. `(\ref{vand})`, `(\ref{nprog})`, lines 489–511.
-/

public section

namespace Papers.arxiv_2407_01618

/-! ### Finite Products of Absolutely Summable Series -/

private def finConsEquiv (N : ℕ) : ℕ × (Fin N → ℕ) ≃ (Fin (N + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun n := (n 0, Fin.tail n)
  left_inv p := by
    ext <;> simp
  right_inv n := Fin.cons_self_tail n

private theorem hasSum_pi_prod_of_summable_norm (N : ℕ) :
    ∀ (f : Fin N → ℕ → ℝ) (L : Fin N → ℝ),
      (∀ j : Fin N, HasSum (f j) (L j)) →
      (∀ j : Fin N, Summable fun m ↦ ‖f j m‖) →
      HasSum (fun n : Fin N → ℕ ↦ ∏ j : Fin N, f j (n j)) (∏ j : Fin N, L j) := by
  induction N with
  | zero =>
    intro f L _ _
    have h1 : HasSum (fun _ : Fin 0 → ℕ ↦ (1 : ℝ)) 1 := by
      simp
    exact h1.congr_fun fun n ↦ by simp
  | succ N ih =>
    intro f L hsum hnorm
    have htail_sum : HasSum (fun n : Fin N → ℕ ↦ ∏ j : Fin N, f j.succ (n j))
        (∏ j : Fin N, L j.succ) :=
      ih (fun j ↦ f j.succ) (fun j ↦ L j.succ)
        (fun j ↦ hsum j.succ) (fun j ↦ hnorm j.succ)
    have htail_norm : Summable fun n : Fin N → ℕ ↦ ‖∏ j : Fin N, f j.succ (n j)‖ := by
      have hprod_norm : (fun n : Fin N → ℕ ↦ ‖∏ j : Fin N, f j.succ (n j)‖) =
          fun n : Fin N → ℕ ↦ ∏ j : Fin N, ‖f j.succ (n j)‖ := by
        ext n
        exact norm_prod _ _
      rw [hprod_norm]
      refine ⟨∏ j : Fin N, ∑' m, ‖f j.succ m‖, ?_⟩
      refine ih (fun j m ↦ ‖f j.succ m‖)
        (fun j ↦ ∑' m, ‖f j.succ m‖) (fun j ↦ (hnorm j.succ).hasSum) (fun j ↦ ?_)
      simpa using hnorm j.succ
    have hmul_sum := summable_mul_of_summable_norm (hnorm 0) htail_norm
    have hmul : HasSum (fun p : ℕ × (Fin N → ℕ) ↦ f 0 p.1 * ∏ j : Fin N, f j.succ (p.2 j))
        (L 0 * ∏ j : Fin N, L j.succ) := by
      rw [← (hsum 0).tsum_eq, ← htail_sum.tsum_eq,
        tsum_mul_tsum_of_summable_norm (hnorm 0) htail_norm]
      exact hmul_sum.hasSum
    have hcons :
        HasSum ((fun n : Fin (N + 1) → ℕ ↦ ∏ j : Fin (N + 1), f j (n j)) ∘ finConsEquiv N)
          (L 0 * ∏ j : Fin N, L j.succ) := by
      refine hmul.congr_fun fun ⟨m, n⟩ ↦ ?_
      simp [finConsEquiv, Fin.prod_univ_succ]
    rw [Fin.prod_univ_succ (f := L)]
    exact (finConsEquiv N).hasSum_iff.mp hcons

private theorem hasSum_prod_exp_mul {N : ℕ} (a : Fin N → ℝ) :
    HasSum (fun n : Fin N → ℕ ↦ ∏ j : Fin N, a j ^ n j / (n j).factorial)
      (∏ j : Fin N, Real.exp (a j)) := by
  refine hasSum_pi_prod_of_summable_norm N
    (fun j m ↦ a j ^ m / (m.factorial : ℝ)) (fun j ↦ Real.exp (a j)) ?_ ?_
  · intro j
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (a j)
  · intro j
    have hnorm : (fun m : ℕ ↦ ‖a j ^ m / (m.factorial : ℝ)‖) =
        fun m : ℕ ↦ ‖a j‖ ^ m / (m.factorial : ℝ) := by
      ext m
      rw [norm_div, norm_pow, Real.norm_natCast]
    rw [hnorm]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖a j‖).summable

/-! ### Unrestricted $N$-Fold Series Expansion -/

/-- Unrestricted $N$-fold series expansion of $\det(\exp(x_i s_j))_{i,j \in \mathrm{Fin}\ N}$
into separated monomial determinants in $x$, generalizing Eqs. `(\ref{tfdet})` and `(5.2)`. -/
theorem hasSum_det_exp_mul {N : ℕ} (x s : Fin N → ℝ) :
    HasSum
      (fun n : Fin N → ℕ ↦
        (∏ k : Fin N, s k ^ n k / (n k).factorial) *
          (Matrix.of fun i j : Fin N ↦ x i ^ n j).det)
      (Matrix.of fun i j : Fin N ↦ Real.exp (x i * s j)).det := by
  rw [Matrix.det_apply']
  simp only [Matrix.of_apply]
  have hperm : ∀ σ : Equiv.Perm (Fin N),
      HasSum
        (fun n : Fin N → ℕ ↦
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ j : Fin N, (x (σ j) * s j) ^ n j / (n j).factorial)
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin N, Real.exp (x (σ j) * s j)) := by
    intro σ
    exact (hasSum_prod_exp_mul (fun j ↦ x (σ j) * s j)).mul_left _
  have hsum := hasSum_sum (s := Finset.univ) fun σ _ ↦ hperm σ
  refine hsum.congr_fun fun n ↦ ?_
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (∏ j : Fin N, (x (σ j) * s j) ^ n j / (n j).factorial) =
        (∏ k : Fin N, s k ^ n k / (n k).factorial) *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin N, x (σ j) ^ n j) := by
    intro σ
    have hprod : (∏ j : Fin N, (x (σ j) * s j) ^ n j / (n j).factorial) =
        (∏ j : Fin N, s j ^ n j / (n j).factorial) * (∏ j : Fin N, x (σ j) ^ n j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_pow]
      ring
    rw [hprod]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Matrix.det_apply']
  simp

/-! ### Ordered Index Tuples and Mikhailov's Separated-Variable Expansion -/

/-- Strictly increasing $N$-tuples of natural-number exponents $n_0 < n_1 < \dots < n_{N-1}$. -/
abbrev OrderedIndexTuple (N : ℕ) := { n : Fin N → ℕ // StrictMono n }

private theorem strictMono_eq_of_range_eq {N : ℕ} {f g : Fin N → ℕ}
    (hf : StrictMono f) (hg : StrictMono g) (hrange : Set.range f = Set.range g) : f = g := by
  ext ⟨i, hi⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hmem : f ⟨i, hi⟩ ∈ Set.range g := by
      rw [← hrange]
      exact ⟨⟨i, hi⟩, rfl⟩
    rcases hmem with ⟨⟨j, hj⟩, hfg⟩
    have hij : j = i := by
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · have hih : f ⟨j, hj⟩ = g ⟨j, hj⟩ := ih j hlt hj
        have hlt1 : f ⟨j, hj⟩ < f ⟨i, hi⟩ := hf hlt
        omega
      · rfl
      · have hmem' : g ⟨i, hi⟩ ∈ Set.range f := by
          rw [hrange]
          exact ⟨⟨i, hi⟩, rfl⟩
        rcases hmem' with ⟨⟨k, hk⟩, hgf⟩
        have hgt1 : g ⟨i, hi⟩ < g ⟨j, hj⟩ := hg hgt
        have hklt : k < i := by
          by_contra hge
          have hle : (⟨i, hi⟩ : Fin N) ≤ ⟨k, hk⟩ := Nat.not_lt.mp hge
          have hfle : f ⟨i, hi⟩ ≤ f ⟨k, hk⟩ := hf.monotone hle
          omega
        have hih : f ⟨k, hk⟩ = g ⟨k, hk⟩ := ih k hklt hk
        have hlt2 : g ⟨k, hk⟩ < g ⟨i, hi⟩ := hg hklt
        omega
    subst hij
    exact hfg.symm

private noncomputable def orderedPermEquivInjective (N : ℕ) :
    OrderedIndexTuple N × Equiv.Perm (Fin N) ≃ { n : Fin N → ℕ // Function.Injective n } where
  toFun p := ⟨p.1.1 ∘ p.2, p.1.2.injective.comp p.2.injective⟩
  invFun n :=
    let S : Finset ℕ := Finset.univ.image n.1
    have hcard : S.card = N := (Finset.card_image_of_injective _ n.2).trans (Finset.card_fin N)
    let e : Fin N ≃o S := S.orderIsoOfFin hcard
    let m : OrderedIndexTuple N :=
      ⟨fun j ↦ (e j : ℕ), fun _ _ hij ↦ Subtype.coe_lt_coe.mpr (e.strictMono hij)⟩
    let φ : Fin N → Fin N := fun j ↦ e.symm ⟨n.1 j, Finset.mem_image_of_mem n.1 (Finset.mem_univ j)⟩
    have hφ_inj : Function.Injective φ := by
      intro j₁ j₂ h
      have heq := congrArg e h
      simp only [φ, OrderIso.apply_symm_apply, Subtype.mk.injEq] at heq
      exact n.2 heq
    ⟨m, Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)⟩
  left_inv p := by
    rcases p with ⟨m, τ⟩
    dsimp only
    set S : Finset ℕ := Finset.univ.image (m.1 ∘ τ)
    have hcard : S.card = N :=
      (Finset.card_image_of_injective _ (m.2.injective.comp τ.injective)).trans (Finset.card_fin N)
    let e : Fin N ≃o S := S.orderIsoOfFin hcard
    have hm_eq : (fun j : Fin N ↦ (e j : ℕ)) = m.1 := by
      refine strictMono_eq_of_range_eq
        (fun _ _ hij ↦ Subtype.coe_lt_coe.mpr (e.strictMono hij)) m.2 ?_
      ext k
      simp only [Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩
        have hmem : (e j : ℕ) ∈ S := (e j).2
        rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
        exact ⟨τ a, ha⟩
      · rintro ⟨j, rfl⟩
        have hmem : m.1 j ∈ S := by
          refine Finset.mem_image.mpr ⟨τ.symm j, Finset.mem_univ _, ?_⟩
          simp
        refine ⟨e.symm ⟨m.1 j, hmem⟩, ?_⟩
        exact congrArg Subtype.val (OrderIso.apply_symm_apply e ⟨m.1 j, hmem⟩)
    refine Prod.ext (Subtype.ext hm_eq) (Equiv.ext fun j ↦ ?_)
    dsimp [Equiv.ofBijective]
    have hval := congrArg Subtype.val
      (OrderIso.apply_symm_apply
        ((Finset.univ.image (m.1 ∘ τ)).orderIsoOfFin
          ((Finset.card_image_of_injective _ (m.2.injective.comp τ.injective)).trans
            (Finset.card_fin N)))
        ⟨(m.1 ∘ τ) j, Finset.mem_image_of_mem (m.1 ∘ τ) (Finset.mem_univ j)⟩)
    have h2 : m.1 (τ j) = (e (τ j) : ℕ) := (congrFun hm_eq (τ j)).symm
    exact e.injective (Subtype.ext (hval.trans h2))
  right_inv n := by
    ext j
    dsimp [Equiv.ofBijective]
    exact congrArg Subtype.val
      (OrderIso.apply_symm_apply
        ((Finset.univ.image n.1).orderIsoOfFin
          ((Finset.card_image_of_injective _ n.2).trans (Finset.card_fin N)))
        ⟨n.1 j, Finset.mem_image_of_mem n.1 (Finset.mem_univ j)⟩)

private theorem orderedPermEquivInjective_apply (N : ℕ)
    (p : OrderedIndexTuple N × Equiv.Perm (Fin N)) :
    ((orderedPermEquivInjective N p).1 : Fin N → ℕ) = p.1.1 ∘ p.2 :=
  rfl

private theorem det_pow_comp_perm {N : ℕ} (x : Fin N → ℝ) (m : Fin N → ℕ)
    (τ : Equiv.Perm (Fin N)) :
    (Matrix.of fun i j : Fin N ↦ x i ^ m (τ j)).det =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) * (Matrix.of fun i j : Fin N ↦ x i ^ m j).det := by
  have hsub : (Matrix.of fun i j : Fin N ↦ x i ^ m (τ j)) =
      (Matrix.of fun i j : Fin N ↦ x i ^ m j).submatrix id τ := by
    ext i j
    simp
  rw [hsub, Matrix.det_permute']

private theorem sum_perm_sign_mul_prod_pow {N : ℕ} (s : Fin N → ℝ) (m : Fin N → ℕ) :
    (∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin N, s k ^ m (τ k)) =
      (Matrix.of fun i j : Fin N ↦ s i ^ m j).det := by
  rw [Matrix.det_apply']
  refine Fintype.sum_bijective (Equiv.inv (Equiv.Perm (Fin N)))
    (Equiv.inv (Equiv.Perm (Fin N))).bijective _ _ fun τ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.of_apply]
  congr 1
  exact Fintype.prod_bijective τ τ.bijective _ _ fun k ↦ by simp

/-- Mikhailov's separated-variable expansion of $\det(\exp(x_i s_j))_{i,j \in \mathrm{Fin}\ N}$
over strictly increasing exponent tuples $n_0 < n_1 < \dots < n_{N-1}$, generalizing
Eqs. `(\ref{detp})` and `(\ref{three})`. -/
theorem hasSum_det_exp_mul_strictMono {N : ℕ} (x s : Fin N → ℝ) :
    HasSum
      (fun n : OrderedIndexTuple N ↦
        (∏ k : Fin N, ((n.1 k).factorial : ℝ)⁻¹) *
          (Matrix.of fun i j : Fin N ↦ s i ^ n.1 j).det *
          (Matrix.of fun i j : Fin N ↦ x i ^ n.1 j).det)
      (Matrix.of fun i j : Fin N ↦ Real.exp (x i * s j)).det := by
  let F : (Fin N → ℕ) → ℝ := fun n ↦
    (∏ k : Fin N, s k ^ n k / (n k).factorial) *
      (Matrix.of fun i j : Fin N ↦ x i ^ n j).det
  have hsupp : Function.support F ⊆ { n : Fin N → ℕ | Function.Injective n } := by
    intro n hn
    rw [Function.mem_support] at hn
    by_contra hninj
    simp only [Set.mem_ofPred_eq, Function.not_injective_iff] at hninj
    rcases hninj with ⟨j₁, j₂, hval, hne⟩
    have hdet : (Matrix.of fun i j : Fin N ↦ x i ^ n j).det = 0 :=
      Matrix.det_zero_of_column_eq hne fun i ↦ by simp [hval]
    exact hn (by simp [F, hdet])
  have hsub : HasSum (fun n : { n : Fin N → ℕ // Function.Injective n } ↦ F n.1)
      (Matrix.of fun i j : Fin N ↦ Real.exp (x i * s j)).det :=
    (hasSum_subtype_iff_of_support_subset hsupp).2 (hasSum_det_exp_mul x s)
  have hpair : HasSum (fun p : OrderedIndexTuple N × Equiv.Perm (Fin N) ↦ F (p.1.1 ∘ p.2))
      (Matrix.of fun i j : Fin N ↦ Real.exp (x i * s j)).det := by
    refine ((orderedPermEquivInjective N).hasSum_iff.2 hsub).congr_fun fun p ↦ ?_
    rw [Function.comp_apply, orderedPermEquivInjective_apply]
  refine hpair.prod_fiberwise fun m ↦ ?_
  have hfiber : ∀ τ : Equiv.Perm (Fin N),
      F (m.1 ∘ τ) =
        ((∏ k : Fin N, ((m.1 k).factorial : ℝ)⁻¹) *
            (Matrix.of fun i j : Fin N ↦ x i ^ m.1 j).det) *
          (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin N, s k ^ m.1 (τ k)) := by
    intro τ
    dsimp only [F, Function.comp_apply]
    have hfac : (∏ k : Fin N, s k ^ m.1 (τ k) / (m.1 (τ k)).factorial) =
        (∏ k : Fin N, ((m.1 k).factorial : ℝ)⁻¹) * (∏ k : Fin N, s k ^ m.1 (τ k)) := by
      simp_rw [div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, mul_comm]
      congr 1
      exact Fintype.prod_bijective τ τ.bijective _ _ fun _ ↦ rfl
    rw [hfac, det_pow_comp_perm]
    ring
  simp_rw [hfiber]
  have hsum_τ := hasSum_fintype fun τ : Equiv.Perm (Fin N) ↦
    ((∏ k : Fin N, ((m.1 k).factorial : ℝ)⁻¹) *
        (Matrix.of fun i j : Fin N ↦ x i ^ m.1 j).det) *
      (((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin N, s k ^ m.1 (τ k))
  rw [← Finset.mul_sum, sum_perm_sign_mul_prod_pow] at hsum_τ
  have hcomm :
      ((∏ k : Fin N, ((m.1 k).factorial : ℝ)⁻¹) *
          (Matrix.of fun i j : Fin N ↦ x i ^ m.1 j).det) *
        (Matrix.of fun i j : Fin N ↦ s i ^ m.1 j).det =
      (∏ k : Fin N, ((m.1 k).factorial : ℝ)⁻¹) *
        (Matrix.of fun i j : Fin N ↦ s i ^ m.1 j).det *
        (Matrix.of fun i j : Fin N ↦ x i ^ m.1 j).det := by
    ring
  rwa [← hcomm]

/-! ### Explicit $2 \times 2$ and $3 \times 3$ Expansions -/

private def pairOrderEquivOrderedTwo :
    { p : ℕ × ℕ // p.1 < p.2 } ≃ OrderedIndexTuple 2 where
  toFun p := ⟨![p.1.1, p.1.2], Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    exact p.2⟩
  invFun n := ⟨(n.1 0, n.1 1), n.2 (by decide : (0 : Fin 2) < 1)⟩
  left_inv p := by
    ext <;> rfl
  right_inv n := by
    ext i
    fin_cases i <;> rfl

/-- Explicit $2 \times 2$ Mikhailov expansion over pairs $n_1 < n_2$, Eq. `(\ref{detp})`. -/
theorem hasSum_det_exp_mul_two (x s : Fin 2 → ℝ) :
    HasSum
      (fun p : { p : ℕ × ℕ // p.1 < p.2 } ↦
        ((p.1.1.factorial : ℝ)⁻¹ * (p.1.2.factorial : ℝ)⁻¹) *
          (s 0 ^ p.1.1 * s 1 ^ p.1.2 - s 0 ^ p.1.2 * s 1 ^ p.1.1) *
          (x 0 ^ p.1.1 * x 1 ^ p.1.2 - x 0 ^ p.1.2 * x 1 ^ p.1.1))
      (Matrix.of fun i j : Fin 2 ↦ Real.exp (x i * s j)).det := by
  have h := pairOrderEquivOrderedTwo.hasSum_iff.2 (hasSum_det_exp_mul_strictMono x s)
  refine h.congr_fun fun p ↦ ?_
  simp only [Function.comp_apply, pairOrderEquivOrderedTwo, Equiv.coe_fn_mk, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.det_fin_two, Matrix.of_apply]

/-- Laplace expansion of the $3 \times 3$ exponential determinant along the third column,
Eq. `(5.1)`. -/
theorem det_exp_mul_three_laplace (x s : Fin 3 → ℝ) :
    (Matrix.of fun i j : Fin 3 ↦ Real.exp (x i * s j)).det =
      (Matrix.of ![![Real.exp (x 0 * s 0), Real.exp (x 0 * s 1)],
        ![Real.exp (x 1 * s 0), Real.exp (x 1 * s 1)]]).det * Real.exp (x 2 * s 2) -
      (Matrix.of ![![Real.exp (x 0 * s 0), Real.exp (x 0 * s 1)],
        ![Real.exp (x 2 * s 0), Real.exp (x 2 * s 1)]]).det * Real.exp (x 1 * s 2) +
      (Matrix.of ![![Real.exp (x 1 * s 0), Real.exp (x 1 * s 1)],
        ![Real.exp (x 2 * s 0), Real.exp (x 2 * s 1)]]).det * Real.exp (x 0 * s 2) := by
  simp [Matrix.det_fin_three, Matrix.det_fin_two]
  ring

private def tripleOrderEquivOrderedThree :
    { t : ℕ × ℕ × ℕ // t.1 < t.2.1 ∧ t.2.1 < t.2.2 } ≃ OrderedIndexTuple 3 where
  toFun t := ⟨![t.1.1, t.1.2.1, t.1.2.2], Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i
    · exact t.2.1
    · exact t.2.2⟩
  invFun n := ⟨(n.1 0, n.1 1, n.1 2),
    ⟨n.2 (by decide : (0 : Fin 3) < 1), n.2 (by decide : (1 : Fin 3) < 2)⟩⟩
  left_inv t := by
    ext <;> rfl
  right_inv n := by
    ext i
    fin_cases i <;> rfl

/-- Explicit $3 \times 3$ Mikhailov expansion over triples $n_1 < n_2 < n_3$,
Eq. `(\ref{three})`. -/
theorem hasSum_det_exp_mul_three (x s : Fin 3 → ℝ) :
    HasSum
      (fun t : { t : ℕ × ℕ × ℕ // t.1 < t.2.1 ∧ t.2.1 < t.2.2 } ↦
        ((t.1.1.factorial : ℝ)⁻¹ * (t.1.2.1.factorial : ℝ)⁻¹ * (t.1.2.2.factorial : ℝ)⁻¹) *
          (Matrix.of fun i j : Fin 3 ↦ s i ^ ![t.1.1, t.1.2.1, t.1.2.2] j).det *
          (Matrix.of fun i j : Fin 3 ↦ x i ^ ![t.1.1, t.1.2.1, t.1.2.2] j).det)
      (Matrix.of fun i j : Fin 3 ↦ Real.exp (x i * s j)).det := by
  have h := tripleOrderEquivOrderedThree.hasSum_iff.2 (hasSum_det_exp_mul_strictMono x s)
  refine h.congr_fun fun t ↦ ?_
  simp only [Function.comp_apply, tripleOrderEquivOrderedThree, Equiv.coe_fn_mk,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]

/-! ### Leading-Order Terms and Small-Parameter Vandermonde Limit -/

/-- The minimal strictly increasing exponent tuple $n_k = k$ for $k \in \mathrm{Fin}\ N$. -/
@[expose] def leadingIndexTuple (N : ℕ) : OrderedIndexTuple N :=
  ⟨fun j : Fin N ↦ (j : ℕ), fun _ _ h ↦ h⟩

/-- Evaluation lemma for `leadingIndexTuple`. -/
@[simp]
theorem leadingIndexTuple_apply (N : ℕ) (j : Fin N) :
    (leadingIndexTuple N).1 j = (j : ℕ) :=
  rfl

/-- For general $N$, the leading term $n_k = k$ in Mikhailov's expansion evaluates to
$(\prod_{k=0}^{N-1} k!^{-1}) \prod_{i < j} (s_j - s_i) \prod_{i < j} (x_j - x_i)$,
Eqs. `(\ref{vand})` and `(\ref{nprog})`. -/
theorem mikhailov_leading_term {N : ℕ} (x s : Fin N → ℝ) :
    (∏ k : Fin N, (((leadingIndexTuple N).1 k).factorial : ℝ)⁻¹) *
        (Matrix.of fun i j : Fin N ↦ s i ^ (leadingIndexTuple N).1 j).det *
        (Matrix.of fun i j : Fin N ↦ x i ^ (leadingIndexTuple N).1 j).det =
      (∏ k : Fin N, ((k : ℕ).factorial : ℝ)⁻¹) *
        vandermondeProd s * vandermondeProd x := by
  have hs : (Matrix.of fun i j : Fin N ↦ s i ^ (leadingIndexTuple N).1 j) =
      Matrix.vandermonde s := by
    ext i j
    simp [Matrix.vandermonde]
  have hx : (Matrix.of fun i j : Fin N ↦ x i ^ (leadingIndexTuple N).1 j) =
      Matrix.vandermonde x := by
    ext i j
    simp [Matrix.vandermonde]
  rw [hs, hx, det_vandermonde_eq_vandermondeProd, det_vandermonde_eq_vandermondeProd]
  rfl

/-- For $N = 2$, the leading term $(n_1, n_2) = (0, 1)$ evaluates to $(s_2 - s_1)(x_2 - x_1)$,
Eq. `(\ref{tmat})`. -/
theorem mikhailov_leading_two (x s : Fin 2 → ℝ) :
    (((0 : ℕ).factorial : ℝ)⁻¹ * ((1 : ℕ).factorial : ℝ)⁻¹) *
        (s 0 ^ 0 * s 1 ^ 1 - s 0 ^ 1 * s 1 ^ 0) *
        (x 0 ^ 0 * x 1 ^ 1 - x 0 ^ 1 * x 1 ^ 0) =
      vandermondeProd s * vandermondeProd x := by
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp [vandermondeProd_def, Fin.prod_univ_two, h0, h1]

/-- For $N = 3$, the leading term $(n_1, n_2, n_3) = (0, 1, 2)$ evaluates to
$\frac{1}{2} s_{21} s_{31} s_{32} x_{21} x_{31} x_{32}$, Eq. `(\ref{thmat})`. -/
theorem mikhailov_leading_three (x s : Fin 3 → ℝ) :
    (((0 : ℕ).factorial : ℝ)⁻¹ * ((1 : ℕ).factorial : ℝ)⁻¹ * ((2 : ℕ).factorial : ℝ)⁻¹) *
        (Matrix.of fun i j : Fin 3 ↦ s i ^ ![0, 1, 2] j).det *
        (Matrix.of fun i j : Fin 3 ↦ x i ^ ![0, 1, 2] j).det =
      (1 / 2 : ℝ) * vandermondeProd s * vandermondeProd x := by
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  simp [Matrix.det_fin_three, vandermondeProd_def, Fin.prod_univ_three, h0, h1, h2]
  ring

private theorem two_mul_sum_fin_val (N : ℕ) :
    2 * ∑ j : Fin N, (j : ℕ) = N * (N - 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    have hmul : 2 * ((∑ j : Fin N, (j : ℕ)) + N) = 2 * (∑ j : Fin N, (j : ℕ)) + 2 * N := by ring
    rw [hmul, ih]
    cases N with
    | zero => simp
    | succ M =>
      simp only [Nat.add_sub_cancel]
      ring

private theorem le_apply_of_strictMono {N : ℕ} {f : Fin N → ℕ} (hf : StrictMono f) (j : Fin N) :
    (j : ℕ) ≤ f j := by
  rcases j with ⟨i, hi⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hprev : i ≤ f ⟨i, Nat.lt_of_succ_lt hi⟩ := ih (Nat.lt_of_succ_lt hi)
    have hlt : f ⟨i, Nat.lt_of_succ_lt hi⟩ < f ⟨i + 1, hi⟩ :=
      hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    dsimp only
    omega

private theorem sum_fin_val_le_of_strictMono {N : ℕ} (n : OrderedIndexTuple N) :
    ∑ j : Fin N, (j : ℕ) ≤ ∑ j : Fin N, n.1 j :=
  Finset.sum_le_sum fun j _ ↦ le_apply_of_strictMono n.2 j

private theorem sum_fin_val_eq_iff {N : ℕ} (n : OrderedIndexTuple N) :
    (∑ j : Fin N, n.1 j = ∑ j : Fin N, (j : ℕ)) ↔ n = leadingIndexTuple N := by
  constructor
  · intro h
    have hall : ∀ j ∈ (Finset.univ : Finset (Fin N)), (j : ℕ) = n.1 j :=
      (Finset.sum_eq_sum_iff_of_le fun j _ ↦ le_apply_of_strictMono n.2 j).1 h.symm
    ext j
    exact (hall j (Finset.mem_univ j)).symm
  · rintro rfl
    rfl

private theorem det_smul_pow {N : ℕ} (t : ℝ) (y : Fin N → ℝ) (m : Fin N → ℕ) :
    (Matrix.of fun i j : Fin N ↦ (t * y i) ^ m j).det =
      t ^ (∑ j : Fin N, m j) * (Matrix.of fun i j : Fin N ↦ y i ^ m j).det := by
  rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.of_apply, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

private theorem summable_mikhailov_norm {N : ℕ} (x s : Fin N → ℝ) :
    Summable fun n : OrderedIndexTuple N ↦
      ‖(∏ k : Fin N, ((n.1 k).factorial : ℝ)⁻¹) *
        (Matrix.of fun i j : Fin N ↦ s i ^ n.1 j).det *
        (Matrix.of fun i j : Fin N ↦ x i ^ n.1 j).det‖ := by
  let R : ℝ := max (‖x‖ + 1) (‖s‖ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hxR : ∀ i : Fin N, |x i| ≤ R := fun i ↦
    le_trans (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i)
      (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_left _ _))
  have hsR : ∀ i : Fin N, |s i| ≤ R := fun i ↦
    le_trans (Real.norm_eq_abs (s i) ▸ norm_le_pi_norm s i)
      (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _))
  have hdet_bound : ∀ (y : Fin N → ℝ) (_ : ∀ i, |y i| ≤ R) (m : Fin N → ℕ),
      ‖(Matrix.of fun i j : Fin N ↦ y i ^ m j).det‖ ≤ (N.factorial : ℝ) * ∏ j : Fin N, R ^ m j := by
    intro y hy m
    rw [Matrix.det_apply']
    calc
      ‖∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin N, y (σ j) ^ m j‖
        ≤ ∑ σ : Equiv.Perm (Fin N), ‖((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin N, y (σ j) ^ m j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin N), ∏ j : Fin N, R ^ m j := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [norm_mul, hsign, one_mul, norm_prod]
          gcongr with j
          rw [norm_pow, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy (σ j)) _
      _ = (N.factorial : ℝ) * ∏ j : Fin N, R ^ m j := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hmajor : Summable fun n : OrderedIndexTuple N ↦
      ((N.factorial : ℝ) * (N.factorial : ℝ)) *
        ∏ k : Fin N, (R ^ 2) ^ n.1 k / (n.1 k).factorial := by
    refine Summable.mul_left _ ?_
    exact (hasSum_prod_exp_mul (fun _ : Fin N ↦ R ^ 2)).summable.comp_injective
      Subtype.val_injective
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmajor
  rw [norm_mul, norm_mul, norm_prod]
  calc
    (∏ k : Fin N, ‖((n.1 k).factorial : ℝ)⁻¹‖) *
        ‖(Matrix.of fun i j : Fin N ↦ s i ^ n.1 j).det‖ *
        ‖(Matrix.of fun i j : Fin N ↦ x i ^ n.1 j).det‖
      ≤ (∏ k : Fin N, ((n.1 k).factorial : ℝ)⁻¹) *
          ((N.factorial : ℝ) * ∏ j : Fin N, R ^ n.1 j) *
          ((N.factorial : ℝ) * ∏ j : Fin N, R ^ n.1 j) := by
        have hfac_eq : (∏ k : Fin N, ‖((n.1 k).factorial : ℝ)⁻¹‖) =
            ∏ k : Fin N, ((n.1 k).factorial : ℝ)⁻¹ := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [hfac_eq]
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hdet_bound s hsR n.1) (by positivity))
          (hdet_bound x hxR n.1) (norm_nonneg _) (by positivity)
    _ = ((N.factorial : ℝ) * (N.factorial : ℝ)) *
          ∏ k : Fin N, (R ^ 2) ^ n.1 k / (n.1 k).factorial := by
        simp only [div_eq_mul_inv, Finset.prod_mul_distrib, ← pow_mul]
        ring_nf
        simp only [pow_mul, Finset.prod_pow]

/-- As $t \to 0$ ($t \ne 0$), the rescaled mixed-variable exponential determinant
$t^{-N(N-1)} \det(\exp((t x_i)(t s_j)))$ converges to the leading-order Vandermonde product
$(\prod_{k=0}^{N-1} k!^{-1}) \prod_{i < j} (s_j - s_i) \prod_{i < j} (x_j - x_i)$,
Eqs. `(\ref{tmat})`, `(\ref{thmat})`, and `(\ref{nprog})`. -/
theorem tendsto_det_exp_mul_rescaled {N : ℕ} (x s : Fin N → ℝ) :
    Filter.Tendsto
      (fun t : ℝ ↦
        t ^ (-((N * (N - 1) : ℕ) : ℤ)) *
          (Matrix.of fun i j : Fin N ↦ Real.exp ((t * x i) * (t * s j))).det)
      (nhdsWithin 0 {0}ᶜ)
      (nhds ((∏ k : Fin N, ((k : ℕ).factorial : ℝ)⁻¹) *
        vandermondeProd s * vandermondeProd x)) := by
  let c : OrderedIndexTuple N → ℝ := fun n ↦
    (∏ k : Fin N, ((n.1 k).factorial : ℝ)⁻¹) *
      (Matrix.of fun i j : Fin N ↦ s i ^ n.1 j).det *
      (Matrix.of fun i j : Fin N ↦ x i ^ n.1 j).det
  let L₀ : ℝ :=
    (∏ k : Fin N, ((k : ℕ).factorial : ℝ)⁻¹) * vandermondeProd s * vandermondeProd x
  have hcL₀ : c (leadingIndexTuple N) = L₀ := mikhailov_leading_term x s
  have hc_norm : Summable fun n : OrderedIndexTuple N ↦ ‖c n‖ := summable_mikhailov_norm x s
  have hbound : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
      ‖t ^ (-((N * (N - 1) : ℕ) : ℤ)) *
          (Matrix.of fun i j : Fin N ↦ Real.exp ((t * x i) * (t * s j))).det - L₀‖ ≤
        (∑' n : OrderedIndexTuple N, ‖c n‖) * t ^ 2 := by
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, t ≠ 0 ∧ |t| ≤ 1 := by
      refine Filter.eventually_and.mpr ⟨self_mem_nhdsWithin, ?_⟩
      exact nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one |> Filter.mem_of_superset <|
        fun t ht ↦ by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
          exact ht.le)
    refine hev.mono fun t ⟨ht0, ht1⟩ ↦ ?_
    have hexp := (hasSum_det_exp_mul_strictMono (fun i ↦ t * x i) (fun j ↦ t * s j)).mul_left
      (t ^ (-((N * (N - 1) : ℕ) : ℤ)))
    have hterm : ∀ n : OrderedIndexTuple N,
        t ^ (-((N * (N - 1) : ℕ) : ℤ)) *
            ((∏ k : Fin N, ((n.1 k).factorial : ℝ)⁻¹) *
              (Matrix.of fun i j : Fin N ↦ (t * s i) ^ n.1 j).det *
              (Matrix.of fun i j : Fin N ↦ (t * x i) ^ n.1 j).det) =
          t ^ (2 * (∑ j : Fin N, n.1 j) - N * (N - 1)) * c n := by
      intro n
      rw [det_smul_pow t s n.1, det_smul_pow t x n.1]
      have hge : N * (N - 1) ≤ 2 * ∑ j : Fin N, n.1 j := by
        rw [← two_mul_sum_fin_val N]
        exact Nat.mul_le_mul_left 2 (sum_fin_val_le_of_strictMono n)
      have hzpow : t ^ (-((N * (N - 1) : ℕ) : ℤ)) *
          (t ^ (∑ j : Fin N, n.1 j) * t ^ (∑ j : Fin N, n.1 j)) =
          t ^ (2 * (∑ j : Fin N, n.1 j) - N * (N - 1)) := by
        rw [← pow_add, ← two_mul, ← zpow_natCast, ← zpow_add₀ ht0, ← zpow_natCast]
        congr 1
        omega
      calc
        t ^ (-((N * (N - 1) : ℕ) : ℤ)) *
            ((∏ k : Fin N, ((n.1 k).factorial : ℝ)⁻¹) *
              (t ^ (∑ j : Fin N, n.1 j) * (Matrix.of fun i j : Fin N ↦ s i ^ n.1 j).det) *
              (t ^ (∑ j : Fin N, n.1 j) * (Matrix.of fun i j : Fin N ↦ x i ^ n.1 j).det))
          = (t ^ (-((N * (N - 1) : ℕ) : ℤ)) *
              (t ^ (∑ j : Fin N, n.1 j) * t ^ (∑ j : Fin N, n.1 j))) * c n := by
            dsimp only [c]
            ring
        _ = t ^ (2 * (∑ j : Fin N, n.1 j) - N * (N - 1)) * c n := by rw [hzpow]
    simp_rw [hterm] at hexp
    have htsum_eq : t ^ (-((N * (N - 1) : ℕ) : ℤ)) *
        (Matrix.of fun i j : Fin N ↦ Real.exp ((t * x i) * (t * s j))).det =
        L₀ + ∑' n : OrderedIndexTuple N,
          if n = leadingIndexTuple N then 0
          else t ^ (2 * (∑ j : Fin N, n.1 j) - N * (N - 1)) * c n := by
      rw [← hexp.tsum_eq, hexp.summable.tsum_eq_add_tsum_ite (leadingIndexTuple N)]
      have hlead : t ^ (2 * (∑ j : Fin N, (leadingIndexTuple N).1 j) - N * (N - 1)) *
          c (leadingIndexTuple N) = L₀ := by
        have hzero : 2 * (∑ j : Fin N, (leadingIndexTuple N).1 j) - N * (N - 1) = 0 := by
          have heq : ∑ j : Fin N, (leadingIndexTuple N).1 j = ∑ j : Fin N, (j : ℕ) := rfl
          rw [heq, two_mul_sum_fin_val, Nat.sub_self]
        rw [hzero, pow_zero, one_mul, hcL₀]
      rw [hlead]
    rw [htsum_eq, add_sub_cancel_left]
    have hsummable_rem : Summable fun n : OrderedIndexTuple N ↦
        if n = leadingIndexTuple N then 0
        else t ^ (2 * (∑ j : Fin N, n.1 j) - N * (N - 1)) * c n := by
      refine Summable.of_norm_bounded (g := fun n ↦ ‖c n‖) hc_norm fun n ↦ ?_
      split_ifs with hne
      · simp
      · rw [norm_mul, norm_pow, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ht1)
    calc
      ‖∑' n : OrderedIndexTuple N,
          if n = leadingIndexTuple N then 0
          else t ^ (2 * (∑ j : Fin N, n.1 j) - N * (N - 1)) * c n‖
        ≤ ∑' n : OrderedIndexTuple N,
            ‖if n = leadingIndexTuple N then 0
             else t ^ (2 * (∑ j : Fin N, n.1 j) - N * (N - 1)) * c n‖ :=
          norm_tsum_le_tsum_norm hsummable_rem.norm
      _ ≤ ∑' n : OrderedIndexTuple N, ‖c n‖ * t ^ 2 := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) hsummable_rem.norm (hc_norm.mul_right _)
          split_ifs with hne
          · simp only [norm_zero]
            exact mul_nonneg (norm_nonneg _) (sq_nonneg t)
          · have hlt : ∑ j : Fin N, (j : ℕ) < ∑ j : Fin N, n.1 j :=
              lt_of_le_of_ne (sum_fin_val_le_of_strictMono n)
                (fun heq ↦ hne ((sum_fin_val_eq_iff n).1 heq.symm))
            have hge2 : 2 ≤ 2 * (∑ j : Fin N, n.1 j) - N * (N - 1) := by
              rw [← two_mul_sum_fin_val N]
              omega
            have hpow_split : 2 * (∑ j : Fin N, n.1 j) - N * (N - 1) =
                2 + (2 * (∑ j : Fin N, n.1 j) - N * (N - 1) - 2) := by omega
            rw [norm_mul, norm_pow, Real.norm_eq_abs, hpow_split, pow_add, sq_abs]
            have htail : |t| ^ (2 * (∑ j : Fin N, n.1 j) - N * (N - 1) - 2) ≤ 1 :=
              pow_le_one₀ (abs_nonneg _) ht1
            calc
              t ^ 2 * |t| ^ (2 * (∑ j : Fin N, n.1 j) - N * (N - 1) - 2) * ‖c n‖
                ≤ (t ^ 2 * 1) * ‖c n‖ := by
                  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                  exact mul_le_mul_of_nonneg_left htail (sq_nonneg t)
              _ = ‖c n‖ * t ^ 2 := by ring
      _ = (∑' n : OrderedIndexTuple N, ‖c n‖) * t ^ 2 := tsum_mul_right
  have ht2 : Filter.Tendsto (fun t : ℝ ↦ (∑' n : OrderedIndexTuple N, ‖c n‖) * t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hcont : Continuous fun t : ℝ ↦ (∑' n : OrderedIndexTuple N, ‖c n‖) * t ^ 2 := by
      fun_prop
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hbound ht2)

end Papers.arxiv_2407_01618
