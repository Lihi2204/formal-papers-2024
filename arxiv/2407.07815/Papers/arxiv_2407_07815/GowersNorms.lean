module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Szegedy, "A higher-order
   generalization of group theory", arXiv:2407.07815, https://arxiv.org/abs/2407.07815v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07815.CubicProducts

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Non-Commutative Gowers Uniformity Norms

This module formalizes the remaining results of Section 5 of Balázs Szegedy,
*A higher-order generalization of group theory* (`arXiv:2407.07815v1`), in Lean with standard
axioms: the seminorm properties and monotonicity of the non-commutative Gowers uniformity norms
$\|f\|_{U_n}$ (Lemmas 5.4 and 5.5), correlation convolution $f \star g$, the $U_2$-norm identity
$\|f\|_{U_2} = \|f \star f\|_2^{1/2}$ (Definition 5.6 and Lemma 5.7), non-degeneracy of
$\|f\|_{U_n}$ for all $n \ge 2$ (Corollaries 5.8 and 5.9), and the normed complex vector space
`WithNoncommGowersNorm G n` on $L^\infty(G)$.

## Main declarations

* `Papers.arxiv_2407_07815.noncommGowersNorm_nonneg`, `noncommGowersNorm_zero`,
  `noncommGowersNorm_add_le`, `noncommGowersNorm_smul`, `noncommGowersNorm_pred_le`:
  seminorm properties and monotonicity (Lemmas 5.4 and 5.5).
* `Papers.arxiv_2407_07815.corrConv`, `cubicProd_two_eq_integral_norm_sq_corrConv`,
  `noncommGowersNorm_two_eq_corrConv`, `noncommGowersNorm_two_eq_zero_iff`,
  `noncommGowersNorm_eq_zero_iff`: correlation convolution $f \star g$, $U_2$-norm identity, and
  non-degeneracy of $\|.\|_{U_n}$ for $n \ge 2$ (Definition 5.6, Lemma 5.7, Corollaries 5.8–5.9).
* `Papers.arxiv_2407_07815.WithNoncommGowersNorm`: $L^\infty(G)$ equipped with $\|.\|_{U_n}$ as a
  normed complex vector space for $n \ge 2$.

## Source correspondence

* Section 5, Lemma 5.4 (Seminorm property, line 376): `noncommGowersNorm_nonneg`,
  `noncommGowersNorm_zero`, `noncommGowersNorm_add_le`, `noncommGowersNorm_smul`.
* Section 5, Lemma 5.5 (Monotonicity, line 390): `noncommGowersNorm_pred_le`.
* Section 5, Definition 5.6 (line 399), Lemma 5.7 (line 402), Corollary 5.8 (line 410), and
  Corollary 5.9 (line 413): `corrConv`, `cubicProd_two_eq_integral_norm_sq_corrConv`,
  `noncommGowersNorm_two_eq_corrConv`, `noncommGowersNorm_two_eq_zero_iff`,
  `noncommGowersNorm_eq_zero_iff`, `WithNoncommGowersNorm`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ComplexOrder ComplexConjugate ENNReal Finset InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_07815

section NoncommGowersNorms

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-! #### Lemma 5.4: Seminorm property of `noncommGowersNorm` -/

private lemma cubicProd_const_re_nonneg' [MeasurableMul₂ G] {n : ℕ} (hn : 0 < n)
    (f : G → ℂ) (hf : IsBoundedBorel f) :
    0 ≤ (cubicProd G (constCubeSystem (n := n) f)).re := by
  have hface : faceSystemOp ⟨0, hn⟩ 0 (constCubeSystem (n := n) f) =
      constCubeSystem (n := n) f := rfl
  rw [← hface]
  exact cubicProd_faceSystemOp_re_nonneg hn ⟨0, hn⟩ 0 _ (fun _ ↦ hf)

/-- Nonnegativity of the non-commutative Gowers uniformity norm $\|f\|_{U_n}$ for $n > 0$. -/
theorem noncommGowersNorm_nonneg [MeasurableMul₂ G] {n : ℕ} (hn : 0 < n)
    {f : G → ℂ} (hf : IsBoundedBorel f) :
    0 ≤ noncommGowersNorm G n f := by
  rw [noncommGowersNorm_def]
  exact Real.rpow_nonneg (cubicProd_const_re_nonneg' hn f hf) _

/-- The non-commutative Gowers uniformity norm of the zero function vanishes. -/
@[simp]
theorem noncommGowersNorm_zero (n : ℕ) :
    noncommGowersNorm G n (0 : G → ℂ) = 0 := by
  rw [noncommGowersNorm_def]
  have hcp : cubicProd G (constCubeSystem (n := n) (0 : G → ℂ)) = 0 := by
    rw [cubicProd_def]
    have hprod : ∀ a : Fin (n + 1) → G,
        (∏ v : Cube n, parityConj v (constCubeSystem (n := n) (0 : G → ℂ) v
          (simpleCubeParam n a v))) = 0 := by
      intro a
      refine Finset.prod_eq_zero (Finset.mem_univ (fun _ ↦ (0 : Fin 2))) ?_
      change parityConj (fun _ ↦ (0 : Fin 2)) (0 : ℂ) = 0
      rw [parityConj_def]
      split_ifs <;> simp
    change (∫ a : Fin (n + 1) → G,
        ∏ v : Cube n, parityConj v (constCubeSystem (n := n) (0 : G → ℂ) v
          (simpleCubeParam n a v)) ∂(Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G)) = 0
    simp_rw [hprod]
    simp
  rw [hcp, Complex.zero_re]
  exact Real.zero_rpow (pow_ne_zero n (inv_ne_zero two_ne_zero))

/-- Absolute homogeneity $\|\alpha f\|_{U_n} = |\alpha| \, \|f\|_{U_n}$ for $n > 0$. -/
theorem noncommGowersNorm_smul [MeasurableMul₂ G] {n : ℕ} (hn : 0 < n)
    (α : ℂ) {f : G → ℂ} (hf : IsBoundedBorel f) :
    noncommGowersNorm G n (α • f) = ‖α‖ * noncommGowersNorm G n f := by
  have hcp : cubicProd G (constCubeSystem (n := n) (α • f)) =
      ((‖α‖ ^ (2 ^ n) : ℝ) : ℂ) * cubicProd G (constCubeSystem (n := n) f) := by
    rw [cubicProd_def, cubicProd_def, ← integral_const_mul]
    congr 1
    funext a
    have hcard_even : (Finset.univ.filter (fun v : Cube n ↦ cubeHeight v % 2 = 0)).card =
        (Finset.univ.filter (fun v : Cube n ↦ cubeHeight v % 2 ≠ 0)).card := by
      let idx0 : Fin n := ⟨0, hn⟩
      let flip0 : Cube n → Cube n := fun v ↦ Function.update v idx0 (1 - v idx0)
      refine Finset.card_bij (fun v _ ↦ flip0 v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [cubeHeight_def] at hv ⊢
        have hsum : (∑ k : Fin n, (flip0 v k : ℕ)) =
            (1 - (v idx0 : ℕ)) + ∑ k ∈ Finset.univ.erase idx0, (v k : ℕ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0)]
          congr 1
          · simp only [flip0, Function.update_self]
            have h0v : (v idx0 : ℕ) = 0 ∨ (v idx0 : ℕ) = 1 := by
              have := (v idx0).isLt; omega
            rcases h0v with h0 | h1
            · have hv0 : v idx0 = 0 := Fin.ext h0
              rw [hv0]; simp
            · have hv0 : v idx0 = 1 := Fin.ext h1
              rw [hv0]; simp
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            simp [flip0, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        have hsum0 : (∑ k : Fin n, (v k : ℕ)) =
            (v idx0 : ℕ) + ∑ k ∈ Finset.univ.erase idx0, (v k : ℕ) :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0)).symm
        rw [hsum]
        rw [hsum0] at hv
        have hv0 : (v idx0 : ℕ) = 0 ∨ (v idx0 : ℕ) = 1 := by
          have := (v idx0).isLt
          omega
        rcases hv0 with h0 | h1 <;> omega
      · intro v₁ _ v₂ _ hflip
        funext k
        by_cases hk : k = idx0
        · subst hk
          have h := congr_fun hflip idx0
          simp only [flip0, Function.update_self] at h
          have hsub : ∀ x y : Fin 2, 1 - x = 1 - y → x = y := by decide
          exact hsub _ _ h
        · have h := congr_fun hflip k
          simpa [flip0, Function.update_of_ne hk] using h
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨flip0 w, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [cubeHeight_def] at hw ⊢
          have hsum : (∑ k : Fin n, (flip0 w k : ℕ)) =
              (1 - (w idx0 : ℕ)) + ∑ k ∈ Finset.univ.erase idx0, (w k : ℕ) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0)]
            congr 1
            · simp only [flip0, Function.update_self]
              have h0w : (w idx0 : ℕ) = 0 ∨ (w idx0 : ℕ) = 1 := by
                have := (w idx0).isLt; omega
              rcases h0w with h0 | h1
              · have hw0 : w idx0 = 0 := Fin.ext h0
                rw [hw0]; simp
              · have hw0 : w idx0 = 1 := Fin.ext h1
                rw [hw0]; simp
            · refine Finset.sum_congr rfl fun k hk ↦ ?_
              simp [flip0, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          have hsum0 : (∑ k : Fin n, (w k : ℕ)) =
              (w idx0 : ℕ) + ∑ k ∈ Finset.univ.erase idx0, (w k : ℕ) :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0)).symm
          rw [hsum]
          rw [hsum0] at hw
          have hw0 : (w idx0 : ℕ) = 0 ∨ (w idx0 : ℕ) = 1 := by
            have := (w idx0).isLt
            omega
          rcases hw0 with h0 | h1 <;> omega
        · funext k
          by_cases hk : k = idx0
          · subst hk
            simp only [flip0, Function.update_self]
            have hinv : ∀ x : Fin 2, 1 - (1 - x) = x := by decide
            exact hinv _
          · simp [flip0, Function.update_of_ne hk]
    have hsplit : (∏ v : Cube n, parityConj v ((α • f) (simpleCubeParam n a v))) =
        (∏ v : Cube n, parityConj v α) *
          ∏ v : Cube n, parityConj v (f (simpleCubeParam n a v)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      simp [Pi.smul_apply, smul_eq_mul, parityConj_mul]
    simp only [constCubeSystem_apply] at hsplit ⊢
    rw [hsplit]
    congr 1
    have hprod_split : (∏ v : Cube n, parityConj v α) =
        (∏ _v ∈ Finset.univ.filter (fun v : Cube n ↦ cubeHeight v % 2 = 0), α) *
          ∏ _v ∈ Finset.univ.filter (fun v : Cube n ↦ cubeHeight v % 2 ≠ 0), starRingEnd ℂ α := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun v : Cube n ↦ cubeHeight v % 2 = 0)]
      congr 1
      · refine Finset.prod_congr rfl fun v hv ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact parityConj_even hv α
      · refine Finset.prod_congr rfl fun v hv ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact parityConj_odd hv α
    rw [hprod_split, Finset.prod_const, Finset.prod_const, ← hcard_even, ← mul_pow,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul]
    have htwo_card : 2 * (Finset.univ.filter (fun v : Cube n ↦ cubeHeight v % 2 = 0)).card =
        2 ^ n := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Cube n))) (p := fun v ↦ cubeHeight v % 2 = 0)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        ← hcard_even] at htot
      omega
    rw [htwo_card, Complex.ofReal_pow]
  rw [noncommGowersNorm_def, hcp]
  have hre : (((‖α‖ ^ (2 ^ n) : ℝ) : ℂ) * cubicProd G (constCubeSystem (n := n) f)).re =
      ‖α‖ ^ (2 ^ n) * (cubicProd G (constCubeSystem (n := n) f)).re := by
    rw [Complex.re_ofReal_mul]
  rw [hre, Real.mul_rpow (pow_nonneg (norm_nonneg _) _) (cubicProd_const_re_nonneg' hn f hf),
    ← Real.rpow_natCast ‖α‖ (2 ^ n), ← Real.rpow_mul (norm_nonneg _)]
  have hmul : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n = 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  rw [hmul, Real.rpow_one, noncommGowersNorm_def]

/-- Triangle inequality $\|f + g\|_{U_n} \le \|f\|_{U_n} + \|g\|_{U_n}$ for the non-commutative
Gowers uniformity norm ($n > 0$). -/
theorem noncommGowersNorm_add_le [MeasurableMul₂ G] {n : ℕ} (hn : 0 < n)
    {f g : G → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    noncommGowersNorm G n (f + g) ≤ noncommGowersNorm G n f + noncommGowersNorm G n g := by
  have hadd_bb : IsBoundedBorel (f + g) := hf.add hg
  by_cases h0 : noncommGowersNorm G n (f + g) = 0
  · rw [h0]
    exact add_nonneg (noncommGowersNorm_nonneg hn hf) (noncommGowersNorm_nonneg hn hg)
  have hpos : 0 < noncommGowersNorm G n (f + g) :=
    lt_of_le_of_ne (noncommGowersNorm_nonneg hn hadd_bb) (Ne.symm h0)
  have hre_add : (cubicProd G (constCubeSystem (n := n) (f + g))).re =
      (noncommGowersNorm G n (f + g)) ^ (2 ^ n : ℕ) := by
    rw [noncommGowersNorm_def, ← Real.rpow_natCast _ (2 ^ n),
      ← Real.rpow_mul (cubicProd_const_re_nonneg' hn _ hadd_bb)]
    have hmul : (2 : ℝ)⁻¹ ^ n * ((2 ^ n : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    rw [hmul, Real.rpow_one]
  have hmultilin : ∀ (S : Finset (Cube n)) (E : Cube n → G → ℂ),
      (∀ v, IsBoundedBorel (E v)) →
      (∀ v ∈ S, E v = f + g) →
      (∀ v ∉ S, E v = f ∨ E v = g) →
      ‖cubicProd G E‖ ≤
        (∏ v ∈ S, (noncommGowersNorm G n f + noncommGowersNorm G n g)) *
          (∏ v ∈ (Finset.univ \ S), noncommGowersNorm G n (E v)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro E hE _ _
      simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty]
      exact norm_cubicProd_le_prod_noncommGowersNorm hn E hE
    | @insert v₀ S hv₀ ih =>
      intro E hE hS hnotS
      have hEv₀ : E v₀ = f + g := hS v₀ (Finset.mem_insert_self v₀ S)
      have hupd_eq : E = Function.update E v₀ (f + g) := by
        funext v
        by_cases hv : v = v₀
        · subst hv; simp [hEv₀]
        · simp [hv]
      rw [hupd_eq]
      rw [cubicProd_update_add E hE v₀ hf hg]
      have hEf : ∀ v, IsBoundedBorel (Function.update E v₀ f v) := fun v ↦ by
        by_cases hv : v = v₀
        · subst hv; simpa using hf
        · simpa [hv] using hE v
      have hEg : ∀ v, IsBoundedBorel (Function.update E v₀ g v) := fun v ↦ by
        by_cases hv : v = v₀
        · subst hv; simpa using hg
        · simpa [hv] using hE v
      have hSf : ∀ v ∈ S, Function.update E v₀ f v = f + g := fun v hv ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hv hv₀)]
        exact hS v (Finset.mem_insert_of_mem hv)
      have hSg : ∀ v ∈ S, Function.update E v₀ g v = f + g := fun v hv ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hv hv₀)]
        exact hS v (Finset.mem_insert_of_mem hv)
      have hnotSf : ∀ v ∉ S, Function.update E v₀ f v = f ∨ Function.update E v₀ f v = g :=
        fun v hv ↦ by
          by_cases heq : v = v₀
          · subst heq; left; simp
          · rw [Function.update_of_ne heq]
            exact hnotS v (by simp [hv, heq])
      have hnotSg : ∀ v ∉ S, Function.update E v₀ g v = f ∨ Function.update E v₀ g v = g :=
        fun v hv ↦ by
          by_cases heq : v = v₀
          · subst heq; right; simp
          · rw [Function.update_of_ne heq]
            exact hnotS v (by simp [hv, heq])
      have ihf := ih (Function.update E v₀ f) hEf hSf hnotSf
      have ihg := ih (Function.update E v₀ g) hEg hSg hnotSg
      have htail_f : (∏ v ∈ Finset.univ \ S, noncommGowersNorm G n (Function.update E v₀ f v)) =
          noncommGowersNorm G n f *
            ∏ v ∈ Finset.univ \ insert v₀ S, noncommGowersNorm G n (E v) := by
        have hmem : v₀ ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, hv₀⟩
        rw [← Finset.mul_prod_erase (Finset.univ \ S) _ hmem, Function.update_self]
        congr 1
        have hset : (Finset.univ \ S).erase v₀ = Finset.univ \ insert v₀ S := by
          ext v; simp [Finset.mem_sdiff, Finset.mem_insert]
        rw [hset]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hne : v ≠ v₀ := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, not_or,
            true_and] at hv
          exact hv.1
        rw [Function.update_of_ne hne]
      have htail_g : (∏ v ∈ Finset.univ \ S, noncommGowersNorm G n (Function.update E v₀ g v)) =
          noncommGowersNorm G n g *
            ∏ v ∈ Finset.univ \ insert v₀ S, noncommGowersNorm G n (E v) := by
        have hmem : v₀ ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, hv₀⟩
        rw [← Finset.mul_prod_erase (Finset.univ \ S) _ hmem, Function.update_self]
        congr 1
        have hset : (Finset.univ \ S).erase v₀ = Finset.univ \ insert v₀ S := by
          ext v; simp [Finset.mem_sdiff, Finset.mem_insert]
        rw [hset]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hne : v ≠ v₀ := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, not_or,
            true_and] at hv
          exact hv.1
        rw [Function.update_of_ne hne]
      have htail_upd : (∏ v ∈ Finset.univ \ insert v₀ S, noncommGowersNorm G n (E v)) =
          ∏ v ∈ Finset.univ \ insert v₀ S,
            noncommGowersNorm G n (Function.update E v₀ (f + g) v) := by
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hne : v ≠ v₀ := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, not_or,
            true_and] at hv
          exact hv.1
        rw [Function.update_of_ne hne]
      rw [htail_f] at ihf
      rw [htail_g] at ihg
      refine (norm_add_le _ _).trans ((add_le_add ihf ihg).trans_eq ?_)
      rw [Finset.prod_insert hv₀, ← htail_upd]
      ring
  have hmain := hmultilin Finset.univ (constCubeSystem (n := n) (f + g))
    (fun _ ↦ hadd_bb) (fun _ _ ↦ rfl) (fun v hv ↦ (hv (Finset.mem_univ v)).elim)
  simp only [Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hmain
  have hnorm_re : (cubicProd G (constCubeSystem (n := n) (f + g))).re ≤
      ‖cubicProd G (constCubeSystem (n := n) (f + g))‖ :=
    Complex.re_le_norm _
  have hpow_le : (noncommGowersNorm G n (f + g)) ^ (2 ^ n : ℕ) ≤
      (noncommGowersNorm G n f + noncommGowersNorm G n g) ^ (2 ^ n : ℕ) := by
    rw [← hre_add]
    exact hnorm_re.trans hmain
  exact le_of_pow_le_pow_left₀ (by positivity)
    (add_nonneg (noncommGowersNorm_nonneg hn hf) (noncommGowersNorm_nonneg hn hg)) hpow_le

/-! #### Monotonicity of `noncommGowersNorm` -/

/-- Monotonicity of the non-commutative Gowers uniformity norms: $\|f\|_{U_n} \le \|f\|_{U_{n+1}}$
for $n \ge 1$. -/
theorem noncommGowersNorm_pred_le [MeasurableMul₂ G] {n : ℕ} (hn : 1 ≤ n)
    {f : G → ℂ} (hf : IsBoundedBorel f) :
    noncommGowersNorm G n f ≤ noncommGowersNorm G (n + 1) f := by
  let F : Cube (n + 1) → G → ℂ :=
    fun v ↦ if v (Fin.last n) = 0 then f else fun _ ↦ 1
  have hF : ∀ v, IsBoundedBorel (F v) := fun v ↦ by
    by_cases hv : v (Fin.last n) = 0
    · simp [F, hv, hf]
    · simp [F, hv, IsBoundedBorel.const 1]
  have hF_prod : cubicProd G F = cubicProd G (constCubeSystem (n := n) f) := by
    rw [cubicProd_def, cubicProd_def]
    let e_fin : (Fin (n + 2) → G) ≃ᵐ ((Fin (n + 1) → G) × G) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ G) (Fin.last (n + 1))).trans
        MeasurableEquiv.prodComm
    have he_mp : MeasurePreserving e_fin
        (Measure.pi fun _ : Fin (n + 2) ↦ TauCeti.haarProb G)
        ((Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G).prod (TauCeti.haarProb G)) := by
      have h1 := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 2) ↦ TauCeti.haarProb G) (Fin.last (n + 1))
      have h2 : MeasurePreserving (MeasurableEquiv.prodComm :
          G × (Fin (n + 1) → G) → (Fin (n + 1) → G) × G)
          ((TauCeti.haarProb G).prod (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G))
          ((Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G).prod (TauCeti.haarProb G)) :=
        Measure.measurePreserving_swap
      exact h2.comp h1
    have hpush : (∫ a : Fin (n + 2) → G,
          ∏ v : Cube (n + 1), parityConj v (F v (simpleCubeParam (n + 1) a v))
          ∂(Measure.pi fun _ : Fin (n + 2) ↦ TauCeti.haarProb G)) =
        ∫ a : Fin (n + 1) → G,
          ∏ v : Cube (n + 1), parityConj v (F v (simpleCubeParam (n + 1)
            (e_fin.symm (a, 1)) v))
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G) := by
      have hΦ_eq : ∀ a : Fin (n + 2) → G,
          (∏ v : Cube (n + 1), parityConj v (F v (simpleCubeParam (n + 1) a v))) =
            ∏ v : Cube (n + 1), parityConj v (F v (simpleCubeParam (n + 1)
              (e_fin.symm ((e_fin a).1, 1)) v)) := by
        intro a
        have hdisj : Disjoint (codimOneFace (Fin.last n) 0) (codimOneFace (Fin.last n) 1) := by
          rw [Finset.disjoint_left]
          intro v h0 h1
          rw [mem_codimOneFace] at h0 h1
          have : (0 : Fin 2) = 1 := h0.symm.trans h1
          cases this
        have hunion : codimOneFace (Fin.last n) 0 ∪ codimOneFace (Fin.last n) 1 = Finset.univ := by
          ext v
          simp only [Fin.isValue, Finset.mem_union, mem_codimOneFace, Finset.mem_univ, iff_true]
          exact Fin.exists_fin_two.mp ⟨v (Fin.last n), rfl⟩
        rw [← hunion, Finset.prod_union hdisj, Finset.prod_union hdisj]
        have hone_1 : ∀ v ∈ codimOneFace (Fin.last n) 1,
            parityConj v (F v (simpleCubeParam (n + 1) a v)) = 1 := fun v hv ↦ by
          rw [mem_codimOneFace] at hv
          have hne : (1 : Fin 2) ≠ 0 := by decide
          simp only [F, hv, hne, ↓reduceIte, parityConj_def]
          split_ifs <;> simp
        have hone_2 : ∀ v ∈ codimOneFace (Fin.last n) 1,
            parityConj v (F v (simpleCubeParam (n + 1)
              (e_fin.symm ((e_fin a).1, 1)) v)) = 1 := fun v hv ↦ by
          rw [mem_codimOneFace] at hv
          have hne : (1 : Fin 2) ≠ 0 := by decide
          simp only [F, hv, hne, ↓reduceIte, parityConj_def]
          split_ifs <;> simp
        rw [Finset.prod_eq_one hone_1, Finset.prod_eq_one hone_2, mul_one, mul_one]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        rw [mem_codimOneFace] at hv
        have he_init : ∀ k : Fin (n + 1),
            e_fin.symm ((e_fin a).1, (1 : G)) k.castSucc = a k.castSucc := fun k ↦ by
          change Fin.insertNth (Fin.last (n + 1)) (1 : G) (Fin.removeNth (Fin.last (n + 1)) a)
            k.castSucc = a k.castSucc
          have hsc : k.castSucc = (Fin.last (n + 1)).succAbove k :=
            (Fin.succAbove_last (n := n + 1) ▸ rfl)
          rw [hsc, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
        have hparam : simpleCubeParam (n + 1) a v =
            simpleCubeParam (n + 1) (e_fin.symm ((e_fin a).1, 1)) v := by
          simp only [simpleCubeParam_apply]
          have h0 : a 0 = (e_fin.symm ((e_fin a).1, 1)) 0 := by
            have := he_init 0
            simpa [Fin.castSucc_zero] using this.symm
          have hsucc : orderedProd (fun i : Fin (n + 1) ↦ a i.succ ^ (v i : ℕ)) =
              orderedProd (fun i : Fin (n + 1) ↦
                (e_fin.symm ((e_fin a).1, 1)) i.succ ^ (v i : ℕ)) := by
            rw [orderedProd_castSucc, orderedProd_castSucc]
            congr 1
            · congr 1; funext i
              have hi := he_init i.succ
              rw [Fin.castSucc_succ] at hi
              rw [hi]
            · simp [hv]
          rw [h0, hsucc]
        rw [hparam]
      have hsub_eq : ∀ a : Fin (n + 2) → G,
          (∏ v : Cube (n + 1), parityConj v (F v (simpleCubeParam (n + 1) a v))) =
            (fun p : (Fin (n + 1) → G) × G ↦
              ∏ v : Cube (n + 1), parityConj v (F v (simpleCubeParam (n + 1)
                (e_fin.symm (p.1, 1)) v))) (e_fin a) :=
        hΦ_eq
      have heq_int : (∫ a : Fin (n + 2) → G,
            ∏ v : Cube (n + 1), parityConj v (F v (simpleCubeParam (n + 1) a v))
            ∂(Measure.pi fun _ : Fin (n + 2) ↦ TauCeti.haarProb G)) =
          ∫ a : Fin (n + 2) → G,
            (fun p : (Fin (n + 1) → G) × G ↦
              ∏ v : Cube (n + 1), parityConj v (F v (simpleCubeParam (n + 1)
                (e_fin.symm (p.1, 1)) v))) (e_fin a)
            ∂(Measure.pi fun _ : Fin (n + 2) ↦ TauCeti.haarProb G) :=
        integral_congr_ae (Filter.Eventually.of_forall hsub_eq)
      rw [heq_int, he_mp.integral_comp' (f := e_fin) (fun p : (Fin (n + 1) → G) × G ↦
        ∏ v : Cube (n + 1), parityConj v (F v (simpleCubeParam (n + 1)
          (e_fin.symm (p.1, 1)) v)))]
      rw [integral_fun_fst (μ := Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G)
        (ν := TauCeti.haarProb G) (fun a : Fin (n + 1) → G ↦
          ∏ v : Cube (n + 1), parityConj v (F v (simpleCubeParam (n + 1)
            (e_fin.symm (a, 1)) v)))]
      simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hpush]
    congr 1
    funext a
    have hdisj : Disjoint (codimOneFace (Fin.last n) 0) (codimOneFace (Fin.last n) 1) := by
      rw [Finset.disjoint_left]
      intro v h0 h1
      rw [mem_codimOneFace] at h0 h1
      have : (0 : Fin 2) = 1 := h0.symm.trans h1
      cases this
    have hunion : codimOneFace (Fin.last n) 0 ∪ codimOneFace (Fin.last n) 1 = Finset.univ := by
      ext v
      simp only [Fin.isValue, Finset.mem_union, mem_codimOneFace, Finset.mem_univ, iff_true]
      exact Fin.exists_fin_two.mp ⟨v (Fin.last n), rfl⟩
    rw [← hunion, Finset.prod_union hdisj]
    have hone : ∀ v ∈ codimOneFace (Fin.last n) 1,
        parityConj v (F v (simpleCubeParam (n + 1) (e_fin.symm (a, 1)) v)) = 1 := fun v hv ↦ by
      rw [mem_codimOneFace] at hv
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [F, hv, hne, ↓reduceIte, parityConj_def]
      split_ifs <;> simp
    rw [Finset.prod_eq_one hone, mul_one]
    let e_face : Cube n ≃ {v : Cube (n + 1) // v ∈ codimOneFace (Fin.last n) 0} :=
      { toFun := fun v ↦ ⟨Fin.snoc v 0, mem_codimOneFace.mpr (by simp)⟩
        invFun := fun v i ↦ v.1 i.castSucc
        left_inv := fun v ↦ by funext i; simp
        right_inv := fun ⟨v, hv⟩ ↦ by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · rw [mem_codimOneFace] at hv; simp [hv]
          · simp }
    rw [← Finset.prod_attach (codimOneFace (Fin.last n) 0)]
    refine (Fintype.prod_equiv e_face _ _ fun v ↦ ?_).symm
    have h0 : F (e_face v).1 = f := by
      simp [F, e_face]
    have hpar : cubeHeight (e_face v).1 = cubeHeight v := by
      rw [cubeHeight_def, cubeHeight_def, Fin.sum_univ_castSucc]
      have hsnoc : ∀ i : Fin n, ((e_face v).1 i.castSucc : ℕ) = (v i : ℕ) := fun i ↦ by
        simp [e_face]
      have hlast : ((e_face v).1 (Fin.last n) : ℕ) = 0 := by simp [e_face]
      simp [hsnoc, hlast]
    have hconj : parityConj (e_face v).1 = parityConj v := by
      funext z
      rw [parityConj_def, parityConj_def, hpar]
    have hparam : simpleCubeParam (n + 1) (e_fin.symm (a, 1)) (e_face v).1 =
        simpleCubeParam n a v := by
      rw [simpleCubeParam_apply, simpleCubeParam_apply]
      have he_init : ∀ k : Fin (n + 1), e_fin.symm (a, (1 : G)) k.castSucc = a k := fun k ↦ by
        have hsc : k.castSucc = (Fin.last (n + 1)).succAbove k :=
          (Fin.succAbove_last (n := n + 1) ▸ rfl)
        have h1 : e_fin.symm (a, (1 : G)) =
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ G) (Fin.last (n + 1))).symm
              (1, a) := rfl
        rw [h1, hsc, MeasurableEquiv.piFinSuccAbove_symm_apply]
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ G) (Fin.last (n + 1)) (1 : G) a k
      have h0' : e_fin.symm (a, 1) 0 = a 0 := by
        simpa [Fin.castSucc_zero] using he_init 0
      have htail : orderedProd (fun i : Fin n ↦
          e_fin.symm (a, 1) i.castSucc.succ ^ (((e_face v).1 i.castSucc : Fin 2) : ℕ)) =
          orderedProd (fun i : Fin n ↦ a i.succ ^ (v i : ℕ)) := by
        congr 1
        funext i
        have hi := he_init i.succ
        rw [Fin.castSucc_succ] at hi
        rw [hi]
        simp [e_face]
      have hlast : e_fin.symm (a, (1 : G)) (Fin.last n).succ ^
          (((e_face v).1 (Fin.last n) : Fin 2) : ℕ) = 1 := by
        have hv_last : (e_face v).1 (Fin.last n) = 0 := by simp [e_face]
        simp [hv_last]
      rw [orderedProd_castSucc, htail, hlast, mul_one, h0']
    rw [h0, hconj, hparam, constCubeSystem_apply]
  have hgcs := norm_cubicProd_le_prod_noncommGowersNorm (Nat.succ_pos n) F hF
  rw [hF_prod] at hgcs
  have hnorm_const : noncommGowersNorm G (n + 1) (fun _ : G ↦ (1 : ℂ)) = 1 := by
    rw [noncommGowersNorm_def]
    have h1 : cubicProd G (constCubeSystem (n := n + 1) (fun _ : G ↦ (1 : ℂ))) = 1 := by
      rw [cubicProd_def]
      simp
    rw [h1, Complex.one_re, Real.one_rpow]
  have hprod_F : (∏ v : Cube (n + 1), noncommGowersNorm G (n + 1) (F v)) =
      (noncommGowersNorm G (n + 1) f) ^ (2 ^ n) := by
    have hdisj : Disjoint (codimOneFace (Fin.last n) 0) (codimOneFace (Fin.last n) 1) := by
      rw [Finset.disjoint_left]
      intro v h0 h1
      rw [mem_codimOneFace] at h0 h1
      have : (0 : Fin 2) = 1 := h0.symm.trans h1
      cases this
    have hunion : codimOneFace (Fin.last n) 0 ∪ codimOneFace (Fin.last n) 1 = Finset.univ := by
      ext v
      simp only [Fin.isValue, Finset.mem_union, mem_codimOneFace, Finset.mem_univ, iff_true]
      exact Fin.exists_fin_two.mp ⟨v (Fin.last n), rfl⟩
    rw [← hunion, Finset.prod_union hdisj]
    have hf0 : ∀ v ∈ codimOneFace (Fin.last n) 0,
        noncommGowersNorm G (n + 1) (F v) = noncommGowersNorm G (n + 1) f := fun v hv ↦ by
      rw [mem_codimOneFace] at hv
      simp [F, hv]
    have hf1 : ∀ v ∈ codimOneFace (Fin.last n) 1,
        noncommGowersNorm G (n + 1) (F v) = 1 := fun v hv ↦ by
      rw [mem_codimOneFace] at hv
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp [F, hv, hne, hnorm_const]
    rw [Finset.prod_congr rfl hf0, Finset.prod_congr rfl hf1, Finset.prod_const, Finset.prod_const,
      one_pow, mul_one]
    congr 1
    have hcard : (codimOneFace (Fin.last n) 0).card = 2 ^ n := by
      let e_face : Cube n ≃ {v : Cube (n + 1) // v ∈ codimOneFace (Fin.last n) 0} :=
        { toFun := fun v ↦ ⟨Fin.snoc v 0, mem_codimOneFace.mpr (by simp)⟩
          invFun := fun v i ↦ v.1 i.castSucc
          left_inv := fun v ↦ by funext i; simp
          right_inv := fun ⟨v, hv⟩ ↦ by
            ext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · rw [mem_codimOneFace] at hv; simp [hv]
            · simp }
      rw [← Fintype.card_coe (codimOneFace (Fin.last n) 0), ← Fintype.card_congr e_face,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hcard
  rw [hprod_F] at hgcs
  have hre_pos : (cubicProd G (constCubeSystem (n := n) f)).re ≤
      ‖cubicProd G (constCubeSystem (n := n) f)‖ :=
    Complex.re_le_norm _
  have hre_eq : (cubicProd G (constCubeSystem (n := n) f)).re =
      (noncommGowersNorm G n f) ^ (2 ^ n : ℕ) := by
    rw [noncommGowersNorm_def, ← Real.rpow_natCast _ (2 ^ n),
      ← Real.rpow_mul (cubicProd_const_re_nonneg' hn f hf)]
    have hmul : (2 : ℝ)⁻¹ ^ n * ((2 ^ n : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    rw [hmul, Real.rpow_one]
  have hpow : (noncommGowersNorm G n f) ^ (2 ^ n : ℕ) ≤
      (noncommGowersNorm G (n + 1) f) ^ (2 ^ n : ℕ) :=
    hre_eq ▸ hre_pos.trans hgcs
  exact le_of_pow_le_pow_left₀ (by positivity)
    (noncommGowersNorm_nonneg (Nat.succ_pos n) hf) hpow

end NoncommGowersNorms

/-! #### $U_2$-norm and correlation convolution -/

/-- The correlation convolution $(f \star g)(x) = \int_G f(xy) \overline{g(y)}\,d\mu(y)$. -/
noncomputable def corrConv (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (f g : G → ℂ) (x : G) : ℂ :=
  ∫ y : G, f (x * y) * starRingEnd ℂ (g y) ∂(TauCeti.haarProb G)

theorem corrConv_def {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (f g : G → ℂ) (x : G) :
    corrConv G f g x = ∫ y : G, f (x * y) * starRingEnd ℂ (g y) ∂(TauCeti.haarProb G) := rfl

section CorrelationConvolution

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The correlation convolution of two bounded Borel functions is bounded and Borel measurable. -/
lemma isBoundedBorel_corrConv [MeasurableMul₂ G] {f g : G → ℂ}
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    IsBoundedBorel (corrConv G f g) := by
  obtain ⟨hmf, Cf, hCf⟩ := hf
  obtain ⟨hmg, Cg, hCg⟩ := hg
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf 1)
  have hmeas_prod : Measurable (fun p : G × G ↦ f (p.1 * p.2) * starRingEnd ℂ (g p.2)) :=
    (hmf.comp (measurable_fst.mul measurable_snd)).mul
      (continuous_star.measurable.comp (hmg.comp measurable_snd))
  refine ⟨hmeas_prod.stronglyMeasurable.integral_prod_right.measurable, Cf * Cg, fun x ↦ ?_⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    ∫ y : G, ‖f (x * y) * starRingEnd ℂ (g y)‖ ∂(TauCeti.haarProb G) ≤
        ∫ _y : G, Cf * Cg ∂(TauCeti.haarProb G) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun y ↦ ?_)
      change ‖f (x * y) * starRingEnd ℂ (g y)‖ ≤ Cf * Cg
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hCf (x * y)) (hCg y) (norm_nonneg _) hCf0
    _ = Cf * Cg := by simp

/-- Identity $(\mathcal{F}_f)_{U_2} = \int_G |f \star f(x)|^2\,d\mu(x)$. -/
theorem cubicProd_two_eq_integral_norm_sq_corrConv [MeasurableMul₂ G]
    {f : G → ℂ} (hf : IsBoundedBorel f) :
    cubicProd G (constCubeSystem (n := 2) f) =
      ((∫ x : G, ‖corrConv G f f x‖ ^ 2 ∂(TauCeti.haarProb G) : ℝ) : ℂ) := by
  rw [cubicProd_def]
  let e₃ : (Fin 3 → G) ≃ᵐ G × G × G :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ G) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl G)
        (MeasurableEquiv.piFinTwo (fun _ ↦ G)))
  have he₃ : MeasurePreserving e₃ (Measure.pi fun _ : Fin 3 ↦ TauCeti.haarProb G)
      ((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G))) := by
    have h1 := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin 3 ↦ TauCeti.haarProb G) 0
    have h2 := (MeasurePreserving.id (TauCeti.haarProb G)).prod
      (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ TauCeti.haarProb G))
    exact h2.comp h1
  let v00 : Cube 2 := fun _ ↦ 0
  let v10 : Cube 2 := fun i ↦ if i = 0 then 1 else 0
  let v01 : Cube 2 := fun i ↦ if i = 0 then 0 else 1
  let v11 : Cube 2 := fun _ ↦ 1
  have hcube2 : (Finset.univ : Finset (Cube 2)) = {v00, v10, v01, v11} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h0 : v 0 = 0 ∨ v 0 = 1 := Fin.exists_fin_two.mp ⟨v 0, rfl⟩
    have h1 : v 1 = 0 ∨ v 1 = 1 := Fin.exists_fin_two.mp ⟨v 1, rfl⟩
    rcases h0 with hv0 | hv0 <;> rcases h1 with hv1 | hv1
    · left; funext i; fin_cases i <;> simp [v00, hv0, hv1]
    · right; right; left; funext i; fin_cases i <;> simp [v01, hv0, hv1]
    · right; left; funext i; fin_cases i <;> simp [v10, hv0, hv1]
    · right; right; right; funext i; fin_cases i <;> simp [v11, hv0, hv1]
  have hpar00 : parityConj v00 = id := by
    funext z; have : cubeHeight v00 % 2 = 0 := by simp [v00, cubeHeight_def]
    exact parityConj_even this z
  have hpar10 : parityConj v10 = starRingEnd ℂ := by
    funext z; have : cubeHeight v10 % 2 ≠ 0 := by simp [v10, cubeHeight_def]
    exact parityConj_odd this z
  have hpar01 : parityConj v01 = starRingEnd ℂ := by
    funext z; have : cubeHeight v01 % 2 ≠ 0 := by simp [v01, cubeHeight_def]
    exact parityConj_odd this z
  have hpar11 : parityConj v11 = id := by
    funext z; have : cubeHeight v11 % 2 = 0 := by simp [v11, cubeHeight_def]
    exact parityConj_even this z
  let Φ : G × G × G → ℂ := fun t ↦
    f t.1 * starRingEnd ℂ (f (t.1 * t.2.1)) *
      (starRingEnd ℂ (f (t.1 * t.2.2)) * f (t.1 * t.2.1 * t.2.2))
  have hΦ_eq : ∀ a : Fin 3 → G,
      (∏ v : Cube 2, parityConj v (constCubeSystem (n := 2) f v (simpleCubeParam 2 a v))) =
        Φ (e₃ a) := by
    intro a
    rw [hcube2]
    have hne00_10 : v00 ∉ ({v10, v01, v11} : Finset (Cube 2)) := by
      intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact absurd (congr_fun h 0) (by decide)
      · exact absurd (congr_fun h 1) (by decide)
      · exact absurd (congr_fun h 0) (by decide)
    have hne10_01 : v10 ∉ ({v01, v11} : Finset (Cube 2)) := by
      intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact absurd (congr_fun h 0) (by decide)
      · exact absurd (congr_fun h 1) (by decide)
    have hne01_11 : v01 ∉ ({v11} : Finset (Cube 2)) := by
      intro h
      simp only [Finset.mem_singleton] at h
      exact absurd (congr_fun h 0) (by decide)
    rw [Finset.prod_insert hne00_10, Finset.prod_insert hne10_01, Finset.prod_insert hne01_11,
      Finset.prod_singleton]
    have ha : (e₃ a).1 = a 0 ∧ (e₃ a).2.1 = a 1 ∧ (e₃ a).2.2 = a 2 := ⟨rfl, rfl, rfl⟩
    have hs00 : simpleCubeParam 2 a v00 = a 0 := by
      simp [simpleCubeParam_apply, v00, orderedProd_two]
    have hs10 : simpleCubeParam 2 a v10 = a 0 * a 1 := by
      simp [simpleCubeParam_apply, v10, orderedProd_two]
    have hs01 : simpleCubeParam 2 a v01 = a 0 * a 2 := by
      simp [simpleCubeParam_apply, v01, orderedProd_two]
    have hs11 : simpleCubeParam 2 a v11 = a 0 * a 1 * a 2 := by
      simp [simpleCubeParam_apply, v11, orderedProd_two, mul_assoc]
    simp only [constCubeSystem_apply, hpar00, hpar10, hpar01, hpar11, id_eq, hs00, hs10, hs01,
      hs11, Φ, ha.1, ha.2.1, ha.2.2]
    ring
  obtain ⟨Cf, hCf⟩ := hf.2
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf 1)
  simp_rw [hΦ_eq]
  change (∫ a : Fin 3 → G, Φ (e₃ a) ∂(Measure.pi fun _ : Fin 3 ↦ TauCeti.haarProb G)) = _
  rw [he₃.integral_comp' (f := e₃) Φ]
  let T_var : G × G × G ≃ᵐ G × G × G :=
    { toFun := fun t ↦ (t.1, t.1 * t.2.1, t.2.2)
      invFun := fun u ↦ (u.1, u.1⁻¹ * u.2.1, u.2.2)
      left_inv := fun t ↦ by ext <;> simp
      right_inv := fun u ↦ by ext <;> simp
      measurable_toFun := measurable_fst.prodMk
        ((measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd))
      measurable_invFun := measurable_fst.prodMk
        ((measurable_fst.inv.mul (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)) }
  have hT_mp : MeasurePreserving T_var
      ((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G)))
      ((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G))) := by
    have hinner : MeasurePreserving (fun p : G × G ↦ (p.1, p.1 * p.2))
        ((TauCeti.haarProb G).prod (TauCeti.haarProb G))
        ((TauCeti.haarProb G).prod (TauCeti.haarProb G)) :=
      MeasurePreserving.skew_product (MeasurePreserving.id (TauCeti.haarProb G))
        (measurable_fst.mul measurable_snd)
        (Filter.Eventually.of_forall fun g ↦
          (measurePreserving_mul_left (TauCeti.haarProb G) g).map_eq)
    let assoc1 : (G × G) × G ≃ᵐ G × G × G := MeasurableEquiv.prodAssoc
    have hassoc_mp : MeasurePreserving assoc1
        (((TauCeti.haarProb G).prod (TauCeti.haarProb G)).prod (TauCeti.haarProb G))
        ((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G))) :=
      measurePreserving_prodAssoc (TauCeti.haarProb G) (TauCeti.haarProb G) (TauCeti.haarProb G)
    have hassoc_symm_mp : MeasurePreserving assoc1.symm
        ((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G)))
        (((TauCeti.haarProb G).prod (TauCeti.haarProb G)).prod (TauCeti.haarProb G)) :=
      hassoc_mp.symm _
    have hprod_mp := hinner.prod (MeasurePreserving.id (TauCeti.haarProb G))
    have hrew : (T_var : G × G × G → G × G × G) =
        assoc1 ∘ Prod.map (fun p : G × G ↦ (p.1, p.1 * p.2)) id ∘ assoc1.symm := rfl
    rw [hrew]
    exact hassoc_mp.comp (hprod_mp.comp hassoc_symm_mp)
  let Ψ : G × G × G → ℂ := fun u ↦
    (f u.1 * starRingEnd ℂ (f (u.1 * u.2.2))) *
      (starRingEnd ℂ (f u.2.1) * f (u.2.1 * u.2.2))
  have hΨ_eq : Φ = Ψ ∘ T_var := by
    funext t
    simp only [Φ, Ψ, T_var, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply]
    ring
  rw [hΨ_eq]
  change (∫ t : G × G × G, Ψ (T_var t)
      ∂((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G)))) = _
  rw [hT_mp.integral_comp' (f := T_var) Ψ]
  let swap12 : G × G × G ≃ᵐ G × G × G :=
    ((MeasurableEquiv.prodAssoc (α := G) (β := G) (γ := G)).symm.trans
      (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl G))).trans
      MeasurableEquiv.prodAssoc
  have hswap12_mp : MeasurePreserving swap12
      ((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G)))
      ((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G))) := by
    have h1 := (measurePreserving_prodAssoc (TauCeti.haarProb G)
      (TauCeti.haarProb G) (TauCeti.haarProb G)).symm _
    have h2 := (Measure.measurePreserving_swap
      (μ := TauCeti.haarProb G) (ν := TauCeti.haarProb G)).prod
      (MeasurePreserving.id (TauCeti.haarProb G))
    have h3 := measurePreserving_prodAssoc (TauCeti.haarProb G)
      (TauCeti.haarProb G) (TauCeti.haarProb G)
    exact h3.comp (h2.comp h1)
  let K_var : G × G × G ≃ᵐ G × G × G :=
    { toFun := fun s ↦ (s.1, s.2.1 * s.1⁻¹, s.1 * s.2.2)
      invFun := fun r ↦ (r.1, r.2.1 * r.1, r.1⁻¹ * r.2.2)
      left_inv := fun s ↦ by ext <;> simp
      right_inv := fun r ↦ by ext <;> simp
      measurable_toFun := measurable_fst.prodMk
        (((measurable_fst.comp measurable_snd).mul measurable_fst.inv).prodMk
          (measurable_fst.mul (measurable_snd.comp measurable_snd)))
      measurable_invFun := measurable_fst.prodMk
        (((measurable_fst.comp measurable_snd).mul measurable_fst).prodMk
          (measurable_fst.inv.mul (measurable_snd.comp measurable_snd))) }
  have hK_mp : MeasurePreserving K_var
      ((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G)))
      ((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G))) := by
    change MeasurePreserving
      (fun s : G × G × G ↦ (s.1, (fun u₁ (p : G × G) ↦ (p.1 * u₁⁻¹, u₁ * p.2)) s.1 s.2)) _ _
    exact MeasurePreserving.skew_product (MeasurePreserving.id (TauCeti.haarProb G))
      (((measurable_fst.comp measurable_snd).mul measurable_fst.inv).prodMk
        (measurable_fst.mul (measurable_snd.comp measurable_snd)))
      (Filter.Eventually.of_forall fun u₁ ↦
        ((measurePreserving_mul_right (TauCeti.haarProb G) u₁⁻¹).prod
          (measurePreserving_mul_left (TauCeti.haarProb G) u₁)).map_eq)
  let S_var : G × G × G ≃ᵐ G × G × G := (swap12.trans K_var).trans swap12
  have hS_mp : MeasurePreserving S_var
      ((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G)))
      ((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G))) :=
    hswap12_mp.comp (hK_mp.comp hswap12_mp)
  let Ξ : G × G × G → ℂ := fun w ↦
    (f (w.1 * w.2.1) * starRingEnd ℂ (f w.2.1)) *
      (starRingEnd ℂ (f (w.1 * w.2.2)) * f w.2.2)
  have hΞ_eq : Ψ = Ξ ∘ S_var := by
    funext u
    have hs : S_var u = (u.1 * u.2.1⁻¹, u.2.1, u.2.1 * u.2.2) := rfl
    have hmul1 : (u.1 * u.2.1⁻¹) * u.2.1 = u.1 := inv_mul_cancel_right u.1 u.2.1
    have hmul2 : (u.1 * u.2.1⁻¹) * (u.2.1 * u.2.2) = u.1 * u.2.2 := by group
    simp only [Ψ, Ξ, Function.comp_apply, hs, hmul1, hmul2]
    ring
  have hΞ_meas : Measurable Ξ := by
    have hmf : Measurable f := hf.1
    exact ((hmf.comp (measurable_fst.mul (measurable_fst.comp measurable_snd))).mul
      (continuous_star.measurable.comp (hmf.comp (measurable_fst.comp measurable_snd)))).mul
      ((continuous_star.measurable.comp
        (hmf.comp (measurable_fst.mul (measurable_snd.comp measurable_snd)))).mul
        (hmf.comp (measurable_snd.comp measurable_snd)))
  have hΞ_int : Integrable Ξ
      ((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G))) := by
    refine Integrable.of_bound hΞ_meas.aestronglyMeasurable (Cf ^ 4)
      (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only [Ξ, norm_mul, Complex.norm_conj]
    calc
      ‖f (w.1 * w.2.1)‖ * ‖f w.2.1‖ * (‖f (w.1 * w.2.2)‖ * ‖f w.2.2‖) ≤
          Cf * Cf * (Cf * Cf) := by
        refine mul_le_mul (mul_le_mul (hCf _) (hCf _) (norm_nonneg _) hCf0)
          (mul_le_mul (hCf _) (hCf _) (norm_nonneg _) hCf0)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hCf0 hCf0)
      _ = Cf ^ 4 := by ring
  rw [hΞ_eq]
  change (∫ u : G × G × G, Ξ (S_var u)
      ∂((TauCeti.haarProb G).prod ((TauCeti.haarProb G).prod (TauCeti.haarProb G)))) = _
  rw [hS_mp.integral_comp' (f := S_var) Ξ, integral_prod _ hΞ_int]
  have hinner_eq : ∀ x : G,
      (∫ uv : G × G, Ξ (x, uv) ∂((TauCeti.haarProb G).prod (TauCeti.haarProb G))) =
        ((‖corrConv G f f x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    let g₁ : G → ℂ := fun u ↦ f (x * u) * starRingEnd ℂ (f u)
    let g₂ : G → ℂ := fun v ↦ starRingEnd ℂ (f (x * v)) * f v
    change (∫ uv : G × G, g₁ uv.1 * g₂ uv.2
      ∂((TauCeti.haarProb G).prod (TauCeti.haarProb G))) = _
    rw [integral_prod_mul g₁ g₂]
    have hconj_int : ∫ v : G, g₂ v ∂(TauCeti.haarProb G) =
        starRingEnd ℂ (corrConv G f f x) := by
      rw [corrConv_def, ← integral_conj]
      congr 1
      funext v
      simp [g₂, mul_comm]
    have hg1_eq : (∫ u : G, g₁ u ∂(TauCeti.haarProb G)) = corrConv G f f x := rfl
    rw [hg1_eq, hconj_int, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hinner_eq]
  exact integral_complex_ofReal

/-- Correlation-convolution identity $\|f\|_{U_2} = \|f \star f\|_2^{1/2}$:
$\|f\|_{U_2} = (\int_G |f \star f(x)|^2\,d\mu(x))^{1/4}$. -/
theorem noncommGowersNorm_two_eq_corrConv [MeasurableMul₂ G]
    {f : G → ℂ} (hf : IsBoundedBorel f) :
    noncommGowersNorm G 2 f =
      (∫ x : G, ‖corrConv G f f x‖ ^ 2 ∂(TauCeti.haarProb G)) ^ ((1 : ℝ) / 4) := by
  rw [noncommGowersNorm_def, cubicProd_two_eq_integral_norm_sq_corrConv hf, Complex.ofReal_re]
  congr 1
  norm_num

/-- Non-degeneracy of the $U_2$-norm: $\|f\|_{U_2} = 0$ if and only if $f = 0$ almost
everywhere with respect to Haar measure. -/
theorem noncommGowersNorm_two_eq_zero_iff [MeasurableMul₂ G]
    {f : G → ℂ} (hf : IsBoundedBorel f) :
    noncommGowersNorm G 2 f = 0 ↔ f =ᵐ[TauCeti.haarProb G] 0 := by
  constructor
  · intro h0
    rw [noncommGowersNorm_two_eq_corrConv hf] at h0
    have hint_nonneg : 0 ≤ ∫ x : G, ‖corrConv G f f x‖ ^ 2 ∂(TauCeti.haarProb G) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hpow0 : ∫ x : G, ‖corrConv G f f x‖ ^ 2 ∂(TauCeti.haarProb G) = 0 := by
      by_contra hne
      have hpos : 0 < ∫ x : G, ‖corrConv G f f x‖ ^ 2 ∂(TauCeti.haarProb G) :=
        lt_of_le_of_ne hint_nonneg (Ne.symm hne)
      have := Real.rpow_pos_of_pos hpos ((1 : ℝ) / 4)
      linarith
    have hcc := isBoundedBorel_corrConv hf hf
    have hint_norm : Integrable (fun x : G ↦ ‖corrConv G f f x‖ ^ 2) (TauCeti.haarProb G) := by
      obtain ⟨hm, C, hC⟩ := hcc
      exact Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable (C ^ 2)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2)
    have hae_zero : (fun x : G ↦ ‖corrConv G f f x‖ ^ 2) =ᵐ[TauCeti.haarProb G] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_norm).mp hpow0
    have hcont : Continuous (corrConv G f f) := by
      obtain ⟨hmf, Cf, hCf⟩ := hf
      have hf_mem : MemLp f 2 (TauCeti.haarProb G) :=
        MemLp.of_bound hmf.aestronglyMeasurable Cf (Filter.Eventually.of_forall hCf)
      let fLp : Lp ℂ 2 (TauCeti.haarProb G) := hf_mem.toLp f
      have hcc_eq : corrConv G f f =
          fun x : G ↦ ⟪fLp, TauCeti.leftRegularLp ℂ G x⁻¹ fLp⟫_ℂ := by
        funext x
        rw [corrConv_def, L2.inner_def]
        refine integral_congr_ae ?_
        have hcomp : (fun y ↦ fLp (x * y)) =ᵐ[TauCeti.haarProb G] fun y ↦ f (x * y) :=
          (measurePreserving_mul_left (TauCeti.haarProb G) x).quasiMeasurePreserving.ae_eq_comp
            hf_mem.coeFn_toLp
        filter_upwards [TauCeti.coeFn_leftRegularLp x⁻¹ fLp, hf_mem.coeFn_toLp, hcomp]
          with y hy_reg hy_f hy_fx
        change f (x * y) * starRingEnd ℂ (f y) =
          @inner ℂ ℂ _ (fLp y) ((TauCeti.leftRegularLp ℂ G x⁻¹ fLp) y)
        rw [RCLike.inner_apply, hy_f, hy_reg, inv_inv]
        have hy_fx' : fLp (x * y) = f (x * y) := hy_fx
        rw [hy_fx']
      rw [hcc_eq]
      exact continuous_const.inner
        ((TauCeti.continuous_leftRegularLp_apply fLp).comp continuous_inv)
    have heq_all : ∀ x : G, corrConv G f f x = 0 := by
      intro x
      have hsupp : Function.support (fun x : G ↦ ‖corrConv G f f x‖ ^ 2) = ∅ := by
        by_contra hne
        obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have hopen : IsOpen (Function.support (fun x : G ↦ ‖corrConv G f f x‖ ^ 2)) :=
          isOpen_ne_fun (hcont.norm.pow 2) continuous_const
        have hpos_m : 0 < TauCeti.haarProb G
            (Function.support (fun x : G ↦ ‖corrConv G f f x‖ ^ 2)) :=
          hopen.measure_pos (TauCeti.haarProb G) ⟨x₀, hx₀⟩
        have hnull : TauCeti.haarProb G
            (Function.support (fun x : G ↦ ‖corrConv G f f x‖ ^ 2)) = 0 := by
          have hae' : ∀ᵐ a ∂TauCeti.haarProb G,
              (fun x ↦ ‖corrConv G f f x‖ ^ 2) a = 0 := hae_zero
          exact ae_iff.mp hae'
        exact absurd hnull hpos_m.ne'
      have hx_nmem : x ∉ Function.support (fun x : G ↦ ‖corrConv G f f x‖ ^ 2) := by
        rw [hsupp]; simp
      simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero, not_not] at hx_nmem
      exact hx_nmem
    have h1 := heq_all 1
    simp only [corrConv_def, one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    change (∫ y : G, ((‖f y‖ ^ 2 : ℝ) : ℂ) ∂(TauCeti.haarProb G)) = 0 at h1
    have hof : (∫ y : G, ((‖f y‖ ^ 2 : ℝ) : ℂ) ∂(TauCeti.haarProb G)) =
        ((∫ y : G, ‖f y‖ ^ 2 ∂(TauCeti.haarProb G) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hof] at h1
    have hre1 : ∫ y : G, ‖f y‖ ^ 2 ∂(TauCeti.haarProb G) = 0 := by
      have := congrArg Complex.re h1
      simpa using this
    have hint_f2 : Integrable (fun y : G ↦ ‖f y‖ ^ 2) (TauCeti.haarProb G) := by
      obtain ⟨hm, C, hC⟩ := hf
      exact Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable (C ^ 2)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hC y) 2)
    have hae_f2 : (fun y : G ↦ ‖f y‖ ^ 2) =ᵐ[TauCeti.haarProb G] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_f2).mp hre1
    filter_upwards [hae_f2] with y hy
    simpa using hy
  · intro hf0
    rw [noncommGowersNorm_two_eq_corrConv hf]
    have hcc0 : ∀ x : G, corrConv G f f x = 0 := fun x ↦ by
      rw [corrConv_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hf0] with y hy
      simp [hy]
    simp [hcc0]

/-- Non-degeneracy of $\|f\|_{U_n}$ for all $n \ge 2$: $\|f\|_{U_n} = 0$ if and only if $f = 0$
almost everywhere with respect to Haar measure. -/
theorem noncommGowersNorm_eq_zero_iff [MeasurableMul₂ G]
    {n : ℕ} (hn : 2 ≤ n) {f : G → ℂ} (hf : IsBoundedBorel f) :
    noncommGowersNorm G n f = 0 ↔ f =ᵐ[TauCeti.haarProb G] 0 := by
  constructor
  · intro h0
    have h2 : noncommGowersNorm G 2 f ≤ noncommGowersNorm G n f := by
      clear h0
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
        exact ih.trans (noncommGowersNorm_pred_le (by omega) hf)
    have h2_0 : noncommGowersNorm G 2 f = 0 :=
      le_antisymm (h2.trans_eq h0) (noncommGowersNorm_nonneg (by decide) hf)
    exact (noncommGowersNorm_two_eq_zero_iff hf).mp h2_0
  · intro hf0
    rw [noncommGowersNorm_def]
    have hcp : cubicProd G (constCubeSystem (n := n) f) = 0 := by
      rw [cubicProd_def]
      refine integral_eq_zero_of_ae ?_
      have hmap0 : (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G).map
          (fun a : Fin (n + 1) → G ↦ a 0) = TauCeti.haarProb G :=
        (measurePreserving_eval (fun _ : Fin (n + 1) ↦ TauCeti.haarProb G) 0).map_eq
      have hae0 : ∀ᵐ a : Fin (n + 1) → G ∂(Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G),
          f (a 0) = 0 := by
        rw [← ae_map_iff (measurable_pi_apply 0).aemeasurable
          (measurableSet_eq_fun hf.1 measurable_const)]
        rw [hmap0]
        exact hf0
      filter_upwards [hae0] with a ha0
      refine Finset.prod_eq_zero (Finset.mem_univ (fun _ ↦ (0 : Fin 2))) ?_
      have hs0 : simpleCubeParam n a (fun _ ↦ 0) = a 0 := by
        rw [simpleCubeParam_apply]
        have h1 : (fun i : Fin n ↦ a i.succ ^ ((0 : Fin 2) : ℕ)) = fun _ ↦ 1 := by
          funext i; simp
        rw [h1, orderedProd_def]
        simp
      change parityConj (fun _ ↦ (0 : Fin 2)) (f (simpleCubeParam n a (fun _ ↦ 0))) = 0
      rw [hs0, ha0, parityConj_def]
      split_ifs <;> simp
    rw [hcp, Complex.zero_re]
    exact Real.zero_rpow (pow_ne_zero n (inv_ne_zero two_ne_zero))

end CorrelationConvolution

section NormedSpace

section Helpers

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Evaluation of `simpleCubeParam n` at any vertex `v : Cube n` pushes forward the product Haar
measure on $G^{n+1}$ to normalized Haar measure on $G$. -/
lemma measurePreserving_simpleCubeParam_eval [MeasurableMul₂ G] (n : ℕ) (v : Cube n) :
    MeasurePreserving (fun a : Fin (n + 1) → G ↦ simpleCubeParam n a v)
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G) (TauCeti.haarProb G) := by
  let e₀ : (Fin (n + 1) → G) ≃ᵐ G × (Fin n → G) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ G) 0
  have he₀_mp : MeasurePreserving e₀
      (Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G)
      ((TauCeti.haarProb G).prod (Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G)) :=
    MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ TauCeti.haarProb G) 0
  let tail : (Fin n → G) → G := fun y ↦ orderedProd (fun i : Fin n ↦ y i ^ (v i : ℕ))
  have htail_meas : Measurable tail := by
    refine (measurable_orderedProd (n := n)).comp ?_
    exact measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).pow_const (v i : ℕ)
  let φ : G × (Fin n → G) → G := fun p ↦ p.1 * tail p.2
  have hcomp : (fun a : Fin (n + 1) → G ↦ simpleCubeParam n a v) = φ ∘ e₀ := by
    funext a
    simp only [simpleCubeParam_apply, φ, tail, e₀, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv, Function.comp_apply]
    congr 2
  rw [hcomp]
  have hskew : MeasurePreserving (fun p : (Fin n → G) × G ↦ (p.1, p.2 * tail p.1))
      ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G).prod (TauCeti.haarProb G))
      ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G).prod (TauCeti.haarProb G)) :=
    MeasurePreserving.skew_product (MeasurePreserving.id _)
      (measurable_snd.mul (htail_meas.comp measurable_fst))
      (Filter.Eventually.of_forall fun y ↦
        (measurePreserving_mul_right (TauCeti.haarProb G) (tail y)).map_eq)
  have hsnd_mp : MeasurePreserving (Prod.snd : (Fin n → G) × G → G)
      ((Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G).prod (TauCeti.haarProb G))
      (TauCeti.haarProb G) :=
    ⟨measurable_snd, Measure.snd_prod⟩
  have hφ_eq : φ = (Prod.snd : (Fin n → G) × G → G) ∘
      (fun p : (Fin n → G) × G ↦ (p.1, p.2 * tail p.1)) ∘ Prod.swap := rfl
  have hφ_mp : MeasurePreserving φ
      ((TauCeti.haarProb G).prod (Measure.pi fun _ : Fin n ↦ TauCeti.haarProb G))
      (TauCeti.haarProb G) := by
    rw [hφ_eq]
    exact hsnd_mp.comp (hskew.comp Measure.measurePreserving_swap)
  exact hφ_mp.comp he₀_mp

/-- Invariance of `cubicProd` under Haar a.e. equality at every cube vertex. -/
lemma cubicProd_congr_ae [MeasurableMul₂ G] {n : ℕ} {F₁ F₂ : Cube n → G → ℂ}
    (hae : ∀ v, F₁ v =ᵐ[TauCeti.haarProb G] F₂ v) :
    cubicProd G F₁ = cubicProd G F₂ := by
  rw [cubicProd_def, cubicProd_def]
  refine integral_congr_ae ?_
  have hae_v : ∀ v : Cube n,
      ∀ᵐ a : Fin (n + 1) → G ∂(Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G),
        F₁ v (simpleCubeParam n a v) = F₂ v (simpleCubeParam n a v) := fun v ↦
    (measurePreserving_simpleCubeParam_eval n v).quasiMeasurePreserving.ae_eq_comp (hae v)
  have hae_all : ∀ᵐ a : Fin (n + 1) → G
      ∂(Measure.pi fun _ : Fin (n + 1) ↦ TauCeti.haarProb G),
      ∀ v : Cube n, F₁ v (simpleCubeParam n a v) = F₂ v (simpleCubeParam n a v) :=
    ae_all_iff.mpr hae_v
  filter_upwards [hae_all] with a ha
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [ha v]

/-- Invariance of `noncommGowersNorm` under Haar a.e. equality. -/
theorem noncommGowersNorm_congr_ae [MeasurableMul₂ G] {n : ℕ} {f₁ f₂ : G → ℂ}
    (hae : f₁ =ᵐ[TauCeti.haarProb G] f₂) :
    noncommGowersNorm G n f₁ = noncommGowersNorm G n f₂ := by
  rw [noncommGowersNorm_def, noncommGowersNorm_def]
  congr 2
  exact cubicProd_congr_ae (fun _ ↦ hae)

end Helpers

/-- $L^\infty(G)$ equipped with the non-commutative Gowers norm $\|.\|_{U_n}$ ($n \ge 2$). -/
structure WithNoncommGowersNorm (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (n : ℕ) where
  /-- The underlying element of $L^\infty(G)$ with respect to normalized Haar measure. -/
  toLp : Lp ℂ ∞ (TauCeti.haarProb G)

section Rep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Canonical bounded Borel representative of an element `f : Lp ℂ ∞ (TauCeti.haarProb G)`,
truncated to `0` outside its essential supremum bound so it is pointwise bounded everywhere. -/
noncomputable def lpInfRep (f : Lp ℂ ∞ (TauCeti.haarProb G)) : G → ℂ :=
  fun x ↦ if ‖(Lp.aestronglyMeasurable f).mk (⇑f) x‖ ≤ ‖f‖ then
    (Lp.aestronglyMeasurable f).mk (⇑f) x else 0

/-- `lpInfRep f` is everywhere bounded and Borel measurable. -/
lemma lpInfRep_isBoundedBorel (f : Lp ℂ ∞ (TauCeti.haarProb G)) :
    IsBoundedBorel (lpInfRep f) := by
  have hm_mk : Measurable ((Lp.aestronglyMeasurable f).mk (⇑f)) :=
    (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hset : MeasurableSet {x : G | ‖(Lp.aestronglyMeasurable f).mk (⇑f) x‖ ≤ ‖f‖} :=
    measurableSet_le hm_mk.norm measurable_const
  have hm : Measurable (lpInfRep f) := hm_mk.ite hset measurable_zero
  refine ⟨hm, ‖f‖, fun x ↦ ?_⟩
  by_cases hx : ‖(Lp.aestronglyMeasurable f).mk (⇑f) x‖ ≤ ‖f‖
  · simp [lpInfRep, hx]
  · simp [lpInfRep, hx, norm_nonneg]

/-- `lpInfRep f` agrees with `f` almost everywhere with respect to normalized Haar measure. -/
lemma lpInfRep_ae_eq (f : Lp ℂ ∞ (TauCeti.haarProb G)) :
    lpInfRep f =ᵐ[TauCeti.haarProb G] ⇑f := by
  have hmk : (Lp.aestronglyMeasurable f).mk (⇑f) =ᵐ[TauCeti.haarProb G] ⇑f :=
    (Lp.aestronglyMeasurable f).ae_eq_mk.symm
  have hle : ∀ᵐ x ∂TauCeti.haarProb G, ‖(f : G → ℂ) x‖ ≤ ‖f‖ := by
    have hae := ae_le_eLpNormEssSup (μ := TauCeti.haarProb G) (f := (f : G → ℂ))
    have hnorm : (eLpNormEssSup (f : G → ℂ) (TauCeti.haarProb G)).toReal = ‖f‖ := by
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    have hne : eLpNormEssSup (f : G → ℂ) (TauCeti.haarProb G) ≠ ⊤ := by
      have hlt := (Lp.memLp f).eLpNorm_lt_top
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at hlt
      exact hlt.ne
    filter_upwards [hae] with x hx
    rw [← hnorm]
    exact ENNReal.toReal_mono hne hx
  filter_upwards [hmk, hle] with x hx_mk hx_le
  change (if ‖(Lp.aestronglyMeasurable f).mk (⇑f) x‖ ≤ ‖f‖ then
    (Lp.aestronglyMeasurable f).mk (⇑f) x else 0) = (f : G → ℂ) x
  rw [hx_mk]
  split_ifs
  rfl

end Rep

namespace WithNoncommGowersNorm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

@[ext]
theorem ext {n : ℕ} {x y : WithNoncommGowersNorm G n} (h : x.toLp = y.toLp) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

/-- Injectivity of `WithNoncommGowersNorm.toLp`. -/
theorem toLp_injective {n : ℕ} :
    Function.Injective (WithNoncommGowersNorm.toLp (G := G) (n := n)) :=
  fun _ _ h ↦ ext h

/-- Zero element of `WithNoncommGowersNorm G n`. -/
noncomputable instance {n : ℕ} : Zero (WithNoncommGowersNorm G n) := ⟨⟨0⟩⟩
/-- Addition on `WithNoncommGowersNorm G n`. -/
noncomputable instance {n : ℕ} : Add (WithNoncommGowersNorm G n) := ⟨fun x y ↦ ⟨x.toLp + y.toLp⟩⟩
/-- Negation on `WithNoncommGowersNorm G n`. -/
noncomputable instance {n : ℕ} : Neg (WithNoncommGowersNorm G n) := ⟨fun x ↦ ⟨-x.toLp⟩⟩
/-- Subtraction on `WithNoncommGowersNorm G n`. -/
noncomputable instance {n : ℕ} : Sub (WithNoncommGowersNorm G n) := ⟨fun x y ↦ ⟨x.toLp - y.toLp⟩⟩
/-- Natural-number scalar multiplication on `WithNoncommGowersNorm G n`. -/
noncomputable instance {n : ℕ} : SMul ℕ (WithNoncommGowersNorm G n) := ⟨fun k x ↦ ⟨k • x.toLp⟩⟩
/-- Integer scalar multiplication on `WithNoncommGowersNorm G n`. -/
noncomputable instance {n : ℕ} : SMul ℤ (WithNoncommGowersNorm G n) := ⟨fun k x ↦ ⟨k • x.toLp⟩⟩
/-- Real scalar multiplication on `WithNoncommGowersNorm G n`. -/
noncomputable instance {n : ℕ} : SMul ℝ (WithNoncommGowersNorm G n) := ⟨fun c x ↦ ⟨c • x.toLp⟩⟩
/-- Complex scalar multiplication on `WithNoncommGowersNorm G n`. -/
noncomputable instance {n : ℕ} : SMul ℂ (WithNoncommGowersNorm G n) := ⟨fun c x ↦ ⟨c • x.toLp⟩⟩

@[simp] theorem toLp_zero (n : ℕ) : (0 : WithNoncommGowersNorm G n).toLp = 0 := rfl
@[simp] theorem toLp_add {n : ℕ} (x y : WithNoncommGowersNorm G n) :
    (x + y).toLp = x.toLp + y.toLp := rfl
@[simp] theorem toLp_neg {n : ℕ} (x : WithNoncommGowersNorm G n) : (-x).toLp = -x.toLp := rfl
@[simp] theorem toLp_sub {n : ℕ} (x y : WithNoncommGowersNorm G n) :
    (x - y).toLp = x.toLp - y.toLp := rfl
@[simp] theorem toLp_smul_nat {n : ℕ} (k : ℕ) (x : WithNoncommGowersNorm G n) :
    (k • x).toLp = k • x.toLp := rfl
@[simp] theorem toLp_smul_int {n : ℕ} (k : ℤ) (x : WithNoncommGowersNorm G n) :
    (k • x).toLp = k • x.toLp := rfl
@[simp] theorem toLp_smul_real {n : ℕ} (c : ℝ) (x : WithNoncommGowersNorm G n) :
    (c • x).toLp = c • x.toLp := rfl
@[simp] theorem toLp_smul_complex {n : ℕ} (c : ℂ) (x : WithNoncommGowersNorm G n) :
    (c • x).toLp = c • x.toLp := rfl

/-- Additive commutative group structure on `WithNoncommGowersNorm G n`. -/
noncomputable instance {n : ℕ} : AddCommGroup (WithNoncommGowersNorm G n) :=
  toLp_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `WithNoncommGowersNorm G n`. -/
noncomputable instance {n : ℕ} : Module ℝ (WithNoncommGowersNorm G n) :=
  toLp_injective.module ℝ
    { toFun := WithNoncommGowersNorm.toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- Complex vector space structure on `WithNoncommGowersNorm G n`. -/
noncomputable instance {n : ℕ} : Module ℂ (WithNoncommGowersNorm G n) :=
  toLp_injective.module ℂ
    { toFun := WithNoncommGowersNorm.toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- Scalar tower compatibility between `ℝ` and `ℂ` on `WithNoncommGowersNorm G n`. -/
instance {n : ℕ} : IsScalarTower ℝ ℂ (WithNoncommGowersNorm G n) where
  smul_assoc r c x := ext (smul_assoc r c x.toLp)

/-- The Gowers $U_n$ norm instance on `WithNoncommGowersNorm G n`. -/
noncomputable instance {n : ℕ} : Norm (WithNoncommGowersNorm G n) where
  norm x := noncommGowersNorm G n (lpInfRep x.toLp)

theorem norm_def {n : ℕ} (x : WithNoncommGowersNorm G n) :
    ‖x‖ = noncommGowersNorm G n (lpInfRep x.toLp) := rfl

/-- For any function $f : G \to \mathbb{C}$ a.e. equal to `x.toLp`, the norm on
`WithNoncommGowersNorm G n` agrees with `noncommGowersNorm G n f`. -/
theorem norm_eq_noncommGowersNorm {n : ℕ} [MeasurableMul₂ G]
    (x : WithNoncommGowersNorm G n) {f : G → ℂ} (hxf : f =ᵐ[TauCeti.haarProb G] ⇑x.toLp) :
    ‖x‖ = noncommGowersNorm G n f := by
  rw [norm_def]
  exact noncommGowersNorm_congr_ae ((lpInfRep_ae_eq x.toLp).trans hxf.symm)

/-- Verification of `NormedSpace.Core ℂ (WithNoncommGowersNorm G n)` for every $n \ge 2$. -/
theorem normedCore [MeasurableMul₂ G]
    (n : ℕ) (hn : 2 ≤ n) : NormedSpace.Core ℂ (WithNoncommGowersNorm G n) where
  norm_nonneg x := by
    rw [norm_def]
    exact noncommGowersNorm_nonneg (by omega) (lpInfRep_isBoundedBorel x.toLp)
  norm_triangle x y := by
    have hx := lpInfRep_isBoundedBorel x.toLp
    have hy := lpInfRep_isBoundedBorel y.toLp
    have hxy : lpInfRep x.toLp + lpInfRep y.toLp =ᵐ[TauCeti.haarProb G] ⇑(x + y).toLp := by
      filter_upwards [lpInfRep_ae_eq x.toLp, lpInfRep_ae_eq y.toLp,
        Lp.coeFn_add x.toLp y.toLp] with g hgx hgy hgxy
      change lpInfRep x.toLp g + lpInfRep y.toLp g = ((x.toLp + y.toLp : _) : G → ℂ) g
      rw [hgxy, Pi.add_apply, hgx, hgy]
    rw [norm_eq_noncommGowersNorm (x + y) hxy, norm_def, norm_def]
    exact noncommGowersNorm_add_le (by omega) hx hy
  norm_smul c x := by
    have hx := lpInfRep_isBoundedBorel x.toLp
    have hcx : c • lpInfRep x.toLp =ᵐ[TauCeti.haarProb G] ⇑(c • x).toLp := by
      filter_upwards [lpInfRep_ae_eq x.toLp, Lp.coeFn_smul c x.toLp] with g hgx hgcx
      change c * lpInfRep x.toLp g = ((c • x.toLp : _) : G → ℂ) g
      rw [hgcx, Pi.smul_apply, smul_eq_mul, hgx]
    rw [norm_eq_noncommGowersNorm (c • x) hcx, norm_def,
      noncommGowersNorm_smul (by omega) c hx]
  norm_eq_zero_iff x := by
    constructor
    · intro hx0
      rw [norm_def, noncommGowersNorm_eq_zero_iff hn (lpInfRep_isBoundedBorel x.toLp)] at hx0
      exact ext (Lp.ext ((lpInfRep_ae_eq x.toLp).symm.trans (hx0.trans (Lp.coeFn_zero _ _ _).symm)))
    · intro hx0
      subst hx0
      rw [norm_eq_noncommGowersNorm 0 (Lp.coeFn_zero _ _ _).symm]
      exact noncommGowersNorm_zero n

/-- `NormedAddCommGroup` structure on `WithNoncommGowersNorm G n` for $n \ge 2$. -/
noncomputable instance {n : ℕ} [MeasurableMul₂ G] [Fact (2 ≤ n)] :
    NormedAddCommGroup (WithNoncommGowersNorm G n) :=
  NormedAddCommGroup.ofCore (normedCore n Fact.out)

/-- Complex `NormedSpace` structure on `WithNoncommGowersNorm G n` for $n \ge 2$. -/
noncomputable instance {n : ℕ} [MeasurableMul₂ G] [Fact (2 ≤ n)] :
    NormedSpace ℂ (WithNoncommGowersNorm G n) :=
  NormedSpace.ofCore (normedCore n Fact.out)

/-- Real `NormedSpace` structure on `WithNoncommGowersNorm G n` for $n \ge 2$. -/
noncomputable instance {n : ℕ} [MeasurableMul₂ G] [Fact (2 ≤ n)] :
    NormedSpace ℝ (WithNoncommGowersNorm G n) :=
  NormedSpace.restrictScalars ℝ ℂ (WithNoncommGowersNorm G n)

end WithNoncommGowersNorm

end NormedSpace

end Papers.arxiv_2407_07815
