module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals of
Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_05859.ModelFiliform

import Mathlib.Analysis.Real.Sqrt

/-!
# Abelian Invariants of Model Filiform Complex Poisson Algebras

Complete computation of all six abelian dimension invariants (`alpha`, `beta`, `alphaA`, `betaA`,
`alphaL`, `betaL`) across all four parameter regimes of `PoissonAlgebra.ModelFiliformPoisson ℂ n`,
together with counterexamples documenting the statement discrepancies in the invariant remark
following Theorem `\label{n-filiform}`.

## Main declarations

- `PoissonAlgebra.modelFiliform_alphaL_eq_betaL`
- `PoissonAlgebra.modelFiliform_case1_alphaA_eq_betaA`,
  `PoissonAlgebra.modelFiliform_case1_three_alpha_eq_beta`,
  `PoissonAlgebra.modelFiliform_case1_alpha_eq_beta`
- `PoissonAlgebra.modelFiliform_case2_trivial_alphaA_eq_betaA`,
  `PoissonAlgebra.modelFiliform_case2_nontrivial_alphaA_eq_betaA`,
  `PoissonAlgebra.modelFiliform_case2_alpha_eq_beta`
- `PoissonAlgebra.modelFiliform_case3_alphaA_eq_betaA`,
  `PoissonAlgebra.modelFiliform_case3_alpha_eq_beta`
- `PoissonAlgebra.modelFiliform_case4_alphaA_eq_betaA`,
  `PoissonAlgebra.modelFiliform_case4_three_alpha_eq_beta`,
  `PoissonAlgebra.modelFiliform_case4_alpha_eq_beta`
- `PoissonAlgebra.modelFiliform_case1_counterexample_alphaA`,
  `PoissonAlgebra.modelFiliform_case1_three_counterexample_alpha`,
  `PoissonAlgebra.modelFiliform_case2_trivial_counterexample_alphaA`,
  `PoissonAlgebra.modelFiliform_case4_three_counterexample_alpha`

## Source correspondence

- Section 5.3, invariant remark following Theorem `\label{n-filiform}`:
  `PoissonAlgebra.modelFiliform_alphaL_eq_betaL` and `PoissonAlgebra.modelFiliform_case1_*` through
  `PoissonAlgebra.modelFiliform_case4_*`.

## Formalization notes

- Item 1 (`lam₁ * lam₃ ≠ 0`) claims `alphaA = betaA = n - 2` and `alpha = beta = n - 2`. Over `ℂ`,
  `lam₁ * t^2 + 2 * lam₂ * t + lam₃ = 0` has a root `t`, so `v = t • x_0 + x_1` satisfies
  `v * v = 0` and `span (v, x_2, ..., x_{n-1})` gives `alphaA = betaA = n - 1` (`n ≥ 3`). At
  `n = 3`, `x_2` is Lie-central, so `span (v, x_2)` gives `alpha = beta = 2 = n - 1`, while
  `alpha = beta = n - 2` holds for `n ≥ 4`.
- Item 2 (`lam₁ = lam₃ = 0`) claims `alphaA = betaA = n - 1` even when `* = 0`; for
  `lam₁ = lam₂ = lam₃ = 0`, `* = 0` gives `alphaA = betaA = n`.
- Item 4 (`lam₁ = 0`, `lam₃ ≠ 0`) cites `[x_0, x_2] = x_3` (`n ≥ 4`); at `n = 3`, `span (x_0, x_2)`
  gives `alpha = beta = 2 = n - 1`.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

section Helpers

private lemma finrank_span_of_coord {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {v : ι → V} (coord : ι → V →ₗ[F] F)
    (hdiag : ∀ i, coord i (v i) = 1) (hoff : ∀ i j, i ≠ j → coord i (v j) = 0) :
    Module.finrank F (Submodule.span F (Set.range v)) = Fintype.card ι := by
  refine finrank_span_eq_card (Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_)
  have hi := congrArg (coord i) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at hi
  · simpa [map_smul, hdiag i] using hi
  · intro j _ hji; rw [map_smul, hoff i j hji.symm, smul_zero]
  · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem

private lemma bilinear_zero_on_span {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    (f : P →ₗ[R] P →ₗ[R] P) {s : Set P} (h : ∀ x ∈ s, ∀ y ∈ s, f x y = 0) :
    ∀ x ∈ Submodule.span R s, ∀ y ∈ Submodule.span R s, f x y = 0 := by
  intro x hx
  refine Submodule.span_induction (fun u hu y hy ↦ ?_) (fun _ _ ↦ by simp)
    (fun u₁ u₂ _ _ ih₁ ih₂ y hy ↦ by
      rw [map_add, LinearMap.add_apply, ih₁ y hy, ih₂ y hy, add_zero])
    (fun r u _ ih y hy ↦ by rw [map_smul, LinearMap.smul_apply, ih y hy, smul_zero]) hx
  exact Submodule.span_induction (fun v hv ↦ h u hu v hv) (by simp)
    (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [map_add, hv₁, hv₂, add_zero])
    (fun r v _ hv ↦ by rw [map_smul, hv, smul_zero]) hy

private lemma bilinear_mem_on_span_top {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    (f : P →ₗ[R] P →ₗ[R] P) {s t : Set P} (ht : Submodule.span R t = ⊤)
    (h : ∀ x ∈ s, ∀ y ∈ t, f x y ∈ Submodule.span R s) :
    ∀ x ∈ Submodule.span R s, ∀ y : P, f x y ∈ Submodule.span R s := by
  intro x hx y
  have hy : y ∈ Submodule.span R t := ht.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
    (fun u₁ u₂ _ _ ih₁ ih₂ ↦ by
      rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun r u _ ih ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ih) hx
  exact Submodule.span_induction (fun v hv ↦ h u hu v hv) (by simp)
    (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [map_add]; exact Submodule.add_mem _ hv₁ hv₂)
    (fun r v _ hv ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hv) hy

private lemma complex_exists_sq_eq (z : ℂ) : ∃ w : ℂ, w * w = z := by
  let r := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hrsq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |z.re| ≤ r :=
    (Real.sqrt_sq_eq_abs z.re).symm ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg z.im))
  have h1 : 0 ≤ (r + z.re) / 2 := div_nonneg
    (by rw [add_comm, ← sub_neg_eq_add]; exact sub_nonneg.mpr (abs_le.mp habs).1) (by norm_num)
  have h2 : 0 ≤ (r - z.re) / 2 := div_nonneg (sub_nonneg.mpr (abs_le.mp habs).2) (by norm_num)
  let u := Real.sqrt ((r + z.re) / 2); let v := Real.sqrt ((r - z.re) / 2)
  have hu2 : u * u = (r + z.re) / 2 := Real.mul_self_sqrt h1
  have hv2 : v * v = (r - z.re) / 2 := Real.mul_self_sqrt h2
  have huv : 2 * u * v = |z.im| := by
    rw [mul_assoc, ← Real.sqrt_mul h1, show (r + z.re) / 2 * ((r - z.re) / 2) = (z.im / 2) ^ 2 by
      have hdiff : (r + z.re) / 2 * ((r - z.re) / 2) = (r ^ 2 - z.re ^ 2) / 4 := by ring
      rw [hdiff, hrsq]; ring, Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  refine ⟨⟨u, if 0 ≤ z.im then v else -v⟩, Complex.ext ?_ ?_⟩
  · by_cases him : 0 ≤ z.im
    · simp only [him, ↓reduceIte, Complex.mul_re, hu2, hv2]; ring
    · simp only [him, ↓reduceIte, Complex.mul_re, mul_neg, neg_mul, neg_neg, hu2, hv2]; ring
  · by_cases him : 0 ≤ z.im
    · simp only [him, ↓reduceIte, Complex.mul_im]
      rw [show u * v + v * u = 2 * u * v by ring, huv, abs_of_nonneg him]
    · have him' : z.im ≤ 0 := le_of_not_ge him
      simp only [him, ↓reduceIte, Complex.mul_im, mul_neg, neg_mul]
      rw [show -(u * v) + -(v * u) = -(2 * u * v) by ring, huv, abs_of_nonpos him', neg_neg]

end Helpers

namespace PoissonAlgebra

section ModelFiliformInvariants

private lemma modelFiliformBracket_x_zero_of_pos {n : ℕ} {lam₁ lam₂ lam₃ : ℂ} {i : Fin n}
    (hi1 : 1 ≤ i.1) (hi2 : i.1 + 1 < n) :
    modelFiliformBracket ℂ n lam₁ lam₂ lam₃
        (ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨0, by omega⟩)
        (ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ i) =
      ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨i.1 + 1, hi2⟩ := by
  ext k; have h := congrFun (congrArg LieAlgebra.ModelFiliform.coords
    (LieAlgebra.ModelFiliform.bracket_x_zero_of_pos (R := ℂ) hi1 hi2)) k
  simpa [LieAlgebra.ModelFiliform.bracket_coords] using h

private lemma modelFiliformBracket_x_zero_last {n : ℕ} (hn : 3 ≤ n) (lam₁ lam₂ lam₃ : ℂ) :
    modelFiliformBracket ℂ n lam₁ lam₂ lam₃
        (ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨0, by omega⟩)
        (ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨n - 1, by omega⟩) = 0 := by
  ext k; have h := congrFun (congrArg LieAlgebra.ModelFiliform.coords
    (LieAlgebra.ModelFiliform.bracket_x_zero_last (R := ℂ) hn)) k
  simpa [LieAlgebra.ModelFiliform.bracket_coords] using h

private lemma modelFiliformBracket_x_of_pos {n : ℕ} {lam₁ lam₂ lam₃ : ℂ} {i j : Fin n}
    (hi : 1 ≤ i.1) (hj : 1 ≤ j.1) :
    modelFiliformBracket ℂ n lam₁ lam₂ lam₃
        (ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ i)
        (ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ j) = 0 := by
  ext k; have h := congrFun (congrArg LieAlgebra.ModelFiliform.coords
    (LieAlgebra.ModelFiliform.bracket_x_of_pos (R := ℂ) hi hj)) k
  simpa [LieAlgebra.ModelFiliform.bracket_coords] using h

private lemma exists_tail_lie_ideal {n m : ℕ} (hn : 3 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (lam₁ lam₂ lam₃ : ℂ) :
    ∃ I : Submodule ℂ (ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃),
      IsLieIdeal (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) I ∧
      IsLieAbelian (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) I ∧
      (2 ≤ m ∨ lam₃ = 0 → IsAssocIdeal I ∧ IsAssocAbelian I) ∧
      Module.finrank ℂ I = n - m ∧
      (∀ u : ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃,
        (∀ i : Fin n, i.1 < m → u.coords i = 0) → u ∈ I) ∧
      (∀ hm : m < n, ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨m, hm⟩ ∈ I) := by
  let v : Fin (n - m) → ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃ :=
    fun j ↦ ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨j.1 + m, by omega⟩
  let I : Submodule ℂ (ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃) := Submodule.span ℂ (Set.range v)
  have hB := isPoissonBracket_modelFiliformBracket ℂ n lam₁ lam₂ lam₃
  have hx_mem : ∀ k : Fin n, m ≤ k.1 →
      ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ k ∈ I := fun k hk ↦ by
    have hkeq : ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ k = v ⟨k.1 - m, by omega⟩ := by
      dsimp [v]; congr 1; exact Fin.ext (by dsimp; omega)
    exact hkeq ▸ Submodule.subset_span ⟨⟨k.1 - m, by omega⟩, rfl⟩
  have hLieId : IsLieIdeal (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) I := by
    rw [isLieIdeal_iff_of_isPoissonBracket hB]
    refine bilinear_mem_on_span_top (modelFiliformBracket ℂ n lam₁ lam₂ lam₃)
      ModelFiliformPoisson.span_x_eq_top fun _ ha _ hb ↦ ?_
    rcases ha with ⟨j, rfl⟩; rcases hb with ⟨r, rfl⟩
    by_cases hr0 : r.1 = 0
    · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
      rw [hreq, hB.skew]
      by_cases hlast : (j.1 + m) + 1 < n
      · rw [modelFiliformBracket_x_zero_of_pos (i := ⟨j.1 + m, by omega⟩) (by dsimp; omega) hlast]
        exact I.neg_mem (hx_mem ⟨j.1 + m + 1, hlast⟩ (by dsimp; omega))
      · have hvj : v j = ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨n - 1, by omega⟩ := by
          dsimp [v]; congr 1; exact Fin.ext (by dsimp; omega)
        rw [hvj, modelFiliformBracket_x_zero_last hn, neg_zero]; exact I.zero_mem
    · rw [modelFiliformBracket_x_of_pos (i := ⟨j.1 + m, by omega⟩) (j := r)
        (by dsimp; omega) (by omega)]
      exact I.zero_mem
  have hLieAb : IsLieAbelian (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) I :=
    bilinear_zero_on_span (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) fun _ ha _ hb ↦ by
      rcases ha with ⟨j₁, rfl⟩; rcases hb with ⟨j₂, rfl⟩
      exact modelFiliformBracket_x_of_pos (by dsimp; omega) (by dsimp; omega)
  have hAssoc : 2 ≤ m ∨ lam₃ = 0 → IsAssocIdeal I ∧ IsAssocAbelian I := fun hcond ↦ by
    refine ⟨bilinear_mem_on_span_top (mulBil ℂ _) ModelFiliformPoisson.span_x_eq_top
        fun _ ha _ hb ↦ ?_,
      bilinear_zero_on_span (mulBil ℂ _) fun _ ha _ hb ↦ ?_⟩
    · rcases ha with ⟨j, rfl⟩; rcases hb with ⟨r, rfl⟩; rw [mulBil_apply]
      by_cases hj : 2 ≤ j.1 + m
      · rw [ModelFiliformPoisson.x_mul_x_eq_zero_of_two_le (Or.inl hj)]; exact I.zero_mem
      · have h3 : lam₃ = 0 := hcond.resolve_left (by omega)
        have hvj : v j = ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨1, by omega⟩ := by
          dsimp [v]; congr 1; exact Fin.ext (by dsimp; omega)
        rw [hvj]
        by_cases hr0 : r.1 = 0
        · have hreq : r = ⟨0, by omega⟩ := Fin.ext hr0
          rw [hreq, mul_comm, ModelFiliformPoisson.x_zero_mul_x_one hn]
          exact I.smul_mem _ (hx_mem ⟨n - 1, by omega⟩ (by dsimp; omega))
        · by_cases hr1 : r.1 = 1
          · have hreq : r = ⟨1, by omega⟩ := Fin.ext hr1
            rw [hreq, ModelFiliformPoisson.x_one_mul_x_one hn]
            have hz : lam₃ • ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨n - 1, by omega⟩ = 0 := by
              rw [h3, zero_smul]
            rw [hz]; exact I.zero_mem
          · rw [ModelFiliformPoisson.x_mul_x_eq_zero_of_two_le (Or.inr (by omega))]
            exact I.zero_mem
    · rcases ha with ⟨j₁, rfl⟩; rcases hb with ⟨j₂, rfl⟩; rw [mulBil_apply]
      by_cases hj1 : 2 ≤ j₁.1 + m
      · exact ModelFiliformPoisson.x_mul_x_eq_zero_of_two_le (Or.inl hj1)
      · by_cases hj2 : 2 ≤ j₂.1 + m
        · exact ModelFiliformPoisson.x_mul_x_eq_zero_of_two_le (Or.inr hj2)
        · have h3 : lam₃ = 0 := hcond.resolve_left (by omega)
          have hv1 : v j₁ = ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨1, by omega⟩ := by
            dsimp [v]; congr 1; exact Fin.ext (by dsimp; omega)
          have hv2 : v j₂ = ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨1, by omega⟩ := by
            dsimp [v]; congr 1; exact Fin.ext (by dsimp; omega)
          rw [hv1, hv2, ModelFiliformPoisson.x_one_mul_x_one hn, h3, zero_smul]
  have hdim : Module.finrank ℂ I = n - m := by
    rw [finrank_span_of_coord (fun j : Fin (n - m) ↦
      ModelFiliformPoisson.coord ℂ n lam₁ lam₂ lam₃ ⟨j.1 + m, by omega⟩)]
    · simp
    · intro j; simp [v]
    · intro j₁ j₂ hne
      have hne' : (⟨j₁.1 + m, by omega⟩ : Fin n) ≠ ⟨j₂.1 + m, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp; intro h; apply hne; exact Fin.ext (by omega))
      simp [v, Pi.single_eq_of_ne hne']
  have hmem_of_zero : ∀ u : ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃,
      (∀ i : Fin n, i.1 < m → u.coords i = 0) → u ∈ I := fun u hu ↦ by
    rw [ModelFiliformPoisson.eq_sum_x u]; refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases him : i.1 < m
    · rw [hu i him, zero_smul]; exact I.zero_mem
    · exact I.smul_mem _ (hx_mem i (by omega))
  exact ⟨I, hLieId, hLieAb, hAssoc, hdim, hmem_of_zero,
    fun hm ↦ hx_mem ⟨m, hm⟩ (by dsimp; omega)⟩

private lemma exists_isotropic_assoc_ideal {n : ℕ} (hn : 3 ≤ n) (lam₁ lam₂ lam₃ : ℂ) :
    ∃ I : Submodule ℂ (ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃),
      IsAssocIdeal I ∧ IsAssocAbelian I ∧ Module.finrank ℂ I = n - 1 ∧
      (n = 3 → IsIdeal (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) I ∧
        IsAbelian (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) I) := by
  have hquad : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
      lam₁ * (a * a) + lam₂ * (a * b + b * a) + lam₃ * (b * b) = 0 := by
    by_cases h1 : lam₁ = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, by rw [h1]; ring⟩
    · obtain ⟨w, hw⟩ := complex_exists_sq_eq (lam₂ ^ 2 - lam₁ * lam₃)
      let t := (-lam₂ + w) / lam₁; refine ⟨t, 1, Or.inr one_ne_zero, ?_⟩
      have ht : lam₁ * (t * t) + lam₂ * (t * 1 + 1 * t) + lam₃ * (1 * 1) =
          ((lam₂ + lam₁ * t) ^ 2 - (lam₂ ^ 2 - lam₁ * lam₃)) / lam₁ := by field_simp [h1]; ring
      have hwt : lam₂ + lam₁ * t = w := by dsimp [t]; field_simp [h1]; ring
      rw [ht, hwt, show w ^ 2 = w * w by ring, hw, sub_self, zero_div]
  obtain ⟨a, b, hab_ne, hiso⟩ := hquad
  let v₀ : ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃ :=
    a • ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨0, by omega⟩ +
      b • ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨1, by omega⟩
  let v : Fin (n - 1) → ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃ := fun j ↦
    if hj : j.1 = 0 then v₀ else ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨j.1 + 1, by omega⟩
  let I : Submodule ℂ (ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃) := Submodule.span ℂ (Set.range v)
  have hx_mem : ∀ k : Fin n, 2 ≤ k.1 →
      ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ k ∈ I := fun k hk ↦ by
    have hkeq : ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ k = v ⟨k.1 - 1, by omega⟩ := by
      simp only [v, show (⟨k.1 - 1, by omega⟩ : Fin (n - 1)).1 ≠ 0 by dsimp; omega, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    exact hkeq ▸ Submodule.subset_span ⟨⟨k.1 - 1, by omega⟩, rfl⟩
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have hv₀_0 : v₀.coords ⟨0, by omega⟩ = a := by simp [v₀]
  have hv₀_1 : v₀.coords ⟨1, by omega⟩ = b := by simp [v₀]
  have hv₀_sq : v₀ * v₀ = 0 := by
    rw [ModelFiliformPoisson.mul_eq_smul_last hn]
    simp [ModelFiliformPoisson.mulCoords_def, hn, hv₀_0, hv₀_1, hiso]
  have hAssocId : IsAssocIdeal I := fun u _ y ↦ by
    rw [ModelFiliformPoisson.mul_eq_smul_last hn]
    exact I.smul_mem _ (hx_mem ⟨n - 1, by omega⟩ (by dsimp; omega))
  have hv_tail : ∀ j : Fin (n - 1), j.1 ≠ 0 →
      (v j).coords ⟨0, by omega⟩ = 0 ∧ (v j).coords ⟨1, by omega⟩ = 0 :=
    fun j hj ↦ ⟨by simp [v, hj], by simp [v, hj]⟩
  have hAssocAb : IsAssocAbelian I := bilinear_zero_on_span (mulBil ℂ _) fun _ ha _ hb ↦ by
    rcases ha with ⟨j₁, rfl⟩; rcases hb with ⟨j₂, rfl⟩; rw [mulBil_apply]
    by_cases hj1 : j₁.1 = 0 <;> by_cases hj2 : j₂.1 = 0
    · simp only [v, hj1, hj2, ↓reduceDIte, hv₀_sq]
    · rw [ModelFiliformPoisson.mul_eq_smul_last hn]
      simp [ModelFiliformPoisson.mulCoords_def, hn, (hv_tail j₂ hj2).1, (hv_tail j₂ hj2).2]
    · rw [ModelFiliformPoisson.mul_eq_smul_last hn]
      simp [ModelFiliformPoisson.mulCoords_def, hn, (hv_tail j₁ hj1).1, (hv_tail j₁ hj1).2]
    · rw [ModelFiliformPoisson.mul_eq_smul_last hn]
      simp [ModelFiliformPoisson.mulCoords_def, hn, (hv_tail j₁ hj1).1, (hv_tail j₁ hj1).2]
  let c₀ : ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃ →ₗ[ℂ] ℂ :=
    if a ≠ 0 then a⁻¹ • ModelFiliformPoisson.coord ℂ n lam₁ lam₂ lam₃ ⟨0, by omega⟩
    else b⁻¹ • ModelFiliformPoisson.coord ℂ n lam₁ lam₂ lam₃ ⟨1, by omega⟩
  have hc₀_v₀ : c₀ v₀ = 1 := by
    by_cases ha0 : a = 0
    · simp [c₀, ha0, hab_ne.resolve_left (not_not.mpr ha0), hv₀_1]
    · simp [c₀, ha0, hv₀_0]
  have hc₀_tail : ∀ j : Fin (n - 1), j.1 ≠ 0 → c₀ (v j) = 0 := fun j hj ↦ by
    dsimp [c₀]; split_ifs <;> simp [hv_tail j hj]
  have hdim : Module.finrank ℂ I = n - 1 := by
    rw [finrank_span_of_coord (fun j : Fin (n - 1) ↦
      if j.1 = 0 then c₀ else ModelFiliformPoisson.coord ℂ n lam₁ lam₂ lam₃ ⟨j.1 + 1, by omega⟩)]
    · simp
    · intro j
      by_cases hj : j.1 = 0
      · simp [hj, v, hc₀_v₀]
      · simp [hj, v]
    · intro j₁ j₂ hne
      by_cases hj1 : j₁.1 = 0
      · simpa [hj1] using hc₀_tail j₂ (fun h ↦ hne (Fin.ext (by omega)))
      · by_cases hj2 : j₂.1 = 0
        · simp [hj1, hj2, v, v₀]
        · have hne' : (⟨j₁.1 + 1, by omega⟩ : Fin n) ≠ ⟨j₂.1 + 1, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp; intro h; apply hne; exact Fin.ext (by omega))
          simp [hj1, hj2, v, Pi.single_eq_of_ne hne']
  refine ⟨I, hAssocId, hAssocAb, hdim, fun hn3 ↦ ?_⟩
  subst hn3
  have hB := isPoissonBracket_modelFiliformBracket ℂ 3 lam₁ lam₂ lam₃
  have hbr_in : ∀ u y : ModelFiliformPoisson ℂ 3 lam₁ lam₂ lam₃,
      modelFiliformBracket ℂ 3 lam₁ lam₂ lam₃ u y ∈ I := fun u y ↦ by
    have hbr_eq : modelFiliformBracket ℂ 3 lam₁ lam₂ lam₃ u y =
        ((modelFiliformBracket ℂ 3 lam₁ lam₂ lam₃ u y).coords ⟨2, by omega⟩) •
          ModelFiliformPoisson.x ℂ 3 lam₁ lam₂ lam₃ ⟨2, by omega⟩ := by
      ext k
      by_cases hk2 : k.1 < 2
      · have hne2 : k ≠ ⟨2, by omega⟩ := Fin.ne_of_val_ne (by omega : k.1 ≠ 2)
        rw [modelFiliformBracket_coords,
          LieAlgebra.ModelFiliform.bracketCoords_eq_zero_of_lt_two hk2,
          ModelFiliformPoisson.smul_coords, Pi.smul_apply, smul_eq_mul,
          ModelFiliformPoisson.x_coords, Pi.single_eq_of_ne hne2, mul_zero]
      · have hkeq : k = ⟨2, by omega⟩ := Fin.ext (by have := k.isLt; dsimp; omega)
        rw [hkeq]; simp
    rw [hbr_eq]; exact I.smul_mem _ (hx_mem ⟨2, by omega⟩ (by dsimp; omega))
  have hbr_v0_x2 : modelFiliformBracket ℂ 3 lam₁ lam₂ lam₃ v₀
      (ModelFiliformPoisson.x ℂ 3 lam₁ lam₂ lam₃ ⟨2, by omega⟩) = 0 := by
    ext k
    by_cases hk2 : k.1 < 2
    · rw [modelFiliformBracket_coords, LieAlgebra.ModelFiliform.bracketCoords_eq_zero_of_lt_two hk2]
      rfl
    · have hk_ge : 2 ≤ k.1 := by omega
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      have hk1 : (⟨k.1 - 1, by omega⟩ : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by dsimp; omega)
      rw [modelFiliformBracket_coords, LieAlgebra.ModelFiliform.bracketCoords_eq_of_two_le hk_ge]
      simp [v₀, h02, hk1]
  have hLieAb : IsLieAbelian (modelFiliformBracket ℂ 3 lam₁ lam₂ lam₃) I :=
    bilinear_zero_on_span (modelFiliformBracket ℂ 3 lam₁ lam₂ lam₃) fun _ ha _ hb ↦ by
      rcases ha with ⟨j₁, rfl⟩; rcases hb with ⟨j₂, rfl⟩
      fin_cases j₁ <;> fin_cases j₂
      · exact hB.apply_self _
      · simpa [v] using hbr_v0_x2
      · rw [hB.skew]; simpa [v] using neg_eq_zero.mpr hbr_v0_x2
      · exact hB.apply_self _
  refine ⟨(isIdeal_iff_of_isPoissonBracket hB).mpr fun u hu y ↦ ⟨hAssocId u hu y, hbr_in u y⟩,
    isAbelian_iff.mpr fun u hu y hy ↦ ⟨hAssocAb u hu y hy, hLieAb u hu y hy⟩⟩

/-- For all parameters `(lam₁, lam₂, lam₃)` and all `n ≥ 3`, the Lie invariants of
`ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃` satisfy `alphaL = betaL = n - 1`. -/
theorem modelFiliform_alphaL_eq_betaL {n : ℕ} (hn : 3 ≤ n) (lam₁ lam₂ lam₃ : ℂ) :
    alphaL ℂ (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) = n - 1 ∧
      betaL ℂ (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) = n - 1 := by
  have hup : alphaL ℂ (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) ≤ n - 1 := by
    obtain ⟨A, hA, hfin⟩ := exists_isLieAbelian_finrank_eq_alphaL ℂ
      (modelFiliformBracket ℂ n lam₁ lam₂ lam₃)
    have hne_top : A ≠ ⊤ := fun htop ↦ by
      have hbr := hA (ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨0, by omega⟩)
        (htop ▸ Submodule.mem_top)
        (ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ ⟨1, by omega⟩) (htop ▸ Submodule.mem_top)
      have h2 := congrFun (congrArg ModelFiliformPoisson.coords hbr) ⟨2, by omega⟩
      rw [modelFiliformBracket_coords,
        LieAlgebra.ModelFiliform.bracketCoords_eq_of_two_le (by dsimp; omega)] at h2
      simp at h2
    have hlt := Submodule.finrank_lt hne_top
    rw [finrank_modelFiliformPoisson, hfin] at hlt; omega
  obtain ⟨I, hLieId, hLieAb, _, hdim, _⟩ :=
    exists_tail_lie_ideal hn (by omega : 1 ≤ 1) (by omega : 1 ≤ n) lam₁ lam₂ lam₃
  have hlow : n - 1 ≤ betaL ℂ (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) :=
    hdim ▸ finrank_le_betaL ℂ hLieId hLieAb
  have hba := betaL_le_alphaL ℂ (modelFiliformBracket ℂ n lam₁ lam₂ lam₃)
  exact ⟨le_antisymm hup (hlow.trans hba), le_antisymm (hba.trans hup) hlow⟩

/-- When at least one of `lam₁, lam₂, lam₃` is nonzero (`n ≥ 3`), the associative invariants of
`ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃` satisfy `alphaA = betaA = n - 1`. -/
theorem modelFiliform_alphaA_eq_betaA_of_ne_zero {n : ℕ} (hn : 3 ≤ n) {lam₁ lam₂ lam₃ : ℂ}
    (hne : lam₁ ≠ 0 ∨ lam₂ ≠ 0 ∨ lam₃ ≠ 0) :
    alphaA ℂ (ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃) = n - 1 ∧
      betaA ℂ (ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃) = n - 1 := by
  have hup : alphaA ℂ (ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃) ≤ n - 1 := by
    obtain ⟨A, hA, hfin⟩ := exists_isAssocAbelian_finrank_eq_alphaA ℂ
      (P := ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃)
    have hzero_top : A = ⊤ → ∀ i j : Fin n,
        (ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ i *
          ModelFiliformPoisson.x ℂ n lam₁ lam₂ lam₃ j).coords ⟨n - 1, by omega⟩ = 0 :=
      fun htop i j ↦ congrFun (congrArg ModelFiliformPoisson.coords
        (hA _ (htop ▸ Submodule.mem_top) _ (htop ▸ Submodule.mem_top))) ⟨n - 1, by omega⟩
    have hne_top : A ≠ ⊤ := fun htop ↦ by
      rcases hne with h1 | h2 | h3
      · have hc := hzero_top htop ⟨0, by omega⟩ ⟨0, by omega⟩
        rw [ModelFiliformPoisson.x_zero_mul_x_zero hn] at hc; simp [h1] at hc
      · have hc := hzero_top htop ⟨0, by omega⟩ ⟨1, by omega⟩
        rw [ModelFiliformPoisson.x_zero_mul_x_one hn] at hc; simp [h2] at hc
      · have hc := hzero_top htop ⟨1, by omega⟩ ⟨1, by omega⟩
        rw [ModelFiliformPoisson.x_one_mul_x_one hn] at hc; simp [h3] at hc
    have hlt := Submodule.finrank_lt hne_top
    rw [finrank_modelFiliformPoisson, hfin] at hlt; omega
  obtain ⟨I, hAssId, hAssAb, hdim, _⟩ := exists_isotropic_assoc_ideal hn lam₁ lam₂ lam₃
  have hlow : n - 1 ≤ betaA ℂ (ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃) :=
    hdim ▸ finrank_le_betaA ℂ hAssId hAssAb
  have hba := betaA_le_alphaA ℂ (P := ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃)
  exact ⟨le_antisymm hup (hlow.trans hba), le_antisymm (hba.trans hup) hlow⟩

/-- When `lam₁ = lam₂ = lam₃ = 0`, the associative multiplication vanishes identically, so
`alphaA = betaA = n`. -/
theorem modelFiliform_alphaA_eq_betaA_of_eq_zero (n : ℕ) :
    alphaA ℂ (ModelFiliformPoisson ℂ n 0 0 0) = n ∧
      betaA ℂ (ModelFiliformPoisson ℂ n 0 0 0) = n := by
  have hAssId : IsAssocIdeal (⊤ : Submodule ℂ (ModelFiliformPoisson ℂ n 0 0 0)) := fun _ _ _ ↦
    Submodule.mem_top
  have hAssAb : IsAssocAbelian (⊤ : Submodule ℂ (ModelFiliformPoisson ℂ n 0 0 0)) := fun a _ b _ ↦
    by ext k; simp [ModelFiliformPoisson.mulCoords_def]
  have hlow : n ≤ betaA ℂ (ModelFiliformPoisson ℂ n 0 0 0) := by
    have hle := finrank_le_betaA ℂ hAssId hAssAb
    rwa [finrank_top, finrank_modelFiliformPoisson] at hle
  have hup : alphaA ℂ (ModelFiliformPoisson ℂ n 0 0 0) ≤ n :=
    (alphaA_le_finrank ℂ).trans_eq (finrank_modelFiliformPoisson ℂ n 0 0 0)
  have hba := betaA_le_alphaA ℂ (P := ModelFiliformPoisson ℂ n 0 0 0)
  exact ⟨le_antisymm hup (hlow.trans hba), le_antisymm (hba.trans hup) hlow⟩

/-- When `lam₃ = 0` (`n ≥ 3`), `span (x_1, ..., x_{n-1})` is a Poisson abelian ideal of dimension
`n - 1`, so `alpha = beta = n - 1`. -/
theorem modelFiliform_alpha_eq_beta_of_lam3_eq_zero {n : ℕ} (hn : 3 ≤ n) (lam₁ lam₂ : ℂ) :
    alpha ℂ (modelFiliformBracket ℂ n lam₁ lam₂ 0) = n - 1 ∧
      beta ℂ (modelFiliformBracket ℂ n lam₁ lam₂ 0) = n - 1 := by
  have hB := isPoissonBracket_modelFiliformBracket ℂ n lam₁ lam₂ 0
  have hup : alpha ℂ (modelFiliformBracket ℂ n lam₁ lam₂ 0) ≤ n - 1 :=
    (alpha_le_alphaL ℂ _).trans_eq (modelFiliform_alphaL_eq_betaL hn lam₁ lam₂ 0).1
  obtain ⟨I, hLieId, hLieAb, hAssoc, hdim, _⟩ :=
    exists_tail_lie_ideal hn (by omega : 1 ≤ 1) (by omega : 1 ≤ n) lam₁ lam₂ 0
  obtain ⟨hAssId, hAssAb⟩ := hAssoc (Or.inr rfl)
  have hId : IsIdeal (modelFiliformBracket ℂ n lam₁ lam₂ 0) I :=
    (isIdeal_iff_of_isPoissonBracket hB).mpr fun u hu y ↦ ⟨hAssId u hu y, (hLieId u hu y).1⟩
  have hAb : IsAbelian (modelFiliformBracket ℂ n lam₁ lam₂ 0) I :=
    isAbelian_iff.mpr fun u hu v hv ↦ ⟨hAssAb u hu v hv, hLieAb u hu v hv⟩
  have hlow : n - 1 ≤ beta ℂ (modelFiliformBracket ℂ n lam₁ lam₂ 0) :=
    hdim ▸ finrank_le_beta ℂ hId hAb
  have hba := beta_le_alpha ℂ (modelFiliformBracket ℂ n lam₁ lam₂ 0)
  exact ⟨le_antisymm hup (hlow.trans hba), le_antisymm (hba.trans hup) hlow⟩

/-- In dimension `n = 3`, `alpha = beta = 2` for all `(lam₁, lam₂, lam₃)`. -/
theorem modelFiliform_alpha_eq_beta_three (lam₁ lam₂ lam₃ : ℂ) :
    alpha ℂ (modelFiliformBracket ℂ 3 lam₁ lam₂ lam₃) = 2 ∧
      beta ℂ (modelFiliformBracket ℂ 3 lam₁ lam₂ lam₃) = 2 := by
  have hup : alpha ℂ (modelFiliformBracket ℂ 3 lam₁ lam₂ lam₃) ≤ 2 :=
    (alpha_le_alphaL ℂ _).trans_eq (modelFiliform_alphaL_eq_betaL (by omega) lam₁ lam₂ lam₃).1
  obtain ⟨I, _, _, hdim, h3⟩ := exists_isotropic_assoc_ideal (n := 3) (by omega) lam₁ lam₂ lam₃
  obtain ⟨hId, hAb⟩ := h3 rfl
  have hlow : 2 ≤ beta ℂ (modelFiliformBracket ℂ 3 lam₁ lam₂ lam₃) := by
    have hle := finrank_le_beta ℂ hId hAb; omega
  have hba := beta_le_alpha ℂ (modelFiliformBracket ℂ 3 lam₁ lam₂ lam₃)
  exact ⟨le_antisymm hup (hlow.trans hba), le_antisymm (hba.trans hup) hlow⟩

/-- When `4 ≤ n` and `lam₃ ≠ 0`, `alpha = beta = n - 2` for all `(lam₁, lam₂)`. -/
theorem modelFiliform_alpha_eq_beta_of_four_le_of_lam3_ne_zero {n : ℕ} (hn : 4 ≤ n)
    (lam₁ lam₂ : ℂ) {lam₃ : ℂ} (h3 : lam₃ ≠ 0) :
    alpha ℂ (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) = n - 2 ∧
      beta ℂ (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) = n - 2 := by
  have hB := isPoissonBracket_modelFiliformBracket ℂ n lam₁ lam₂ lam₃
  have hup : alpha ℂ (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) ≤ n - 2 := by
    obtain ⟨A, hA, hfin⟩ := exists_isAbelian_finrank_eq_alpha ℂ
      (modelFiliformBracket ℂ n lam₁ lam₂ lam₃)
    rw [← hfin]
    by_cases hall0 : ∀ a ∈ A, a.coords ⟨0, by omega⟩ = 0
    · obtain ⟨S₀, _, _, _, hdim_S₀, hmem_S₀, hx1_S₀⟩ :=
        exists_tail_lie_ideal (by omega : 3 ≤ n) (by omega : 1 ≤ 1) (by omega : 1 ≤ n)
          lam₁ lam₂ lam₃
      have hA_le : A ≤ S₀ := fun a ha ↦ hmem_S₀ a fun i hi ↦ by
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi0]; exact hall0 a ha
      have hne_S₀ : A ≠ S₀ := fun heq ↦ by
        have hm := (hA _ (heq ▸ hx1_S₀ (by omega)) _ (heq ▸ hx1_S₀ (by omega))).1
        rw [mulBil_apply, ModelFiliformPoisson.x_one_mul_x_one (by omega)] at hm
        have hc := congrFun (congrArg ModelFiliformPoisson.coords hm) ⟨n - 1, by omega⟩
        simp [h3] at hc
      have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hA_le hne_S₀)
      rw [hdim_S₀] at hlt; omega
    · push Not at hall0; obtain ⟨a, haA, ha0⟩ := hall0
      let φ : A →ₗ[ℂ] (Fin (n - 2) → ℂ) :=
        { toFun := fun u j ↦ if hj : j.1 = 0 then u.1.coords ⟨0, by omega⟩
            else u.1.coords ⟨j.1 + 2, by omega⟩
          map_add' := fun u v ↦ funext fun j ↦ by by_cases hj : j.1 = 0 <;> simp [hj]
          map_smul' := fun r u ↦ funext fun j ↦ by by_cases hj : j.1 = 0 <;> simp [hj] }
      have hinj : Function.Injective φ := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu
        have hu0 : u.1.coords ⟨0, by omega⟩ = 0 := by
          have := congrFun hu ⟨0, by omega⟩; simpa [φ] using this
        have hu3 : ∀ k : Fin n, 3 ≤ k.1 → u.1.coords k = 0 := fun k hk ↦ by
          have := congrFun hu ⟨k.1 - 2, by omega⟩
          have hk_ne : (⟨k.1 - 2, by omega⟩ : Fin (n - 2)).1 ≠ 0 := by dsimp; omega
          simp only [φ, Pi.zero_apply, LinearMap.coe_mk, AddHom.coe_mk, hk_ne, ↓reduceDIte]
            at this
          simpa [show (⟨k.1 - 2 + 2, by omega⟩ : Fin n) = k from Fin.ext (by dsimp; omega)]
            using this
        have hbr : modelFiliformBracket ℂ n lam₁ lam₂ lam₃ a u.1 = 0 := (hA a haA u.1 u.2).2
        have hcoord_br : ∀ m : Fin n, 2 ≤ m.1 →
            a.coords ⟨0, by omega⟩ * u.1.coords ⟨m.1 - 1, by omega⟩ = 0 := fun m hm ↦ by
          have h := congrFun (congrArg ModelFiliformPoisson.coords hbr) m
          rw [modelFiliformBracket_coords,
            LieAlgebra.ModelFiliform.bracketCoords_eq_of_two_le hm] at h
          simpa [hu0] using h
        have hu1 : u.1.coords ⟨1, by omega⟩ = 0 :=
          (mul_eq_zero.mp (hcoord_br ⟨2, by omega⟩ (by dsimp; omega))).resolve_left ha0
        have hu2 : u.1.coords ⟨2, by omega⟩ = 0 :=
          (mul_eq_zero.mp (hcoord_br ⟨3, by omega⟩ (by dsimp; omega))).resolve_left ha0
        refine Subtype.ext (ModelFiliformPoisson.ext (funext fun k ↦ ?_))
        by_cases hk0 : k.1 = 0
        · exact (Fin.ext hk0 : k = ⟨0, by omega⟩) ▸ hu0
        · by_cases hk1 : k.1 = 1
          · exact (Fin.ext hk1 : k = ⟨1, by omega⟩) ▸ hu1
          · by_cases hk2 : k.1 = 2
            · exact (Fin.ext hk2 : k = ⟨2, by omega⟩) ▸ hu2
            · exact hu3 k (by omega)
      exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by rw [Module.finrank_fin_fun])
  obtain ⟨I, hLieId, hLieAb, hAssoc, hdim, _⟩ :=
    exists_tail_lie_ideal (by omega : 3 ≤ n) (by omega : 1 ≤ 2) (by omega : 2 ≤ n) lam₁ lam₂ lam₃
  obtain ⟨hAssId, hAssAb⟩ := hAssoc (Or.inl (by omega))
  have hId : IsIdeal (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) I :=
    (isIdeal_iff_of_isPoissonBracket hB).mpr fun u hu y ↦ ⟨hAssId u hu y, (hLieId u hu y).1⟩
  have hAb : IsAbelian (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) I :=
    isAbelian_iff.mpr fun u hu v hv ↦ ⟨hAssAb u hu v hv, hLieAb u hu v hv⟩
  have hlow : n - 2 ≤ beta ℂ (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) :=
    hdim ▸ finrank_le_beta ℂ hId hAb
  have hba := beta_le_alpha ℂ (modelFiliformBracket ℂ n lam₁ lam₂ lam₃)
  exact ⟨le_antisymm hup (hlow.trans hba), le_antisymm (hba.trans hup) hlow⟩

/-- In the first regime (`lam₁ ≠ 0`, `lam₃ ≠ 0`, `3 ≤ n`), `alphaA = betaA = n - 1`. -/
theorem modelFiliform_case1_alphaA_eq_betaA {n : ℕ} (hn : 3 ≤ n) {lam₁ lam₂ lam₃ : ℂ}
    (h1 : lam₁ ≠ 0) (_h3 : lam₃ ≠ 0) :
    alphaA ℂ (ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃) = n - 1 ∧
      betaA ℂ (ModelFiliformPoisson ℂ n lam₁ lam₂ lam₃) = n - 1 :=
  modelFiliform_alphaA_eq_betaA_of_ne_zero hn (Or.inl h1)

/-- In the first regime (`lam₁ ≠ 0`, `lam₃ ≠ 0`) at `n = 3`, `alpha = beta = 2 = n - 1`. -/
theorem modelFiliform_case1_three {lam₁ lam₂ lam₃ : ℂ} (_h1 : lam₁ ≠ 0) (_h3 : lam₃ ≠ 0) :
    alpha ℂ (modelFiliformBracket ℂ 3 lam₁ lam₂ lam₃) = 2 ∧
      beta ℂ (modelFiliformBracket ℂ 3 lam₁ lam₂ lam₃) = 2 :=
  modelFiliform_alpha_eq_beta_three lam₁ lam₂ lam₃

/-- In the first regime (`lam₁ ≠ 0`, `lam₃ ≠ 0`, `4 ≤ n`), `alpha = beta = n - 2`. -/
theorem modelFiliform_case1_four_le {n : ℕ} (hn : 4 ≤ n) {lam₁ lam₂ lam₃ : ℂ}
    (_h1 : lam₁ ≠ 0) (h3 : lam₃ ≠ 0) :
    alpha ℂ (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) = n - 2 ∧
      beta ℂ (modelFiliformBracket ℂ n lam₁ lam₂ lam₃) = n - 2 :=
  modelFiliform_alpha_eq_beta_of_four_le_of_lam3_ne_zero hn lam₁ lam₂ h3

/-- In the second regime (`lam₁ = lam₃ = 0`, `3 ≤ n`), `alpha = beta = n - 1` for all `lam₂`,
while `alphaA = betaA = n - 1` when `lam₂ ≠ 0` and `alphaA = betaA = n` when `lam₂ = 0`. -/
theorem modelFiliform_case2 {n : ℕ} (hn : 3 ≤ n) (lam₂ : ℂ) :
    alpha ℂ (modelFiliformBracket ℂ n 0 lam₂ 0) = n - 1 ∧
      beta ℂ (modelFiliformBracket ℂ n 0 lam₂ 0) = n - 1 ∧
      (lam₂ ≠ 0 → alphaA ℂ (ModelFiliformPoisson ℂ n 0 lam₂ 0) = n - 1 ∧
        betaA ℂ (ModelFiliformPoisson ℂ n 0 lam₂ 0) = n - 1) ∧
      (lam₂ = 0 → alphaA ℂ (ModelFiliformPoisson ℂ n 0 lam₂ 0) = n ∧
        betaA ℂ (ModelFiliformPoisson ℂ n 0 lam₂ 0) = n) := by
  have hP := modelFiliform_alpha_eq_beta_of_lam3_eq_zero hn 0 lam₂
  refine ⟨hP.1, hP.2, fun h2 ↦ modelFiliform_alphaA_eq_betaA_of_ne_zero hn (Or.inr (Or.inl h2)),
    fun h2 ↦ by subst h2; exact modelFiliform_alphaA_eq_betaA_of_eq_zero n⟩

/-- In the third regime (`lam₁ ≠ 0`, `lam₃ = 0`, `3 ≤ n`), all four invariants satisfy
`alpha = beta = alphaA = betaA = n - 1`. -/
theorem modelFiliform_case3 {n : ℕ} (hn : 3 ≤ n) {lam₁ : ℂ} (h1 : lam₁ ≠ 0) (lam₂ : ℂ) :
    alpha ℂ (modelFiliformBracket ℂ n lam₁ lam₂ 0) = n - 1 ∧
      beta ℂ (modelFiliformBracket ℂ n lam₁ lam₂ 0) = n - 1 ∧
      alphaA ℂ (ModelFiliformPoisson ℂ n lam₁ lam₂ 0) = n - 1 ∧
      betaA ℂ (ModelFiliformPoisson ℂ n lam₁ lam₂ 0) = n - 1 :=
  let hP := modelFiliform_alpha_eq_beta_of_lam3_eq_zero hn lam₁ lam₂
  let hA := modelFiliform_alphaA_eq_betaA_of_ne_zero hn (lam₂ := lam₂) (lam₃ := 0) (Or.inl h1)
  ⟨hP.1, hP.2, hA.1, hA.2⟩

/-- In the fourth regime (`lam₁ = 0`, `lam₃ ≠ 0`, `3 ≤ n`), `alphaA = betaA = n - 1`. -/
theorem modelFiliform_case4_alphaA_eq_betaA {n : ℕ} (hn : 3 ≤ n) (lam₂ : ℂ) {lam₃ : ℂ}
    (h3 : lam₃ ≠ 0) :
    alphaA ℂ (ModelFiliformPoisson ℂ n 0 lam₂ lam₃) = n - 1 ∧
      betaA ℂ (ModelFiliformPoisson ℂ n 0 lam₂ lam₃) = n - 1 :=
  modelFiliform_alphaA_eq_betaA_of_ne_zero hn (Or.inr (Or.inr h3))

/-- In the fourth regime (`lam₁ = 0`, `lam₃ ≠ 0`) at `n = 3`, `alpha = beta = 2 = n - 1`. -/
theorem modelFiliform_case4_three (lam₂ : ℂ) {lam₃ : ℂ} (_h3 : lam₃ ≠ 0) :
    alpha ℂ (modelFiliformBracket ℂ 3 0 lam₂ lam₃) = 2 ∧
      beta ℂ (modelFiliformBracket ℂ 3 0 lam₂ lam₃) = 2 :=
  modelFiliform_alpha_eq_beta_three 0 lam₂ lam₃

/-- In the fourth regime (`lam₁ = 0`, `lam₃ ≠ 0`, `4 ≤ n`), `alpha = beta = n - 2`. -/
theorem modelFiliform_case4_four_le {n : ℕ} (hn : 4 ≤ n) (lam₂ : ℂ) {lam₃ : ℂ} (h3 : lam₃ ≠ 0) :
    alpha ℂ (modelFiliformBracket ℂ n 0 lam₂ lam₃) = n - 2 ∧
      beta ℂ (modelFiliformBracket ℂ n 0 lam₂ lam₃) = n - 2 :=
  modelFiliform_alpha_eq_beta_of_four_le_of_lam3_ne_zero hn 0 lam₂ h3

/-- Counterexample: for `(1, 0, 1)` (`n ≥ 3`), `alphaA = betaA = n - 1 ≠ n - 2`. -/
theorem modelFiliform_case1_counterexample_alphaA {n : ℕ} (hn : 3 ≤ n) :
    alphaA ℂ (ModelFiliformPoisson ℂ n 1 0 1) = n - 1 ∧
      betaA ℂ (ModelFiliformPoisson ℂ n 1 0 1) = n - 1 ∧
      alphaA ℂ (ModelFiliformPoisson ℂ n 1 0 1) ≠ n - 2 ∧
      betaA ℂ (ModelFiliformPoisson ℂ n 1 0 1) ≠ n - 2 :=
  have h := modelFiliform_case1_alphaA_eq_betaA hn (lam₂ := 0) one_ne_zero one_ne_zero
  ⟨h.1, h.2, by omega, by omega⟩

/-- Counterexample: for `(1, 0, 1)` at `n = 3`, `alpha = beta = 2 ≠ 3 - 2`. -/
theorem modelFiliform_case1_three_counterexample_alpha :
    alpha ℂ (modelFiliformBracket ℂ 3 1 0 1) = 2 ∧
      beta ℂ (modelFiliformBracket ℂ 3 1 0 1) = 2 ∧
      alpha ℂ (modelFiliformBracket ℂ 3 1 0 1) ≠ 3 - 2 ∧
      beta ℂ (modelFiliformBracket ℂ 3 1 0 1) ≠ 3 - 2 :=
  have h := modelFiliform_case1_three (lam₁ := 1) (lam₂ := 0) (lam₃ := 1) one_ne_zero one_ne_zero
  ⟨h.1, h.2, by omega, by omega⟩

/-- Counterexample: for `(0, 0, 0)` (`n ≥ 3`), `alphaA = betaA = n ≠ n - 1`. -/
theorem modelFiliform_case2_trivial_counterexample_alphaA {n : ℕ} (hn : 3 ≤ n) :
    alphaA ℂ (ModelFiliformPoisson ℂ n 0 0 0) = n ∧
      betaA ℂ (ModelFiliformPoisson ℂ n 0 0 0) = n ∧
      alphaA ℂ (ModelFiliformPoisson ℂ n 0 0 0) ≠ n - 1 ∧
      betaA ℂ (ModelFiliformPoisson ℂ n 0 0 0) ≠ n - 1 :=
  have h := (modelFiliform_case2 hn 0).2.2.2 rfl
  ⟨h.1, h.2, by omega, by omega⟩

/-- Counterexample: for `(0, 0, 1)` at `n = 3`, `alpha = beta = 2 ≠ 3 - 2`. -/
theorem modelFiliform_case4_three_counterexample_alpha :
    alpha ℂ (modelFiliformBracket ℂ 3 0 0 1) = 2 ∧
      beta ℂ (modelFiliformBracket ℂ 3 0 0 1) = 2 ∧
      alpha ℂ (modelFiliformBracket ℂ 3 0 0 1) ≠ 3 - 2 ∧
      beta ℂ (modelFiliformBracket ℂ 3 0 0 1) ≠ 3 - 2 :=
  have h := modelFiliform_case4_three 0 (lam₃ := 1) one_ne_zero
  ⟨h.1, h.2, by omega, by omega⟩

end ModelFiliformInvariants

end PoissonAlgebra

end Papers.arxiv_2405_05859
