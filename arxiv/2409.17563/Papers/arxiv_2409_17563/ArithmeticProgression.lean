module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, "Translation-based
   completeness on compact intervals", arXiv:2409.17563, https://arxiv.org/abs/2409.17563v1, DOI:
   https://doi.org/10.1016/j.jat.2024.106104. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2409_17563.Defs

import Papers.arxiv_2409_17563.ShiftPolynomials

/-!
# Arithmetic-Progression Completeness for Linear Combinations of Decaying Shifts

This module establishes the characterization of completeness on compact intervals for linear
combinations of translates along a non-degenerate arithmetic progression `aℤ + b` (`a ≠ 0`) when the
generating function `f : ℝ → ℂ` is continuous and has super-exponential decay
(`arXiv:2409.17563v1`, Section 1 and Section 3):

1. **Normalized generator and span invariance**: every nonzero linear combination
   `F ∈ Submodule.span ℂ (translateSet f (arithProg a b))` can be shifted and rescaled to a
   normalized generator `F₀ = translate b f + ∑ j : Fin n, c j • translate (a * (j + 1) + b) f`
   (`1 ≤ n`) satisfying `Submodule.span ℂ (translateSet F (arithProg a 0)) =
   Submodule.span ℂ (translateSet F₀ (arithProg a 0))` (`exists_normalized_generator_span_eq`).
2. **Uniform approximation of every arithmetic-progression shift**: combining the shift-elimination
   polynomials `shiftPoly` with compact-interval super-exponential decay yields, for every `k : ℤ`,
   explicit approximants `translate (a * k) (A (m + 1))` in
   `Submodule.span ℂ (translateSet F (arithProg a 0))` converging uniformly on `Set.Icc α β` to
   `translate (a * k + b) f` (`exists_seq_mem_span_tendstoUniformlyOn_translate`). Consequently, the
   topological closures of the `aℤ`-span of `F` and the `(aℤ + b)`-span of `f` coincide both in
   `C(Set.Icc α β, ℂ)` and in `MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))`
   for all `1 ≤ p ≤ ∞` (`topologicalClosure_span_translateContinuousSet_arithProg_eq`,
   `topologicalClosure_span_translateLpSet_arithProg_eq`).
3. **Unconditional implications, repaired three-way equivalences, and zero-generator sharpness**:
   the implication `(1) → (3)` and equivalence `(1) ↔ (2)` hold unconditionally for all continuous
   `f` (`isCompleteInContinuous_arithProg_of_mem_span_ne_zero`,
   `isCompleteInLp_arithProg_of_mem_span_ne_zero`,
   `isCompleteInContinuous_arithProg_iff_exists_mem_span`,
   `isCompleteInLp_arithProg_iff_exists_mem_span`); under `f ≠ 0` all three conditions are
   equivalent (`arithProg_completeness_continuous_tfae`, `arithProg_completeness_lp_tfae`, with
   specialization to polynomial-Gaussian products in
   `arithProg_completeness_polyGaussian_continuous_tfae` and
   `arithProg_completeness_polyGaussian_lp_tfae`); and at `f = 0` on `Set.Icc 0 1` condition `(3)`
   holds vacuously while `(1)` and `(2)` fail (`counterexample_zero_arithProg_continuous`,
   `counterexample_zero_arithProg_lp`).

## Main declarations

- `TranslateCompleteness.exists_normalized_generator_span_eq`
- `TranslateCompleteness.exists_seq_mem_span_tendstoUniformlyOn_translate`
- `TranslateCompleteness.topologicalClosure_span_translateContinuousSet_arithProg_eq`,
  `TranslateCompleteness.topologicalClosure_span_translateLpSet_arithProg_eq`
- `TranslateCompleteness.isCompleteInContinuous_arithProg_of_mem_span_ne_zero`,
  `TranslateCompleteness.isCompleteInLp_arithProg_of_mem_span_ne_zero`
- `TranslateCompleteness.isCompleteInContinuous_arithProg_iff_exists_mem_span`,
  `TranslateCompleteness.isCompleteInLp_arithProg_iff_exists_mem_span`
- `TranslateCompleteness.arithProg_completeness_continuous_tfae`,
  `TranslateCompleteness.arithProg_completeness_lp_tfae`
- `TranslateCompleteness.arithProg_completeness_polyGaussian_continuous_tfae`,
  `TranslateCompleteness.arithProg_completeness_polyGaussian_lp_tfae`
- `TranslateCompleteness.counterexample_zero_arithProg_continuous`,
  `TranslateCompleteness.counterexample_zero_arithProg_lp`

## Source correspondence

- `main.tex` (`arXiv:2409.17563v1`):
  - Section 1, lines 120–127:
    `isCompleteInContinuous_arithProg_of_mem_span_ne_zero`,
    `isCompleteInLp_arithProg_of_mem_span_ne_zero`,
    `isCompleteInContinuous_arithProg_iff_exists_mem_span`,
    `isCompleteInLp_arithProg_iff_exists_mem_span`,
    `arithProg_completeness_continuous_tfae`, `arithProg_completeness_lp_tfae`,
    `arithProg_completeness_polyGaussian_continuous_tfae`,
    `arithProg_completeness_polyGaussian_lp_tfae`,
    `counterexample_zero_arithProg_continuous`, `counterexample_zero_arithProg_lp`.
  - Section 3, lines 384–399:
    `exists_normalized_generator_span_eq`.
  - Section 3, lines 401–442 (`\label{eq:g_p_Q}`, and global shift-invariance prior to interval
    restriction):
    `exists_seq_mem_span_tendstoUniformlyOn_translate`,
    `topologicalClosure_span_translateContinuousSet_arithProg_eq`,
    `topologicalClosure_span_translateLpSet_arithProg_eq`.

## Formalization Notes

- In `\label{thm:2}` (`arXiv:2409.17563v1`, Section 1, lines 120–127), the statement does not
  exclude `f = 0`. For `f = 0`, continuity and super-exponential decay both hold, and
  `Submodule.span ℂ (translateSet 0 (arithProg a b)) = {0}`, so condition `(3)` holds vacuously
  because `Submodule.span ℂ (translateSet 0 (arithProg a b)) \ {0}` is empty; however, on any
  non-empty compact interval `I = Set.Icc α β` (for example `Set.Icc 0 1` with `a = 1`, `b = 0`),
  conditions `(1)` and `(2)` fail because the closed span of `{0}` is `{0} ≠ X`
  (`counterexample_zero_arithProg_continuous`, `counterexample_zero_arithProg_lp`). The implications
  `(1) → (3)` and `(1) ↔ (2)` hold without assuming `f ≠ 0`, and adding `f ≠ 0` yields the full
  three-way equivalence (`arithProg_completeness_continuous_tfae`,
  `arithProg_completeness_lp_tfae`).
- In Section 3, Step 3 (`arXiv:2409.17563v1`, line 438), translation `T_{aj}` does not act as an
  internal operator on the restricted space `C(I)` or `L^p(I)` because `g(t - aj)` evaluates outside
  `I`; instead, shifting the global approximants `A_ℓ ∈ span(T(F, aℤ))` on `ℝ` by `a * k` before
  restricting to `I` yields `T_{ak} A_ℓ → T_{ak + b} f` uniformly on `I` for every `k : ℤ`
  (`exists_seq_mem_span_tendstoUniformlyOn_translate`).
-/

public section

open scoped ENNReal

namespace TranslateCompleteness

/-! ### 1. Normalized generator representation -/

private lemma exists_finset_sum_of_mem_span_arithProg {f F : ℝ → ℂ} {a b : ℝ}
    (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))) :
    ∃ (S : Finset ℤ) (d : ℤ → ℂ),
      F = ∑ k ∈ S, d k • translate (a * (k : ℝ) + b) f := by
  induction hF using Submodule.span_induction with
  | mem u hu =>
    rcases mem_translateSet_iff.mp hu with ⟨x, hx, rfl⟩
    rcases mem_arithProg_iff.mp hx with ⟨k, rfl⟩
    exact ⟨{k}, fun _ ↦ 1, by simp⟩
  | zero =>
    exact ⟨∅, 0, by simp⟩
  | add u v _ _ ihu ihv =>
    rcases ihu with ⟨S₁, d₁, rfl⟩
    rcases ihv with ⟨S₂, d₂, rfl⟩
    refine ⟨S₁ ∪ S₂, fun k ↦ (if k ∈ S₁ then d₁ k else 0) + (if k ∈ S₂ then d₂ k else 0), ?_⟩
    have h₁ : ∑ k ∈ S₁ ∪ S₂, (if k ∈ S₁ then d₁ k else 0) • translate (a * (k : ℝ) + b) f =
        ∑ k ∈ S₁, d₁ k • translate (a * (k : ℝ) + b) f := by
      rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [hk, ↓reduceIte]
      · intro k _ hk
        simp only [hk, ↓reduceIte, zero_smul]
    have h₂ : ∑ k ∈ S₁ ∪ S₂, (if k ∈ S₂ then d₂ k else 0) • translate (a * (k : ℝ) + b) f =
        ∑ k ∈ S₂, d₂ k • translate (a * (k : ℝ) + b) f := by
      rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [hk, ↓reduceIte]
      · intro k _ hk
        simp only [hk, ↓reduceIte, zero_smul]
    rw [← h₁, ← h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_smul]
  | smul c u _ ihu =>
    rcases ihu with ⟨S, d, rfl⟩
    refine ⟨S, fun k ↦ c * d k, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul]

private lemma exists_min_shift_decomp {f F : ℝ → ℂ} {a b : ℝ}
    (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))) (hF_ne : F ≠ 0) :
    ∃ (m₀ : ℤ) (d₀ : ℂ) (n : ℕ) (c : Fin n → ℂ),
      d₀ ≠ 0 ∧ 1 ≤ n ∧
      d₀⁻¹ • translate (-(a * (m₀ : ℝ))) F =
        translate b f + ∑ j : Fin n, c j • translate (a * ((j.1 : ℝ) + 1) + b) f := by
  classical
  rcases exists_finset_sum_of_mem_span_arithProg hF with ⟨S, d, hF_eq⟩
  let S' : Finset ℤ := S.filter fun k : ℤ ↦ d k ≠ 0
  let d' : ℤ → ℂ := fun k ↦ if k ∈ S' then d k else 0
  have hF_S' : F = ∑ k ∈ S', d' k • translate (a * (k : ℝ) + b) f := by
    rw [hF_eq, ← Finset.sum_subset (Finset.filter_subset (fun k : ℤ ↦ d k ≠ 0) S)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [d', hk, ↓reduceIte]
    · intro k hkS hkS'
      have hdk : d k = 0 := by
        by_contra hne
        exact hkS' (Finset.mem_filter.mpr ⟨hkS, hne⟩)
      rw [hdk, zero_smul]
  have hS'_ne : S'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h_empty
    rw [h_empty, Finset.sum_empty] at hF_S'
    exact hF_ne hF_S'
  let m₀ : ℤ := S'.min' hS'_ne
  let m₁ : ℤ := S'.max' hS'_ne
  have hm₀_mem : m₀ ∈ S' := S'.min'_mem hS'_ne
  have hd₀ : d' m₀ ≠ 0 := by
    simp only [d', hm₀_mem, ↓reduceIte]
    exact (Finset.mem_filter.mp hm₀_mem).2
  let m : ℤ := max (m₀ + 1) m₁
  let n : ℕ := (m - m₀).toNat
  have hn : 1 ≤ n := by omega
  have hn_cast : (n : ℤ) = m - m₀ := by omega
  let φ : Fin n → ℤ := fun j ↦ m₀ + (j.1 : ℤ) + 1
  let T : Finset ℤ := insert m₀ (Finset.univ.image φ)
  have hsub : S' ⊆ T := by
    intro k hk
    have hm₀_le : m₀ ≤ k := S'.min'_le k hk
    have hk_le : k ≤ m₁ := S'.le_max' k hk
    by_cases hk0 : k = m₀
    · exact hk0 ▸ Finset.mem_insert_self m₀ _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      let idx : ℕ := (k - m₀ - 1).toNat
      have hidx : idx < n := by omega
      refine ⟨⟨idx, hidx⟩, Finset.mem_univ _, ?_⟩
      dsimp only [φ]
      omega
  have hm₀_not_mem : m₀ ∉ Finset.univ.image φ := by
    rintro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    dsimp only [φ] at hj
    omega
  have hφ_inj : Set.InjOn φ ↑(Finset.univ : Finset (Fin n)) := by
    intro i _ j _ hij
    apply Fin.ext
    dsimp only [φ] at hij
    omega
  have hF_T : F =
      d' m₀ • translate (a * (m₀ : ℝ) + b) f +
        ∑ j : Fin n, d' (φ j) • translate (a * ((φ j : ℤ) : ℝ) + b) f := by
    rw [hF_S', Finset.sum_subset hsub fun k _ hk ↦ by simp only [d', hk, ↓reduceIte, zero_smul],
      Finset.sum_insert hm₀_not_mem, Finset.sum_image hφ_inj]
  refine ⟨m₀, d' m₀, n, fun j ↦ (d' m₀)⁻¹ * d' (φ j), hd₀, hn, ?_⟩
  rw [hF_T, translate_add_fun, smul_add, translate_smul, translate_add, smul_smul,
    inv_mul_cancel₀ hd₀, one_smul, translate_sum, Finset.smul_sum]
  congr 1
  · congr 1
    ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [translate_smul, translate_add, smul_smul]
    congr 2
    dsimp only [φ]
    push_cast
    ring

/-- Every nonzero `F ∈ Submodule.span ℂ (translateSet f (arithProg a b))` admits a normalized
generator `F₀ = translate b f + ∑ j : Fin n, c j • translate (a * (j + 1) + b) f` with `1 ≤ n`
whose `aℤ`-translates generate the exact same `ℂ`-linear span as those of `F`. -/
theorem exists_normalized_generator_span_eq {f F : ℝ → ℂ} {a b : ℝ}
    (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))) (hF_ne : F ≠ 0) :
    ∃ (n : ℕ) (c : Fin n → ℂ), 1 ≤ n ∧
      Submodule.span ℂ (translateSet F (arithProg a 0)) =
        Submodule.span ℂ
          (translateSet
            (translate b f + ∑ j : Fin n, c j • translate (a * ((j.1 : ℝ) + 1) + b) f)
            (arithProg a 0)) := by
  rcases exists_min_shift_decomp hF hF_ne with ⟨m₀, d₀, n, c, hd₀, hn, hF₀_eq⟩
  let F₀ : ℝ → ℂ := translate b f + ∑ j : Fin n, c j • translate (a * ((j.1 : ℝ) + 1) + b) f
  have hF₀_mem : F₀ ∈ Submodule.span ℂ (translateSet F (arithProg a 0)) := by
    dsimp only [F₀]
    rw [← hF₀_eq]
    refine Submodule.smul_mem _ d₀⁻¹ (Submodule.subset_span ?_)
    refine translate_mem_translateSet (mem_arithProg_iff.mpr ⟨-m₀, ?_⟩)
    push_cast
    ring
  have hF_recover : F = d₀ • translate (a * (m₀ : ℝ)) F₀ := by
    dsimp only [F₀]
    rw [← hF₀_eq, translate_smul, translate_add, smul_smul, mul_inv_cancel₀ hd₀, one_smul,
      add_neg_cancel, translate_zero]
  have hF_mem : F ∈ Submodule.span ℂ (translateSet F₀ (arithProg a 0)) := by
    rw [hF_recover]
    refine Submodule.smul_mem _ d₀ (Submodule.subset_span ?_)
    exact translate_mem_translateSet (mem_arithProg_iff.mpr ⟨m₀, by ring⟩)
  exact ⟨n, c, hn,
    le_antisymm (span_translateSet_arithProg_zero_le hF_mem)
      (span_translateSet_arithProg_zero_le hF₀_mem)⟩

/-! ### 2. Uniform approximation of arithmetic-progression shifts and closure equality -/

private lemma tendsto_finset_sum_zero {ι : Type*} (I : Finset ι) {g : ι → ℕ → ℝ}
    (hg : ∀ i ∈ I, Filter.Tendsto (g i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun m ↦ ∑ i ∈ I, g i m) Filter.atTop (nhds 0) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert j s hjs ih =>
    have hj : Filter.Tendsto (g j) Filter.atTop (nhds 0) := hg j (Finset.mem_insert_self j s)
    have hs : Filter.Tendsto (fun m ↦ ∑ i ∈ s, g i m) Filter.atTop (nhds 0) :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hjs, add_zero] using hj.add hs

/-- If `a ≠ 0`, `f : ℝ → ℂ` has super-exponential decay, and
`F ∈ Submodule.span ℂ (translateSet f (arithProg a b))` is nonzero, then for every compact interval
`Set.Icc α β` and every integer `k : ℤ` there exists a sequence in
`Submodule.span ℂ (translateSet F (arithProg a 0))` converging uniformly on `Set.Icc α β` to
`translate (a * k + b) f`. -/
theorem exists_seq_mem_span_tendstoUniformlyOn_translate {a : ℝ} (ha : a ≠ 0) (b α β : ℝ)
    {f F : ℝ → ℂ} (hf_decay : HasSuperExpDecay f)
    (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))) (hF_ne : F ≠ 0) (k : ℤ) :
    ∃ A : ℕ → ℝ → ℂ,
      (∀ m : ℕ, A m ∈ Submodule.span ℂ (translateSet F (arithProg a 0))) ∧
      TendstoUniformlyOn A (translate (a * (k : ℝ) + b) f) Filter.atTop (Set.Icc α β) := by
  rcases exists_normalized_generator_span_eq hF hF_ne with ⟨n, c, _, hspan⟩
  let F₀ : ℝ → ℂ := translate b f + ∑ j : Fin n, c j • translate (a * ((j.1 : ℝ) + 1) + b) f
  let A₀ : ℕ → ℝ → ℂ := fun m ↦
    translate b f +
      ∑ j : Fin n,
        MvPolynomial.eval c (shiftPoly n (m + 1) j) •
          translate (a * (((m + 1 : ℕ) : ℝ) + (j.1 : ℝ)) + b) f
  let A : ℕ → ℝ → ℂ := fun m ↦ translate (a * (k : ℝ)) (A₀ m)
  have hA_mem : ∀ m : ℕ, A m ∈ Submodule.span ℂ (translateSet F (arithProg a 0)) := by
    intro m
    have hA₀_mem : A₀ m ∈ Submodule.span ℂ (translateSet F (arithProg a 0)) := by
      rw [hspan]
      exact translate_add_sum_eval_shiftPoly_mem_span f a b n c (Nat.le_add_left 1 m)
    exact translate_mem_span_arithProg_zero hA₀_mem k
  let b' : Fin n → ℝ := fun j ↦ a * ((j.1 : ℝ) + (k : ℝ)) + b
  have hA_apply : ∀ (m : ℕ) (t : ℝ),
      A m t = translate (a * (k : ℝ) + b) f t +
        ∑ j : Fin n,
          MvPolynomial.eval c (shiftPoly n (m + 1) j) *
            translate (a * ((m + 1 : ℕ) : ℝ) + b' j) f t := by
    intro m t
    dsimp only [A, A₀]
    rw [translate_add_fun, translate_add, translate_sum, Pi.add_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [translate_smul, translate_add, Pi.smul_apply, smul_eq_mul]
    congr 2
    dsimp only [b']
    ring
  rcases exists_pow_bound_eval_shiftPoly n c with ⟨C, hC_pos, hC_bound⟩
  let S : Fin n → ℕ → ℝ := fun j ℓ ↦
    sSup ((fun u ↦ ‖translate (a * (ℓ : ℝ) + b' j) f u‖) '' Set.Icc α β)
  have hterm_lim : ∀ j : Fin n,
      Filter.Tendsto (fun m : ℕ ↦ C ^ (m + 1) * S j (m + 1)) Filter.atTop (nhds 0) :=
    fun j ↦ (tendsto_pow_mul_sSup_norm_translate_nat isCompact_Icc hf_decay ha (b' j) C).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hsum_lim : Filter.Tendsto
      (fun m : ℕ ↦ ∑ j : Fin n, C ^ (m + 1) * S j (m + 1)) Filter.atTop (nhds 0) :=
    tendsto_finset_sum_zero Finset.univ fun j _ ↦ hterm_lim j
  have hnat_cocompact : Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop (Filter.cocompact ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).mono_right atTop_le_cocompact
  have hbdd_all : ∀ᶠ m : ℕ in Filter.atTop, ∀ j : Fin n,
      BddAbove ((fun u ↦ ‖translate (a * ((m + 1 : ℕ) : ℝ) + b' j) f u‖) '' Set.Icc α β) := by
    rw [Filter.eventually_all]
    intro j
    exact (Filter.tendsto_add_atTop_nat 1).eventually
      (hnat_cocompact.eventually
        (eventually_bddAbove_norm_translate_image isCompact_Icc hf_decay ha (b' j)))
  refine ⟨A, hA_mem, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hbdd_all, Metric.tendsto_nhds.mp hsum_lim ε hε] with m hm_bdd hm_sum t ht
  rw [dist_eq_norm, hA_apply m t, sub_add_cancel_left, norm_neg]
  have hle_sum :
      ‖∑ j : Fin n,
          MvPolynomial.eval c (shiftPoly n (m + 1) j) *
            translate (a * ((m + 1 : ℕ) : ℝ) + b' j) f t‖ ≤
        ∑ j : Fin n, C ^ (m + 1) * S j (m + 1) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hC_bound (m + 1) (Nat.le_add_left 1 m) j)
      (le_csSup (hm_bdd j) ⟨t, ht, rfl⟩) (norm_nonneg _) (pow_nonneg hC_pos.le _)
  have hsum_lt : ∑ j : Fin n, C ^ (m + 1) * S j (m + 1) < ε :=
    (Real.le_norm_self _).trans_lt (by simpa only [dist_zero_right] using hm_sum)
  exact hle_sum.trans_lt hsum_lt

/-- For `a ≠ 0`, any continuous super-exponentially decaying `f : ℝ → ℂ`, and any nonzero
`F ∈ Submodule.span ℂ (translateSet f (arithProg a b))`, the closed `ℂ`-linear span of the `aℤ`-
translates of `F` in `C(Set.Icc α β, ℂ)` coincides with the closed `ℂ`-linear span of the
`(aℤ + b)`-translates of `f`. -/
theorem topologicalClosure_span_translateContinuousSet_arithProg_eq {a : ℝ} (ha : a ≠ 0)
    (b α β : ℝ) {f F : ℝ → ℂ} (hf_cont : Continuous f) (hf_decay : HasSuperExpDecay f)
    (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))) (hF_ne : F ≠ 0) :
    (Submodule.span ℂ
      (translateContinuousSet α β F (continuous_of_mem_span_translateSet hf_cont hF)
        (arithProg a 0))).topologicalClosure =
    (Submodule.span ℂ
      (translateContinuousSet α β f hf_cont (arithProg a b))).topologicalClosure := by
  let hF_cont : Continuous F := continuous_of_mem_span_translateSet hf_cont hF
  apply le_antisymm
  · refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    intro g hg
    rcases mem_translateContinuousSet_iff.mp hg with ⟨x, hx, rfl⟩
    rcases mem_arithProg_iff.mp hx with ⟨k, rfl⟩
    have hk : translate (a * (k : ℝ) + 0) F ∈
        Submodule.span ℂ (translateSet f (arithProg a b)) := by
      simpa only [add_zero] using translate_mem_span_arithProg hF k
    exact restrictContinuousMap_mem_span_translateSet α β hf_cont hk
      (Continuous.translate hF_cont _)
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.span ℂ
        (translateContinuousSet α β F hF_cont (arithProg a 0))).isClosed_topologicalClosure
    intro g hg
    rcases mem_translateContinuousSet_iff.mp hg with ⟨x, hx, rfl⟩
    rcases mem_arithProg_iff.mp hx with ⟨k, rfl⟩
    rcases exists_seq_mem_span_tendstoUniformlyOn_translate ha b α β hf_decay hF hF_ne k with
      ⟨A, hA_mem, hA_unif⟩
    exact restrictContinuousMap_mem_topologicalClosure_of_tendstoUniformlyOn hF_cont hA_mem
      (Continuous.translate hf_cont _) hA_unif

/-- For `a ≠ 0`, `1 ≤ p ≤ ∞`, any continuous super-exponentially decaying `f : ℝ → ℂ`, and any
nonzero `F ∈ Submodule.span ℂ (translateSet f (arithProg a b))`, the closed `ℂ`-linear span of the
`aℤ`-translates of `F` in `MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))`
coincides with the closed `ℂ`-linear span of the `(aℤ + b)`-translates of `f`. -/
theorem topologicalClosure_span_translateLpSet_arithProg_eq {a : ℝ} (ha : a ≠ 0) (b α β : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {f F : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_decay : HasSuperExpDecay f)
    (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))) (hF_ne : F ≠ 0) :
    (Submodule.span ℂ
      (translateLpSet α β p F (continuous_of_mem_span_translateSet hf_cont hF)
        (arithProg a 0))).topologicalClosure =
    (Submodule.span ℂ (translateLpSet α β p f hf_cont (arithProg a b))).topologicalClosure := by
  let hF_cont : Continuous F := continuous_of_mem_span_translateSet hf_cont hF
  apply le_antisymm
  · refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    intro v hv
    rcases mem_translateLpSet_iff.mp hv with ⟨x, hx, rfl⟩
    rcases mem_arithProg_iff.mp hx with ⟨k, rfl⟩
    have hk : translate (a * (k : ℝ) + 0) F ∈
        Submodule.span ℂ (translateSet f (arithProg a b)) := by
      simpa only [add_zero] using translate_mem_span_arithProg hF k
    exact restrictLp_mem_span_translateLpSet α β p hf_cont hk (Continuous.translate hF_cont _)
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.span ℂ
        (translateLpSet α β p F hF_cont (arithProg a 0))).isClosed_topologicalClosure
    intro v hv
    rcases mem_translateLpSet_iff.mp hv with ⟨x, hx, rfl⟩
    rcases mem_arithProg_iff.mp hx with ⟨k, rfl⟩
    rcases exists_seq_mem_span_tendstoUniformlyOn_translate ha b α β hf_decay hF hF_ne k with
      ⟨A, hA_mem, hA_unif⟩
    exact restrictLp_mem_topologicalClosure_of_tendstoUniformlyOn p hF_cont hA_mem
      (Continuous.translate hf_cont _) hA_unif

/-! ### 3. Unconditional completeness implications and equivalences -/

/-- If `a ≠ 0`, `f : ℝ → ℂ` is continuous with super-exponential decay, and `translateSet f
(arithProg a b)` is complete in `C(Set.Icc α β, ℂ)`, then `translateSet F (arithProg a 0)` is
complete in `C(Set.Icc α β, ℂ)` for every nonzero
`F ∈ Submodule.span ℂ (translateSet f (arithProg a b))`. -/
theorem isCompleteInContinuous_arithProg_of_mem_span_ne_zero {a : ℝ} (ha : a ≠ 0) {b α β : ℝ}
    {f F : ℝ → ℂ} {hf_cont : Continuous f} (hf_decay : HasSuperExpDecay f)
    (hcomp : IsCompleteInContinuous α β f hf_cont (arithProg a b))
    (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))) (hF_ne : F ≠ 0) :
    IsCompleteInContinuous α β F (continuous_of_mem_span_translateSet hf_cont hF)
      (arithProg a 0) := by
  rw [isCompleteInContinuous_iff] at hcomp ⊢
  rw [topologicalClosure_span_translateContinuousSet_arithProg_eq ha b α β hf_cont hf_decay hF
    hF_ne, hcomp]

/-- If `a ≠ 0`, `1 ≤ p ≤ ∞`, `f : ℝ → ℂ` is continuous with super-exponential decay, and
`translateSet f (arithProg a b)` is complete in
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))`, then
`translateSet F (arithProg a 0)` is complete in `Lp` for every nonzero
`F ∈ Submodule.span ℂ (translateSet f (arithProg a b))`. -/
theorem isCompleteInLp_arithProg_of_mem_span_ne_zero {a : ℝ} (ha : a ≠ 0) {b α β : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f F : ℝ → ℂ} {hf_cont : Continuous f}
    (hf_decay : HasSuperExpDecay f)
    (hcomp : IsCompleteInLp α β p f hf_cont (arithProg a b))
    (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))) (hF_ne : F ≠ 0) :
    IsCompleteInLp α β p F (continuous_of_mem_span_translateSet hf_cont hF) (arithProg a 0) := by
  rw [isCompleteInLp_iff] at hcomp ⊢
  rw [topologicalClosure_span_translateLpSet_arithProg_eq ha b α β p hf_cont hf_decay hF hF_ne,
    hcomp]

private lemma translate_mem_span_arithProg_self (a b : ℝ) (f : ℝ → ℂ) :
    translate b f ∈ Submodule.span ℂ (translateSet f (arithProg a b)) :=
  Submodule.subset_span (translate_mem_translateSet (mem_arithProg_self a b))

private lemma translateContinuousSet_translate_arithProg_zero (α β a b : ℝ) {f : ℝ → ℂ}
    (hf : Continuous f) (hFb : Continuous (translate b f)) :
    translateContinuousSet α β (translate b f) hFb (arithProg a 0) =
      translateContinuousSet α β f hf (arithProg a b) := by
  ext g
  simp only [mem_translateContinuousSet_iff, mem_arithProg_iff]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨a * (k : ℝ) + b, ⟨k, rfl⟩, ?_⟩
    ext t
    simp [translate_add]
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨a * (k : ℝ) + 0, ⟨k, rfl⟩, ?_⟩
    ext t
    simp [translate_add]

private lemma translateLpSet_translate_arithProg_zero (α β a b : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {f : ℝ → ℂ} (hf : Continuous f) (hFb : Continuous (translate b f)) :
    translateLpSet α β p (translate b f) hFb (arithProg a 0) =
      translateLpSet α β p f hf (arithProg a b) := by
  rw [translateLpSet_def, translateLpSet_def,
    translateContinuousSet_translate_arithProg_zero α β a b hf hFb]

/-- Unconditional equivalence in `C(Set.Icc α β, ℂ)`: for any continuous `f : ℝ → ℂ` and any
`a b α β : ℝ`, completeness of `translateSet f (arithProg a b)` holds if and only if there exists
`F ∈ Submodule.span ℂ (translateSet f (arithProg a b))` such that `translateSet F (arithProg a 0)`
is complete. -/
theorem isCompleteInContinuous_arithProg_iff_exists_mem_span {a b α β : ℝ} {f : ℝ → ℂ}
    {hf_cont : Continuous f} :
    IsCompleteInContinuous α β f hf_cont (arithProg a b) ↔
      ∃ (F : ℝ → ℂ) (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))),
        IsCompleteInContinuous α β F (continuous_of_mem_span_translateSet hf_cont hF)
          (arithProg a 0) := by
  constructor
  · intro hcomp
    refine ⟨translate b f, translate_mem_span_arithProg_self a b f, ?_⟩
    rw [isCompleteInContinuous_iff,
      translateContinuousSet_translate_arithProg_zero α β a b hf_cont]
    exact isCompleteInContinuous_iff.mp hcomp
  · rintro ⟨F, hF, hcomp⟩
    exact IsCompleteInContinuous.of_mem_span_arithProg hF hcomp

/-- Unconditional equivalence in
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))`: for `1 ≤ p ≤ ∞`, any
continuous `f : ℝ → ℂ`, and any `a b α β : ℝ`, completeness of `translateSet f (arithProg a b)`
holds if and only if there exists `F ∈ Submodule.span ℂ (translateSet f (arithProg a b))` such that
`translateSet F (arithProg a 0)` is complete. -/
theorem isCompleteInLp_arithProg_iff_exists_mem_span {a b α β : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℝ → ℂ} {hf_cont : Continuous f} :
    IsCompleteInLp α β p f hf_cont (arithProg a b) ↔
      ∃ (F : ℝ → ℂ) (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))),
        IsCompleteInLp α β p F (continuous_of_mem_span_translateSet hf_cont hF)
          (arithProg a 0) := by
  constructor
  · intro hcomp
    refine ⟨translate b f, translate_mem_span_arithProg_self a b f, ?_⟩
    rw [isCompleteInLp_iff, translateLpSet_translate_arithProg_zero α β a b p hf_cont]
    exact isCompleteInLp_iff.mp hcomp
  · rintro ⟨F, hF, hcomp⟩
    exact IsCompleteInLp.of_mem_span_arithProg hF hcomp

/-! ### 4. Repaired three-way equivalences for nonzero generators -/

/-- Three-way equivalence of completeness in `C(Set.Icc α β, ℂ)` along an arithmetic progression
`arithProg a b` (`a ≠ 0`) for any nonzero continuous function `f : ℝ → ℂ` with super-exponential
decay: completeness of `translateSet f (arithProg a b)` is equivalent both to completeness of
`translateSet F (arithProg a 0)` for some `F ∈ Submodule.span ℂ (translateSet f (arithProg a b))`
and to completeness of `translateSet F (arithProg a 0)` for every nonzero
`F ∈ Submodule.span ℂ (translateSet f (arithProg a b))`. -/
theorem arithProg_completeness_continuous_tfae {a : ℝ} (ha : a ≠ 0) (b α β : ℝ) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf_decay : HasSuperExpDecay f) (hf_ne : f ≠ 0) :
    List.TFAE
      [ IsCompleteInContinuous α β f hf_cont (arithProg a b),
        ∃ (F : ℝ → ℂ) (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))),
          IsCompleteInContinuous α β F (continuous_of_mem_span_translateSet hf_cont hF)
            (arithProg a 0),
        ∀ (F : ℝ → ℂ) (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))),
          F ≠ 0 →
          IsCompleteInContinuous α β F (continuous_of_mem_span_translateSet hf_cont hF)
            (arithProg a 0) ] := by
  refine List.tfae_of_forall (b := IsCompleteInContinuous α β f hf_cont (arithProg a b)) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact Iff.rfl
  · exact isCompleteInContinuous_arithProg_iff_exists_mem_span.symm
  · constructor
    · intro hforall
      have hFb_mem : translate b f ∈ Submodule.span ℂ (translateSet f (arithProg a b)) :=
        translate_mem_span_arithProg_self a b f
      have hFb_ne : translate b f ≠ 0 := mt translate_eq_zero_iff.mp hf_ne
      exact IsCompleteInContinuous.of_mem_span_arithProg hFb_mem
        (hforall (translate b f) hFb_mem hFb_ne)
    · intro hcomp F hF hF_ne
      exact isCompleteInContinuous_arithProg_of_mem_span_ne_zero ha hf_decay hcomp hF hF_ne

/-- Three-way equivalence of completeness in
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))` (`1 ≤ p ≤ ∞`) along an
arithmetic progression `arithProg a b` (`a ≠ 0`) for any nonzero continuous function `f : ℝ → ℂ`
with super-exponential decay. -/
theorem arithProg_completeness_lp_tfae {a : ℝ} (ha : a ≠ 0) (b α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf_decay : HasSuperExpDecay f) (hf_ne : f ≠ 0) :
    List.TFAE
      [ IsCompleteInLp α β p f hf_cont (arithProg a b),
        ∃ (F : ℝ → ℂ) (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))),
          IsCompleteInLp α β p F (continuous_of_mem_span_translateSet hf_cont hF)
            (arithProg a 0),
        ∀ (F : ℝ → ℂ) (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))),
          F ≠ 0 →
          IsCompleteInLp α β p F (continuous_of_mem_span_translateSet hf_cont hF)
            (arithProg a 0) ] := by
  refine List.tfae_of_forall (b := IsCompleteInLp α β p f hf_cont (arithProg a b)) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact Iff.rfl
  · exact isCompleteInLp_arithProg_iff_exists_mem_span.symm
  · constructor
    · intro hforall
      have hFb_mem : translate b f ∈ Submodule.span ℂ (translateSet f (arithProg a b)) :=
        translate_mem_span_arithProg_self a b f
      have hFb_ne : translate b f ≠ 0 := mt translate_eq_zero_iff.mp hf_ne
      exact IsCompleteInLp.of_mem_span_arithProg hFb_mem (hforall (translate b f) hFb_mem hFb_ne)
    · intro hcomp F hF hF_ne
      exact isCompleteInLp_arithProg_of_mem_span_ne_zero ha hf_decay hcomp hF hF_ne

/-- Specialization of the three-way arithmetic-progression completeness equivalence in
`C(Set.Icc α β, ℂ)` to nonzero polynomial-Gaussian products `polyGaussian q c` (`q ≠ 0`,
`c > 0`). -/
theorem arithProg_completeness_polyGaussian_continuous_tfae {a : ℝ} (ha : a ≠ 0) (b α β : ℝ)
    {q : Polynomial ℂ} (hq : q ≠ 0) {c : ℝ} (hc : 0 < c) :
    List.TFAE
      [ IsCompleteInContinuous α β (polyGaussian q c) (continuous_polyGaussian q c)
          (arithProg a b),
        ∃ (F : ℝ → ℂ)
          (hF : F ∈ Submodule.span ℂ (translateSet (polyGaussian q c) (arithProg a b))),
          IsCompleteInContinuous α β F
            (continuous_of_mem_span_translateSet (continuous_polyGaussian q c) hF)
            (arithProg a 0),
        ∀ (F : ℝ → ℂ)
          (hF : F ∈ Submodule.span ℂ (translateSet (polyGaussian q c) (arithProg a b))),
          F ≠ 0 →
          IsCompleteInContinuous α β F
            (continuous_of_mem_span_translateSet (continuous_polyGaussian q c) hF)
            (arithProg a 0) ] :=
  arithProg_completeness_continuous_tfae ha b α β (continuous_polyGaussian q c)
    (hasSuperExpDecay_polyGaussian hc q) (polyGaussian_ne_zero hq c)

/-- Specialization of the three-way arithmetic-progression completeness equivalence in
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))` (`1 ≤ p ≤ ∞`) to nonzero
polynomial-Gaussian products `polyGaussian q c` (`q ≠ 0`, `c > 0`). -/
theorem arithProg_completeness_polyGaussian_lp_tfae {a : ℝ} (ha : a ≠ 0) (b α β : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : Polynomial ℂ} (hq : q ≠ 0) {c : ℝ} (hc : 0 < c) :
    List.TFAE
      [ IsCompleteInLp α β p (polyGaussian q c) (continuous_polyGaussian q c) (arithProg a b),
        ∃ (F : ℝ → ℂ)
          (hF : F ∈ Submodule.span ℂ (translateSet (polyGaussian q c) (arithProg a b))),
          IsCompleteInLp α β p F
            (continuous_of_mem_span_translateSet (continuous_polyGaussian q c) hF)
            (arithProg a 0),
        ∀ (F : ℝ → ℂ)
          (hF : F ∈ Submodule.span ℂ (translateSet (polyGaussian q c) (arithProg a b))),
          F ≠ 0 →
          IsCompleteInLp α β p F
            (continuous_of_mem_span_translateSet (continuous_polyGaussian q c) hF)
            (arithProg a 0) ] :=
  arithProg_completeness_lp_tfae ha b α β p (continuous_polyGaussian q c)
    (hasSuperExpDecay_polyGaussian hc q) (polyGaussian_ne_zero hq c)

/-! ### 5. Zero-generator counterexamples to unguarded `(3) ⟹ (1)` and `(3) ⟹ (2)` -/

private lemma eq_zero_of_mem_span_translateSet_zero {Λ : Set ℝ} {F : ℝ → ℂ}
    (hF : F ∈ Submodule.span ℂ (translateSet 0 Λ)) : F = 0 := by
  induction hF using Submodule.span_induction with
  | mem u hu =>
    rcases mem_translateSet_iff.mp hu with ⟨x, _, rfl⟩
    exact translate_zero_fun x
  | zero =>
    rfl
  | add _ _ _ _ ih₁ ih₂ =>
    rw [ih₁, ih₂, add_zero]
  | smul c _ _ ih =>
    rw [ih, smul_zero]

/-- On `Set.Icc 0 1` with `a = 1` and `b = 0`, the zero function `f = 0` is continuous and has
super-exponential decay, and vacuously every nonzero `F ∈ Submodule.span ℂ (translateSet 0
(arithProg 1 0))` generates a complete `ℤ`-system in `C(Set.Icc 0 1, ℂ)`, whereas neither
`translateSet 0 (arithProg 1 0)` nor `translateSet F (arithProg 1 0)` for any `F` in its span is
complete in `C(Set.Icc 0 1, ℂ)`. -/
theorem counterexample_zero_arithProg_continuous :
    Continuous (0 : ℝ → ℂ) ∧
    HasSuperExpDecay (0 : ℝ → ℂ) ∧
    (∀ (F : ℝ → ℂ) (hF : F ∈ Submodule.span ℂ (translateSet 0 (arithProg 1 0))),
      F ≠ 0 →
      IsCompleteInContinuous 0 1 F (continuous_of_mem_span_translateSet continuous_zero hF)
        (arithProg 1 0)) ∧
    ¬ IsCompleteInContinuous 0 1 0 continuous_zero (arithProg 1 0) ∧
    ¬ ∃ (F : ℝ → ℂ) (hF : F ∈ Submodule.span ℂ (translateSet 0 (arithProg 1 0))),
        IsCompleteInContinuous 0 1 F (continuous_of_mem_span_translateSet continuous_zero hF)
          (arithProg 1 0) := by
  have hnot_comp : ¬ IsCompleteInContinuous 0 1 0 continuous_zero (arithProg 1 0) := by
    intro hcomp
    rcases isCompleteInContinuous_iff_forall_approx.mp hcomp
        (ContinuousMap.const (Set.Icc (0 : ℝ) 1) (1 : ℂ)) (1 / 2) (by positivity) with
      ⟨h, hh, hbound⟩
    have hh0 : h = 0 := eq_zero_of_mem_span_translateSet_zero hh
    have ht := hbound ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    rw [hh0, ContinuousMap.const_apply, Pi.zero_apply, sub_zero, norm_one] at ht
    linarith
  refine ⟨continuous_zero, hasSuperExpDecay_zero, ?_, hnot_comp, ?_⟩
  · intro F hF hF_ne
    exact (hF_ne (eq_zero_of_mem_span_translateSet_zero hF)).elim
  · exact mt isCompleteInContinuous_arithProg_iff_exists_mem_span.mpr hnot_comp

/-- On `Set.Icc 0 1` with `a = 1`, `b = 0`, and `1 ≤ p ≤ ∞`, the zero function `f = 0` is
continuous and has super-exponential decay, and vacuously every nonzero
`F ∈ Submodule.span ℂ (translateSet 0 (arithProg 1 0))` generates a complete `ℤ`-system in
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc 0 1))`, whereas neither
`translateSet 0 (arithProg 1 0)` nor `translateSet F (arithProg 1 0)` for any `F` in its span is
complete in `Lp`. -/
theorem counterexample_zero_arithProg_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (0 : ℝ → ℂ) ∧
    HasSuperExpDecay (0 : ℝ → ℂ) ∧
    (∀ (F : ℝ → ℂ) (hF : F ∈ Submodule.span ℂ (translateSet 0 (arithProg 1 0))),
      F ≠ 0 →
      IsCompleteInLp 0 1 p F (continuous_of_mem_span_translateSet continuous_zero hF)
        (arithProg 1 0)) ∧
    ¬ IsCompleteInLp 0 1 p 0 continuous_zero (arithProg 1 0) ∧
    ¬ ∃ (F : ℝ → ℂ) (hF : F ∈ Submodule.span ℂ (translateSet 0 (arithProg 1 0))),
        IsCompleteInLp 0 1 p F (continuous_of_mem_span_translateSet continuous_zero hF)
          (arithProg 1 0) := by
  have hnot_comp : ¬ IsCompleteInLp 0 1 p 0 continuous_zero (arithProg 1 0) := by
    intro hcomp
    let E := MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
    have hrest_zero : ∀ (g : ℝ → ℂ) (hg : Continuous g), g = 0 → restrictLp 0 1 p hg = 0 := by
      rintro _ hg rfl
      exact restrictLp_zero 0 1 p hg
    have hspan_bot :
        Submodule.span ℂ (translateLpSet 0 1 p 0 continuous_zero (arithProg 1 0)) = ⊥ := by
      refine eq_bot_iff.mpr (Submodule.span_le.mpr ?_)
      intro v hv
      rcases mem_translateLpSet_iff.mp hv with ⟨x, _, rfl⟩
      exact (Submodule.mem_bot ℂ).mpr (hrest_zero _ _ (translate_zero_fun x))
    have hbot_closed : IsClosed (((⊥ : Submodule ℂ E) : Set E)) := by
      simpa only [Submodule.bot_coe] using isClosed_singleton
    have hclos_bot :
        (Submodule.span ℂ
          (translateLpSet 0 1 p 0 continuous_zero (arithProg 1 0))).topologicalClosure = ⊥ := by
      rw [hspan_bot]
      exact hbot_closed.submodule_topologicalClosure_eq
    have htop_eq_bot : (⊤ : Submodule ℂ E) = ⊥ := by
      rw [← isCompleteInLp_iff.mp hcomp, hclos_bot]
    let oneLp : E := restrictLp 0 1 p (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℂ))
    have hone_zero : oneLp = 0 := (Submodule.mem_bot ℂ).mp (htop_eq_bot ▸ Submodule.mem_top)
    have hae_one :
        (oneLp : ℝ → ℂ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
          fun _ : ℝ ↦ (1 : ℂ) :=
      coeFn_restrictLp 0 1 p continuous_const
    have hae_zero :
        (oneLp : ℝ → ℂ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
          (0 : ℝ → ℂ) := by
      rw [hone_zero]
      exact MeasureTheory.Lp.coeFn_zero ℂ p _
    have hae_false : ∀ᵐ _ ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), False :=
      (hae_one.symm.trans hae_zero).mono fun _ h ↦ one_ne_zero h
    have hvol_zero :
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 0 := by
      rw [MeasureTheory.ae_iff] at hae_false
      simpa only [not_false_eq_true, Set.ofPred_true] using hae_false
    rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc] at hvol_zero
    norm_num at hvol_zero
  refine ⟨continuous_zero, hasSuperExpDecay_zero, ?_, hnot_comp, ?_⟩
  · intro F hF hF_ne
    exact (hF_ne (eq_zero_of_mem_span_translateSet_zero hF)).elim
  · exact mt isCompleteInLp_arithProg_iff_exists_mem_span.mpr hnot_comp

end TranslateCompleteness
