module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mauras, Divyarthi Mohan, Rebecca
   Reiffenhäuser, "Optimal Stopping with Interdependent Values", arXiv:2404.06293,
   https://arxiv.org/abs/2404.06293. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2404_06293.Defs
public import Papers.arxiv_2404_06293.ProphetHardness
public import Papers.arxiv_2404_06293.ProphetMyopic
public import Papers.arxiv_2404_06293.SecretaryAlgo
public import Papers.arxiv_2404_06293.SecretaryCore
public import Papers.arxiv_2404_06293.SecretaryDummy
public import Papers.arxiv_2404_06293.SecretaryMechanism
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secretary Model: 4-Approximation Under Submodular Valuations and Joint Non-Vacuity Witnesses

Lemma 5 (`lem:submodular-bound`), Algorithm 5 (`algo:secretary_sos`), and Theorem 6
(`thm:sos-4approx`) from Appendix A (`main.tex:725-805`) of Simon Mauras, Divyarthi Mohan, and
Rebecca Reiffenhäuser, *Optimal Stopping with Interdependent Values* (`arXiv:2404.06293`), together
with concrete non-degenerate interdependent joint non-vacuity witnesses for the main prophet and
secretary theorems.

## Main definitions

- `secretarySubmodularCutoff`: sampling-phase cutoff `⌊n / 2⌋` of Algorithm 5 (`main.tex:749,775`).

## Main results

- `submodular_uniform_subset_expectation`: Lemma 5 (`lem:submodular-bound`, `main.tex:737-742`),
  proving `(k / n) * v(s) ≤ E_{|A| = k}[v(s_A)]` for every submodular valuation `v` and `k ≤ n`.
- `secretarySubmodularAlgo_four_competitive`: Theorem 6 (`thm:sos-4approx`, `main.tex:758-805`),
  proving an exact non-asymptotic `4`-approximation `(1 / 4) * OPT ≤ E[ALG_myopic]` for every
  `n ≥ 1`, with farsighted corollary `secretarySubmodularAlgo_farsighted_four_competitive`.
- `witness_prophet_theorems_nonvacuous` and `witness_secretary_theorems_nonvacuous`: joint
  non-vacuity witnesses on a concrete non-degenerate 3-agent interdependent valuation profile.
-/

public section

namespace Papers.arxiv_2404_06293

open scoped NNReal

/-! ### Lemma 5: Uniform subset expectation bound for submodular valuations -/

/-- **Lemma 5 (`lem:submodular-bound`, `main.tex:737-742`)**: for every `n ≥ 1`, `k ≤ n`,
submodular valuation `v` over `Fin n`, and signal profile `s`, the expected value of `v(s_A)`
over a uniformly random `k`-element subset `A ⊆ Fin n` is at least `(k / n) * v(s)`. -/
public theorem submodular_uniform_subset_expectation {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hkn : k ≤ n)
    {v : Valuation (Fin n)} (hsubmod : IsSubmodular v) (s : SignalProfile (Fin n)) :
    ((k : ℝ) / (n : ℝ)) * (v s : ℝ) ≤
      uniformSubsetExpect Finset.univ k (fun A ↦ (v (restrictSignal s A) : ℝ)) := by
  classical
  let E : ℕ → ℝ := fun j ↦
    uniformPermExpect fun σ : Equiv.Perm (Fin n) ↦ (v (restrictSignal s (arrivedPrefix σ j)) : ℝ)
  have hE_eq : ∀ j ≤ n,
      E j = uniformSubsetExpect Finset.univ j (fun A ↦ (v (restrictSignal s A) : ℝ)) := by
    intro j hj
    cases j with
    | zero =>
      simp only [E, arrivedPrefix_zero, uniformPermExpect_const, uniformSubsetExpect_eq]
      simp [Finset.powersetCard_zero]
    | succ j =>
      let t : Fin n := ⟨j, by omega⟩
      have hpre : ∀ σ : Equiv.Perm (Fin n), arrivedPrefix σ (j + 1) = arrivedSet σ t := fun σ ↦
        (arrivedSet_eq_arrivedPrefix σ t).symm
      simp only [E, hpre]
      exact uniformEquivExpect_arrivedSet (Fintype.card_fin n) t
        (fun A ↦ (v (restrictSignal s A) : ℝ))
  have hEn : E n = (v s : ℝ) := by
    simp only [E, arrivedPrefix_self, restrictSignal_univ]
    exact uniformPermExpect_const (v s : ℝ)
  have hE0_nn : 0 ≤ E 0 := uniformEquivExpect_nonneg fun _ ↦ NNReal.coe_nonneg _
  -- Average marginal increments `Δ j = E (j + 1) - E j` are non-increasing in `j`.
  let Δ : ℕ → ℝ := fun j ↦ E (j + 1) - E j
  have hΔ_step : ∀ j : ℕ, j + 1 < n → Δ (j + 1) ≤ Δ j := by
    intro j hj
    let p0 : Fin n := ⟨j, by omega⟩
    let p1 : Fin n := ⟨j + 1, by omega⟩
    let τ : Equiv.Perm (Fin n) := Equiv.swap p0 p1
    have hp01 : p0 ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
    have hΔ_eq : ∀ m : ℕ, Δ m =
        (∑ σ : Equiv.Perm (Fin n),
          ((v (restrictSignal s (arrivedPrefix σ (m + 1))) : ℝ) -
            (v (restrictSignal s (arrivedPrefix σ m)) : ℝ))) / (Nat.factorial n : ℝ) := fun m ↦ by
      dsimp only [Δ, E]
      rw [uniformPermExpect_eq, uniformPermExpect_eq, ← sub_div, Finset.sum_sub_distrib]
    rw [hΔ_eq (j + 1), hΔ_eq j]
    have hfac_nn : (0 : ℝ) ≤ (Nat.factorial n : ℝ) := Nat.cast_nonneg _
    refine div_le_div_of_nonneg_right ?_ hfac_nn
    have hreidx :
        ∑ σ : Equiv.Perm (Fin n),
          ((v (restrictSignal s (arrivedPrefix σ (j + 1))) : ℝ) -
            (v (restrictSignal s (arrivedPrefix σ j)) : ℝ)) =
        ∑ σ : Equiv.Perm (Fin n),
          ((v (restrictSignal s (arrivedPrefix (σ * τ) (j + 1))) : ℝ) -
            (v (restrictSignal s (arrivedPrefix (σ * τ) j)) : ℝ)) := by
      exact (Equiv.sum_comp (Equiv.mulRight τ) fun σ : Equiv.Perm (Fin n) ↦
        (v (restrictSignal s (arrivedPrefix σ (j + 1))) : ℝ) -
          (v (restrictSignal s (arrivedPrefix σ j)) : ℝ)).symm
    rw [hreidx]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    let a : Fin n := σ p1
    let A : Finset (Fin n) := arrivedPrefix σ j
    let B : Finset (Fin n) := arrivedPrefix σ (j + 1)
    have hAB : A ⊆ B := by
      intro x hx
      rw [mem_arrivedPrefix] at hx ⊢
      omega
    have haB : a ∉ B := by
      rw [mem_arrivedPrefix]
      simp [a, p1]
    have haA : a ∉ A := fun h ↦ haB (hAB h)
    have hB_ins : arrivedPrefix σ (j + 2) = insert a B := by
      ext x
      simp only [B, a, Finset.mem_insert, mem_arrivedPrefix]
      constructor
      · intro hx
        by_cases h1 : (σ.symm x).val = j + 1
        · left
          have heq : σ.symm x = p1 := Fin.ext h1
          rw [← heq, σ.apply_symm_apply]
        · right; omega
      · rintro (rfl | hx)
        · simp [p1]
        · omega
    have hsymm : ∀ x : Fin n, (σ * τ).symm x = τ (σ.symm x) := fun x ↦ by
      apply (σ * τ).injective
      simp [Equiv.Perm.mul_apply, τ]
    have hτA : arrivedPrefix (σ * τ) j = A := by
      ext x
      simp only [A, mem_arrivedPrefix, hsymm, τ]
      by_cases h0 : σ.symm x = p0
      · rw [h0]; simp [p0, p1]
      · by_cases h1 : σ.symm x = p1
        · rw [h1]; simp [p0, p1]
        · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
    have hτA_ins : arrivedPrefix (σ * τ) (j + 1) = insert a A := by
      ext x
      simp only [A, a, Finset.mem_insert, mem_arrivedPrefix, hsymm, τ]
      by_cases h0 : σ.symm x = p0
      · rw [h0]
        have hne : σ p0 ≠ σ p1 := fun h ↦ hp01 (σ.injective h)
        have hne' : x ≠ σ p1 := by rw [← σ.apply_symm_apply x, h0]; exact hne
        simp [p0, p1, hne']
      · by_cases h1 : σ.symm x = p1
        · rw [h1]
          have heq : x = σ p1 := by rw [← σ.apply_symm_apply x, h1]
          simp [p0, p1, heq]
        · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
          have hne' : x ≠ σ p1 := fun h ↦ h1 (by rw [h, Equiv.symm_apply_apply])
          have hvalne : (σ.symm x).val ≠ j := fun hv ↦ h0 (Fin.ext hv)
          simp only [hne', false_or]
          omega
    let sHi : SignalProfile (Fin n) := restrictSignal s (insert a B)
    let sLo : SignalProfile (Fin n) := restrictSignal s A
    have hle : sLo ≤ sHi := by
      intro x
      by_cases hxA : x ∈ A
      · have hxB : x ∈ insert a B := Finset.mem_insert_of_mem (hAB hxA)
        simp [sLo, sHi, hxA, hxB]
      · simp [sLo, hxA]
    have hupdHi : Function.update sHi a (sLo a) = restrictSignal s B := by
      ext x
      by_cases hxa : x = a
      · subst hxa; simp [sLo, haA, haB]
      · simp [sHi, hxa, restrictSignal_apply]
    have hupdLo : Function.update sLo a (sHi a) = restrictSignal s (insert a A) := by
      ext x
      by_cases hxa : x = a
      · subst hxa; simp [sHi]
      · simp [sLo, hxa, restrictSignal_apply]
    have hsub := hsubmod a sHi sLo hle
    rw [hupdHi, hupdLo] at hsub
    simpa only [hB_ins, hτA_ins, hτA, sHi, sLo] using hsub
  have hΔ_anti : ∀ {i j : ℕ}, i ≤ j → j < n → Δ j ≤ Δ i := by
    intro i j hij hjn
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hΔ_step m (by omega)).trans (ih (by omega))
  -- Compare `n * ∑_{i < k} Δ i` and `k * ∑_{j < n} Δ j`.
  have hsum_split : ∑ j ∈ Finset.range n, Δ j =
      (∑ i ∈ Finset.range k, Δ i) + ∑ j ∈ Finset.Ico k n, Δ j := by
    have hun : Finset.range n = Finset.range k ∪ Finset.Ico k n := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range k) (Finset.Ico k n) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hun, Finset.sum_union hdisj]
  have hdiff_nn : 0 ≤ ((n - k : ℕ) : ℝ) * (∑ i ∈ Finset.range k, Δ i) -
      (k : ℝ) * (∑ j ∈ Finset.Ico k n, Δ j) := by
    have h1 : ((n - k : ℕ) : ℝ) * (∑ i ∈ Finset.range k, Δ i) =
        ∑ i ∈ Finset.range k, ∑ _j ∈ Finset.Ico k n, Δ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have h2 : (k : ℝ) * (∑ j ∈ Finset.Ico k n, Δ j) =
        ∑ _i ∈ Finset.range k, ∑ j ∈ Finset.Ico k n, Δ j := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j hj ↦ ?_
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico] at hj
    exact sub_nonneg.mpr (hΔ_anti (by omega) hj.2)
  have htel_k : ∑ i ∈ Finset.range k, Δ i = E k - E 0 := Finset.sum_range_sub E k
  have htel_n : ∑ j ∈ Finset.range n, Δ j = E n - E 0 := Finset.sum_range_sub E n
  have hnkR : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  have hk_le_nR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hmul : (k : ℝ) * (E n - E 0) ≤ (n : ℝ) * (E k - E 0) := by
    rw [← htel_k, ← htel_n, hsum_split]
    rw [hnkR] at hdiff_nn
    linarith only [hdiff_nn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hEk_bound : (k : ℝ) * (v s : ℝ) ≤ (n : ℝ) * E k := by
    have hE0_cmp : (k : ℝ) * E 0 ≤ (n : ℝ) * E 0 := mul_le_mul_of_nonneg_right hk_le_nR hE0_nn
    rw [hEn] at hmul
    linarith only [hmul, hE0_cmp]
  rw [← hE_eq k hkn, div_mul_eq_mul_div, div_le_iff₀ hn_pos]
  linarith only [hEk_bound]

/-! ### Algorithm 5 and Theorem 6: Exact 4-approximation for every `n ≥ 1` -/

/-- Sampling-phase cutoff `⌊n / 2⌋` of Algorithm 5 (`algo:secretary_sos`, `main.tex:749,775`). -/
public def secretarySubmodularCutoff (n : ℕ) : ℕ :=
  n / 2

/-- Submodular lower bound on `alphaSeq` (`main.tex:799-800`): for `n ≥ 2`, `1 ≤ m ≤ n`, and
submodular `v aStar`, `((m - 1) / (n - 1)) * v_{a⋆}(s) ≤ α_m`. -/
public theorem alphaSeq_ge_of_submodular {n : ℕ} (hn : 2 ≤ n) {v : Fin n → Valuation (Fin n)}
    (aStar : Fin n) (hsubmod : IsSubmodular (v aStar)) (s : SignalProfile (Fin n))
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (((m - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (v aStar s : ℝ) ≤ alphaSeq v s aStar m := by
  classical
  -- Transport `v aStar` to `Fin (n - 1)` by fixing coordinate `aStar` at `s aStar`.
  let U : Finset (Fin n) := Finset.univ.erase aStar
  have hUcard : U.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ aStar), Finset.card_univ, Fintype.card_fin]
  have hcard_sub : Fintype.card {a : Fin n // a ≠ aStar} = n - 1 := by
    have h1 : Fintype.card {a : Fin n // a ≠ aStar} = U.card := by
      rw [Fintype.card_subtype]
      congr 1; ext a; simp [U]
    exact h1.trans hUcard
  let e : Fin (n - 1) ≃ {a : Fin n // a ≠ aStar} :=
    (Fintype.equivFinOfCardEq hcard_sub).symm
  let extend : SignalProfile (Fin (n - 1)) → SignalProfile (Fin n) :=
    fun t x ↦ if hx : x = aStar then s aStar else t (e.symm ⟨x, hx⟩)
  let w : Valuation (Fin (n - 1)) := fun t ↦ v aStar (extend t)
  let s' : SignalProfile (Fin (n - 1)) := fun i ↦ s (e i).1
  have hext_s' : extend s' = s := by
    ext x
    by_cases hx : x = aStar
    · subst hx; simp [extend]
    · simp only [extend, hx, ↓reduceDIte, s']
      have h1 : (e (e.symm ⟨x, hx⟩)).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      rw [h1]
  have hext_update : ∀ (t : SignalProfile (Fin (n - 1))) (i : Fin (n - 1)) (z : ℝ≥0),
      extend (Function.update t i z) = Function.update (extend t) (e i).1 z := by
    intro t i z
    ext x
    by_cases hx : x = aStar
    · subst hx
      have hne : x ≠ (e i).1 := (e i).2.symm
      simp [extend, hne]
    · by_cases hxi : x = (e i).1
      · subst hxi
        have hsymm : e.symm ⟨(e i).1, hx⟩ = i := e.symm_apply_apply i
        simp [extend, hx, hsymm]
      · have hsymm_ne : e.symm ⟨x, hx⟩ ≠ i := fun h ↦ hxi (by
          have := congrArg (fun k ↦ (e k).1) h
          simpa using this)
        simp [extend, hx, hxi, hsymm_ne]
  have hw_submod : IsSubmodular w := by
    intro i t t' hle
    have hext_le : extend t' ≤ extend t := fun x ↦ by
      by_cases hx : x = aStar
      · simp [extend, hx]
      · simp only [extend, hx, ↓reduceDIte]; exact hle _
    have hstep := hsubmod (e i).1 (extend t) (extend t') hext_le
    have hti : extend t (e i).1 = t i := by
      simp only [extend, (e i).2, ↓reduceDIte]
      rw [e.symm_apply_apply]
    have ht'i : extend t' (e i).1 = t' i := by
      simp only [extend, (e i).2, ↓reduceDIte]
      rw [e.symm_apply_apply]
    simpa only [w, hext_update, hti, ht'i] using hstep
  have hlem5 := submodular_uniform_subset_expectation (show 1 ≤ n - 1 by omega)
    (show m - 1 ≤ n - 1 by omega) hw_submod s'
  have hws' : w s' = v aStar s := by simp [w, hext_s']
  rw [hws'] at hlem5
  -- Match the `Fin (n - 1)` subset expectation with `alphaSeq v s aStar m`.
  have hmatch :
      uniformSubsetExpect (Finset.univ : Finset (Fin (n - 1))) (m - 1)
        (fun A ↦ (w (restrictSignal s' A) : ℝ)) =
      alphaSeq v s aStar m := by
    rw [alphaSeq_eq, uniformSubsetExpect_eq, uniformSubsetExpect_eq]
    have hcard_eq : (Finset.univ : Finset (Fin (n - 1))).card = U.card := by
      rw [Finset.card_univ, Fintype.card_fin, hUcard]
    rw [hcard_eq]
    congr 1
    refine Finset.sum_bij (fun A _ ↦ A.image fun i ↦ (e i).1) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_powersetCard] at hA ⊢
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨(e i).2, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injective _ fun i₁ i₂ h ↦ e.injective (Subtype.ext h), hA.2]
    · intro A₁ _ A₂ _ heq
      ext i
      have h1 : (e i).1 ∈ A₁.image (fun j ↦ (e j).1) ↔ (e i).1 ∈ A₂.image (fun j ↦ (e j).1) := by
        rw [heq]
      simp only [Finset.mem_image] at h1
      constructor
      · intro hi
        rcases h1.mp ⟨i, hi, rfl⟩ with ⟨j, hj, hjeq⟩
        have : j = i := e.injective (Subtype.ext hjeq)
        exact this ▸ hj
      · intro hi
        rcases h1.mpr ⟨i, hi, rfl⟩ with ⟨j, hj, hjeq⟩
        have : j = i := e.injective (Subtype.ext hjeq)
        exact this ▸ hj
    · intro X hX
      rw [Finset.mem_powersetCard] at hX
      let A : Finset (Fin (n - 1)) := Finset.univ.filter fun i ↦ (e i).1 ∈ X
      have himg : A.image (fun i ↦ (e i).1) = X := by
        ext x
        simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          have hne : x ≠ aStar := (Finset.mem_erase.mp (hX.1 hx)).1
          refine ⟨e.symm ⟨x, hne⟩, ?_, congrArg Subtype.val (e.apply_symm_apply ⟨x, hne⟩)⟩
          simpa [congrArg Subtype.val (e.apply_symm_apply ⟨x, hne⟩)] using hx
      have hAcard : A.card = m - 1 := by
        have h1 := Finset.card_image_of_injective A fun i₁ i₂ h ↦ e.injective (Subtype.ext h)
        rw [himg, hX.2] at h1
        exact h1.symm
      exact ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAcard⟩, himg⟩
    · intro A _
      have hext_res : extend (restrictSignal s' A) =
          restrictSignal s (insert aStar (A.image fun i ↦ (e i).1)) := by
        ext x
        by_cases hx : x = aStar
        · subst hx; simp [extend]
        · simp only [extend, hx, ↓reduceDIte, restrictSignal_apply, Finset.mem_insert, false_or]
          by_cases hmem : e.symm ⟨x, hx⟩ ∈ A
          · have himg : x ∈ A.image (fun i ↦ (e i).1) :=
              Finset.mem_image.mpr ⟨e.symm ⟨x, hx⟩, hmem,
                congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
            simp only [hmem, himg, ↓reduceIte, s']
            rw [congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)]
          · have hnot : x ∉ A.image (fun i ↦ (e i).1) := by
              intro himg
              rcases Finset.mem_image.mp himg with ⟨i, hi, rfl⟩
              exact hmem (by simpa [e.symm_apply_apply] using hi)
            simp [hmem, hnot]
      simp [w, hext_res]
  rw [← hmatch]
  exact hlem5

/-- **Theorem 6 (`thm:sos-4approx`, `main.tex:758-805`)**: for EVERY `n ≥ 1` and monotone
submodular valuations `v`, Algorithm 5 (`algo:secretary_sos`, cutoff `⌊n / 2⌋`) achieves an exact
non-asymptotic `4`-approximation `(1 / 4) * max_i v_i(s) ≤ E[ALG_myopic]`. -/
public theorem secretarySubmodularAlgo_four_competitive {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ a, Monotone (v a))
    (hsubmod : ∀ a, IsSubmodular (v a)) (s : SignalProfile (Fin n)) :
    (1 / 4 : ℝ) * (maxFarsightedVal v s : ℝ) ≤
      secretaryAlgoExpectedWelfare .myopic (secretarySubmodularCutoff n) v s := by
  by_cases hn1 : n = 1
  · subst hn1
    have hk0 : secretarySubmodularCutoff 1 = 0 := rfl
    rw [hk0]
    have hstop : ∀ σ : Equiv.Perm (Fin 1), secretaryAlgoStoppingTime 0 v s σ = some 0 := by
      intro σ
      rw [secretaryAlgoStoppingTime_eq, bestStoppingTime_eq_some_iff]
      refine ⟨⟨Nat.zero_le _, ?_⟩, fun j hj ↦ absurd hj (by fin_cases j; exact lt_irrefl _)⟩
      exact Subsingleton.elim _ _
    have hwelf : ∀ σ : Equiv.Perm (Fin 1),
        (secretaryAlgoWelfare .myopic 0 v s σ : ℝ) = (maxFarsightedVal v s : ℝ) := fun σ ↦ by
      rw [secretaryAlgoWelfare_eq, hstop σ]
      dsimp only
      have harr : arrivedSet σ 0 = Finset.univ := by
        ext a; simp only [mem_arrivedSet, Finset.mem_univ, iff_true]
        exact le_of_eq (Subsingleton.elim _ _)
      have hres : restrictSignal s (arrivedSet σ 0) = s := by
        rw [harr, restrictSignal_univ]
      have hσ0 : σ 0 = 0 := Subsingleton.elim _ _
      rw [hres, hσ0]
      have hmax : maxFarsightedVal v s = v 0 s := by
        unfold maxFarsightedVal
        have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext x; fin_cases x; simp
        rw [huniv, Finset.sup_singleton]
      rw [hmax]
    rw [secretaryAlgoExpectedWelfare_eq]
    simp only [hwelf, uniformPermExpect_const]
    have hnn : (0 : ℝ) ≤ (maxFarsightedVal v s : ℝ) := NNReal.coe_nonneg _
    linarith only [hnn]
  · have hn2 : 2 ≤ n := by omega
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨aStar, -, haStar_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun a ↦ v a s)
    have hopt_eq : (maxFarsightedVal v s : ℝ) = (v aStar s : ℝ) := by exact_mod_cast haStar_eq
    set k := secretarySubmodularCutoff n
    have hk1 : 1 ≤ k := by dsimp [k, secretarySubmodularCutoff]; omega
    have hkn : k ≤ n := by dsimp [k, secretarySubmodularCutoff]; omega
    have hmain := secretaryAlgo_alpha_sum_bound hk1 hkn v s aStar
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hterm : ∀ m ∈ Finset.Icc (k + 1) n,
        (v aStar s : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ alphaSeq v s aStar m / ((m - 1 : ℕ) : ℝ) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
      have hα := alphaSeq_ge_of_submodular hn2 aStar (hsubmod aStar) s (by omega) hm.2
      rw [div_le_div_iff₀ hn1_pos hm1_pos]
      have hmul' := mul_le_mul_of_nonneg_right hα hn1_pos.le
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hn1_pos.ne'] at hmul'
      linarith only [hmul']
    have hcard_Icc : (Finset.Icc (k + 1) n).card = n - k := by
      rw [Nat.card_Icc]; omega
    have hsum_lb : ((n - k : ℕ) : ℝ) * ((v aStar s : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤
        ∑ m ∈ Finset.Icc (k + 1) n, alphaSeq v s aStar m / ((m - 1 : ℕ) : ℝ) := by
      calc ((n - k : ℕ) : ℝ) * ((v aStar s : ℝ) / ((n - 1 : ℕ) : ℝ))
          = ∑ _m ∈ Finset.Icc (k + 1) n, (v aStar s : ℝ) / ((n - 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, hcard_Icc, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.Icc (k + 1) n, alphaSeq v s aStar m / ((m - 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum hterm
    -- Exact arithmetic: `4 * (n / 2) * (n - n / 2) ≥ n * (n - 1)` for all `n ≥ 2`.
    have hquad_nat : n * (n - 1) ≤ 4 * k * (n - k) := by
      dsimp only [k, secretarySubmodularCutoff]
      have hdiv := Nat.div_add_mod n 2
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have heq : n = 2 * (n / 2) := by omega
        have hsub : n - n / 2 = n / 2 := by omega
        rw [hsub]
        have h1' : 2 * (n / 2) * (2 * (n / 2) - 1) ≤ 4 * (n / 2) * (n / 2) := by
          have : 2 * (n / 2) - 1 ≤ 2 * (n / 2) := Nat.sub_le _ _
          calc 2 * (n / 2) * (2 * (n / 2) - 1)
              ≤ 2 * (n / 2) * (2 * (n / 2)) := Nat.mul_le_mul_left _ this
            _ = 4 * (n / 2) * (n / 2) := by ring
        simpa [← heq] using h1'
      · have heq : n = 2 * (n / 2) + 1 := by omega
        have hsub : n - n / 2 = n / 2 + 1 := by omega
        have hsub1 : n - 1 = 2 * (n / 2) := by omega
        rw [hsub, hsub1]
        have h1' : (2 * (n / 2) + 1) * (2 * (n / 2)) ≤ 4 * (n / 2) * (n / 2 + 1) := by nlinarith
        simpa [← heq] using h1'
    have hquadR : (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) * ((n - k : ℕ) : ℝ) := by
      exact_mod_cast hquad_nat
    have hratio : (1 / 4 : ℝ) ≤ ((k : ℝ) / (n : ℝ)) * (((n - k : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (mul_pos hn_pos hn1_pos)]
      linarith only [hquadR]
    have hkn_nn : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
    rw [hopt_eq]
    calc (1 / 4 : ℝ) * (v aStar s : ℝ)
        ≤ ((k : ℝ) / (n : ℝ)) * (((n - k : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (v aStar s : ℝ) :=
          mul_le_mul_of_nonneg_right hratio (NNReal.coe_nonneg _)
      _ = ((k : ℝ) / (n : ℝ)) * (((n - k : ℕ) : ℝ) * ((v aStar s : ℝ) / ((n - 1 : ℕ) : ℝ))) := by
          ring
      _ ≤ ((k : ℝ) / (n : ℝ)) *
            ∑ m ∈ Finset.Icc (k + 1) n, alphaSeq v s aStar m / ((m - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_lb hkn_nn
      _ ≤ secretaryAlgoExpectedWelfare .myopic k v s := hmain

/-- Farsighted welfare corollary of Theorem 6 (`main.tex:756`). -/
public theorem secretarySubmodularAlgo_farsighted_four_competitive {n : ℕ} (hn : 1 ≤ n)
    {v : Fin n → Valuation (Fin n)} (hmono : ∀ a, Monotone (v a))
    (hsubmod : ∀ a, IsSubmodular (v a)) (s : SignalProfile (Fin n)) :
    (1 / 4 : ℝ) * (maxFarsightedVal v s : ℝ) ≤
      secretaryAlgoExpectedWelfare .farsighted (secretarySubmodularCutoff n) v s :=
  (secretarySubmodularAlgo_four_competitive hn hmono hsubmod s).trans
    (secretaryAlgoExpectedWelfare_myopic_le_farsighted _ hmono s)

/-! ### Joint non-vacuity witnesses on a non-degenerate interdependent instance -/

/-- Non-degenerate 3-agent interdependent linear valuation profile
`v_i(s) = 2 s_i + ∑_j s_j = 3 s_i + ∑_{j ≠ i} s_j` used to witness joint non-vacuity of the main
prophet and secretary theorems. -/
private def witnessInterdependentVal : Fin 3 → Valuation (Fin 3) :=
  fun i s ↦ 2 * s i + ∑ j : Fin 3, s j

private theorem witnessInterdependentVal_mono (i : Fin 3) :
    Monotone (witnessInterdependentVal i) := by
  intro s₁ s₂ hle
  unfold witnessInterdependentVal
  exact add_le_add (mul_le_mul_of_nonneg_left (hle i) (by norm_num))
    (Finset.sum_le_sum fun j _ ↦ hle j)

private theorem witnessInterdependentVal_submod (i : Fin 3) :
    IsSubmodular (witnessInterdependentVal i) := by
  intro j s s' _
  have hsum : ∀ (t : SignalProfile (Fin 3)) (z : ℝ≥0),
      (∑ l : Fin 3, (Function.update t j z l : ℝ)) - ∑ l : Fin 3, (t l : ℝ) =
        (z : ℝ) - (t j : ℝ) := fun t z ↦ by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [hlj]
    · intro h; exact absurd (Finset.mem_univ j) h
  unfold witnessInterdependentVal
  push_cast
  have h1 := hsum s (s' j)
  have h2 := hsum s' (s j)
  by_cases hji : i = j
  · subst hji
    simp only [Function.update_self]
    linarith only [h1, h2]
  · simp only [Function.update_of_ne hji]
    linarith only [h1, h2]

private theorem witnessInterdependentVal_singleCrossing :
    IsSingleCrossing witnessInterdependentVal := by
  intro i j s z hsz
  have hsum : (∑ l : Fin 3, (Function.update s i z l : ℝ)) - ∑ l : Fin 3, (s l : ℝ) =
      (z : ℝ) - (s i : ℝ) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro l _ hli; simp [hli]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hszR : (s i : ℝ) ≤ (z : ℝ) := NNReal.coe_le_coe.mpr hsz
  unfold witnessInterdependentVal
  push_cast
  by_cases hji : j = i
  · subst hji; exact le_rfl
  · simp only [Function.update_of_ne hji, Function.update_self]
    linarith only [hsum, hszR]

/-- Joint non-vacuity witness for the main prophet theorems (Theorems 2 & 3, Corollary 1,
Lemma 2): exhibits a non-degenerate 3-agent genuinely interdependent valuation profile and a
nontrivial product probability distribution jointly satisfying all hypotheses with positive
optimal welfare. -/
public theorem witness_prophet_theorems_nonvacuous :
    ∃ (μ : Fin 3 → MeasureTheory.Measure ℝ≥0) (v : Fin 3 → Valuation (Fin 3)),
      (∀ i, MeasureTheory.IsProbabilityMeasure (μ i)) ∧
      (∀ i, Monotone (v i)) ∧
      (∀ i, IsSubadditive (v i)) ∧
      (∀ i, IsSubmodular (v i)) ∧
      (∀ i, Measurable (v i)) ∧
      IsSingleCrossing v ∧
      (∃ s s' : SignalProfile (Fin 3), s 0 = s' 0 ∧ v 0 s ≠ v 0 s') ∧
      MeasureTheory.Integrable (fun s ↦ (maxMyopicVal v s : ℝ)) (MeasureTheory.Measure.pi μ) ∧
      0 < expectedOpt μ .myopic v := by
  let μ0 : MeasureTheory.Measure ℝ≥0 :=
    (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac 1 +
      (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac 2
  have hprob0 : MeasureTheory.IsProbabilityMeasure μ0 := by
    constructor
    simp [μ0, ENNReal.inv_two_add_inv_two]
  let μ : Fin 3 → MeasureTheory.Measure ℝ≥0 := fun _ ↦ μ0
  have hprob : ∀ i, MeasureTheory.IsProbabilityMeasure (μ i) := fun _ ↦ hprob0
  let v := witnessInterdependentVal
  have hmono := witnessInterdependentVal_mono
  have hsubmod := witnessInterdependentVal_submod
  have hsubadd : ∀ i, IsSubadditive (v i) := fun i ↦ (hsubmod i).isSubadditive
  have hmeas : ∀ i, Measurable (v i) := fun i ↦ by
    unfold v witnessInterdependentVal
    exact (measurable_const.mul (measurable_pi_apply i)).add
      (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  have hmeas_max : Measurable (fun s ↦ (maxMyopicVal v s : ℝ)) := by
    have hmeas_pre : ∀ i : Fin 3, Measurable (fun s : SignalProfile (Fin 3) ↦
        v i (restrictPrefix s i)) := fun i ↦ by
      refine (hmeas i).comp (Measurable.of_eval fun j ↦ ?_)
      by_cases hj : j ≤ i
      · simp only [restrictPrefix_apply_of_le _ hj]; exact measurable_pi_apply j
      · simp only [restrictPrefix_apply_of_gt _ (lt_of_not_ge hj)]; exact measurable_const
    have h1 : Measurable (maxMyopicVal v) := by
      have heq : maxMyopicVal v = fun s ↦
          v 0 (restrictPrefix s 0) ⊔ (v 1 (restrictPrefix s 1) ⊔ v 2 (restrictPrefix s 2)) := by
        ext s
        unfold maxMyopicVal
        have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [huniv]
        simp
      rw [heq]
      exact (hmeas_pre 0).sup ((hmeas_pre 1).sup (hmeas_pre 2))
    exact NNReal.continuous_coe.measurable.comp h1
  have hsupp0 : ∀ᵐ x ∂μ0, x ≤ (2 : ℝ≥0) := by
    rw [MeasureTheory.ae_iff]
    have hms : MeasurableSet {x : ℝ≥0 | ¬ x ≤ (2 : ℝ≥0)} := by
      have : {x : ℝ≥0 | ¬ x ≤ (2 : ℝ≥0)} = {x : ℝ≥0 | (2 : ℝ≥0) < x} := by ext x; simp
      rw [this]; exact measurableSet_lt measurable_const measurable_id
    have h1 : μ0 {x : ℝ≥0 | ¬ x ≤ 2} = 0 := by
      simp only [μ0, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        MeasureTheory.Measure.dirac_apply' _ hms]
      simp
    exact h1
  have hcoord_le2 : ∀ j : Fin 3, ∀ᵐ s ∂(MeasureTheory.Measure.pi μ), s j ≤ (2 : ℝ≥0) := fun j ↦ by
    have hmp := MeasureTheory.measurePreserving_eval μ j
    exact hmp.quasiMeasurePreserving.ae hsupp0
  have hall_le2 : ∀ᵐ s ∂(MeasureTheory.Measure.pi μ), ∀ j : Fin 3, s j ≤ (2 : ℝ≥0) := by
    filter_upwards [hcoord_le2 0, hcoord_le2 1, hcoord_le2 2] with s h0 h1 h2 j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have hint_max :
      MeasureTheory.Integrable (fun s ↦ (maxMyopicVal v s : ℝ)) (MeasureTheory.Measure.pi μ) := by
    refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (10 : ℝ))
      hmeas_max.aestronglyMeasurable ?_
    filter_upwards [hall_le2] with s hs
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    have hle : maxMyopicVal v s ≤ 10 := by
      refine Finset.sup_le fun i _ ↦ ?_
      have h1 : v i (restrictPrefix s i) ≤ v i s := hmono i (restrictSignal_le s _)
      have h2 : v i s ≤ 10 := by
        unfold v witnessInterdependentVal
        have hi : s i ≤ 2 := hs i
        have hsum : ∑ j : Fin 3, s j ≤ 6 := by
          rw [Fin.sum_univ_three]
          have h0 := hs 0; have h1' := hs 1; have h2' := hs 2
          calc s 0 + s 1 + s 2 ≤ 2 + 2 + 2 := add_le_add (add_le_add h0 h1') h2'
            _ = 6 := by norm_num
        calc 2 * s i + ∑ j : Fin 3, s j ≤ 2 * 2 + 6 :=
              add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num)) hsum
          _ = 10 := by norm_num
      exact h1.trans h2
    exact_mod_cast hle
  have hint_coord0 :
      MeasureTheory.Integrable (fun s : SignalProfile (Fin 3) ↦ (s 0 : ℝ))
        (MeasureTheory.Measure.pi μ) := by
    refine MeasureTheory.Integrable.mono' (MeasureTheory.integrable_const (2 : ℝ))
      (NNReal.continuous_coe.measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable ?_
    filter_upwards [hcoord_le2 0] with s hs
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast hs
  have hopt_pos : 0 < expectedOpt μ .myopic v := by
    have hge : ∫ s, (s 0 : ℝ) ∂(MeasureTheory.Measure.pi μ) ≤ expectedOpt μ .myopic v := by
      rw [expectedOpt_myopic]
      refine MeasureTheory.integral_mono hint_coord0 hint_max fun s ↦ ?_
      have hle1 : s 0 ≤ v 0 (restrictPrefix s 0) := by
        unfold v witnessInterdependentVal
        have h0 : restrictPrefix s 0 0 = s 0 := restrictPrefix_apply_of_le s le_rfl
        rw [h0]
        calc s 0 ≤ 2 * s 0 := by
              have : (1 : ℝ≥0) * s 0 ≤ 2 * s 0 :=
                mul_le_mul_of_nonneg_right (by norm_num) zero_le
              simpa using this
          _ ≤ 2 * s 0 + ∑ j : Fin 3, restrictPrefix s 0 j := le_self_add
      have hle2 : v 0 (restrictPrefix s 0) ≤ maxMyopicVal v s :=
        Finset.le_sup (f := fun i ↦ v i (restrictPrefix s i)) (Finset.mem_univ 0)
      exact NNReal.coe_le_coe.mpr (hle1.trans hle2)
    have hge1 : (1 : ℝ) ≤ ∫ s, (s 0 : ℝ) ∂(MeasureTheory.Measure.pi μ) := by
      have h1 : ∀ᵐ x ∂μ0, (1 : ℝ≥0) ≤ x := by
        rw [MeasureTheory.ae_iff]
        have hms : MeasurableSet {x : ℝ≥0 | ¬ (1 : ℝ≥0) ≤ x} := by
          have : {x : ℝ≥0 | ¬ (1 : ℝ≥0) ≤ x} = {x : ℝ≥0 | x < (1 : ℝ≥0)} := by ext x; simp
          rw [this]; exact measurableSet_lt measurable_id measurable_const
        have : μ0 {x : ℝ≥0 | ¬ (1 : ℝ≥0) ≤ x} = 0 := by
          simp only [μ0, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hms]
          simp
        exact this
      have hae : ∀ᵐ s ∂(MeasureTheory.Measure.pi μ), (1 : ℝ) ≤ (s 0 : ℝ) := by
        filter_upwards [(MeasureTheory.measurePreserving_eval μ 0).quasiMeasurePreserving.ae h1]
          with s hs
        exact_mod_cast hs
      have hconst : ∫ _s : SignalProfile (Fin 3), (1 : ℝ) ∂(MeasureTheory.Measure.pi μ) = 1 := by
        simp [MeasureTheory.integral_const]
      rw [← hconst]
      exact MeasureTheory.integral_mono_ae (MeasureTheory.integrable_const 1) hint_coord0 hae
    linarith only [hge, hge1]
  refine ⟨μ, v, hprob, hmono, hsubadd, hsubmod, hmeas, witnessInterdependentVal_singleCrossing,
    ⟨![0, 0, 0], ![0, 1, 0], rfl, by simp [v, witnessInterdependentVal, Fin.sum_univ_three]⟩,
    hint_max, hopt_pos⟩

/-- Joint non-vacuity witness for the main secretary theorems (Theorems 4, 5, & 6, Corollary 2,
Lemma 4): exhibits a non-degenerate 3-agent genuinely interdependent valuation profile and signal
profile jointly satisfying all hypotheses with strictly positive `maxFarsightedVal`. -/
public theorem witness_secretary_theorems_nonvacuous :
    ∃ (v : Fin 3 → Valuation (Fin 3)) (s : SignalProfile (Fin 3)),
      (∀ i, Monotone (v i)) ∧
      (∀ i, IsSubadditive (v i)) ∧
      (∀ i, IsSubmodular (v i)) ∧
      IsSingleCrossing v ∧
      (∃ s₁ s₂ : SignalProfile (Fin 3), s₁ 0 = s₂ 0 ∧ v 0 s₁ ≠ v 0 s₂) ∧
      (0 : ℝ) < (maxFarsightedVal v s : ℝ) := by
  let v := witnessInterdependentVal
  let s : SignalProfile (Fin 3) := ![1, 2, 3]
  refine ⟨v, s, witnessInterdependentVal_mono,
    fun i ↦ (witnessInterdependentVal_submod i).isSubadditive,
    witnessInterdependentVal_submod, witnessInterdependentVal_singleCrossing,
    ⟨![0, 0, 0], ![0, 1, 0], rfl, by simp [v, witnessInterdependentVal, Fin.sum_univ_three]⟩, ?_⟩
  have hle : (v 2 s : ℝ) ≤ (maxFarsightedVal v s : ℝ) :=
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i ↦ v i s) (Finset.mem_univ 2))
  have hv2 : (v 2 s : ℝ) = 12 := by
    simp only [v, witnessInterdependentVal, Fin.sum_univ_three, s]
    norm_num
  linarith only [hle, hv2]

end Papers.arxiv_2404_06293
