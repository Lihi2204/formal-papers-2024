module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hinata Harada, Hideaki Iiduka, "Convergence
   of Sharpness-Aware Minimization Algorithms using Increasing Batch Size and Decaying Learning
   Rate", arXiv:2409.09984 (v3), https://arxiv.org/abs/2409.09984v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09984.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Finite-Population Mean and Variance Bounds for Without-Replacement Mini-Batches

Combinatorial and measure-theoretic proofs of Proposition A.1 (`\label{prop:1}`,
`acml26_submission_template.tex:708-785`) in `arXiv:2409.09984v3` under uniform
without-replacement sampling (`IsWithoutReplacementAssumption`), implementing the finite-population
variance identity referenced at `acml26_submission_template.tex:1565` (Freund Theorem 8.6) and
the v3 finite-population correction bound `((n - b_t) / (n - 1)) * (σ² / b_t) ≤ σ² / b_t`:

- `uniformOn_injective_coord_map`: every coordinate marginal of the uniform distribution on
  injective tuples `{idx : Fin b → Fin n | Function.Injective idx}` (`1 ≤ b ≤ n`) is
  `uniformOn (Set.univ : Set (Fin n))`.
- `uniformOn_injective_pair_real`: exact joint probability `(n * (n - 1))⁻¹` for two distinct
  batch coordinates `(i₁ ≠ i₂)` hitting distinct indices `(j₁ ≠ j₂)`.
- `wor_miniBatchGrad_integral_eq`: unbiasedness `𝔼[∇ f_{S_t}(x)] = ∇ f_S(x)`.
- `wor_miniBatchGrad_variance_eq`: exact finite-population variance identity
  `((n - b_t) / (n - 1)) * (b_t⁻¹ * σ_0²)` (for `n > 1`).
- `wor_miniBatchGrad_variance_le_fpc` and `wor_fpc_mul_variance_le`: the v3 finite-population
  correction bound `𝔼[‖∇ f_{S_t}(x) - ∇ f_S(x)‖²] ≤ ((n - b_t) / (n - 1)) * (σ² / b_t)` and
  `((n - b_t) / (n - 1)) * (σ² / b_t) ≤ σ² / b_t` (for `1 < n`, `1 ≤ b_t ≤ n`).
- `wor_miniBatchGrad_variance_le`: combined variance bound
  `𝔼[‖∇ f_{S_t}(x) - ∇ f_S(x)‖²] ≤ σ² / b_t`.

## Source correspondence

- `acml26_submission_template.tex:708-785` (`Proposition A.1`):
  `wor_miniBatchGrad_integral_eq`, `wor_miniBatchGrad_variance_le_fpc`, `wor_fpc_mul_variance_le`,
  `wor_miniBatchGrad_variance_le`.
- `acml26_submission_template.tex:1565` (Proposition A.1 and Freund Theorem 8.6):
  `wor_miniBatchGrad_variance_eq`, `wor_miniBatchGrad_variance_le`.
-/

public section

namespace Papers.arxiv_2409_09984

open Filter MeasureTheory ProbabilityTheory Metric Set Topology
open scoped RealInnerProductSpace

noncomputable section

section UniformWithoutReplacement

/-- Uniform singleton probability `(n : ℝ)⁻¹` on `Fin n` for `0 < n`. -/
theorem uniformOn_fin_univ_real_singleton {n : ℕ} (hn : 0 < n) (j : Fin n) :
    (uniformOn (Set.univ : Set (Fin n))).real {j} = (n : ℝ)⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]

/-- Expectation of a function under `uniformOn (Set.univ : Set (Fin n))` for `0 < n`. -/
theorem integral_uniformOn_fin_univ {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hn : 0 < n) (g : Fin n → E) :
    ∫ j : Fin n, g j ∂(uniformOn (Set.univ : Set (Fin n))) = (n : ℝ)⁻¹ • ∑ j : Fin n, g j := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [uniformOn_fin_univ_real_singleton hn, ← Finset.smul_sum]

/-- Pushing `uniformOn (Set.univ : Set (Fin 2))` forward along constant `Fin 1 → Fin 2` tuples
gives the uniform distribution on injective `1`-tuples. -/
theorem uniformOn_fin2_map_unique :
    Measure.map (fun a : Fin 2 ↦ fun _ : Fin 1 ↦ a) (uniformOn (Set.univ : Set (Fin 2))) =
      uniformOn {idx : Fin 1 → Fin 2 | Function.Injective idx} := by
  have huniv : {idx : Fin 1 → Fin 2 | Function.Injective idx} = Set.univ := by
    ext idx
    simp [Function.injective_of_subsingleton]
  rw [huniv]
  refine Measure.ext_of_singleton fun idx ↦ ?_
  have hmeas : Measurable (fun a : Fin 2 ↦ fun _ : Fin 1 ↦ a) :=
    Measurable.of_eval fun _ ↦ measurable_id
  rw [Measure.map_apply hmeas (measurableSet_singleton idx)]
  have hpre : (fun a : Fin 2 ↦ fun _ : Fin 1 ↦ a) ⁻¹' {idx} = {idx 0} := by
    ext a
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      exact congrFun h 0
    · intro h
      ext i
      rw [Subsingleton.elim i 0, h]
  rw [hpre, uniformOn_univ, uniformOn_univ, Measure.count_singleton, Measure.count_singleton,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one]

private lemma perm_two_swap {α : Type*} {a₁ a₂ b₁ b₂ : α}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ σ : Equiv.Perm α, σ a₁ = b₁ ∧ σ a₂ = b₂ := by
  classical
  let s₁ := Equiv.swap a₁ b₁
  let s₂ := Equiv.swap (s₁ a₂) b₂
  refine ⟨s₁.trans s₂, ?_, ?_⟩
  · have h1 : s₁ a₂ ≠ b₁ := by
      intro h
      have h' : s₁ a₂ = s₁ a₁ := h.trans (Equiv.swap_apply_left a₁ b₁).symm
      exact ha (s₁.injective h').symm
    change s₂ (s₁ a₁) = b₁
    rw [Equiv.swap_apply_left a₁ b₁]
    exact Equiv.swap_apply_of_ne_of_ne h1.symm hb
  · change s₂ (s₁ a₂) = b₂
    exact Equiv.swap_apply_left (s₁ a₂) b₂

private lemma uniformOn_injective_real_eq_card_div {b n : ℕ} (P : (Fin b → Fin n) → Prop) :
    (uniformOn {idx : Fin b → Fin n | Function.Injective idx}).real {idx | P idx} =
      (Nat.card {x : {idx : Fin b → Fin n // Function.Injective idx} // P x.1} : ℝ) /
        (Fintype.card {idx : Fin b → Fin n // Function.Injective idx} : ℝ) := by
  classical
  let U : Set (Fin b → Fin n) := {idx | Function.Injective idx}
  let S : Set (Fin b → Fin n) := {idx | P idx}
  have hU_fin : U.Finite := Set.toFinite U
  have hUS_fin : (U ∩ S).Finite := Set.toFinite (U ∩ S)
  rw [measureReal_def, uniformOn, cond_apply hU_fin.measurableSet,
    Measure.count_apply_finite _ hUS_fin, Measure.count_apply_finite _ hU_fin]
  have hcard1 : (hUS_fin.toFinset.card : ℕ) =
      Nat.card {x : {idx : Fin b → Fin n // Function.Injective idx} // P x.1} := by
    rw [← Set.ncard_eq_toFinset_card _ hUS_fin, Nat.card_eq_fintype_card,
      ← Set.fintypeCard_eq_ncard]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hcard2 : (hU_fin.toFinset.card : ℕ) =
      Fintype.card {idx : Fin b → Fin n // Function.Injective idx} := by
    rw [← Set.ncard_eq_toFinset_card _ hU_fin, ← Set.fintypeCard_eq_ncard]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    hcard1, hcard2, inv_mul_eq_div]

private lemma card_injective_coord_eq {b n : ℕ} (i : Fin b) (j₁ j₂ : Fin n) :
    Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} // x.1 i = j₁} =
      Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} // x.1 i = j₂} := by
  classical
  let s := Equiv.swap j₁ j₂
  refine Fintype.card_congr
    { toFun := fun x ↦
        ⟨⟨s ∘ x.1.1, s.injective.comp x.1.2⟩, by simp [s, x.2]⟩
      invFun := fun y ↦
        ⟨⟨s.symm ∘ y.1.1, s.symm.injective.comp y.1.2⟩, by
          simp [s, Equiv.symm_swap, y.2]⟩
      left_inv := fun x ↦ by
        ext k
        simp [s]
      right_inv := fun y ↦ by
        ext k
        simp [s] }

private lemma card_injective_eq_mul_coord {b n : ℕ} (i : Fin b) (j : Fin n) :
    Fintype.card {idx : Fin b → Fin n // Function.Injective idx} =
      n * Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} // x.1 i = j} := by
  classical
  let e : {idx : Fin b → Fin n // Function.Injective idx} ≃
      Σ k : Fin n, {x : {idx : Fin b → Fin n // Function.Injective idx} // x.1 i = k} :=
    { toFun := fun x ↦ ⟨x.1 i, ⟨x, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨k, ⟨x, hx⟩⟩ ↦ by subst hx; rfl }
  calc Fintype.card {idx : Fin b → Fin n // Function.Injective idx}
      = ∑ k : Fin n,
          Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} // x.1 i = k} := by
        rw [Fintype.card_congr e, Fintype.card_sigma]
    _ = ∑ _k : Fin n,
          Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} // x.1 i = j} := by
        refine Finset.sum_congr rfl fun k _ ↦ card_injective_coord_eq i k j
    _ = n * Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} // x.1 i = j} := by
        simp [Fintype.card_fin]

private lemma uniformOn_injective_coord_real {b n : ℕ} (hn : 0 < n) (hbn : b ≤ n)
    (i : Fin b) (j : Fin n) :
    (uniformOn {idx : Fin b → Fin n | Function.Injective idx}).real {idx | idx i = j} =
      (n : ℝ)⁻¹ := by
  classical
  rw [uniformOn_injective_real_eq_card_div (fun idx ↦ idx i = j), Nat.card_eq_fintype_card]
  let idx₀ : {idx : Fin b → Fin n // Function.Injective idx} :=
    ⟨Fin.castLE hbn, Fin.castLE_injective hbn⟩
  have hT_pos : 0 < Fintype.card {idx : Fin b → Fin n // Function.Injective idx} :=
    Fintype.card_pos_iff.mpr ⟨idx₀⟩
  have hmul := card_injective_eq_mul_coord i j
  set c := Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} // x.1 i = j}
  have hc_pos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := Nat.eq_zero_of_not_pos h0
    rw [hc0, mul_zero] at hmul
    omega
  rw [hmul, Nat.cast_mul]
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hc_ne, hn_ne]

/-- Every coordinate marginal of the uniform distribution on injective tuples `Fin b ↪ Fin n`
(`b ≤ n`) is `uniformOn (Set.univ : Set (Fin n))`. -/
theorem uniformOn_injective_coord_map {b n : ℕ} (hn : 0 < n) (hbn : b ≤ n) (i : Fin b) :
    Measure.map (fun idx : Fin b → Fin n ↦ idx i)
        (uniformOn {idx : Fin b → Fin n | Function.Injective idx}) =
      uniformOn (Set.univ : Set (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let U : Set (Fin b → Fin n) := {idx | Function.Injective idx}
  have hne : U.Nonempty := ⟨Fin.castLE hbn, Fin.castLE_injective hbn⟩
  have : IsProbabilityMeasure (uniformOn U) :=
    isProbabilityMeasure_uniformOn (Set.toFinite U) hne
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine Measure.ext_of_singleton fun j ↦ ?_
  have hmeas : Measurable (fun idx : Fin b → Fin n ↦ idx i) := measurable_pi_apply i
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change (Measure.map (fun idx : Fin b → Fin n ↦ idx i) (uniformOn U)).real {j} =
    (uniformOn (Set.univ : Set (Fin n))).real {j}
  rw [measureReal_def, Measure.map_apply hmeas (measurableSet_singleton j),
    show (fun idx : Fin b → Fin n ↦ idx i) ⁻¹' {j} = {idx | idx i = j} by rfl,
    ← measureReal_def, uniformOn_injective_coord_real hn hbn i j,
    uniformOn_fin_univ_real_singleton hn j]

private lemma card_injective_pair_eq {b n : ℕ} {i₁ i₂ : Fin b}
    {j₁ j₂ k₁ k₂ : Fin n} (hj : j₁ ≠ j₂) (hk : k₁ ≠ k₂) :
    Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} //
        x.1 i₁ = j₁ ∧ x.1 i₂ = j₂} =
      Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} //
        x.1 i₁ = k₁ ∧ x.1 i₂ = k₂} := by
  classical
  obtain ⟨σ, hσ1, hσ2⟩ := perm_two_swap hj hk
  refine Fintype.card_congr
    { toFun := fun x ↦
        ⟨⟨σ ∘ x.1.1, σ.injective.comp x.1.2⟩,
          ⟨by simp [x.2.1, hσ1], by simp [x.2.2, hσ2]⟩⟩
      invFun := fun y ↦
        ⟨⟨σ.symm ∘ y.1.1, σ.symm.injective.comp y.1.2⟩,
          ⟨by simp [y.2.1, ← hσ1], by simp [y.2.2, ← hσ2]⟩⟩
      left_inv := fun x ↦ by
        ext m
        simp
      right_inv := fun y ↦ by
        ext m
        simp }

private lemma card_injective_coord_eq_mul_pair {b n : ℕ}
    {i₁ i₂ : Fin b} (hi : i₁ ≠ i₂) {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂) :
    Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} // x.1 i₁ = j₁} =
      (n - 1) * Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} //
        x.1 i₁ = j₁ ∧ x.1 i₂ = j₂} := by
  classical
  let s := Finset.univ.erase j₁
  let e : {x : {idx : Fin b → Fin n // Function.Injective idx} // x.1 i₁ = j₁} ≃
      Σ k : {k : Fin n // k ∈ s},
        {x : {idx : Fin b → Fin n // Function.Injective idx} // x.1 i₁ = j₁ ∧ x.1 i₂ = k.1} :=
    { toFun := fun x ↦
        ⟨⟨x.1.1 i₂, Finset.mem_erase.mpr
          ⟨fun h ↦ hi (x.1.2 (h.trans x.2.symm)).symm, Finset.mem_univ _⟩⟩,
          ⟨x.1, x.2, rfl⟩⟩
      invFun := fun p ↦ ⟨p.2.1, p.2.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨k, hk⟩, ⟨x, hx1, hx2⟩⟩
        dsimp at hx2
        subst hx2
        rfl }
  calc Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} // x.1 i₁ = j₁}
      = ∑ k : {k : Fin n // k ∈ s},
          Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} //
            x.1 i₁ = j₁ ∧ x.1 i₂ = k.1} := by
        rw [Fintype.card_congr e, Fintype.card_sigma]
    _ = ∑ _k : {k : Fin n // k ∈ s},
          Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} //
            x.1 i₁ = j₁ ∧ x.1 i₂ = j₂} := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkj : j₁ ≠ k.1 := (Finset.mem_erase.mp k.2).1.symm
        exact card_injective_pair_eq hkj hj
    _ = s.card * Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} //
          x.1 i₁ = j₁ ∧ x.1 i₂ = j₂} := by
        simp
    _ = (n - 1) * Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} //
          x.1 i₁ = j₁ ∧ x.1 i₂ = j₂} := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin]

/-- Exact joint probability of two distinct batch coordinates `(i₁ ≠ i₂)` hitting distinct
indices `(j₁ ≠ j₂)` under uniform sampling without replacement (`b ≤ n`). -/
theorem uniformOn_injective_pair_real {b n : ℕ} (hbn : b ≤ n)
    {i₁ i₂ : Fin b} (hi : i₁ ≠ i₂) {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂) :
    (uniformOn {idx : Fin b → Fin n | Function.Injective idx}).real
        {idx | idx i₁ = j₁ ∧ idx i₂ = j₂} =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ := by
  classical
  have hn2 : 2 ≤ n := by
    have h2 : 1 < n := by
      simpa using Fintype.one_lt_card_iff.mpr ⟨j₁, j₂, hj⟩
    omega
  have hn : 0 < n := by omega
  rw [uniformOn_injective_real_eq_card_div (fun idx ↦ idx i₁ = j₁ ∧ idx i₂ = j₂),
    Nat.card_eq_fintype_card]
  let idx₀ : {idx : Fin b → Fin n // Function.Injective idx} :=
    ⟨Fin.castLE hbn, Fin.castLE_injective hbn⟩
  have hT_pos : 0 < Fintype.card {idx : Fin b → Fin n // Function.Injective idx} :=
    Fintype.card_pos_iff.mpr ⟨idx₀⟩
  have hmul1 := card_injective_eq_mul_coord i₁ j₁
  have hmul2 := card_injective_coord_eq_mul_pair hi hj
  set c₂ := Fintype.card {x : {idx : Fin b → Fin n // Function.Injective idx} //
    x.1 i₁ = j₁ ∧ x.1 i₂ = j₂}
  have htot : Fintype.card {idx : Fin b → Fin n // Function.Injective idx} = n * (n - 1) * c₂ := by
    rw [hmul1, hmul2, mul_assoc]
  have hc2_pos : 0 < c₂ := by
    by_contra h0
    have hc0 : c₂ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hc0, mul_zero] at htot
    omega
  rw [htot, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hc2_ne : (c₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc2_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  field_simp [hc2_ne, hn_ne, hn1_ne]

private lemma integral_uniformOn_injective_pair {b n : ℕ} (hbn : b ≤ n)
    {i₁ i₂ : Fin b} (hi : i₁ ≠ i₂) (g : Fin n → Fin n → ℝ) :
    ∫ idx : Fin b → Fin n, g (idx i₁) (idx i₂)
        ∂(uniformOn {idx : Fin b → Fin n | Function.Injective idx}) =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, g j₁ j₂ := by
  classical
  let μ : Measure (Fin b → Fin n) := uniformOn {idx : Fin b → Fin n | Function.Injective idx}
  have hU_fin : ({k : Fin b → Fin n | Function.Injective k} : Set (Fin b → Fin n)).Finite :=
    Set.toFinite _
  have hsupp : ∀ idx : Fin b → Fin n,
      ¬ Function.Injective idx → μ.real {idx} = 0 := by
    intro idx hnot
    rw [measureReal_def]
    dsimp [μ]
    rw [uniformOn, cond_apply hU_fin.measurableSet]
    have hinter : {k : Fin b → Fin n | Function.Injective k} ∩ {idx} = ∅ := by
      ext k
      simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hk hEq
      exact hnot (hEq ▸ hk)
    rw [hinter, measure_empty, mul_zero, ENNReal.toReal_zero]
  have hsum_pair : ∀ j₁ j₂ : Fin n,
      ∑ idx : Fin b → Fin n with idx i₁ = j₁ ∧ idx i₂ = j₂, μ.real {idx} =
        μ.real {idx | idx i₁ = j₁ ∧ idx i₂ = j₂} := by
    intro j₁ j₂
    rw [← measureReal_biUnion_finset]
    · congr 1
      ext idx
      simp
    · intro x _ y _ hxy
      exact Set.disjoint_singleton.mpr hxy
    · intro x _
      exact measurableSet_singleton x
  have hpart :
      ∑ idx : Fin b → Fin n, μ.real {idx} * g (idx i₁) (idx i₂) =
        ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          ∑ idx : Fin b → Fin n with idx i₁ = j₁ ∧ idx i₂ = j₂,
            μ.real {idx} * g j₁ j₂ := by
    let s : Finset (Fin b → Fin n) := Finset.univ
    have hmap : s.sum (fun idx ↦ μ.real {idx} * g (idx i₁) (idx i₂)) =
        ∑ p : Fin n × Fin n, ∑ idx ∈ s with (idx i₁, idx i₂) = p,
          μ.real {idx} * g (idx i₁) (idx i₂) :=
      (Finset.sum_fiberwise s (fun idx ↦ (idx i₁, idx i₂))
        (fun idx ↦ μ.real {idx} * g (idx i₁) (idx i₂))).symm
    rw [hmap, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    refine Finset.sum_congr (by ext idx; simp [s, Prod.ext_iff]) fun idx hidx ↦ ?_
    rcases (Finset.mem_filter.mp hidx).2 with ⟨h1, h2⟩
    rw [h1, h2]
  rw [integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul]
  rw [hpart]
  have hinner : ∀ j₁ j₂ : Fin n,
      (∑ idx : Fin b → Fin n with idx i₁ = j₁ ∧ idx i₂ = j₂, μ.real {idx} * g j₁ j₂) =
        μ.real {idx | idx i₁ = j₁ ∧ idx i₂ = j₂} * g j₁ j₂ := by
    intro j₁ j₂
    rw [← Finset.sum_mul, hsum_pair j₁ j₂]
  simp_rw [hinner]
  have hdiag : ∀ j₁ : Fin n, μ.real {idx | idx i₁ = j₁ ∧ idx i₂ = j₁} = 0 := by
    intro j₁
    rw [← hsum_pair j₁ j₁]
    refine Finset.sum_eq_zero fun idx hidx ↦ ?_
    rcases (Finset.mem_filter.mp hidx).2 with ⟨h1, h2⟩
    apply hsupp idx
    intro hinj
    exact hi (hinj (h1.trans h2.symm))
  have hsplit : ∀ j₁ : Fin n,
      ∑ j₂ : Fin n, μ.real {idx | idx i₁ = j₁ ∧ idx i₂ = j₂} * g j₁ j₂ =
        ∑ j₂ ∈ Finset.univ.erase j₁,
          ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * g j₁ j₂ := by
    intro j₁
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), hdiag j₁, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
    have hj : j₁ ≠ j₂ := (Finset.mem_erase.mp hj₂).1.symm
    rw [uniformOn_injective_pair_real hbn hi hj]
  simp_rw [hsplit, ← Finset.mul_sum]

private lemma wor_zero_mean_avg_norm_sq_eq {d b n : ℕ} (hn1 : 1 < n) (hb : 0 < b) (hbn : b ≤ n)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (hsum : ∑ j : Fin n, v j = 0) :
    ∫ idx : Fin b → Fin n, ‖(b : ℝ)⁻¹ • ∑ i : Fin b, v (idx i)‖ ^ 2
        ∂(uniformOn {idx : Fin b → Fin n | Function.Injective idx}) =
      (((n : ℝ) - (b : ℝ)) / ((n : ℝ) - 1)) *
        ((b : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖v j‖ ^ 2)) := by
  let μ : Measure (Fin b → Fin n) := uniformOn {idx : Fin b → Fin n | Function.Injective idx}
  have hn : 0 < n := Nat.zero_lt_of_lt hn1
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
  have hsq : ∀ idx : Fin b → Fin n,
      ‖(b : ℝ)⁻¹ • ∑ i : Fin b, v (idx i)‖ ^ 2 =
        (b : ℝ)⁻¹ ^ 2 * ∑ i₁ : Fin b, ∑ i₂ : Fin b, ⟪v (idx i₁), v (idx i₂)⟫ := by
    intro idx
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), mul_pow]
    congr 1
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [inner_sum]
  simp_rw [hsq]
  rw [integral_const_mul]
  have hint_inner : ∀ i₁ i₂ : Fin b, Integrable (fun idx ↦ ⟪v (idx i₁), v (idx i₂)⟫) μ :=
    fun _ _ ↦ Integrable.of_finite
  rw [integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦ hint_inner i₁ i₂]
  have hsum_i₂ : ∀ i₁ : Fin b,
      ∫ idx, (∑ i₂ : Fin b, ⟪v (idx i₁), v (idx i₂)⟫) ∂μ =
        ∑ i₂ : Fin b, ∫ idx, ⟪v (idx i₁), v (idx i₂)⟫ ∂μ := fun i₁ ↦
    integral_finsetSum _ fun i₂ _ ↦ hint_inner i₁ i₂
  simp_rw [hsum_i₂]
  set Psum : ℝ := ∑ j : Fin n, ‖v j‖ ^ 2
  have hdiag_term : ∀ i : Fin b, ∫ idx, ⟪v (idx i), v (idx i)⟫ ∂μ = (n : ℝ)⁻¹ * Psum := by
    intro i
    have hmap : Measure.map (fun idx : Fin b → Fin n ↦ idx i) μ =
        uniformOn (Set.univ : Set (Fin n)) :=
      uniformOn_injective_coord_map hn hbn i
    have hsm : AEStronglyMeasurable (fun j : Fin n ↦ ‖v j‖ ^ 2)
        (Measure.map (fun idx : Fin b → Fin n ↦ idx i) μ) := by
      rw [hmap]
      exact StronglyMeasurable.of_discrete.aestronglyMeasurable
    simp_rw [real_inner_self_eq_norm_sq]
    change ∫ idx, (fun j : Fin n ↦ ‖v j‖ ^ 2) (idx i) ∂μ = _
    have hmeas_i : Measurable (fun idx : Fin b → Fin n ↦ idx i) := measurable_pi_apply i
    have hint_eq : ∫ idx, (fun j : Fin n ↦ ‖v j‖ ^ 2) (idx i) ∂μ =
        ∫ j : Fin n, ‖v j‖ ^ 2 ∂(Measure.map (fun idx : Fin b → Fin n ↦ idx i) μ) :=
      (integral_map hmeas_i.aemeasurable hsm).symm
    rw [hint_eq, hmap, integral_uniformOn_fin_univ hn, smul_eq_mul]
  have hoff_sum : ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁, ⟪v j₁, v j₂⟫ = -Psum := by
    have hrow : ∀ j₁ : Fin n,
        ∑ j₂ ∈ Finset.univ.erase j₁, ⟪v j₁, v j₂⟫ = -‖v j₁‖ ^ 2 := by
      intro j₁
      have h0 : ∑ j₂ : Fin n, ⟪v j₁, v j₂⟫ = 0 := by
        rw [← inner_sum, hsum, inner_zero_right]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), real_inner_self_eq_norm_sq] at h0
      linarith
    simp_rw [hrow, Finset.sum_neg_distrib]
    rfl
  have hoff_term : ∀ i₁ i₂ : Fin b, i₁ ≠ i₂ →
      ∫ idx, ⟪v (idx i₁), v (idx i₂)⟫ ∂μ = -(((n : ℝ) * ((n : ℝ) - 1))⁻¹ * Psum) := by
    intro i₁ i₂ hi
    rw [integral_uniformOn_injective_pair hbn hi (fun j₁ j₂ ↦ ⟪v j₁, v j₂⟫), hoff_sum]
    ring
  have hinner_sum : ∀ i₁ : Fin b,
      ∑ i₂ : Fin b, ∫ idx, ⟪v (idx i₁), v (idx i₂)⟫ ∂μ =
        (n : ℝ)⁻¹ * Psum - ((b : ℝ) - 1) * (((n : ℝ) * ((n : ℝ) - 1))⁻¹ * Psum) := by
    intro i₁
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), hdiag_term i₁]
    have hrest : ∑ i₂ ∈ Finset.univ.erase i₁, ∫ idx, ⟪v (idx i₁), v (idx i₂)⟫ ∂μ =
        ∑ _i₂ ∈ Finset.univ.erase i₁, -(((n : ℝ) * ((n : ℝ) - 1))⁻¹ * Psum) :=
      Finset.sum_congr rfl fun i₂ hi₂ ↦
        hoff_term i₁ i₂ (Finset.ne_of_mem_erase hi₂).symm
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₁),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hb, Nat.cast_one]
    ring
  simp_rw [hinner_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn1
    linarith
  field_simp [hb_ne, hn_ne, hn1_ne]
  ring

end UniformWithoutReplacement

section WithoutReplacementPropA1

variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {L : Fin n → ℝ} {σ : ℝ}
variable {ζ : Ω → Fin n} {b : ℕ → ℕ} {ξ : (t : ℕ) → Ω → Fin (b t) → Fin n}

/-- Unbiasedness of `miniBatchGrad` under uniform without-replacement mini-batch sampling. -/
theorem wor_miniBatchGrad_integral_eq (h : IsWithoutReplacementAssumption P f L σ ζ b ξ)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, miniBatchGrad f (ξ t ω) x ∂P = gradient (empiricalLoss f) x := by
  obtain ⟨hn, _, _, hζ, hmean, _, hb, hmeas_ξ, hindep_t, _, hmap_ζ, hmap_ξ⟩ :=
    (isWithoutReplacementAssumption_iff P f L σ ζ b ξ).mp h
  have : IsProbabilityMeasure P := hindep_t.isProbabilityMeasure
  have hb_pos : 0 < b t := (hb t).1
  have hb_ne : (b t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin (b t))),
      Integrable (fun ω ↦ gradient (f (ξ t ω i)) x) P := by
    intro i _
    have : IsFiniteMeasure (Measure.map (fun ω ↦ ξ t ω i) P) := Measure.isFiniteMeasure_map P _
    have hint_map : Integrable (fun j : Fin n ↦ gradient (f j) x)
        (Measure.map (fun ω ↦ ξ t ω i) P) := Integrable.of_finite
    change Integrable ((fun j : Fin n ↦ gradient (f j) x) ∘ fun ω ↦ ξ t ω i) P
    exact hint_map.comp_measurable (hmeas_ξ t i)
  simp_rw [miniBatchGrad_def]
  rw [integral_smul, integral_finsetSum _ hint]
  have hcoord : ∀ i : Fin (b t),
      ∫ ω, gradient (f (ξ t ω i)) x ∂P = gradient (empiricalLoss f) x := by
    intro i
    have hmeas_t : Measurable (ξ t) := Measurable.of_eval fun k ↦ hmeas_ξ t k
    have hmap_ti : Measure.map (fun ω ↦ ξ t ω i) P = Measure.map ζ P := by
      have hcomp : (fun ω ↦ ξ t ω i) = (fun idx : Fin (b t) → Fin n ↦ idx i) ∘ ξ t := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply i) hmeas_t, hmap_ξ t,
        uniformOn_injective_coord_map hn (hb t).2 i, hmap_ζ]
    have hsm : AEStronglyMeasurable (fun j : Fin n ↦ gradient (f j) x) (Measure.map ζ P) :=
      StronglyMeasurable.of_discrete.aestronglyMeasurable
    have hsm_ti : AEStronglyMeasurable (fun j : Fin n ↦ gradient (f j) x)
        (Measure.map (fun ω ↦ ξ t ω i) P) :=
      StronglyMeasurable.of_discrete.aestronglyMeasurable
    change ∫ ω, (fun j : Fin n ↦ gradient (f j) x) (ξ t ω i) ∂P = _
    have h1 : ∫ ω, (fun j : Fin n ↦ gradient (f j) x) (ξ t ω i) ∂P =
        ∫ j : Fin n, gradient (f j) x ∂(Measure.map (fun ω ↦ ξ t ω i) P) :=
      (integral_map (hmeas_ξ t i).aemeasurable hsm_ti).symm
    have h2 : ∫ ω, (fun j : Fin n ↦ gradient (f j) x) (ζ ω) ∂P =
        ∫ j : Fin n, gradient (f j) x ∂(Measure.map ζ P) :=
      (integral_map hζ.aemeasurable hsm).symm
    rw [h1, hmap_ti, ← h2]
    exact hmean x
  have hsum : ∑ i : Fin (b t), ∫ ω, gradient (f (ξ t ω i)) x ∂P =
      (b t : ℝ) • gradient (empiricalLoss f) x := by
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  rw [hsum, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]

private lemma sum_grad_sub_empirical_eq_zero
    (h : IsWithoutReplacementAssumption P f L σ ζ b ξ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin n, (gradient (f j) x - gradient (empiricalLoss f) x) = 0 := by
  obtain ⟨hn, hsmooth, _⟩ := (isWithoutReplacementAssumption_iff P f L σ ζ b ξ).mp h
  have hsmooth' := (isSmoothLossFamily_iff f L).mp hsmooth
  have hLip : ∀ j, TauCeti.HasLipschitzGrad (L j) (f j) (gradient (f j)) :=
    fun j ↦ (hsmooth' j).2
  have hemp_eq : empiricalLoss f = fun y ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, f (id j) y := by
    ext y; exact empiricalLoss_def f y
  have hemp_grad : gradient (empiricalLoss f) x =
      (n : ℝ)⁻¹ • ∑ j : Fin n, gradient (f j) x := by
    rw [hemp_eq]
    simpa using gradient_weightedAvg hn f L hLip id x
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ n, hemp_grad, smul_smul, mul_inv_cancel₀ hn_ne, one_smul, sub_self]

/-- Exact finite-population variance identity for `miniBatchGrad` under uniform
without-replacement sampling when `1 < n`. -/
theorem wor_miniBatchGrad_variance_eq (h : IsWithoutReplacementAssumption P f L σ ζ b ξ)
    (hn1 : 1 < n) (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖miniBatchGrad f (ξ t ω) x - gradient (empiricalLoss f) x‖ ^ 2 ∂P =
      (((n : ℝ) - (b t : ℝ)) / ((n : ℝ) - 1)) *
        ((b t : ℝ)⁻¹ * ∫ ω, ‖gradient (f (ζ ω)) x - gradient (empiricalLoss f) x‖ ^ 2 ∂P) := by
  obtain ⟨hn, _, _, hζ, _, _, hb, hmeas_ξ, _, _, hmap_ζ, hmap_ξ⟩ :=
    (isWithoutReplacementAssumption_iff P f L σ ζ b ξ).mp h
  have hb_pos : 0 < b t := (hb t).1
  have hb_ne : (b t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  have hmeas_t : Measurable (ξ t) := Measurable.of_eval fun k ↦ hmeas_ξ t k
  let v : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ gradient (f j) x - gradient (empiricalLoss f) x
  have hsum_const : gradient (empiricalLoss f) x =
      (b t : ℝ)⁻¹ • ∑ _i : Fin (b t), gradient (empiricalLoss f) x := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ (b t), smul_smul, inv_mul_cancel₀ hb_ne, one_smul]
  have hdiff : ∀ idx : Fin (b t) → Fin n,
      miniBatchGrad f idx x - gradient (empiricalLoss f) x =
        (b t : ℝ)⁻¹ • ∑ i : Fin (b t), v (idx i) := by
    intro idx
    rw [miniBatchGrad_def]
    conv_lhs => rhs; rw [hsum_const]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hmap_lhs :
      ∫ ω, ‖miniBatchGrad f (ξ t ω) x - gradient (empiricalLoss f) x‖ ^ 2 ∂P =
        ∫ idx : Fin (b t) → Fin n, ‖(b t : ℝ)⁻¹ • ∑ i : Fin (b t), v (idx i)‖ ^ 2
          ∂(uniformOn {idx : Fin (b t) → Fin n | Function.Injective idx}) := by
    simp_rw [hdiff]
    have hsm : AEStronglyMeasurable
        (fun idx : Fin (b t) → Fin n ↦ ‖(b t : ℝ)⁻¹ • ∑ i : Fin (b t), v (idx i)‖ ^ 2)
        (Measure.map (ξ t) P) :=
      StronglyMeasurable.of_discrete.aestronglyMeasurable
    change ∫ ω, (fun idx : Fin (b t) → Fin n ↦
        ‖(b t : ℝ)⁻¹ • ∑ i : Fin (b t), v (idx i)‖ ^ 2) (ξ t ω) ∂P = _
    have hint_eq := (integral_map hmeas_t.aemeasurable hsm).symm
    rw [hint_eq, hmap_ξ t]
  have hmap_rhs :
      ∫ ω, ‖gradient (f (ζ ω)) x - gradient (empiricalLoss f) x‖ ^ 2 ∂P =
        (n : ℝ)⁻¹ * ∑ j : Fin n, ‖v j‖ ^ 2 := by
    have hsm : AEStronglyMeasurable (fun j : Fin n ↦ ‖v j‖ ^ 2)
        (Measure.map ζ P) :=
      StronglyMeasurable.of_discrete.aestronglyMeasurable
    change ∫ ω, (fun j : Fin n ↦ ‖v j‖ ^ 2) (ζ ω) ∂P = _
    have hint_eq := (integral_map hζ.aemeasurable hsm).symm
    rw [hint_eq, hmap_ζ, integral_uniformOn_fin_univ hn, smul_eq_mul]
  rw [hmap_lhs, hmap_rhs]
  exact wor_zero_mean_avg_norm_sq_eq hn1 hb_pos (hb t).2 v
    (sum_grad_sub_empirical_eq_zero h x)

/-- Finite-population variance bound `𝔼[‖∇ f_{S_t}(x) - ∇ f_S(x)‖²] ≤ ((n - b_t) / (n - 1)) *
(σ² / b_t)` for `miniBatchGrad` under uniform without-replacement sampling when `1 < n`. -/
theorem wor_miniBatchGrad_variance_le_fpc (h : IsWithoutReplacementAssumption P f L σ ζ b ξ)
    (hn1 : 1 < n) (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖miniBatchGrad f (ξ t ω) x - gradient (empiricalLoss f) x‖ ^ 2 ∂P ≤
      (((n : ℝ) - (b t : ℝ)) / ((n : ℝ) - 1)) * (σ ^ 2 / (b t : ℝ)) := by
  obtain ⟨_, _, _, _, _, hvar, hb, _, _, _, _, _⟩ :=
    (isWithoutReplacementAssumption_iff P f L σ ζ b ξ).mp h
  have hbn : b t ≤ n := (hb t).2
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn1
    linarith
  have hnum_nonneg : 0 ≤ (n : ℝ) - (b t : ℝ) := by
    have : (b t : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
    linarith
  have hfpc_nonneg : 0 ≤ ((n : ℝ) - (b t : ℝ)) / ((n : ℝ) - 1) :=
    div_nonneg hnum_nonneg hn1_pos.le
  rw [wor_miniBatchGrad_variance_eq h hn1 t x]
  calc (((n : ℝ) - (b t : ℝ)) / ((n : ℝ) - 1)) *
        ((b t : ℝ)⁻¹ * ∫ ω, ‖gradient (f (ζ ω)) x - gradient (empiricalLoss f) x‖ ^ 2 ∂P)
      ≤ (((n : ℝ) - (b t : ℝ)) / ((n : ℝ) - 1)) * ((b t : ℝ)⁻¹ * σ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hvar x) (inv_nonneg.mpr (Nat.cast_nonneg (b t))))
          hfpc_nonneg
    _ = (((n : ℝ) - (b t : ℝ)) / ((n : ℝ) - 1)) * (σ ^ 2 / (b t : ℝ)) := by
        rw [inv_mul_eq_div]

/-- Finite-population correction factor bound: for `1 < n` and `1 ≤ b ≤ n`,
`((n - b) / (n - 1)) * (σ² / b) ≤ σ² / b`. -/
theorem wor_fpc_mul_variance_le {n b : ℕ} (hn1 : 1 < n) (hb1 : 1 ≤ b) (hbn : b ≤ n) (σ : ℝ) :
    (((n : ℝ) - (b : ℝ)) / ((n : ℝ) - 1)) * (σ ^ 2 / (b : ℝ)) ≤ σ ^ 2 / (b : ℝ) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn1
    linarith
  have hrem_le : n - b ≤ n - 1 := Nat.sub_le_sub_left hb1 n
  have hnum_le : (n : ℝ) - (b : ℝ) ≤ (n : ℝ) - 1 := by
    rw [← Nat.cast_sub hbn, ← Nat.cast_one, ← Nat.cast_sub hn1.le]
    exact_mod_cast hrem_le
  have hfac_le : ((n : ℝ) - (b : ℝ)) / ((n : ℝ) - 1) ≤ 1 :=
    (div_le_one hn1_pos).mpr hnum_le
  have hvar_nonneg : 0 ≤ σ ^ 2 / (b : ℝ) :=
    div_nonneg (sq_nonneg σ) (Nat.cast_nonneg b)
  calc (((n : ℝ) - (b : ℝ)) / ((n : ℝ) - 1)) * (σ ^ 2 / (b : ℝ))
      ≤ 1 * (σ ^ 2 / (b : ℝ)) := mul_le_mul_of_nonneg_right hfac_le hvar_nonneg
    _ = σ ^ 2 / (b : ℝ) := one_mul _

/-- Variance bound `𝔼[‖∇ f_{S_t}(x) - ∇ f_S(x)‖²] ≤ σ² / b_t` for `miniBatchGrad` under uniform
without-replacement sampling. -/
theorem wor_miniBatchGrad_variance_le (h : IsWithoutReplacementAssumption P f L σ ζ b ξ)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖miniBatchGrad f (ξ t ω) x - gradient (empiricalLoss f) x‖ ^ 2 ∂P ≤
      σ ^ 2 / (b t : ℝ) := by
  obtain ⟨hn, _, _, _, _, _, hb, _, _, _, _, _⟩ :=
    (isWithoutReplacementAssumption_iff P f L σ ζ b ξ).mp h
  have ⟨hb1, hbn⟩ := hb t
  have hb_pos : 0 < b t := hb1
  have hb_cast_pos : (0 : ℝ) < b t := Nat.cast_pos.mpr hb_pos
  by_cases hn1 : n = 1
  · have hbt1 : b t = 1 := by omega
    have hsum := sum_grad_sub_empirical_eq_zero h x
    have hv0 : gradient (f ⟨0, hn⟩) x - gradient (empiricalLoss f) x = 0 := by
      have hfin : (Finset.univ : Finset (Fin n)) = {⟨0, hn⟩} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
        omega
      simpa [hfin] using hsum
    have hzero : (fun ω ↦ ‖miniBatchGrad f (ξ t ω) x - gradient (empiricalLoss f) x‖ ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      ext ω
      have hidx0 : ξ t ω ⟨0, hb_pos⟩ = ⟨0, hn⟩ := by
        ext
        have hlt := (ξ t ω ⟨0, hb_pos⟩).isLt
        omega
      have hsum1 : ∑ i : Fin (b t), gradient (f (ξ t ω i)) x =
          gradient (f (ξ t ω ⟨0, hb_pos⟩)) x := by
        refine Finset.sum_eq_single (⟨0, hb_pos⟩ : Fin (b t)) ?_ ?_
        · intro i _ hi
          exact absurd (Fin.ext (by have := i.isLt; omega)) hi
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [miniBatchGrad_def, hsum1, hidx0, hbt1, Nat.cast_one, inv_one, one_smul, hv0,
        norm_zero, zero_pow two_ne_zero]
    rw [hzero, integral_zero]
    exact div_nonneg (sq_nonneg σ) hb_cast_pos.le
  · have hn_gt1 : 1 < n := by omega
    exact (wor_miniBatchGrad_variance_le_fpc h hn_gt1 t x).trans
      (wor_fpc_mul_variance_le hn_gt1 hb1 hbn σ)

end WithoutReplacementPropA1

end

end Papers.arxiv_2409_09984
