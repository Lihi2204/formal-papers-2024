module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.InjectivityAlgebra

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Almost-Sure Subspace Separation and Multi-Layer Typical Injectivity

Formalizes the almost-sure ReLU subspace-union separation theorems, the fair-Bernoulli active
support point-mass bound, the inductive prefix-to-full-network typical injectivity transfer for
arbitrary depth, its 2-layer and 3-layer specializations (Lemma 1 and Lemma 2), and the resulting
injectivity capacity upper-bound principles from Mihailo Stojnic, *"Deep ReLU networks --
injectivity capacity upper bounds"*, `arXiv:2412.19677v1` (Sections 2, 3.1, 3.1.1, and 3.2).

## Source Correspondence

- `rowSelectMatrix`, `measurePreserving_rowSelect_stdGaussianMatrix`,
  `ae_reluVec_injOn_biUnion_of_finrank_le`, `ae_reluVec_eq_imp_eq_biUnion_of_finrank_le`:
  Section 2, Equations `(eq:ex1a4a0)`–`(eq:ex1a4a0a3)` (repaired on the finite union of `≤ n`-dim
  subnetwork prefix subspaces without assuming `S₁ ≠ S₂`).
- `measureReal_activeSupportCard_reluVec_mulVec_eq_le`: Asymptotic vanishing of the boundary event
  `‖max(A u₀, 0)‖₀ = n` needed for weak-mode asymptotic injectivity as `n → ∞`.
- `isTypicallyInjectiveByMode_two_of_fRp2_pos`: Section 3.1, Lemma 1 (`lemma:lemma1`, L1206–1224).
- `isTypicallyInjectiveByMode_three_of_fRp3_pos`: Section 3.1.1, Lemma 2 (`lemma:lemma1`,
  L1642–1666).
- `isTypicallyInjectiveByMode_succ_of_fRpMulti_pos`,
  `exists_proportionalRegime_snoc_of_isInjectivelyAdmissible`,
  `injectivityCapacity_le_of_isTypicallyInjective`,
  `injectivityCapacity_le_of_isInjectivelyAdmissible`: Section 2 (`(eq:ex1a3)`) and Section 3.2.

## Formalization Notes

In `(eq:ex1a4a0a2)`–`(eq:ex1a4a0a3)`, two distinct inputs can share the same Layer-1 active support
`S₁ = S₂`; separation instead uses `ae_injOn_mulVec_of_finrank_le` directly on `V₁ ⊔ V₂` (of
dimension `≤ 2n`) across all row subsets `s` of size `≥ 2n`. In weak mode, `f_{rp} > 0` enforces
`≥ n` active outputs rather than `≥ n + 1`, so finite-`n` weak injectivity can fail on a positive-
probability cone, while asymptotic typical weak injectivity holds as `n → ∞` because the boundary
event `{‖max(A u₀, 0)‖₀ = n}` has probability `O(n^{-1/2}) → 0`; see
`Papers/arxiv_2412_19677/README.md`.
-/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2412_19677

/-! ### 1. Row-selection Gaussian isometric invariance -/

public section

/-- Coordinate-embedding matrix `Q ∈ ℝ^{m × k}` whose `j`-th column is the `e j`-th standard basis
vector. -/
def rowSelectMatrix {k m : ℕ} (e : Fin k ↪ Fin m) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i = e j then 1 else 0

theorem rowSelectMatrix_def {k m : ℕ} (e : Fin k ↪ Fin m) :
    rowSelectMatrix e = Matrix.of fun i j ↦ if i = e j then 1 else 0 := by
  unfold rowSelectMatrix; rfl

@[simp]
theorem rowSelectMatrix_apply {k m : ℕ} (e : Fin k ↪ Fin m) (i : Fin m) (j : Fin k) :
    rowSelectMatrix e i j = if i = e j then 1 else 0 := by
  rw [rowSelectMatrix_def, Matrix.of_apply]

/-- Columns of `rowSelectMatrix e` are orthonormal: `Qᵀ * Q = 1`. -/
@[simp]
theorem transpose_mul_rowSelectMatrix {k m : ℕ} (e : Fin k ↪ Fin m) :
    (rowSelectMatrix e)ᵀ * rowSelectMatrix e = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases h : j₁ = j₂
  · subst h
    rw [Finset.sum_eq_single (e j₁)]
    · simp
    · intro i _ hi; simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = e j₁
    · subst hi
      have hne : e j₁ ≠ e j₂ := fun heq ↦ h (e.injective heq)
      simp [hne]
    · simp [hi]

/-- Left multiplication by `(rowSelectMatrix e)ᵀ` extracts the rows indexed by `e`. -/
@[simp]
theorem transpose_mul_rowSelectMatrix_mulVec {k m d : ℕ} (e : Fin k ↪ Fin m)
    (A : Matrix (Fin m) (Fin d) ℝ) (u : Fin d → ℝ) :
    ((rowSelectMatrix e)ᵀ * A).mulVec u = fun j ↦ A.mulVec u (e j) := by
  ext j
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (e j)]
  · simp
  · intro i _ hi; simp [hi]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Extracting `k` distinct rows of `stdGaussianMatrix m d` via `e : Fin k ↪ Fin m` yields
`stdGaussianMatrix k d`. -/
theorem measurePreserving_rowSelect_stdGaussianMatrix {k m : ℕ} (e : Fin k ↪ Fin m) (d : ℕ) :
    MeasurePreserving (fun A : Matrix (Fin m) (Fin d) ℝ ↦ (rowSelectMatrix e)ᵀ * A)
      (stdGaussianMatrix m d) (stdGaussianMatrix k d) :=
  measurePreserving_transpose_mul_stdGaussianMatrix (transpose_mul_rowSelectMatrix e)

end

/-! ### 2. Almost-sure strong and weak ReLU separation on finite subspace unions -/

private lemma eq_on_activeSupport_of_reluVec_eq {m : ℕ} {v₁ v₂ : Fin m → ℝ}
    (h : reluVec v₁ = reluVec v₂) {i : Fin m} (hi : 0 < v₁ i) :
    v₁ i = v₂ i := by
  have h1 : relu (v₁ i) = v₁ i := relu_of_nonneg hi.le
  have h2 : relu (v₂ i) = v₁ i := by
    have hci := (congrFun h i).symm
    rwa [reluVec_apply, reluVec_apply, h1] at hci
  by_cases hv₂ : 0 ≤ v₂ i
  · rw [relu_of_nonneg hv₂] at h2
    exact h2.symm
  · rw [relu_of_nonpos (le_of_not_ge hv₂)] at h2
    linarith

private lemma ae_eq_of_eq_on_finset_of_finrank_le {m d : ℕ}
    (W : Submodule ℝ (Fin d → ℝ)) (s : Finset (Fin m)) (hW : Module.finrank ℝ W ≤ s.card) :
    ∀ᵐ A ∂stdGaussianMatrix m d,
      ∀ u₁ ∈ W, ∀ u₂ ∈ W, (∀ i ∈ s, A.mulVec u₁ i = A.mulVec u₂ i) → u₁ = u₂ := by
  let e : Fin s.card ↪ Fin m := (s.orderEmbOfFin rfl).toEmbedding
  have hinj : ∀ᵐ B ∂stdGaussianMatrix s.card d, Set.InjOn B.mulVec (W : Set (Fin d → ℝ)) := by
    simpa [scaledGaussianMatrix_one] using
      ae_injOn_mulVec_of_finrank_le W hW (one_ne_zero : (1 : ℝ) ≠ 0)
  have hpull :=
    (measurePreserving_rowSelect_stdGaussianMatrix e d).quasiMeasurePreserving.ae hinj
  filter_upwards [hpull] with A hA u₁ hu₁ u₂ hu₂ heq
  refine hA hu₁ hu₂ ?_
  rw [transpose_mul_rowSelectMatrix_mulVec, transpose_mul_rowSelectMatrix_mulVec]
  ext j
  exact heq (e j) (s.orderEmbOfFin_mem rfl j)

public section

/-- **Almost-sure strong single-layer ReLU separation on a finite union of subspaces.** Given a
finite family `S` of subspaces of `ℝᵈ` each of dimension `≤ n`, almost every `m × d` standard
Gaussian matrix `A` separates all pairs `u₁, u₂ ∈ ⋃ V ∈ S, V` whenever `reluVec (A u₁)` has at
least `2 n` strictly positive coordinates. -/
theorem ae_reluVec_injOn_biUnion_of_finrank_le {m d n : ℕ}
    (S : Finset (Submodule ℝ (Fin d → ℝ))) (hS : ∀ V ∈ S, Module.finrank ℝ V ≤ n) :
    ∀ᵐ A ∂stdGaussianMatrix m d,
      ∀ u₁ ∈ (⋃ V ∈ S, (V : Set (Fin d → ℝ))),
      ∀ u₂ ∈ (⋃ V ∈ S, (V : Set (Fin d → ℝ))),
        2 * n ≤ activeSupportCard (reluVec (A.mulVec u₁)) →
        reluVec (A.mulVec u₁) = reluVec (A.mulVec u₂) → u₁ = u₂ := by
  classical
  let subSets : Finset (Finset (Fin m)) := Finset.univ.filter fun s ↦ 2 * n ≤ s.card
  have hae : ∀ᵐ A ∂stdGaussianMatrix m d,
      ∀ V₁ ∈ S, ∀ V₂ ∈ S, ∀ s ∈ subSets,
        ∀ u₁ ∈ V₁ ⊔ V₂, ∀ u₂ ∈ V₁ ⊔ V₂,
          (∀ i ∈ s, A.mulVec u₁ i = A.mulVec u₂ i) → u₁ = u₂ := by
    rw [Filter.eventually_all_finset]
    intro V₁ hV₁
    rw [Filter.eventually_all_finset]
    intro V₂ hV₂
    rw [Filter.eventually_all_finset]
    intro s hs
    have hdim : Module.finrank ℝ (V₁ ⊔ V₂ : Submodule ℝ (Fin d → ℝ)) ≤ s.card := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
      have h1 := hS V₁ hV₁
      have h2 := hS V₂ hV₂
      have hs' : 2 * n ≤ s.card := (Finset.mem_filter.mp hs).2
      omega
    exact ae_eq_of_eq_on_finset_of_finrank_le (V₁ ⊔ V₂) s hdim
  filter_upwards [hae] with A hA u₁ hu₁ u₂ hu₂ hcard heq
  obtain ⟨V₁, hV₁, hu₁V⟩ := Set.mem_iUnion₂.mp hu₁
  obtain ⟨V₂, hV₂, hu₂V⟩ := Set.mem_iUnion₂.mp hu₂
  let s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < A.mulVec u₁ i
  have hs_mem : s ∈ subSets := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
    rw [activeSupportCard_reluVec, activeSupportCard_def] at hcard
    exact hcard
  refine hA V₁ hV₁ V₂ hV₂ s hs_mem u₁ (Submodule.mem_sup_left hu₁V)
    u₂ (Submodule.mem_sup_right hu₂V) fun i hi ↦ ?_
  exact eq_on_activeSupport_of_reluVec_eq heq (Finset.mem_filter.mp hi).2

/-- **Almost-sure weak single-layer ReLU separation on a finite union of subspaces.** Given a
finite family `S` of subspaces of `ℝᵈ` each of dimension `≤ n` and a fixed vector `u₀ ∈ ℝᵈ`, almost
every `m × d` standard Gaussian matrix `A` uniquely identifies `u₀` against all `u ∈ ⋃ V ∈ S, V`
whenever `reluVec (A u₀)` has at least `n + 1` strictly positive coordinates. -/
theorem ae_reluVec_eq_imp_eq_biUnion_of_finrank_le {m d n : ℕ}
    (S : Finset (Submodule ℝ (Fin d → ℝ))) (hS : ∀ V ∈ S, Module.finrank ℝ V ≤ n)
    (u₀ : Fin d → ℝ) :
    ∀ᵐ A ∂stdGaussianMatrix m d,
      n + 1 ≤ activeSupportCard (reluVec (A.mulVec u₀)) →
      ∀ u ∈ (⋃ V ∈ S, (V : Set (Fin d → ℝ))),
        reluVec (A.mulVec u) = reluVec (A.mulVec u₀) → u = u₀ := by
  classical
  let subSets : Finset (Finset (Fin m)) := Finset.univ.filter fun s ↦ n + 1 ≤ s.card
  have hae : ∀ᵐ A ∂stdGaussianMatrix m d,
      ∀ V ∈ S, ∀ s ∈ subSets,
        ∀ u₁ ∈ V ⊔ (ℝ ∙ u₀), ∀ u₂ ∈ V ⊔ (ℝ ∙ u₀),
          (∀ i ∈ s, A.mulVec u₁ i = A.mulVec u₂ i) → u₁ = u₂ := by
    rw [Filter.eventually_all_finset]
    intro V hV
    rw [Filter.eventually_all_finset]
    intro s hs
    have hspan : Module.finrank ℝ (ℝ ∙ u₀) ≤ 1 := by
      by_cases hu₀ : u₀ = 0
      · subst hu₀
        rw [Submodule.span_zero_singleton, finrank_bot]
        exact Nat.zero_le 1
      · rw [finrank_span_singleton hu₀]
    have hdim : Module.finrank ℝ (V ⊔ (ℝ ∙ u₀) : Submodule ℝ (Fin d → ℝ)) ≤ s.card := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (ℝ ∙ u₀)
      have hV' := hS V hV
      have hs' : n + 1 ≤ s.card := (Finset.mem_filter.mp hs).2
      omega
    exact ae_eq_of_eq_on_finset_of_finrank_le (V ⊔ (ℝ ∙ u₀)) s hdim
  filter_upwards [hae] with A hA hcard u hu heq
  obtain ⟨V, hV, huV⟩ := Set.mem_iUnion₂.mp hu
  let s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < A.mulVec u₀ i
  have hs_mem : s ∈ subSets := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
    rw [activeSupportCard_reluVec, activeSupportCard_def] at hcard
    exact hcard
  have heq' : ∀ i ∈ s, A.mulVec u i = A.mulVec u₀ i := fun i hi ↦
    (eq_on_activeSupport_of_reluVec_eq heq.symm (Finset.mem_filter.mp hi).2).symm
  exact hA V hV s hs_mem u (Submodule.mem_sup_left huV)
    u₀ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u₀)) heq'

end

/-! ### 3. Fair-Bernoulli active-support point-mass bound -/

private lemma centralBinom_sq_bound : ∀ r : ℕ,
    (2 * r + 1) * (Nat.centralBinom r) ^ 2 ≤ 4 ^ (2 * r)
  | 0 => by simp
  | r + 1 => by
    have ih := centralBinom_sq_bound r
    have hid := Nat.succ_mul_centralBinom_succ r
    have hstep : (r + 1) ^ 2 * ((2 * (r + 1) + 1) * (Nat.centralBinom (r + 1)) ^ 2) ≤
        (r + 1) ^ 2 * 4 ^ (2 * (r + 1)) := by
      calc (r + 1) ^ 2 * ((2 * (r + 1) + 1) * (Nat.centralBinom (r + 1)) ^ 2)
          = (2 * r + 3) * ((r + 1) * Nat.centralBinom (r + 1)) ^ 2 := by ring
        _ = (2 * r + 3) * (2 * (2 * r + 1) * Nat.centralBinom r) ^ 2 := by rw [hid]
        _ = 4 * (2 * r + 3) * (2 * r + 1) * ((2 * r + 1) * (Nat.centralBinom r) ^ 2) := by ring
        _ ≤ 4 * (2 * r + 3) * (2 * r + 1) * 4 ^ (2 * r) :=
            Nat.mul_le_mul_left _ ih
        _ ≤ 16 * (r + 1) ^ 2 * 4 ^ (2 * r) := by
            refine Nat.mul_le_mul_right _ ?_
            nlinarith
        _ = (r + 1) ^ 2 * 4 ^ (2 * (r + 1)) := by ring
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)

private lemma mul_choose_half_sq_le_four_pow (m : ℕ) :
    m * (m.choose (m / 2)) ^ 2 ≤ 4 ^ m := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · have hdiv : 2 * r / 2 = r := by omega
    rw [hdiv, ← Nat.centralBinom_eq_two_mul_choose]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ (2 * r))).trans (centralBinom_sq_bound r)
  · have hdiv : (2 * r + 1) / 2 = r := by omega
    rw [hdiv]
    have hle : (2 * r + 1).choose r ≤ 2 * Nat.centralBinom r := by
      cases r with
      | zero => simp
      | succ k =>
        have hmid : (2 * k + 2).choose k ≤ (2 * k + 2).choose (k + 1) := by
          simpa [show (2 * k + 2) / 2 = k + 1 by omega] using Nat.choose_le_middle k (2 * k + 2)
        calc (2 * (k + 1) + 1).choose (k + 1)
            = (2 * k + 2).choose k + (2 * k + 2).choose (k + 1) :=
              Nat.choose_succ_succ (2 * k + 2) k
          _ ≤ (2 * k + 2).choose (k + 1) + (2 * k + 2).choose (k + 1) :=
              Nat.add_le_add_right hmid _
          _ = 2 * Nat.centralBinom (k + 1) := by
              rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = 2 * k + 2 by omega]
              ring
    calc (2 * r + 1) * ((2 * r + 1).choose r) ^ 2
        ≤ (2 * r + 1) * (2 * Nat.centralBinom r) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)
      _ = 4 * ((2 * r + 1) * (Nat.centralBinom r) ^ 2) := by ring
      _ ≤ 4 * 4 ^ (2 * r) := Nat.mul_le_mul_left 4 (centralBinom_sq_bound r)
      _ = 4 ^ (2 * r + 1) := by ring

private lemma choose_mul_half_pow_le_sqrt_two_div {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (m.choose n : ℝ) * (1 / 2 : ℝ) ^ m ≤ √2 / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (hn.trans hnm)
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsm_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hmid : (m.choose n : ℝ) ≤ (m.choose (m / 2) : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_middle n m)
  have hnat : (m : ℝ) * (m.choose (m / 2) : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
    exact_mod_cast mul_choose_half_sq_le_four_pow m
  have hpow : ((1 / 2 : ℝ) ^ m) ^ 2 * (4 : ℝ) ^ m = 1 := by
    rw [← pow_mul, show (1 / 2 : ℝ) ^ (m * 2) = ((1 / 2 : ℝ) ^ 2) ^ m by rw [← pow_mul]; ring,
      ← mul_pow]
    norm_num
  have hsq : ((m.choose (m / 2) : ℝ) * (1 / 2 : ℝ) ^ m * √(m : ℝ)) ^ 2 ≤ 1 := by
    calc ((m.choose (m / 2) : ℝ) * (1 / 2 : ℝ) ^ m * √(m : ℝ)) ^ 2
        = ((m : ℝ) * (m.choose (m / 2) : ℝ) ^ 2) * ((1 / 2 : ℝ) ^ m) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
      _ ≤ (4 : ℝ) ^ m * ((1 / 2 : ℝ) ^ m) ^ 2 :=
          mul_le_mul_of_nonneg_right hnat (sq_nonneg _)
      _ = 1 := by linarith [hpow]
  have h1 : (m.choose (m / 2) : ℝ) * (1 / 2 : ℝ) ^ m ≤ 1 / √(m : ℝ) := by
    rw [le_div_iff₀ hsm_pos]
    have hnn : 0 ≤ (m.choose (m / 2) : ℝ) * (1 / 2 : ℝ) ^ m * √(m : ℝ) :=
      mul_nonneg (by positivity) hsm_pos.le
    nlinarith
  have h2 : 1 / √(m : ℝ) ≤ √2 / √(n : ℝ) := by
    have hle_sqrt : √(n : ℝ) ≤ √(m : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr hnm)
    have h1le : (1 : ℝ) ≤ √2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc 1 / √(m : ℝ) ≤ 1 / √(n : ℝ) := one_div_le_one_div_of_le hsn_pos hle_sqrt
      _ ≤ √2 / √(n : ℝ) := div_le_div_of_nonneg_right h1le hsn_pos.le
  calc (m.choose n : ℝ) * (1 / 2 : ℝ) ^ m
      ≤ (m.choose (m / 2) : ℝ) * (1 / 2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hmid (by positivity)
    _ ≤ 1 / √(m : ℝ) := h1
    _ ≤ √2 / √(n : ℝ) := h2

private lemma gaussianReal_zero_one_real_Ioi :
    (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) = 1 / 2 := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := (1 : ℝ≥0))
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext t; simp
  have hneg : (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) =
      (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) := by
    simpa [Measure.real, Measure.map_apply measurable_neg measurableSet_Ioi, hpre] using
      congrArg (fun ν : Measure ℝ ↦ ν.real (Set.Ioi (0 : ℝ))) hmap
  have hzero : (gaussianReal 0 1).real ({0} : Set ℝ) = 0 := by
    have hac := gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    simp [Measure.real, hac Real.volume_singleton]
  have hunion : Set.Iio (0 : ℝ) ∪ {0} ∪ Set.Ioi (0 : ℝ) = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ,
      iff_true]
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr h
  have hd1 : Disjoint (Set.Iio (0 : ℝ)) ({0} : Set ℝ) := Set.disjoint_singleton_right.mpr (by simp)
  have hd2 : Disjoint (Set.Iio (0 : ℝ) ∪ {0}) (Set.Ioi (0 : ℝ)) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h2 h1,
      Set.disjoint_singleton_left.mpr (by simp)⟩
  have htot : (gaussianReal 0 1).real (Set.Iio (0 : ℝ) ∪ {0} ∪ Set.Ioi (0 : ℝ)) = 1 := by
    rw [hunion]; simp [Measure.real]
  rw [measureReal_union hd2 measurableSet_Ioi,
    measureReal_union hd1 (measurableSet_singleton 0), hneg, hzero, add_zero] at htot
  linarith

private lemma gaussianReal_zero_one_real_Iic :
    (gaussianReal 0 1).real (Set.Iic (0 : ℝ)) = 1 / 2 := by
  have hc : Set.Iic (0 : ℝ) = (Set.Ioi (0 : ℝ))ᶜ := by ext t; simp
  rw [hc, probReal_compl_eq_one_sub measurableSet_Ioi, gaussianReal_zero_one_real_Ioi]
  norm_num

public section

/-- **Fair-Bernoulli active-support point-mass bound.** For any nonzero vector `u₀ ∈ ℝᵈ` and any
`1 ≤ n`, the probability under `A ~ stdGaussianMatrix m d` that `reluVec (A u₀)` has exactly `n`
strictly positive coordinates is at most `√2 / √n`. -/
theorem measureReal_activeSupportCard_reluVec_mulVec_eq_le {m d n : ℕ}
    {u₀ : Fin d → ℝ} (hu₀ : u₀ ≠ 0) (hn : 1 ≤ n) :
    (stdGaussianMatrix m d).real
      {A | activeSupportCard (reluVec (A.mulVec u₀)) = n} ≤ √2 / √(n : ℝ) := by
  classical
  by_cases hnm : n ≤ m
  · have hnu : 0 < euclNorm u₀ :=
      lt_of_le_of_ne (euclNorm_nonneg u₀) (Ne.symm (mt (euclNorm_eq_zero_iff u₀).mp hu₀))
    let q : Fin d → ℝ := (euclNorm u₀)⁻¹ • u₀
    have hq_norm : euclNorm q = 1 := by
      rw [euclNorm_smul, abs_of_pos (inv_pos.mpr hnu), inv_mul_cancel₀ hnu.ne']
    let R : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun k _ ↦ q k
    have hR : Rᵀ * R = 1 := by
      ext a b; fin_cases a; fin_cases b
      simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
        ↓reduceIte, ← sq, ← euclNorm_sq, hq_norm, one_pow]
    let emb : Fin m ↪ Fin m × Fin 1 := ⟨fun i ↦ (i, 0), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    let μ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
    have hmp : MeasurePreserving (fun A : Matrix (Fin m) (Fin d) ℝ ↦ fun i : Fin m ↦ (A * R) i 0)
        (stdGaussianMatrix m d) μ :=
      ((TauCeti.measurePreserving_pi_comp_embedding
          (fun _ : Fin m × Fin 1 ↦ gaussianReal 0 1) emb).comp
        (measurePreserving_entry_stdGaussianMatrix m 1)).comp
        (measurePreserving_mul_right_stdGaussianMatrix hR)
    let Φ : Matrix (Fin m) (Fin d) ℝ → (Fin m → ℝ) := fun A i ↦ (A * R) i 0
    have hΦ_sign (A : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) :
        0 < Φ A i ↔ 0 < A.mulVec u₀ i := by
      have hval : Φ A i = (euclNorm u₀)⁻¹ * A.mulVec u₀ i := by
        simp only [Φ, R, q, Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hval, mul_pos_iff_of_pos_left (inv_pos.mpr hnu)]
    let C : Finset (Fin m) → Set (Fin m → ℝ) := fun s ↦
      Set.univ.pi fun i : Fin m ↦ if i ∈ s then Set.Ioi (0 : ℝ) else Set.Iic (0 : ℝ)
    let P : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard n
    let U : Set (Fin m → ℝ) := ⋃ s ∈ P, C s
    have hC_meas (s : Finset (Fin m)) : MeasurableSet (C s) :=
      MeasurableSet.univ_pi fun i ↦ by
        by_cases hi : i ∈ s <;> simp [hi, measurableSet_Ioi, measurableSet_Iic]
    have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion P fun s _ ↦ hC_meas s
    have hsub : {A : Matrix (Fin m) (Fin d) ℝ |
        activeSupportCard (reluVec (A.mulVec u₀)) = n} ⊆ Φ ⁻¹' U := by
      intro A hA
      rw [Set.mem_ofPred_eq, activeSupportCard_reluVec, activeSupportCard_def] at hA
      let s : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < A.mulVec u₀ i
      refine Set.mem_iUnion₂.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hA⟩, ?_⟩
      intro i _
      by_cases hi : i ∈ s
      · simp only [hi, ↓reduceIte, Set.mem_Ioi, hΦ_sign]
        exact (Finset.mem_filter.mp hi).2
      · simp only [hi, ↓reduceIte, Set.mem_Iic]
        have hnot : ¬ (0 < A.mulVec u₀ i) := fun hpos ↦
          hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
        exact le_of_not_gt (mt (hΦ_sign A i).mp hnot)
    have hC_real (s : Finset (Fin m)) : μ.real (C s) = (1 / 2 : ℝ) ^ m := by
      rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
      have hterm (i : Fin m) :
          (gaussianReal 0 1 (if i ∈ s then Set.Ioi (0 : ℝ) else Set.Iic (0 : ℝ))).toReal =
            1 / 2 := by
        change (gaussianReal 0 1).real (if i ∈ s then Set.Ioi (0 : ℝ) else Set.Iic (0 : ℝ)) = 1 / 2
        by_cases hi : i ∈ s
        · simp [hi, gaussianReal_zero_one_real_Ioi]
        · simp [hi, gaussianReal_zero_one_real_Iic]
      simp [hterm]
    have hpre_eq : (stdGaussianMatrix m d).real (Φ ⁻¹' U) = μ.real U := by
      rw [Measure.real, Measure.real, ← hmp.map_eq, Measure.map_apply hmp.measurable hU_meas]
    calc (stdGaussianMatrix m d).real {A | activeSupportCard (reluVec (A.mulVec u₀)) = n}
        ≤ (stdGaussianMatrix m d).real (Φ ⁻¹' U) := measureReal_mono hsub
      _ = μ.real U := hpre_eq
      _ ≤ ∑ s ∈ P, μ.real (C s) := measureReal_biUnion_finset_le P C
      _ = (m.choose n : ℝ) * (1 / 2 : ℝ) ^ m := by
          simp [P, hC_real, Finset.card_powersetCard]
      _ ≤ √2 / √(n : ℝ) := choose_mul_half_pow_le_sqrt_two_div hn hnm
  · push Not at hnm
    have hemp : {A : Matrix (Fin m) (Fin d) ℝ |
        activeSupportCard (reluVec (A.mulVec u₀)) = n} = ∅ := by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      rw [activeSupportCard_reluVec, activeSupportCard_def] at h
      have hle : (Finset.univ.filter fun i : Fin m ↦ 0 < A.mulVec u₀ i).card ≤ m := by
        simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin m ↦ 0 < A.mulVec u₀ i)
      omega
    rw [hemp, measureReal_empty]
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end

/-! ### 4. Inductive multi-layer typical injectivity transfer, Lemma 1, Lemma 2, and capacity -/

local instance instSecondCountableTopologyMatrix (m n : Type*) [Countable m] [Countable n] :
    SecondCountableTopology (Matrix m n ℝ) :=
  ({ toEquiv := Matrix.of.symm
     continuous_toFun :=
       continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)
     continuous_invFun :=
       continuous_matrixOf.mpr continuous_id } :
    Matrix m n ℝ ≃ₜ (m → n → ℝ)).secondCountableTopology

private lemma continuous_reluVec {m : ℕ} : Continuous (reluVec (m := m)) := by
  rw [continuous_pi_iff]
  intro i
  have h : (fun x : Fin m → ℝ ↦ reluVec x i) = fun x ↦ max (x i) 0 := by
    funext x; rw [reluVec_apply, relu_def]
  rw [h]
  exact (continuous_apply i).max continuous_const

private lemma continuous_reluNet : ∀ {L : ℕ} (dims : Fin (L + 1) → ℕ),
    Continuous (fun p : ((l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) ×
        (Fin (dims 0) → ℝ) ↦ reluNet dims p.1 p.2)
  | 0, dims => by
    have h : (fun p : ((l : Fin 0) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) ×
        (Fin (dims 0) → ℝ) ↦ reluNet dims p.1 p.2) = Prod.snd := by
      funext p; simp [reluNet_zero]
    rw [h]; exact continuous_snd
  | L + 1, dims => by
    have ih := continuous_reluNet (fun j ↦ dims j.castSucc)
    have hsub : Continuous (fun p :
        ((l : Fin (L + 1)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) ×
          (Fin (dims 0) → ℝ) ↦
        ((fun l : Fin L ↦ p.1 l.castSucc), (p.2 : Fin (dims (Fin.castSucc 0)) → ℝ))) :=
      (continuous_pi fun l ↦ (continuous_apply l.castSucc).comp continuous_fst).prodMk
        continuous_snd
    have hlast : Continuous (fun p :
        ((l : Fin (L + 1)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) ×
          (Fin (dims 0) → ℝ) ↦ p.1 (Fin.last L)) :=
      (continuous_apply (Fin.last L)).comp continuous_fst
    have h : (fun p :
        ((l : Fin (L + 1)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) ×
          (Fin (dims 0) → ℝ) ↦ reluNet dims p.1 p.2) =
        fun p ↦ reluVec ((p.1 (Fin.last L)).mulVec
          (reluNet (fun j ↦ dims j.castSucc) (fun l ↦ p.1 l.castSucc) p.2)) := by
      funext p; rw [reluNet_succ]
    rw [h]
    exact continuous_reluVec.comp (hlast.matrix_mulVec (ih.comp hsub))

private lemma measurableSet_forall_ne_of_pos {Ω E F : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [SeminormedAddCommGroup E] [ProperSpace E] [TopologicalSpace F] [T2Space F]
    {Q : Ω × E → ℝ} {g h : Ω × E → F}
    (hQ : Continuous Q) (hg : Continuous g) (hh : Continuous h) :
    MeasurableSet {ω : Ω | ∀ x : E, 0 < Q (ω, x) → g (ω, x) ≠ h (ω, x)} := by
  let B (k : ℕ) := Metric.closedBall (0 : E) (k : ℝ)
  have hcomp (k : ℕ) : CompactSpace (B k) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) (k : ℝ))
  let C (k r : ℕ) : Set (Ω × B k) :=
    {q | (r + 1 : ℝ)⁻¹ ≤ Q (q.1, q.2.1) ∧ g (q.1, q.2.1) = h (q.1, q.2.1)}
  have hpair (k : ℕ) : Continuous (fun q : Ω × B k ↦ (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hC_closed (k r : ℕ) : IsClosed (C k r) :=
    (isClosed_le continuous_const (hQ.comp (hpair k))).inter
      (isClosed_eq (hg.comp (hpair k)) (hh.comp (hpair k)))
  have himg_closed (k r : ℕ) : IsClosed (Prod.fst '' C k r) :=
    @isClosedMap_fst_of_compactSpace Ω (B k) _ _ (hcomp k) _ (hC_closed k r)
  have hcompl : ({ω : Ω | ∀ x : E, 0 < Q (ω, x) → g (ω, x) ≠ h (ω, x)})ᶜ =
      ⋃ (k : ℕ) (r : ℕ), Prod.fst '' C k r := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_ne_iff,
      Set.mem_iUnion, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨x, hpos, heq⟩
      obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
      obtain ⟨r, hr⟩ := exists_nat_one_div_lt hpos
      have hxB : x ∈ B k := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hk
      exact ⟨k, r, ω, ⟨x, hxB⟩, ⟨by simpa [one_div] using hr.le, heq⟩, rfl⟩
    · rintro ⟨k, r, _, ⟨x, _⟩, ⟨hr, heq⟩, rfl⟩
      have hpos : (0 : ℝ) < (r + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      exact ⟨x, hpos.trans_le hr, heq⟩
  rw [← MeasurableSet.compl_iff, hcompl]
  exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun r ↦ (himg_closed k r).measurableSet

private lemma measurableSet_injective_reluNet {L : ℕ} (dims : Fin (L + 1) → ℕ) :
    MeasurableSet {W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ |
      Function.Injective (reluNet dims W)} := by
  have hset :
      {W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ |
        Function.Injective (reluNet dims W)} =
      {W | ∀ p : (Fin (dims 0) → ℝ) × (Fin (dims 0) → ℝ),
        0 < dist p.1 p.2 → reluNet dims W p.1 ≠ reluNet dims W p.2} := by
    ext W
    simp only [Set.mem_ofPred_eq, Function.Injective, Prod.forall, dist_pos]
    exact ⟨fun hinj x₁ x₂ hne heq ↦ hne (hinj heq), fun h x₁ x₂ heq ↦ by
      by_contra hne; exact h x₁ x₂ hne heq⟩
  rw [hset]
  have h1 : Continuous (fun q :
      ((l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) ×
        ((Fin (dims 0) → ℝ) × (Fin (dims 0) → ℝ)) ↦ (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have h2 : Continuous (fun q :
      ((l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) ×
        ((Fin (dims 0) → ℝ) × (Fin (dims 0) → ℝ)) ↦ (q.1, q.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  exact measurableSet_forall_ne_of_pos
    ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))
    ((continuous_reluNet dims).comp h1)
    ((continuous_reluNet dims).comp h2)

private lemma measurableSet_weakInjective_reluNet {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (x₀ : Fin (dims 0) → ℝ) :
    MeasurableSet {W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ |
      ∀ x, reluNet dims W x = reluNet dims W x₀ → x = x₀} := by
  have hset :
      {W : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ |
        ∀ x, reluNet dims W x = reluNet dims W x₀ → x = x₀} =
      {W | ∀ x : Fin (dims 0) → ℝ, 0 < dist x x₀ → reluNet dims W x ≠ reluNet dims W x₀} := by
    ext W
    simp only [Set.mem_ofPred_eq, dist_pos]
    exact ⟨fun h x hne heq ↦ hne (h x heq), fun h x heq ↦ by
      by_contra hne; exact h x hne heq⟩
  rw [hset]
  have h0 : Continuous (fun q :
      ((l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ) ×
        (Fin (dims 0) → ℝ) ↦ (q.1, x₀)) :=
    continuous_fst.prodMk continuous_const
  exact measurableSet_forall_ne_of_pos
    (continuous_snd.dist continuous_const)
    (continuous_reluNet dims)
    ((continuous_reluNet dims).comp h0)

private lemma measurePreserving_splitLast_matrixChainMeasure {L : ℕ} (dims : Fin (L + 2) → ℕ) :
    MeasurePreserving
      (fun W : (l : Fin (L + 1)) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ ↦
        ((fun l : Fin L ↦ W l.castSucc), W (Fin.last L)))
      (matrixChainMeasure dims (fun _ ↦ 1))
      ((matrixChainMeasure (fun j ↦ dims j.castSucc) (fun _ ↦ 1)).prod
        (stdGaussianMatrix (dims (Fin.last (L + 1))) (dims (Fin.last L).castSucc))) := by
  let α : Fin (L + 1) → Type := fun l ↦ Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ
  let μl : (l : Fin (L + 1)) → Measure (α l) :=
    fun l ↦ scaledGaussianMatrix (dims l.succ) (dims l.castSucc) 1
  let e : ((l : Fin (L + 1)) → α l) ≃ᵐ ((l : Fin L) → α l.castSucc) × α (Fin.last L) :=
    { toFun := fun W ↦ ((fun l ↦ W l.castSucc), W (Fin.last L))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun W ↦ funext fun l ↦
        Fin.lastCases (Fin.snoc_last _ _) (fun k ↦ Fin.snoc_castSucc _ _ k) l
      right_inv := fun p ↦ Prod.ext (funext fun l ↦ Fin.snoc_castSucc p.2 p.1 l)
        (Fin.snoc_last p.2 p.1)
      measurable_toFun := (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply l.castSucc).prodMk
        (measurable_pi_apply (Fin.last L))
      measurable_invFun := by
        change Measurable fun p : ((l : Fin L) → α l.castSucc) × α (Fin.last L) ↦
          Fin.snoc p.1 p.2
        exact measurable_pi_iff.mpr fun l ↦ Fin.lastCases
          (by
            have h : (fun p : ((l : Fin L) → α l.castSucc) × α (Fin.last L) ↦
                Fin.snoc p.1 p.2 (Fin.last L)) = Prod.snd :=
              funext fun p ↦ Fin.snoc_last p.2 p.1
            rw [h]; exact measurable_snd)
          (fun k ↦ by
            have h : (fun p : ((l : Fin L) → α l.castSucc) × α (Fin.last L) ↦
                Fin.snoc p.1 p.2 k.castSucc) = (fun f ↦ f k) ∘ Prod.fst :=
              funext fun p ↦ Fin.snoc_castSucc p.2 p.1 k
            rw [h]; exact (measurable_pi_apply k).comp measurable_fst) l }
  have hsnoc : MeasurePreserving e.symm
      ((Measure.pi fun l : Fin L ↦ μl l.castSucc).prod (μl (Fin.last L))) (Measure.pi μl) := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    have hpre : e.symm ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi fun l : Fin L ↦ s l.castSucc) ×ˢ s (Fin.last L) := by
      ext ⟨f, x⟩
      have he : e.symm (f, x) = Fin.snoc f x := rfl
      simp only [Set.mem_preimage, he, Set.mem_univ_pi, Set.mem_prod]
      exact ⟨fun h ↦ ⟨fun l ↦ by simpa [Fin.snoc_castSucc] using h l.castSucc,
          by simpa [Fin.snoc_last] using h (Fin.last L)⟩,
        fun ⟨hf, hx⟩ l ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hx)
          (fun k ↦ by simpa [Fin.snoc_castSucc] using hf k) l⟩
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
      Measure.pi_pi, Fin.prod_univ_castSucc]
  have hlast_eq : μl (Fin.last L) =
      stdGaussianMatrix (dims (Fin.last (L + 1))) (dims (Fin.last L).castSucc) := by
    simp [μl, scaledGaussianMatrix_one]
  simpa [matrixChainMeasure_def, μl, hlast_eq, e] using hsnoc.symm e.symm

private lemma measureReal_inter_ge_of_measurableSet {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (F : Set α) {M : Set α} (hM : MeasurableSet M) :
    μ.real F + μ.real M - 1 ≤ μ.real (F ∩ M) := by
  have hsub : F ⊆ (F ∩ M) ∪ Mᶜ := fun x hx ↦ by
    by_cases hm : x ∈ M
    · exact Or.inl ⟨hx, hm⟩
    · exact Or.inr hm
  have hle : μ.real F ≤ μ.real (F ∩ M) + μ.real Mᶜ :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub hM] at hle
  linarith

private lemma measurableSet_strongSep_prod {L : ℕ} (dims' : Fin (L + 1) → ℕ)
    (mLast n : ℕ) :
    MeasurableSet {p :
      ((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
        Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ |
      ∀ x₁ x₂ : Fin (dims' 0) → ℝ,
        2 * n ≤ activeSupportCard (reluVec (p.2.mulVec (reluNet dims' p.1 x₁))) →
        reluVec (p.2.mulVec (reluNet dims' p.1 x₁)) =
          reluVec (p.2.mulVec (reluNet dims' p.1 x₂)) →
        reluNet dims' p.1 x₁ = reluNet dims' p.1 x₂} := by
  classical
  have hu₁ : Continuous (fun q :
      (((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
        Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ) ×
      ((Fin (dims' 0) → ℝ) × (Fin (dims' 0) → ℝ)) ↦ reluNet dims' q.1.1 q.2.1) :=
    (continuous_reluNet dims').comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have hu₂ : Continuous (fun q :
      (((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
        Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ) ×
      ((Fin (dims' 0) → ℝ) × (Fin (dims' 0) → ℝ)) ↦ reluNet dims' q.1.1 q.2.2) :=
    (continuous_reluNet dims').comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have hA : Continuous (fun q :
      (((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
        Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ) ×
      ((Fin (dims' 0) → ℝ) × (Fin (dims' 0) → ℝ)) ↦ q.1.2) :=
    continuous_snd.comp continuous_fst
  by_cases hn : n = 0
  · subst hn
    have hset :
        {p : ((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
            Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ |
          ∀ x₁ x₂ : Fin (dims' 0) → ℝ,
            0 ≤ activeSupportCard (reluVec (p.2.mulVec (reluNet dims' p.1 x₁))) →
            reluVec (p.2.mulVec (reluNet dims' p.1 x₁)) =
              reluVec (p.2.mulVec (reluNet dims' p.1 x₂)) →
            reluNet dims' p.1 x₁ = reluNet dims' p.1 x₂} =
        {p | ∀ q : (Fin (dims' 0) → ℝ) × (Fin (dims' 0) → ℝ),
          0 < dist (reluNet dims' p.1 q.1) (reluNet dims' p.1 q.2) →
          reluVec (p.2.mulVec (reluNet dims' p.1 q.1)) ≠
            reluVec (p.2.mulVec (reluNet dims' p.1 q.2))} := by
      ext p; simp only [Nat.zero_le, forall_true_left, Set.mem_ofPred_eq, Prod.forall, dist_pos]
      exact ⟨fun h x₁ x₂ hne heq ↦ hne (h x₁ x₂ heq), fun h x₁ x₂ heq ↦ by
        by_contra hne; exact h x₁ x₂ hne heq⟩
    simp only [Nat.mul_zero]
    rw [hset]
    exact measurableSet_forall_ne_of_pos (hu₁.dist hu₂)
      (continuous_reluVec.comp (hA.matrix_mulVec hu₁))
      (continuous_reluVec.comp (hA.matrix_mulVec hu₂))
  · have hn_pos : 0 < 2 * n := by omega
    let subSets : Finset (Finset (Fin mLast)) := Finset.univ.filter fun s ↦ 2 * n ≤ s.card
    let piece (s : Finset (Fin mLast)) :
        Set (((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
          Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ) :=
      if hs : s.Nonempty then
        {p | ∀ q : (Fin (dims' 0) → ℝ) × (Fin (dims' 0) → ℝ),
          0 < min (dist (reluNet dims' p.1 q.1) (reluNet dims' p.1 q.2))
            (s.inf' hs fun i ↦ p.2.mulVec (reluNet dims' p.1 q.1) i) →
          reluVec (p.2.mulVec (reluNet dims' p.1 q.1)) ≠
            reluVec (p.2.mulVec (reluNet dims' p.1 q.2))}
      else Set.univ
    have hpiece_meas (s : Finset (Fin mLast)) (hs : s.Nonempty) : MeasurableSet (piece s) := by
      simp only [piece, hs, ↓reduceDIte]
      have hinf : Continuous (fun q :
          (((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
            Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ) ×
          ((Fin (dims' 0) → ℝ) × (Fin (dims' 0) → ℝ)) ↦
          s.inf' hs fun i ↦ q.1.2.mulVec (reluNet dims' q.1.1 q.2.1) i) :=
        Continuous.finset_inf'_apply hs fun i _ ↦ (continuous_apply i).comp (hA.matrix_mulVec hu₁)
      exact measurableSet_forall_ne_of_pos ((hu₁.dist hu₂).min hinf)
        (continuous_reluVec.comp (hA.matrix_mulVec hu₁))
        (continuous_reluVec.comp (hA.matrix_mulVec hu₂))
    have hne_of_mem {s : Finset (Fin mLast)} (hs : s ∈ subSets) : s.Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le hn_pos (Finset.mem_filter.mp hs).2)
    have hset :
        {p : ((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
            Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ |
          ∀ x₁ x₂ : Fin (dims' 0) → ℝ,
            2 * n ≤ activeSupportCard (reluVec (p.2.mulVec (reluNet dims' p.1 x₁))) →
            reluVec (p.2.mulVec (reluNet dims' p.1 x₁)) =
              reluVec (p.2.mulVec (reluNet dims' p.1 x₂)) →
            reluNet dims' p.1 x₁ = reluNet dims' p.1 x₂} =
        ⋂ s ∈ subSets, piece s := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hp s hs
        simp only [piece, hne_of_mem hs, ↓reduceDIte, Set.mem_ofPred_eq, Prod.forall, lt_min_iff,
          Finset.lt_inf'_iff, dist_pos]
        rintro x₁ x₂ ⟨hne, hall⟩ heq
        have hcard : 2 * n ≤ activeSupportCard (reluVec (p.2.mulVec (reluNet dims' p.1 x₁))) := by
          rw [activeSupportCard_reluVec, activeSupportCard_def]
          exact (Finset.mem_filter.mp hs).2.trans (Finset.card_le_card fun i hi ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩)
        exact hne (hp x₁ x₂ hcard heq)
      · intro hp x₁ x₂ hcard heq
        by_contra hne
        let s : Finset (Fin mLast) :=
          Finset.univ.filter fun i ↦ 0 < p.2.mulVec (reluNet dims' p.1 x₁) i
        have hs : s ∈ subSets := by
          rw [activeSupportCard_reluVec, activeSupportCard_def] at hcard
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, hcard⟩
        have hps := hp s hs
        simp only [piece, hne_of_mem hs, ↓reduceDIte, Set.mem_ofPred_eq, Prod.forall, lt_min_iff,
          Finset.lt_inf'_iff, dist_pos] at hps
        exact hps x₁ x₂ ⟨hne, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩ heq
    rw [hset]
    exact Finset.measurableSet_biInter subSets fun s hs ↦ hpiece_meas s (hne_of_mem hs)

private lemma measurableSet_weakSep_prod {L : ℕ} (dims' : Fin (L + 1) → ℕ)
    (mLast n : ℕ) (x₀ : Fin (dims' 0) → ℝ) :
    MeasurableSet {p :
      ((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
        Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ |
      ∀ x : Fin (dims' 0) → ℝ,
        n + 1 ≤ activeSupportCard (reluVec (p.2.mulVec (reluNet dims' p.1 x₀))) →
        reluVec (p.2.mulVec (reluNet dims' p.1 x)) =
          reluVec (p.2.mulVec (reluNet dims' p.1 x₀)) →
        reluNet dims' p.1 x = reluNet dims' p.1 x₀} := by
  classical
  let subSets : Finset (Finset (Fin mLast)) := Finset.univ.filter fun s ↦ n + 1 ≤ s.card
  have hne_of_mem {s : Finset (Fin mLast)} (hs : s ∈ subSets) : s.Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos n) (Finset.mem_filter.mp hs).2)
  let piece (s : Finset (Fin mLast)) :
      Set (((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
        Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ) :=
    if hs : s.Nonempty then
      {p | ∀ x : Fin (dims' 0) → ℝ,
        0 < min (dist (reluNet dims' p.1 x) (reluNet dims' p.1 x₀))
          (s.inf' hs fun i ↦ p.2.mulVec (reluNet dims' p.1 x₀) i) →
        reluVec (p.2.mulVec (reluNet dims' p.1 x)) ≠
          reluVec (p.2.mulVec (reluNet dims' p.1 x₀))}
    else Set.univ
  have hpiece_meas (s : Finset (Fin mLast)) (hs : s.Nonempty) : MeasurableSet (piece s) := by
    simp only [piece, hs, ↓reduceDIte]
    have hu : Continuous (fun q :
        (((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
          Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ) ×
        (Fin (dims' 0) → ℝ) ↦ reluNet dims' q.1.1 q.2) :=
      (continuous_reluNet dims').comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hu₀ : Continuous (fun q :
        (((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
          Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ) ×
        (Fin (dims' 0) → ℝ) ↦ reluNet dims' q.1.1 x₀) :=
      (continuous_reluNet dims').comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_const)
    have hA : Continuous (fun q :
        (((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
          Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ) ×
        (Fin (dims' 0) → ℝ) ↦ q.1.2) :=
      continuous_snd.comp continuous_fst
    have hinf : Continuous (fun q :
        (((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
          Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ) ×
        (Fin (dims' 0) → ℝ) ↦
        s.inf' hs fun i ↦ q.1.2.mulVec (reluNet dims' q.1.1 x₀) i) :=
      Continuous.finset_inf'_apply hs fun i _ ↦ (continuous_apply i).comp (hA.matrix_mulVec hu₀)
    exact measurableSet_forall_ne_of_pos ((hu.dist hu₀).min hinf)
      (continuous_reluVec.comp (hA.matrix_mulVec hu))
      (continuous_reluVec.comp (hA.matrix_mulVec hu₀))
  have hset :
      {p : ((l : Fin L) → Matrix (Fin (dims' l.succ)) (Fin (dims' l.castSucc)) ℝ) ×
          Matrix (Fin mLast) (Fin (dims' (Fin.last L))) ℝ |
        ∀ x : Fin (dims' 0) → ℝ,
          n + 1 ≤ activeSupportCard (reluVec (p.2.mulVec (reluNet dims' p.1 x₀))) →
          reluVec (p.2.mulVec (reluNet dims' p.1 x)) =
            reluVec (p.2.mulVec (reluNet dims' p.1 x₀)) →
          reluNet dims' p.1 x = reluNet dims' p.1 x₀} =
      ⋂ s ∈ subSets, piece s := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hp s hs
      simp only [piece, hne_of_mem hs, ↓reduceDIte, Set.mem_ofPred_eq, lt_min_iff,
        Finset.lt_inf'_iff, dist_pos]
      rintro x ⟨hne, hall⟩ heq
      have hcard : n + 1 ≤ activeSupportCard (reluVec (p.2.mulVec (reluNet dims' p.1 x₀))) := by
        rw [activeSupportCard_reluVec, activeSupportCard_def]
        exact (Finset.mem_filter.mp hs).2.trans (Finset.card_le_card fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩)
      exact hne (hp x hcard heq)
    · intro hp x hcard heq
      by_contra hne
      let s : Finset (Fin mLast) :=
        Finset.univ.filter fun i ↦ 0 < p.2.mulVec (reluNet dims' p.1 x₀) i
      have hs : s ∈ subSets := by
        rw [activeSupportCard_reluVec, activeSupportCard_def] at hcard
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ s, hcard⟩
      have hps := hp s hs
      simp only [piece, hne_of_mem hs, ↓reduceDIte, Set.mem_ofPred_eq, lt_min_iff,
        Finset.lt_inf'_iff, dist_pos] at hps
      exact hps x ⟨hne, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩ heq
  rw [hset]
  exact Finset.measurableSet_biInter subSets fun s hs ↦ hpiece_meas s (hne_of_mem hs)

private lemma measurableSet_activeSupportCard_eq {m : ℕ} (k : ℕ) :
    MeasurableSet {v : Fin m → ℝ | activeSupportCard v = k} := by
  classical
  let P : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard k
  let C (s : Finset (Fin m)) : Set (Fin m → ℝ) :=
    Set.univ.pi fun i : Fin m ↦ if i ∈ s then Set.Ioi (0 : ℝ) else Set.Iic (0 : ℝ)
  have hset : {v : Fin m → ℝ | activeSupportCard v = k} = ⋃ s ∈ P, C s := by
    ext v
    simp only [Set.mem_ofPred_eq, activeSupportCard_def, Set.mem_iUnion, P, C,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, Set.mem_univ_pi]
    constructor
    · intro hk
      refine ⟨Finset.univ.filter fun i ↦ 0 < v i, hk, fun i ↦ ?_⟩
      by_cases hi : 0 < v i <;> simp [hi, le_of_not_gt]
    · rintro ⟨s, rfl, hs⟩
      have hfilt : (Finset.univ.filter fun i : Fin m ↦ 0 < v i) = s := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsi := hs i
        by_cases hi : i ∈ s
        · simp only [hi, ↓reduceIte, Set.mem_Ioi] at hsi; exact ⟨fun _ ↦ hi, fun _ ↦ hsi⟩
        · simp only [hi, ↓reduceIte, Set.mem_Iic] at hsi
          exact ⟨fun hpos ↦ absurd hpos (not_lt_of_ge hsi), fun h ↦ absurd h hi⟩
      rw [hfilt]
  rw [hset]
  exact Finset.measurableSet_biUnion P fun s _ ↦ MeasurableSet.univ_pi fun i ↦ by
    by_cases hi : i ∈ s <;> simp [hi, measurableSet_Ioi, measurableSet_Iic]

public section

/-- Typical global (strong) injectivity implies mode-indexed typical injectivity in either mode. -/
theorem IsTypicallyInjective.isTypicallyInjectiveByMode {L : ℕ} {m : ℕ → Fin (L + 1) → ℕ}
    (h : IsTypicallyInjective m) (mode : InjectivityMode) :
    IsTypicallyInjectiveByMode mode m := by
  cases mode
  · rw [isTypicallyInjectiveByMode_weak, isTypicallyWeaklyInjective_iff]
    rw [isTypicallyInjective_iff] at h
    intro xBar
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
    · exact Filter.Eventually.of_forall fun n ↦
        measureReal_mono fun W hW x hx ↦ hW hx
    · exact Filter.Eventually.of_forall fun _ ↦ measureReal_le_one
  · rwa [isTypicallyInjectiveByMode_strong]

/-- **Inductive `(L + 1)`-layer typical injectivity transfer.** For any architecture sequence
`m : ℕ → Fin (L + 2) → ℕ` with `m n 0 = n`, if the `L`-layer prefix architecture is typically
injective (in `mode`) and `ℙ(0 < fRpMulti mode (m n) W) → 1` as `n → ∞`, then the full
`(L + 1)`-layer architecture is typically injective (in `mode`). -/
theorem isTypicallyInjectiveByMode_succ_of_fRpMulti_pos (mode : InjectivityMode) {L : ℕ}
    {m : ℕ → Fin (L + 2) → ℕ} (hm0 : ∀ n, m n 0 = n)
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hfRp : Tendsto
      (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real {W | 0 < fRpMulti mode (m n) W})
      atTop (nhds 1)) :
    IsTypicallyInjectiveByMode mode m := by
  let mPrev : ℕ → Fin (L + 1) → ℕ := fun n j ↦ m n j.castSucc
  have hinf_le (n : ℕ) : Finset.univ.inf' Finset.univ_nonempty (mPrev n) ≤ n := by
    calc Finset.univ.inf' Finset.univ_nonempty (mPrev n) ≤ mPrev n 0 :=
          Finset.inf'_le _ (Finset.mem_univ 0)
      _ = n := hm0 n
  cases mode
  · rw [isTypicallyInjectiveByMode_weak, isTypicallyWeaklyInjective_iff] at hPrev ⊢
    intro xBar
    have hsqrt_zero : Tendsto (fun n : ℕ ↦ √2 / √(n : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (nhds 0) :=
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
          (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa [div_eq_mul_inv] using h1.const_mul √2
    let lower (n : ℕ) : ℝ :=
      (matrixChainMeasure (m n) (fun _ ↦ 1)).real {W | 0 < fRpMulti .weak (m n) W} +
        (matrixChainMeasure (mPrev n) (fun _ ↦ 1)).real
          {W' | ∀ x, reluNet (mPrev n) W' x = reluNet (mPrev n) W' (xBar n) → x = xBar n} -
        1 - √2 / √(n : ℝ)
    have hlower_tendsto : Tendsto lower atTop (nhds 1) := by
      have hsum := (hfRp.add (hPrev xBar)).sub (tendsto_const_nhds (x := (1 : ℝ)))
      have hsub := hsum.sub hsqrt_zero
      simpa [lower, mPrev] using hsub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      let μ := matrixChainMeasure (m n) (fun _ ↦ 1)
      let μPrev := matrixChainMeasure (mPrev n) (fun _ ↦ 1)
      let μLast := stdGaussianMatrix (m n (Fin.last (L + 1))) (mPrev n (Fin.last L))
      let ν := μPrev.prod μLast
      let F := {W | 0 < fRpMulti .weak (m n) W}
      let Gprev := {W' | ∀ x, reluNet (mPrev n) W' x = reluNet (mPrev n) W' (xBar n) → x = xBar n}
      let Target := {W | ∀ x, reluNet (m n) W x = reluNet (m n) W (xBar n) → x = xBar n}
      by_cases hx₀ : xBar n = 0
      · have hFT : F ⊆ Target := by
          intro W hW x heq
          rw [hx₀, reluNet_zero_input] at heq
          rw [hx₀]
          by_contra hxne
          have hcard := threshold_le_activeSupportCard_of_fRpMulti_pos hW hxne
          rw [InjectivityMode.threshold_weak, hm0 n, heq] at hcard
          have h0 : activeSupportCard (0 : Fin (m n (Fin.last (L + 1))) → ℝ) = 0 := by
            simp [activeSupportCard_def]
          omega
        have hle1 : μPrev.real Gprev ≤ 1 := measureReal_le_one
        have hpos_sq : 0 ≤ √2 / √(n : ℝ) := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hmono : μ.real F ≤ μ.real Target := measureReal_mono hFT
        dsimp [lower]
        linarith
      · let Ψ : ((l : Fin (L + 1)) → Matrix (Fin (m n l.succ)) (Fin (m n l.castSucc)) ℝ) →
            ((l : Fin L) → Matrix (Fin (mPrev n l.succ)) (Fin (mPrev n l.castSucc)) ℝ) ×
              Matrix (Fin (m n (Fin.last (L + 1)))) (Fin (mPrev n (Fin.last L))) ℝ :=
          fun W ↦ ((fun l : Fin L ↦ W l.castSucc), W (Fin.last L))
        have hmp : MeasurePreserving Ψ μ ν := measurePreserving_splitLast_matrixChainMeasure (m n)
        let M₁ := Gprev ×ˢ (Set.univ : Set (Matrix (Fin (m n (Fin.last (L + 1))))
          (Fin (mPrev n (Fin.last L))) ℝ))
        have hG_meas : MeasurableSet Gprev := measurableSet_weakInjective_reluNet (mPrev n) (xBar n)
        have hM₁_meas : MeasurableSet M₁ := hG_meas.prod MeasurableSet.univ
        have hM₁_real : ν.real M₁ = μPrev.real Gprev := by
          simp [M₁, ν, Measure.real, Measure.prod_prod]
        let M₂ := {p :
          ((l : Fin L) → Matrix (Fin (mPrev n l.succ)) (Fin (mPrev n l.castSucc)) ℝ) ×
            Matrix (Fin (m n (Fin.last (L + 1)))) (Fin (mPrev n (Fin.last L))) ℝ |
          ∀ x : Fin (mPrev n 0) → ℝ,
            n + 1 ≤ activeSupportCard (reluVec (p.2.mulVec (reluNet (mPrev n) p.1 (xBar n)))) →
            reluVec (p.2.mulVec (reluNet (mPrev n) p.1 x)) =
              reluVec (p.2.mulVec (reluNet (mPrev n) p.1 (xBar n))) →
            reluNet (mPrev n) p.1 x = reluNet (mPrev n) p.1 (xBar n)}
        have hM₂_meas : MeasurableSet M₂ :=
          measurableSet_weakSep_prod (mPrev n) (m n (Fin.last (L + 1))) n (xBar n)
        have hM₂_ae : ∀ᵐ p ∂ν, p ∈ M₂ := by
          refine (Measure.ae_prod_iff_ae_ae hM₂_meas).mpr (ae_of_all _ fun W' ↦ ?_)
          obtain ⟨S, hScov, hSdim⟩ := exists_finset_subspaces_reluNet (mPrev n) W'
          have hSn : ∀ V ∈ S, Module.finrank ℝ V ≤ n :=
            fun V hV ↦ (hSdim V hV).trans (hinf_le n)
          filter_upwards [ae_reluVec_eq_imp_eq_biUnion_of_finrank_le S hSn
            (reluNet (mPrev n) W' (xBar n))] with A hA x hcard heq
          exact hA hcard (reluNet (mPrev n) W' x) (hScov ⟨x, rfl⟩) heq
        have hM₂_compl : ν.real M₂ᶜ = 0 := by
          have h0 : ν M₂ᶜ = 0 := ae_iff.mp hM₂_ae
          simp [Measure.real, h0]
        let B := {p :
          ((l : Fin L) → Matrix (Fin (mPrev n l.succ)) (Fin (mPrev n l.castSucc)) ℝ) ×
            Matrix (Fin (m n (Fin.last (L + 1)))) (Fin (mPrev n (Fin.last L))) ℝ |
          reluNet (mPrev n) p.1 (xBar n) ≠ 0 ∧
            activeSupportCard (reluVec (p.2.mulVec (reluNet (mPrev n) p.1 (xBar n)))) = n}
        have hB_meas : MeasurableSet B := by
          have hu₀_cont : Continuous (fun p :
              ((l : Fin L) → Matrix (Fin (mPrev n l.succ)) (Fin (mPrev n l.castSucc)) ℝ) ×
                Matrix (Fin (m n (Fin.last (L + 1)))) (Fin (mPrev n (Fin.last L))) ℝ ↦
              reluNet (mPrev n) p.1 (xBar n)) :=
            (continuous_reluNet (mPrev n)).comp (continuous_fst.prodMk continuous_const)
          have hmul_cont : Continuous (fun p :
              ((l : Fin L) → Matrix (Fin (mPrev n l.succ)) (Fin (mPrev n l.castSucc)) ℝ) ×
                Matrix (Fin (m n (Fin.last (L + 1)))) (Fin (mPrev n (Fin.last L))) ℝ ↦
              p.2.mulVec (reluNet (mPrev n) p.1 (xBar n))) :=
            continuous_snd.matrix_mulVec hu₀_cont
          have h1 : MeasurableSet {p :
              ((l : Fin L) → Matrix (Fin (mPrev n l.succ)) (Fin (mPrev n l.castSucc)) ℝ) ×
                Matrix (Fin (m n (Fin.last (L + 1)))) (Fin (mPrev n (Fin.last L))) ℝ |
              reluNet (mPrev n) p.1 (xBar n) ≠ 0} :=
            (isOpen_compl_singleton.preimage hu₀_cont).measurableSet
          have h2 : MeasurableSet {p :
              ((l : Fin L) → Matrix (Fin (mPrev n l.succ)) (Fin (mPrev n l.castSucc)) ℝ) ×
                Matrix (Fin (m n (Fin.last (L + 1)))) (Fin (mPrev n (Fin.last L))) ℝ |
              activeSupportCard (reluVec (p.2.mulVec (reluNet (mPrev n) p.1 (xBar n)))) = n} := by
            have heq_set : {p :
                ((l : Fin L) → Matrix (Fin (mPrev n l.succ)) (Fin (mPrev n l.castSucc)) ℝ) ×
                  Matrix (Fin (m n (Fin.last (L + 1)))) (Fin (mPrev n (Fin.last L))) ℝ |
                activeSupportCard (reluVec (p.2.mulVec (reluNet (mPrev n) p.1 (xBar n)))) = n} =
                (fun p ↦ p.2.mulVec (reluNet (mPrev n) p.1 (xBar n))) ⁻¹'
                  {v | activeSupportCard v = n} := by
              ext p; simp [activeSupportCard_reluVec]
            rw [heq_set]
            exact hmul_cont.measurable (measurableSet_activeSupportCard_eq n)
          exact h1.inter h2
        have hB_real : ν.real B ≤ √2 / √(n : ℝ) := by
          have hrhs_nn : 0 ≤ √2 / √(n : ℝ) := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hslice (W' : (l : Fin L) →
              Matrix (Fin (mPrev n l.succ)) (Fin (mPrev n l.castSucc)) ℝ) :
              μLast (Prod.mk W' ⁻¹' B) ≤ ENNReal.ofReal (√2 / √(n : ℝ)) := by
            by_cases hu₀ : reluNet (mPrev n) W' (xBar n) = 0
            · have hemp : Prod.mk W' ⁻¹' B = ∅ := by ext A; simp [B, hu₀]
              simp [hemp]
            · have hset : Prod.mk W' ⁻¹' B =
                  {A | activeSupportCard
                    (reluVec (A.mulVec (reluNet (mPrev n) W' (xBar n)))) = n} := by
                ext A; simp [B, hu₀]
              rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top μLast _)]
              exact ENNReal.ofReal_le_ofReal
                (measureReal_activeSupportCard_reluVec_mulVec_eq_le hu₀ hn)
          have hprod_le : ν B ≤ ENNReal.ofReal (√2 / √(n : ℝ)) := by
            rw [Measure.prod_apply hB_meas]
            calc ∫⁻ W', μLast (Prod.mk W' ⁻¹' B) ∂μPrev
                ≤ ∫⁻ _, ENNReal.ofReal (√2 / √(n : ℝ)) ∂μPrev := lintegral_mono hslice
              _ = ENNReal.ofReal (√2 / √(n : ℝ)) := by simp [μPrev]
          rw [Measure.real, ← ENNReal.toReal_ofReal hrhs_nn]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le
        let M := (M₁ ∩ M₂) ∩ Bᶜ
        have hM_meas : MeasurableSet M := (hM₁_meas.inter hM₂_meas).inter hB_meas.compl
        have hMc_sub : Mᶜ ⊆ (M₁ᶜ ∪ M₂ᶜ) ∪ B := by
          intro p hp
          simp only [M, Set.mem_compl_iff, Set.mem_inter_iff, not_and_or, not_not] at hp
          rcases hp with (h1 | h2) | hb
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr hb
        have hM_real : μPrev.real Gprev - √2 / √(n : ℝ) ≤ ν.real M := by
          have hMc_le : ν.real Mᶜ ≤ ν.real M₁ᶜ + ν.real M₂ᶜ + ν.real B := by
            have h1 := measureReal_mono (μ := ν) hMc_sub
            have h2 := measureReal_union_le (μ := ν) (M₁ᶜ ∪ M₂ᶜ) B
            have h3 := measureReal_union_le (μ := ν) M₁ᶜ M₂ᶜ
            linarith
          rw [probReal_compl_eq_one_sub hM_meas, probReal_compl_eq_one_sub hM₁_meas,
            hM₁_real, hM₂_compl] at hMc_le
          linarith
        have hΨM_meas : MeasurableSet (Ψ ⁻¹' M) := hmp.measurable hM_meas
        have hΨM_real : μ.real (Ψ ⁻¹' M) = ν.real M := by
          rw [Measure.real, Measure.real, ← hmp.map_eq, Measure.map_apply hmp.measurable hM_meas]
        have hsub_T : F ∩ Ψ ⁻¹' M ⊆ Target := by
          rintro W ⟨hF, ⟨⟨hM₁W, hM₂W⟩, hBW⟩⟩ x heq
          let W' : (l : Fin L) → Matrix (Fin (mPrev n l.succ)) (Fin (mPrev n l.castSucc)) ℝ :=
            fun l ↦ W l.castSucc
          let A := W (Fin.last L)
          let u₀ := reluNet (mPrev n) W' (xBar n)
          have hu₀_ne : u₀ ≠ 0 := by
            intro h0
            have hzero : reluNet (mPrev n) W' 0 = u₀ := by rw [reluNet_zero_input, h0]
            exact hx₀ (hM₁W.1 0 hzero).symm
          have hge_n : n ≤ activeSupportCard (reluVec (A.mulVec u₀)) := by
            have hcard := threshold_le_activeSupportCard_of_fRpMulti_pos hF hx₀
            rw [InjectivityMode.threshold_weak, hm0 n, reluNet_succ] at hcard
            exact hcard
          have hne_n : activeSupportCard (reluVec (A.mulVec u₀)) ≠ n :=
            fun heqn ↦ hBW ⟨hu₀_ne, heqn⟩
          have hge_succ : n + 1 ≤ activeSupportCard (reluVec (A.mulVec u₀)) := by omega
          rw [reluNet_succ, reluNet_succ] at heq
          have hu_eq : reluNet (mPrev n) W' x = u₀ := hM₂W x hge_succ heq
          exact hM₁W.1 x hu_eq
        have hinter := measureReal_inter_ge_of_measurableSet (μ := μ) F hΨM_meas
        have hmono := measureReal_mono (μ := μ) hsub_T
        rw [hΨM_real] at hinter
        dsimp [lower]
        linarith
    · exact Filter.Eventually.of_forall fun _ ↦ measureReal_le_one
  · rw [isTypicallyInjectiveByMode_strong, isTypicallyInjective_iff] at hPrev ⊢
    let lower (n : ℕ) : ℝ :=
      (matrixChainMeasure (m n) (fun _ ↦ 1)).real {W | 0 < fRpMulti .strong (m n) W} +
        (matrixChainMeasure (mPrev n) (fun _ ↦ 1)).real
          {W' | Function.Injective (reluNet (mPrev n) W')} - 1
    have hlower_tendsto : Tendsto lower atTop (nhds 1) := by
      have hsum := (hfRp.add hPrev).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa [lower, mPrev] using hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds ?_ ?_
    · refine Filter.Eventually.of_forall fun n ↦ ?_
      let μ := matrixChainMeasure (m n) (fun _ ↦ 1)
      let μPrev := matrixChainMeasure (mPrev n) (fun _ ↦ 1)
      let μLast := stdGaussianMatrix (m n (Fin.last (L + 1))) (mPrev n (Fin.last L))
      let ν := μPrev.prod μLast
      let F := {W | 0 < fRpMulti .strong (m n) W}
      let Gprev := {W' | Function.Injective (reluNet (mPrev n) W')}
      let Target := {W | Function.Injective (reluNet (m n) W)}
      let Ψ : ((l : Fin (L + 1)) → Matrix (Fin (m n l.succ)) (Fin (m n l.castSucc)) ℝ) →
          ((l : Fin L) → Matrix (Fin (mPrev n l.succ)) (Fin (mPrev n l.castSucc)) ℝ) ×
            Matrix (Fin (m n (Fin.last (L + 1)))) (Fin (mPrev n (Fin.last L))) ℝ :=
        fun W ↦ ((fun l : Fin L ↦ W l.castSucc), W (Fin.last L))
      have hmp : MeasurePreserving Ψ μ ν := measurePreserving_splitLast_matrixChainMeasure (m n)
      let M₁ := Gprev ×ˢ (Set.univ : Set (Matrix (Fin (m n (Fin.last (L + 1))))
        (Fin (mPrev n (Fin.last L))) ℝ))
      have hM₁_meas : MeasurableSet M₁ :=
        (measurableSet_injective_reluNet (mPrev n)).prod MeasurableSet.univ
      have hM₁_real : ν.real M₁ = μPrev.real Gprev := by
        simp [M₁, ν, Measure.real, Measure.prod_prod]
      let M₂ := {p :
        ((l : Fin L) → Matrix (Fin (mPrev n l.succ)) (Fin (mPrev n l.castSucc)) ℝ) ×
          Matrix (Fin (m n (Fin.last (L + 1)))) (Fin (mPrev n (Fin.last L))) ℝ |
        ∀ x₁ x₂ : Fin (mPrev n 0) → ℝ,
          2 * n ≤ activeSupportCard (reluVec (p.2.mulVec (reluNet (mPrev n) p.1 x₁))) →
          reluVec (p.2.mulVec (reluNet (mPrev n) p.1 x₁)) =
            reluVec (p.2.mulVec (reluNet (mPrev n) p.1 x₂)) →
          reluNet (mPrev n) p.1 x₁ = reluNet (mPrev n) p.1 x₂}
      have hM₂_meas : MeasurableSet M₂ :=
        measurableSet_strongSep_prod (mPrev n) (m n (Fin.last (L + 1))) n
      have hM₂_ae : ∀ᵐ p ∂ν, p ∈ M₂ := by
        refine (Measure.ae_prod_iff_ae_ae hM₂_meas).mpr (ae_of_all _ fun W' ↦ ?_)
        obtain ⟨S, hScov, hSdim⟩ := exists_finset_subspaces_reluNet (mPrev n) W'
        have hSn : ∀ V ∈ S, Module.finrank ℝ V ≤ n :=
          fun V hV ↦ (hSdim V hV).trans (hinf_le n)
        filter_upwards [ae_reluVec_injOn_biUnion_of_finrank_le S hSn] with A hA x₁ x₂ hcard heq
        exact hA (reluNet (mPrev n) W' x₁) (hScov ⟨x₁, rfl⟩)
          (reluNet (mPrev n) W' x₂) (hScov ⟨x₂, rfl⟩) hcard heq
      have hM₂_compl : ν.real M₂ᶜ = 0 := by
        have h0 : ν M₂ᶜ = 0 := ae_iff.mp hM₂_ae
        simp [Measure.real, h0]
      let M := M₁ ∩ M₂
      have hM_meas : MeasurableSet M := hM₁_meas.inter hM₂_meas
      have hM_real : μPrev.real Gprev ≤ ν.real M := by
        have hMc_sub : Mᶜ ⊆ M₁ᶜ ∪ M₂ᶜ := fun p hp ↦ by
          simp only [M, Set.mem_compl_iff, Set.mem_inter_iff, not_and_or] at hp
          exact hp
        have hMc_le : ν.real Mᶜ ≤ ν.real M₁ᶜ + ν.real M₂ᶜ :=
          (measureReal_mono hMc_sub).trans (measureReal_union_le _ _)
        rw [probReal_compl_eq_one_sub hM_meas, probReal_compl_eq_one_sub hM₁_meas,
          hM₁_real, hM₂_compl] at hMc_le
        linarith
      have hΨM_meas : MeasurableSet (Ψ ⁻¹' M) := hmp.measurable hM_meas
      have hΨM_real : μ.real (Ψ ⁻¹' M) = ν.real M := by
        rw [Measure.real, Measure.real, ← hmp.map_eq, Measure.map_apply hmp.measurable hM_meas]
      have hsub_T : F ∩ Ψ ⁻¹' M ⊆ Target := by
        rintro W ⟨hF, ⟨hM₁W, hM₂W⟩⟩ x₁ x₂ heq
        by_cases hx₁ : x₁ = 0
        · by_cases hx₂ : x₂ = 0
          · rw [hx₁, hx₂]
          · have hcard := threshold_le_activeSupportCard_of_fRpMulti_pos hF hx₂
            rw [InjectivityMode.threshold_strong, hm0 n, reluNet_succ] at hcard
            rw [reluNet_succ, reluNet_succ] at heq
            exact (hM₁W.1 (hM₂W x₂ x₁ hcard heq.symm)).symm
        · have hcard := threshold_le_activeSupportCard_of_fRpMulti_pos hF hx₁
          rw [InjectivityMode.threshold_strong, hm0 n, reluNet_succ] at hcard
          rw [reluNet_succ, reluNet_succ] at heq
          exact hM₁W.1 (hM₂W x₁ x₂ hcard heq)
      have hinter := measureReal_inter_ge_of_measurableSet (μ := μ) F hΨM_meas
      have hmono := measureReal_mono (μ := μ) hsub_T
      rw [hΨM_real] at hinter
      dsimp [lower]
      linarith
    · exact Filter.Eventually.of_forall fun _ ↦ measureReal_le_one

/-- **2-layer algebraic injectivity representation (Lemma 1, `lemma:lemma1`, L1206–1224).** If the
first-layer subnetwork of `m : ℕ → Fin 3 → ℕ` (`m n 0 = n`) is typically injective in `mode` and
`ℙ(0 < fRp2 mode (W 0) (W 1)) → 1` as `n → ∞`, then the 2-layer Gaussian ReLU network is typically
injective in `mode`. -/
theorem isTypicallyInjectiveByMode_two_of_fRp2_pos (mode : InjectivityMode)
    {m : ℕ → Fin 3 → ℕ} (hm0 : ∀ n, m n 0 = n)
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hfRp : Tendsto
      (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real {W | 0 < fRp2 mode (W 0) (W 1)})
      atTop (nhds 1)) :
    IsTypicallyInjectiveByMode mode m := by
  refine isTypicallyInjectiveByMode_succ_of_fRpMulti_pos mode hm0 hPrev ?_
  simpa only [fRpMulti_two_eq_fRp2] using hfRp

/-- **3-layer algebraic injectivity representation (Lemma 2, `lemma:lemma1`, L1642–1666).** If the
2-layer prefix subnetwork of `m : ℕ → Fin 4 → ℕ` (`m n 0 = n`) is typically injective in `mode`
and `ℙ(0 < fRp3 mode (W 0) (W 1) (W 2)) → 1` as `n → ∞`, then the 3-layer Gaussian ReLU network is
typically injective in `mode`. -/
theorem isTypicallyInjectiveByMode_three_of_fRp3_pos (mode : InjectivityMode)
    {m : ℕ → Fin 4 → ℕ} (hm0 : ∀ n, m n 0 = n)
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hfRp : Tendsto
      (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real
        {W | 0 < fRp3 mode (W 0) (W 1) (W 2)})
      atTop (nhds 1)) :
    IsTypicallyInjectiveByMode mode m := by
  refine isTypicallyInjectiveByMode_succ_of_fRpMulti_pos mode hm0 hPrev ?_
  simpa only [fRpMulti_three_eq_fRp3] using hfRp

/-- Extending an injectively admissible prefix profile `αPrev : Fin L → ℝ` by a final expansion
ratio `αL ≥ 0` yields a proportional dimension sequence `m : ℕ → Fin (L + 2) → ℕ` whose initial
`L`-layer prefix subnetwork is typically globally injective. -/
theorem exists_proportionalRegime_snoc_of_isInjectivelyAdmissible {L : ℕ}
    {αPrev : Fin L → ℝ} (hAdm : IsInjectivelyAdmissible αPrev)
    {αL : ℝ} (hαL : 0 ≤ αL) :
    ∃ m : ℕ → Fin (L + 2) → ℕ,
      IsProportionalRegime m (Fin.snoc (Fin.cons 1 αPrev) αL) ∧
      IsTypicallyInjective (fun n j ↦ m n j.castSucc) := by
  have hceil : Tendsto (fun n : ℕ ↦ (⌈αL * (n : ℝ)⌉₊ : ℝ) / (n : ℝ)) atTop (nhds αL) := by
    have hinv : Tendsto (fun n : ℕ ↦ αL + (n : ℝ)⁻¹) atTop (nhds αL) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [le_div_iff₀ hn_pos]
      exact Nat.le_ceil _
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ hn_pos, add_mul, inv_mul_cancel₀ hn_pos.ne']
      exact (Nat.ceil_lt_add_one (mul_nonneg hαL hn_pos.le)).le
  obtain ⟨mPrev, hmPrev_prop, hmPrev_inj⟩ : ∃ mPrev : ℕ → Fin (L + 1) → ℕ,
      IsProportionalRegime mPrev (Fin.cons 1 αPrev) ∧ IsTypicallyInjective mPrev := by
    cases L with
    | zero =>
      refine ⟨fun n _ ↦ n, (isProportionalRegime_iff _ _).mpr ⟨fun _ ↦ rfl, rfl, fun i ↦ ?_⟩,
        (isTypicallyInjective_iff _).mpr ?_⟩
      · rw [Fin.eq_zero i, Fin.cons_zero]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact (div_self hn_ne).symm
      · have huniv (n : ℕ) : {W : (l : Fin 0) → Matrix (Fin n) (Fin n) ℝ |
            Function.Injective (reluNet (fun _ : Fin 1 ↦ n) W)} = Set.univ := by
          ext W; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          intro x₁ x₂ h; rwa [reluNet_zero, reluNet_zero] at h
        simp [huniv, Measure.real]
    | succ L' =>
      rw [isInjectivelyAdmissible_iff] at hAdm
      obtain ⟨mPrev, hprop, hinj⟩ := hAdm (Fin.last L')
      have hprof : prefixProfile αPrev (Fin.last L') = Fin.cons 1 αPrev := by
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simp
        · simp
      rw [hprof] at hprop
      exact ⟨mPrev, hprop, hinj⟩
  rw [isProportionalRegime_iff] at hmPrev_prop
  let m : ℕ → Fin (L + 2) → ℕ := fun n ↦ Fin.snoc (mPrev n) ⌈αL * (n : ℝ)⌉₊
  have hcast : (fun n (j : Fin (L + 1)) ↦ m n j.castSucc) = mPrev := by
    funext n j; exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) _ (mPrev n) j
  have h0_eq : (0 : Fin (L + 2)) = (0 : Fin (L + 1)).castSucc := rfl
  refine ⟨m, (isProportionalRegime_iff _ _).mpr ⟨?_, ?_, ?_⟩, by rwa [hcast]⟩
  · intro n
    dsimp only [m]
    rw [h0_eq]
    exact (Fin.snoc_castSucc (α := fun _ ↦ ℕ) _ (mPrev n) 0).trans (hmPrev_prop.1 n)
  · rw [h0_eq]
    exact (Fin.snoc_castSucc (α := fun _ ↦ ℝ) αL (Fin.cons 1 αPrev) 0).trans
      (Fin.cons_zero (α := fun _ ↦ ℝ) 1 αPrev)
  · intro i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simpa [m, Fin.snoc_last (α := fun _ ↦ ℕ), Fin.snoc_last (α := fun _ ↦ ℝ)] using hceil
    · simpa [m, Fin.snoc_castSucc (α := fun _ ↦ ℕ), Fin.snoc_castSucc (α := fun _ ↦ ℝ)] using
        hmPrev_prop.2.2 k

/-- Any typically globally injective proportional architecture with final expansion ratio `αL > 0`
upper-bounds `injectivityCapacity αPrev`. -/
theorem injectivityCapacity_le_of_isTypicallyInjective {L : ℕ}
    {αPrev : Fin L → ℝ} {αL : ℝ} (hαL : 0 < αL)
    {m : ℕ → Fin (L + 2) → ℕ}
    (hm : IsProportionalRegime m (Fin.snoc (Fin.cons 1 αPrev) αL))
    (hinj : IsTypicallyInjective m) :
    injectivityCapacity αPrev ≤ αL := by
  let S : Set ℝ := {β : ℝ | 0 < β ∧ ∃ m' : ℕ → Fin (L + 2) → ℕ,
    IsProportionalRegime m' (Fin.snoc (Fin.cons 1 αPrev) β) ∧ IsTypicallyInjective m'}
  have hbdd : BddBelow S := ⟨0, fun _ hβ ↦ hβ.1.le⟩
  have hmem : αL ∈ S := ⟨hαL, m, hm, hinj⟩
  rw [injectivityCapacity_def]
  exact csInf_le hbdd hmem

/-- **End-to-end injectivity capacity upper-bound criterion.** If `αPrev : Fin L → ℝ` is injectively
admissible, `αL > 0`, and `ℙ(0 < fRpMulti .strong (m n) W) → 1` holds along proportional regimes
with profile `Fin.snoc (Fin.cons 1 αPrev) αL` and typically injective prefix, then
`injectivityCapacity αPrev ≤ αL`. -/
theorem injectivityCapacity_le_of_isInjectivelyAdmissible {L : ℕ}
    {αPrev : Fin L → ℝ} (hAdm : IsInjectivelyAdmissible αPrev)
    {αL : ℝ} (hαL : 0 < αL)
    (hfRp : ∀ m : ℕ → Fin (L + 2) → ℕ,
      IsProportionalRegime m (Fin.snoc (Fin.cons 1 αPrev) αL) →
      IsTypicallyInjective (fun n j ↦ m n j.castSucc) →
      Tendsto (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real
        {W | 0 < fRpMulti .strong (m n) W}) atTop (nhds 1)) :
    injectivityCapacity αPrev ≤ αL := by
  obtain ⟨m, hm_prop, hm_prev⟩ :=
    exists_proportionalRegime_snoc_of_isInjectivelyAdmissible hAdm hαL.le
  have hm0 : ∀ n, m n 0 = n := ((isProportionalRegime_iff _ _).mp hm_prop).1
  have hinj : IsTypicallyInjective m := by
    rw [← isTypicallyInjectiveByMode_strong]
    exact isTypicallyInjectiveByMode_succ_of_fRpMulti_pos .strong hm0
      (hm_prev.isTypicallyInjectiveByMode .strong) (hfRp m hm_prop hm_prev)
  exact injectivityCapacity_le_of_isTypicallyInjective hαL hm_prop hinj

end

end Papers.arxiv_2412_19677
