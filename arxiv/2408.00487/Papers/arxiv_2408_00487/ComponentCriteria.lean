module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón Kojakhmetov, "On the Eigenvalues of Graphs with Mixed
Algebraic Structure", arXiv:2408.00487 (staged source dated 2024-08-01),
https://arxiv.org/abs/2408.00487v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2408_00487.ReducedPerturbation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Two-Component and Connected-Graph Criteria for Positive Definiteness

This module formalizes Lemma 2 (`\label{lm:two_cc}`, Eq. `\label{eq:two_dim_matrix}`) and
Corollary 2 (`\label{cor:one_cc}`, Section 2.1, `sections/definitions.tex`) of Riccardo Bonetto
and Hildeberto Jardón Kojakhmetov, *On the Eigenvalues of Graphs with Mixed Algebraic Structure*
(`arXiv:2408.00487`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `posDef_mixedMatrix_two_components_iff`: Lemma 2 (`\label{lm:two_cc}`, Eq.
  `\label{eq:two_dim_matrix}`) — when `G` has two connected components `c₁ ≠ c₂`,
  `mixedMatrix G H ε` is positive definite for all sufficiently small `ε > 0` iff
  `interComponentEdges G H c₁ c₂ ^ 2 <`
  `4 * intraComponentEdges G H c₁ * intraComponentEdges G H c₂`.
* `posDef_mixedMatrix_of_connected`: Corollary 2 (Part 1) — if `G` is
  connected and `H.edgeFinset` is nonempty, then `mixedMatrix G H ε` is positive definite for all
  sufficiently small `ε > 0`.
* `minEigenvalue_mixedMatrix_connected_asymptotic`: Corollary 2 (Part 2) —
  for connected `G` on `n = Fintype.card V` vertices, every eigenvalue of `mixedMatrix G H ε` is
  bounded below by `ε * (2 * #E_H / n) - C * ε ^ 2` for small `ε > 0`, while the minimum
  eigenvalue is bounded above by `ε * (2 * #E_H / n)`.

## Source correspondence

- `arXiv:2408.00487`, Section 2.1 (`\label{sec:perturbations}`, `sections/definitions.tex`):
  - Lemma 2 (`\label{lm:two_cc}`, Eq. `\label{eq:two_dim_matrix}`):
    `posDef_mixedMatrix_two_components_iff`.
  - Corollary 2:
    `posDef_mixedMatrix_of_connected`, `minEigenvalue_mixedMatrix_connected_asymptotic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_00487

open Finset Matrix SimpleGraph

section Lemma2AndCorollary2

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma two_mul_le_add_sq (a b : ℝ) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Lemma 2 (`\label{lm:two_cc}`, Eq. `\label{eq:two_dim_matrix}`): when `G` has two connected
components `c₁ ≠ c₂` covering `G.ConnectedComponent`, `mixedMatrix G H ε` is positive definite
for all sufficiently small `ε > 0` if and only if
`s ^ 2 < 4 * s₁ * s₂`, where `s₁, s₂` are the numbers of edges of `H` within `c₁, c₂` and `s` is
the number of edges of `H` between `c₁` and `c₂`. -/
theorem posDef_mixedMatrix_two_components_iff
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent]
    {c₁ c₂ : G.ConnectedComponent} (hne : c₁ ≠ c₂)
    (hcov : ∀ c : G.ConnectedComponent, c = c₁ ∨ c = c₂) :
    (∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → (mixedMatrix G H ε).PosDef) ↔
      (interComponentEdges G H c₁ c₂) ^ 2 <
        4 * intraComponentEdges G H c₁ * intraComponentEdges G H c₂ := by
  rw [posDef_mixedMatrix_iff_reducedPerturbationMatrix_posDef]
  let K := reducedPerturbationMatrix G H
  set n₁ : ℝ := (Fintype.card {v : V // G.connectedComponentMk v = c₁} : ℝ)
  set n₂ : ℝ := (Fintype.card {v : V // G.connectedComponentMk v = c₂} : ℝ)
  have hn₁ : 0 < n₁ := by
    dsimp [n₁]
    exact_mod_cast card_connectedComponent_pos G c₁
  have hn₂ : 0 < n₂ := by
    dsimp [n₂]
    exact_mod_cast card_connectedComponent_pos G c₂
  set s₁ : ℝ := (intraComponentEdges G H c₁ : ℝ)
  set s₂ : ℝ := (intraComponentEdges G H c₂ : ℝ)
  set s : ℝ := (interComponentEdges G H c₁ c₂ : ℝ)
  have hK11 : K c₁ c₁ = 2 * s₁ / n₁ := by simp [K, s₁, n₁]
  have hK22 : K c₂ c₂ = 2 * s₂ / n₂ := by simp [K, s₂, n₂]
  have hK12 : K c₁ c₂ = s / Real.sqrt (n₁ * n₂) := by
    simp [K, hne, s, n₁, n₂]
  have hK21 : K c₂ c₁ = K c₁ c₂ := (isSymm_reducedPerturbationMatrix G H).apply c₁ c₂
  have hquad : ∀ u : G.ConnectedComponent → ℝ,
      u ⬝ᵥ (K *ᵥ u) =
        (2 * s₁ / n₁) * u c₁ ^ 2 + 2 * (s / Real.sqrt (n₁ * n₂)) * (u c₁ * u c₂) +
          (2 * s₂ / n₂) * u c₂ ^ 2 := by
    intro u
    have hsum : ∀ f : G.ConnectedComponent → ℝ, ∑ c, f c = f c₁ + f c₂ := by
      intro f
      have huniv : (Finset.univ : Finset G.ConnectedComponent) = {c₁, c₂} := by
        ext c
        simp [hcov c]
      rw [huniv, Finset.sum_pair hne]
    simp only [dotProduct, Matrix.mulVec, hsum, hK11, hK22, hK12, hK21]
    ring
  have hcast_iff : ((interComponentEdges G H c₁ c₂) ^ 2 <
      4 * intraComponentEdges G H c₁ * intraComponentEdges G H c₂) ↔ s ^ 2 < 4 * s₁ * s₂ := by
    dsimp [s, s₁, s₂]
    norm_cast
  rw [hcast_iff]
  constructor
  · intro hK
    by_cases hs₁ : s₁ = 0
    · exfalso
      let u0 : G.ConnectedComponent → ℝ := Pi.single c₁ 1
      have hu : u0 ≠ 0 := by simp [u0]
      have hpos := hK.dotProduct_mulVec_pos hu
      simp only [star_trivial] at hpos
      rw [hquad] at hpos
      simp [u0, hs₁, hne] at hpos
    · have hs₁_pos : 0 < s₁ := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hs₁)
      let u : G.ConnectedComponent → ℝ :=
        Pi.single c₁ (-s * n₁) + Pi.single c₂ (2 * s₁ * Real.sqrt (n₁ * n₂))
      have hu : u ≠ 0 := by
        intro hu0
        have hc2 := congr_fun hu0 c₂
        simp only [u, Pi.add_apply, Pi.single_eq_of_ne hne.symm, Pi.single_eq_same, zero_add,
          Pi.zero_apply, mul_eq_zero] at hc2
        rcases hc2 with (h | h) | h
        · exact absurd h (by norm_num)
        · exact hs₁ h
        · exact (Real.sqrt_pos.mpr (mul_pos hn₁ hn₂)).ne' h
      have hpos := hK.dotProduct_mulVec_pos hu
      simp only [star_trivial] at hpos
      rw [hquad] at hpos
      have huc1 : u c₁ = -s * n₁ := by simp [u, hne]
      have huc2 : u c₂ = 2 * s₁ * Real.sqrt (n₁ * n₂) := by simp [u, hne.symm]
      rw [huc1, huc2] at hpos
      have hsq : Real.sqrt (n₁ * n₂) ^ 2 = n₁ * n₂ := Real.sq_sqrt (mul_pos hn₁ hn₂).le
      have hsq_ne : Real.sqrt (n₁ * n₂) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hn₁ hn₂)).ne'
      have hcalc : (2 * s₁ / n₁) * (-s * n₁) ^ 2 +
          2 * (s / Real.sqrt (n₁ * n₂)) * (-s * n₁ * (2 * s₁ * Real.sqrt (n₁ * n₂))) +
          (2 * s₂ / n₂) * (2 * s₁ * Real.sqrt (n₁ * n₂)) ^ 2 =
          2 * s₁ * n₁ * (4 * s₁ * s₂ - s ^ 2) := by
        calc
          (2 * s₁ / n₁) * (-s * n₁) ^ 2 +
              2 * (s / Real.sqrt (n₁ * n₂)) * (-s * n₁ * (2 * s₁ * Real.sqrt (n₁ * n₂))) +
              (2 * s₂ / n₂) * (2 * s₁ * Real.sqrt (n₁ * n₂)) ^ 2
              = 2 * s₁ * s ^ 2 * n₁ - 4 * s₁ * s ^ 2 * n₁ +
                  8 * s₁ ^ 2 * s₂ * (Real.sqrt (n₁ * n₂) ^ 2 / n₂) := by
                field_simp [hn₁.ne', hn₂.ne', hsq_ne]
                ring
          _ = 2 * s₁ * s ^ 2 * n₁ - 4 * s₁ * s ^ 2 * n₁ +
                  8 * s₁ ^ 2 * s₂ * (n₁ * n₂ / n₂) := by rw [hsq]
          _ = 2 * s₁ * n₁ * (4 * s₁ * s₂ - s ^ 2) := by
                field_simp [hn₂.ne']
                ring
      rw [hcalc] at hpos
      have hfactor : 0 < 2 * s₁ * n₁ := by positivity
      have hdiff : 0 < 4 * s₁ * s₂ - s ^ 2 := pos_of_mul_pos_right hpos hfactor.le
      linarith
  · intro hlt
    have hs₁_nonneg : 0 ≤ s₁ := Nat.cast_nonneg _
    have hs₂_nonneg : 0 ≤ s₂ := Nat.cast_nonneg _
    have hs_nonneg : 0 ≤ s := Nat.cast_nonneg _
    have hs₁_pos : 0 < s₁ := by
      by_contra hle
      have hs₁0 : s₁ = 0 := le_antisymm (le_of_not_gt hle) hs₁_nonneg
      nlinarith [sq_nonneg s]
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_reducedPerturbationMatrix G H)
      fun u hu ↦ ?_
    simp only [star_trivial]
    rw [hquad]
    have hsq : Real.sqrt (n₁ * n₂) ^ 2 = n₁ * n₂ := Real.sq_sqrt (mul_pos hn₁ hn₂).le
    have hsq_ne : Real.sqrt (n₁ * n₂) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hn₁ hn₂)).ne'
    have hcomplete : (2 * s₁ / n₁) * u c₁ ^ 2 +
        2 * (s / Real.sqrt (n₁ * n₂)) * (u c₁ * u c₂) + (2 * s₂ / n₂) * u c₂ ^ 2 =
        (2 * s₁ / n₁) * (u c₁ + (s * n₁ / (2 * s₁ * Real.sqrt (n₁ * n₂))) * u c₂) ^ 2 +
          ((4 * s₁ * s₂ - s ^ 2) / (2 * s₁ * n₂)) * u c₂ ^ 2 := by
      have h1 : (2 * s₁ / n₁) *
          (u c₁ + (s * n₁ / (2 * s₁ * Real.sqrt (n₁ * n₂))) * u c₂) ^ 2 =
          (2 * s₁ / n₁) * u c₁ ^ 2 + 2 * (s / Real.sqrt (n₁ * n₂)) * (u c₁ * u c₂) +
            (s ^ 2 * n₁ / (2 * s₁ * Real.sqrt (n₁ * n₂) ^ 2)) * u c₂ ^ 2 := by
        field_simp [hn₁.ne', hs₁_pos.ne', hsq_ne]
        ring
      rw [h1, hsq]
      field_simp [hn₂.ne', hs₁_pos.ne']
      ring
    rw [hcomplete]
    by_cases huc2 : u c₂ = 0
    · have huc1 : u c₁ ≠ 0 := by
        intro h1
        apply hu
        ext c
        rcases hcov c with rfl | rfl <;> simp [h1, huc2]
      rw [huc2]
      simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      have : 0 < u c₁ ^ 2 := sq_pos_of_ne_zero huc1
      have : 0 < 2 * s₁ / n₁ := by positivity
      positivity
    · have ht1 : 0 ≤ (2 * s₁ / n₁) *
          (u c₁ + (s * n₁ / (2 * s₁ * Real.sqrt (n₁ * n₂))) * u c₂) ^ 2 := by positivity
      have ht2 : 0 < ((4 * s₁ * s₂ - s ^ 2) / (2 * s₁ * n₂)) * u c₂ ^ 2 := by
        have : 0 < (4 * s₁ * s₂ - s ^ 2) / (2 * s₁ * n₂) := by positivity
        have : 0 < u c₂ ^ 2 := sq_pos_of_ne_zero huc2
        positivity
      linarith

/-- Corollary 2 (Part 1): if `G` is connected and `H.edgeFinset` is
non-empty, then `mixedMatrix G H ε` is positive definite for all sufficiently small `ε > 0`. -/
theorem posDef_mixedMatrix_of_connected
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hconn : G.Connected) (hH : H.edgeFinset.Nonempty) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → (mixedMatrix G H ε).PosDef := by
  classical
  have hneV : Nonempty V := hconn.nonempty
  have hsub : Subsingleton G.ConnectedComponent :=
    ⟨fun c d ↦ by
      obtain ⟨u, rfl⟩ := Quot.exists_rep c
      obtain ⟨w, rfl⟩ := Quot.exists_rep d
      exact ConnectedComponent.eq.mpr (hconn u w)⟩
  rw [posDef_mixedMatrix_iff_reducedPerturbationMatrix_posDef]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_reducedPerturbationMatrix G H)
    fun u hu ↦ ?_
  simp only [star_trivial]
  obtain ⟨v₀⟩ := hneV
  let c₀ : G.ConnectedComponent := G.connectedComponentMk v₀
  have huc₀ : u c₀ ≠ 0 := by
    intro h0
    apply hu
    ext c
    rw [hsub.elim c c₀, h0, Pi.zero_apply]
  have hintra : intraComponentEdges G H c₀ = H.edgeFinset.card := by
    rw [intraComponentEdges_def]
    congr 1
    ext e
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _ v _
    exact hsub.elim _ _
  have hcardV : Fintype.card {v : V // G.connectedComponentMk v = c₀} = Fintype.card V :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun v ↦ hsub.elim _ _)
  have huniv : (Finset.univ : Finset G.ConnectedComponent) = {c₀} := by
    ext c
    simp [hsub.elim c c₀]
  simp only [dotProduct, Matrix.mulVec, huniv, Finset.sum_singleton,
    reducedPerturbationMatrix_apply, ↓reduceIte, hintra, hcardV]
  have hepos : (0 : ℝ) < (H.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hH.card_pos
  have hvpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hconn.nonempty)
  have hcoeff : 0 < 2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by positivity
  have husq : 0 < u c₀ ^ 2 := sq_pos_of_ne_zero huc₀
  have heq : u c₀ * (2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) * u c₀) =
      (2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * u c₀ ^ 2 := by ring
  rw [heq]
  exact mul_pos hcoeff husq

/-- Corollary 2 (Part 2): for a connected graph `G` on `n = Fintype.card V`
vertices, every eigenvalue of `mixedMatrix G H ε` is bounded below by
`ε * (2 * #E_H / n) - C * ε ^ 2` for small `ε > 0`, while the minimum eigenvalue is bounded above
by `ε * (2 * #E_H / n)`, establishing the first-order asymptotic expansion
$\mu_0(\varepsilon) = \varepsilon \frac{2 \#\mathcal{E}_{\mathcal{H}}}{n} + O(\varepsilon^2)$. -/
theorem minEigenvalue_mixedMatrix_connected_asymptotic
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hconn : G.Connected) :
    ∃ (C ε₀ : ℝ), 0 ≤ C ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        (∃ i : V, (isHermitian_mixedMatrix G H ε).eigenvalues i ≤
          ε * (2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ))) ∧
        (∀ i : V,
          ε * (2 * (H.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) - C * ε ^ 2 ≤
            (isHermitian_mixedMatrix G H ε).eigenvalues i) := by
  classical
  have hneV : Nonempty V := hconn.nonempty
  have hsub : Subsingleton G.ConnectedComponent :=
    ⟨fun c d ↦ by
      obtain ⟨u, rfl⟩ := Quot.exists_rep c
      obtain ⟨w, rfl⟩ := Quot.exists_rep d
      exact ConnectedComponent.eq.mpr (hconn u w)⟩
  obtain ⟨v₀⟩ := hneV
  let c₀ : G.ConnectedComponent := G.connectedComponentMk v₀
  obtain ⟨lamMin, W, hlamPos, _, hLlower, horth⟩ := exists_pos_eigenspace_lower_bound G
  set n : ℝ := (Fintype.card V : ℝ)
  set θ₀ : ℝ := 2 * (H.edgeFinset.card : ℝ) / n
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hconn.nonempty)
  have hintra : intraComponentEdges G H c₀ = H.edgeFinset.card := by
    rw [intraComponentEdges_def]
    congr 1
    ext e
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _ v _
    exact hsub.elim _ _
  have hcardV : Fintype.card {v : V // G.connectedComponentMk v = c₀} = Fintype.card V :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun v ↦ hsub.elim _ _)
  have hK00 : reducedPerturbationMatrix G H c₀ c₀ = θ₀ := by
    simp [hintra, hcardV, θ₀, n]
  let e₀ : V → ℝ := normalizedComponentIndicator G c₀
  have he₀_norm : e₀ ⬝ᵥ e₀ = 1 := by
    simpa [e₀] using dotProduct_normalizedComponentIndicator G c₀ c₀
  have he₀_ker : G.lapMatrix ℝ *ᵥ e₀ = 0 := lapMatrix_mulVec_normalizedComponentIndicator G c₀
  have he₀_rayleigh : e₀ ⬝ᵥ (H.adjMatrix ℝ *ᵥ e₀) = θ₀ := by
    rw [← reducedPerturbationMatrix_apply_eq_dotProduct G H c₀ c₀, hK00]
  set C : ℝ := 2 * n ^ 2 / lamMin
  refine ⟨C, lamMin / (2 * (n + θ₀ + 1)), by positivity, by positivity, fun ε hεpos hεlt ↦ ?_⟩
  constructor
  · by_contra! hall
    let hM := isHermitian_mixedMatrix G H ε
    have hray : e₀ ⬝ᵥ (mixedMatrix G H ε *ᵥ e₀) = ε * θ₀ := by
      simp [mixedMatrix_def, Matrix.add_mulVec, he₀_ker, Matrix.smul_mulVec, dotProduct_smul,
        he₀_rayleigh]
    have hspec : e₀ ⬝ᵥ (mixedMatrix G H ε *ᵥ e₀) =
        ∑ i : V, hM.eigenvalues i * ((hM.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ e₀) i ^ 2 :=
      quadraticForm_eq_sum_eigenvalues hM e₀
    have hstrict : (ε * θ₀) * (e₀ ⬝ᵥ e₀) <
        ∑ i : V, hM.eigenvalues i * ((hM.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ e₀) i ^ 2 := by
      rw [dotProduct_self_eq_sum_eigenCoords hM e₀, Finset.mul_sum]
      refine Finset.sum_lt_sum ?_ ?_
      · intro i _
        exact mul_le_mul_of_nonneg_right (hall i).le (sq_nonneg _)
      · have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_norm
        have hcoords_ne : (hM.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ e₀ ≠ 0 :=
          fun h ↦ he₀_ne ((eigenvectorUnitary_transpose_mulVec_eq_zero_iff hM e₀).mp h)
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hcoords_ne
        exact ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right (hall i₀) (sq_pos_of_ne_zero hi₀)⟩
    rw [he₀_norm, mul_one, ← hspec, hray] at hstrict
    exact lt_irrefl _ hstrict
  · intro i
    let hM := isHermitian_mixedMatrix G H ε
    let vi : V → ℝ := ⇑(hM.eigenvectorBasis i)
    have hvi_norm : vi ⬝ᵥ vi = 1 := by
      have hUU : (hM.eigenvectorUnitary : Matrix V V ℝ)ᵀ *
          (hM.eigenvectorUnitary : Matrix V V ℝ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
      have hii := congr_fun (congr_fun hUU i) i
      simpa [vi, Matrix.mul_apply, dotProduct] using hii
    have hvi_eig : hM.eigenvalues i = vi ⬝ᵥ (mixedMatrix G H ε *ᵥ vi) := by
      have hm := hM.mulVec_eigenvectorBasis i
      rw [hm, dotProduct_smul, hvi_norm, smul_eq_mul, mul_one]
    rw [hvi_eig]
    rcases exists_ker_orth_decomp G vi with ⟨hx₀_ker, _, hpyth, horth_all⟩
    set u : G.ConnectedComponent → ℝ := fun c ↦ normalizedComponentIndicator G c ⬝ᵥ vi
    set x₀ : V → ℝ := ∑ c, u c • normalizedComponentIndicator G c
    set xOrth : V → ℝ := vi - x₀
    have huniv : (Finset.univ : Finset G.ConnectedComponent) = {c₀} := by
      ext c
      simp [hsub.elim c c₀]
    have hx₀_eq : x₀ = u c₀ • e₀ := by
      simp [x₀, huniv, e₀]
    have hu_norm : u ⬝ᵥ u = u c₀ ^ 2 := by
      simp [dotProduct, huniv, sq]
    have hx₀_norm : x₀ ⬝ᵥ x₀ = u c₀ ^ 2 := by
      rw [hx₀_eq, smul_dotProduct, dotProduct_smul, he₀_norm]
      ring
    have hxOrth_mem : xOrth ∈ W := horth xOrth horth_all
    have hvi_eq : vi = x₀ + xOrth := (add_sub_cancel x₀ vi).symm
    have hLvi : vi ⬝ᵥ (G.lapMatrix ℝ *ᵥ vi) = xOrth ⬝ᵥ (G.lapMatrix ℝ *ᵥ xOrth) := by
      conv_lhs => rw [hvi_eq]
      rw [Matrix.mulVec_add, hx₀_ker, zero_add, add_dotProduct,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (G.isSymm_lapMatrix ℝ).eq,
        hx₀_ker, zero_dotProduct, zero_add]
    have hAvi : vi ⬝ᵥ (H.adjMatrix ℝ *ᵥ vi) =
        θ₀ * u c₀ ^ 2 + 2 * (x₀ ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth)) +
          xOrth ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth) := by
      conv_lhs => rw [hvi_eq]
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      have h00 : x₀ ⬝ᵥ (H.adjMatrix ℝ *ᵥ x₀) = θ₀ * u c₀ ^ 2 := by
        rw [hx₀_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, he₀_rayleigh,
          smul_eq_mul, smul_eq_mul]
        ring
      have hsym : xOrth ⬝ᵥ (H.adjMatrix ℝ *ᵥ x₀) = x₀ ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, H.isSymm_adjMatrix.eq,
          dotProduct_comm]
      linarith
    have hcross : |x₀ ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth)| ≤
        n * |u c₀| * Real.sqrt (xOrth ⬝ᵥ xOrth) := by
      have hb := abs_dotProduct_adjMatrix_mulVec_bilin_le H x₀ xOrth
      rw [hx₀_norm, Real.sqrt_sq_eq_abs] at hb
      simpa [n] using hb
    have hamgm : 2 * (ε * (n * |u c₀| * Real.sqrt (xOrth ⬝ᵥ xOrth))) ≤
        C * ε ^ 2 * u c₀ ^ 2 + (lamMin / 2) * (xOrth ⬝ᵥ xOrth) := by
      have hp0 : 0 ≤ xOrth ⬝ᵥ xOrth := Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (xOrth v)
      have h1 : Real.sqrt (C * ε ^ 2) ^ 2 = C * ε ^ 2 := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (lamMin / 2) ^ 2 = lamMin / 2 := Real.sq_sqrt (by positivity)
      have h3 : Real.sqrt (xOrth ⬝ᵥ xOrth) ^ 2 = xOrth ⬝ᵥ xOrth := Real.sq_sqrt hp0
      have hprod : Real.sqrt (C * ε ^ 2) * Real.sqrt (lamMin / 2) = ε * n := by
        rw [← Real.sqrt_mul (by positivity)]
        have heq : C * ε ^ 2 * (lamMin / 2) = (ε * n) ^ 2 := by
          dsimp [C]
          field_simp [hlamPos.ne']
        rw [heq, Real.sqrt_sq (by positivity)]
      have hsq := two_mul_le_add_sq (Real.sqrt (C * ε ^ 2) * |u c₀|)
        (Real.sqrt (lamMin / 2) * Real.sqrt (xOrth ⬝ᵥ xOrth))
      rw [mul_pow, mul_pow, h1, h2, sq_abs, h3] at hsq
      have hrew : (Real.sqrt (C * ε ^ 2) * |u c₀|) *
          (Real.sqrt (lamMin / 2) * Real.sqrt (xOrth ⬝ᵥ xOrth)) =
          ε * (n * |u c₀| * Real.sqrt (xOrth ⬝ᵥ xOrth)) := by
        calc
          (Real.sqrt (C * ε ^ 2) * |u c₀|) *
              (Real.sqrt (lamMin / 2) * Real.sqrt (xOrth ⬝ᵥ xOrth))
              = (Real.sqrt (C * ε ^ 2) * Real.sqrt (lamMin / 2)) *
                  |u c₀| * Real.sqrt (xOrth ⬝ᵥ xOrth) := by ring
          _ = (ε * n) * |u c₀| * Real.sqrt (xOrth ⬝ᵥ xOrth) := by rw [hprod]
          _ = ε * (n * |u c₀| * Real.sqrt (xOrth ⬝ᵥ xOrth)) := by ring
      rwa [hrew] at hsq
    have hM : vi ⬝ᵥ (mixedMatrix G H ε *ᵥ vi) =
        vi ⬝ᵥ (G.lapMatrix ℝ *ᵥ vi) + ε * (vi ⬝ᵥ (H.adjMatrix ℝ *ᵥ vi)) := by
      rw [mixedMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul]
    have hL := hLlower xOrth hxOrth_mem
    have hdiag := abs_dotProduct_adjMatrix_mulVec_le H xOrth
    have hc1 : -(n * |u c₀| * Real.sqrt (xOrth ⬝ᵥ xOrth)) ≤
        x₀ ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth) :=
      (abs_le.mp hcross).1
    have hd1 : -(n * (xOrth ⬝ᵥ xOrth)) ≤ xOrth ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth) :=
      (abs_le.mp hdiag).1
    have hθ_nonneg : 0 ≤ θ₀ :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hn_pos.le
    have hε_small : ε * (n + θ₀) ≤ lamMin / 2 := by
      have h2pos : (0 : ℝ) < 2 * (n + θ₀ + 1) :=
        mul_pos (two_pos : (0 : ℝ) < 2)
          (add_pos_of_nonneg_of_pos (add_nonneg hn_pos.le hθ_nonneg) zero_lt_one)
      have hlt1 : ε * (2 * (n + θ₀ + 1)) < lamMin := (lt_div_iff₀ h2pos).mp hεlt
      have h2epos : (0 : ℝ) ≤ 2 * ε := mul_nonneg zero_le_two hεpos.le
      linarith
    have hsum1 : u c₀ ^ 2 + xOrth ⬝ᵥ xOrth = 1 := by
      rw [← hu_norm, ← hpyth, hvi_norm]
    have hp_nonneg : 0 ≤ xOrth ⬝ᵥ xOrth :=
      Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (xOrth v)
    have hC_nonneg : 0 ≤ C := by positivity
    have hcross_eps : -(2 * (ε * (n * |u c₀| * Real.sqrt (xOrth ⬝ᵥ xOrth)))) ≤
        ε * (2 * (x₀ ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth))) := by
      linarith [mul_le_mul_of_nonneg_left hc1 hεpos.le]
    have hdiag_eps : -(ε * n * (xOrth ⬝ᵥ xOrth)) ≤ ε * (xOrth ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth)) := by
      linarith [mul_le_mul_of_nonneg_left hd1 hεpos.le]
    have hrem_nonneg : 0 ≤ (lamMin / 2 - ε * (n + θ₀)) * (xOrth ⬝ᵥ xOrth) :=
      mul_nonneg (by linarith) hp_nonneg
    have hce_nonneg : 0 ≤ C * ε ^ 2 * (xOrth ⬝ᵥ xOrth) :=
      mul_nonneg (mul_nonneg hC_nonneg (sq_nonneg ε)) hp_nonneg
    rw [hM, hLvi, hAvi]
    have hsplit_u : ε * (θ₀ * u c₀ ^ 2) - C * ε ^ 2 * u c₀ ^ 2 =
        (ε * θ₀ - C * ε ^ 2) - (ε * θ₀ - C * ε ^ 2) * (xOrth ⬝ᵥ xOrth) := by
      have hu2 : u c₀ ^ 2 = 1 - xOrth ⬝ᵥ xOrth := by linarith
      rw [hu2]
      ring
    linarith

end Lemma2AndCorollary2

end Papers.arxiv_2408_00487
