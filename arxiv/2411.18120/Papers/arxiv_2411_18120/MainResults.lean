module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. D. Mednykh, I. A. Mednykh, G. K.
   Sokolova, "One can hear a discrete rectangular torus", arXiv:2411.18120 (v1),
   https://arxiv.org/abs/2411.18120v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18120.TorusSpectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# One Can Hear a Discrete Rectangular Torus (Proposition 1 and Theorem 2)

Formalization of Sections 2.6 and 3 of A. D. Mednykh, I. A. Mednykh, and G. K. Sokolova,
"One can hear a discrete rectangular torus" (`arXiv:2411.18120v1`):

1. **Spectral recovery of the largest factor and theta-factor cancellation**:
   - `eq_of_four_mul_sin_sq_pi_div_eq`: for `2 ≤ m₁, m₂`,
     `4 * sin²(π / m₁) = 4 * sin²(π / m₂)` implies `m₁ = m₂`.
   - `isospectral_cancel_cycleMultigraph_right`: for `k ≥ 2`, isospectrality of
     `A □ cycleMultigraph k` and `B □ cycleMultigraph k` implies isospectrality of `A` and `B`
     by positivity of `Θ_{C_k}(t)`.
2. **One can hear the dimension of a discrete torus (`dim_eq_of_isospectral_discreteTorus`,
   Proposition 1)**:
   - Two isospectral sorted discrete rectangular tori `T_{m₁,...,m_p}` (`1 < m₁ ≤ ... ≤ m_p`) and
     `T_{\tilde{m}_1,...,\tilde{m}_{\tilde{p}}}` (`1 < \tilde{m}_1 ≤ ... ≤ \tilde{m}_{\tilde{p}}`)
     have the same dimension `p = \tilde{p}`.
3. **One can hear a discrete rectangular torus (`discreteTorus_isospectral_iff_iso` and
   `isDiscreteTorus_isospectral_iff_iso`, Theorem 2)**:
   - Two discrete rectangular tori are isospectral if and only if they are isomorphic.
   - Includes concrete non-vacuity and sharpness witnesses on `T_{2, 3} ≃g T_{3, 2}` and
     `T_{2, 6} \not\simeq_g T_{3, 4}`.

## Main declarations

* `Papers.arxiv_2411_18120.eq_of_four_mul_sin_sq_pi_div_eq`,
  `Papers.arxiv_2411_18120.isospectral_cancel_cycleMultigraph_right`.
* `Papers.arxiv_2411_18120.dim_eq_of_isospectral_discreteTorus` (Proposition `\ref{dimprop}`),
  `Papers.arxiv_2411_18120.dim_eq_of_isospectral_discreteTorus_unsorted`.
* `Papers.arxiv_2411_18120.eq_of_isospectral_sorted_discreteTorus`,
  `Papers.arxiv_2411_18120.discreteTorus_isospectral_iff_iso` (Theorem `\ref{mainth}`),
  `Papers.arxiv_2411_18120.isDiscreteTorus_isospectral_iff_iso` (Theorem `\ref{mainth}`).
* `Papers.arxiv_2411_18120.torus23_isospectral_torus32`,
  `Papers.arxiv_2411_18120.torus26_not_isospectral_torus34`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Graph

namespace Papers.arxiv_2411_18120

/-! ### 1. Largest-Factor Recovery and Theta-Factor Cancellation -/

/-- For integers `m₁, m₂ ≥ 2`, equality of Fiedler values
`4 * sin²(π / m₁) = 4 * sin²(π / m₂)` implies `m₁ = m₂`. -/
theorem eq_of_four_mul_sin_sq_pi_div_eq {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    (heq : 4 * Real.sin (Real.pi / (m₁ : ℝ)) ^ 2 = 4 * Real.sin (Real.pi / (m₂ : ℝ)) ^ 2) :
    m₁ = m₂ := by
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_nn : 0 ≤ Real.sin (Real.pi / (m₁ : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m₁)))
  have h2_nn : 0 ≤ Real.sin (Real.pi / (m₂ : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m₂)))
  have hsq : Real.sin (Real.pi / (m₁ : ℝ)) ^ 2 = Real.sin (Real.pi / (m₂ : ℝ)) ^ 2 := by linarith
  have hsin_eq : Real.sin (Real.pi / (m₁ : ℝ)) = Real.sin (Real.pi / (m₂ : ℝ)) := by
    nlinarith
  have h1_mem : Real.pi / (m₁ : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    refine ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hm₁_pos], ?_⟩
    rw [div_le_div_iff₀ hm₁_pos (by norm_num)]
    have : (2 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
    nlinarith [Real.pi_pos]
  have h2_mem : Real.pi / (m₂ : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    refine ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hm₂_pos], ?_⟩
    rw [div_le_div_iff₀ hm₂_pos (by norm_num)]
    have : (2 : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂
    nlinarith [Real.pi_pos]
  have hdiv_eq : Real.pi / (m₁ : ℝ) = Real.pi / (m₂ : ℝ) :=
    Real.strictMonoOn_sin.injOn h1_mem h2_mem hsin_eq
  have hcast_eq : (m₁ : ℝ) = (m₂ : ℝ) := by
    have hinv : (m₁ : ℝ)⁻¹ = (m₂ : ℝ)⁻¹ := mul_left_cancel₀ Real.pi_ne_zero (by
      simpa [div_eq_mul_inv] using hdiv_eq)
    exact inv_injective hinv
  exact Nat.cast_injective hcast_eq

/-- Theta-factor cancellation for isospectral graphs: if `A □ cycleMultigraph k` and
`B □ cycleMultigraph k` are isospectral for some `k ≥ 2`, then `A` and `B` are isospectral. -/
theorem isospectral_cancel_cycleMultigraph_right {α₁ β₁ α₂ β₂ : Type*}
    (A : Graph α₁ β₁) [Fintype V(A)] [Finite E(A)]
    (B : Graph α₂ β₂) [Fintype V(B)] [Finite E(B)]
    {k : ℕ} (hk : 2 ≤ k)
    (hiso : (A □ cycleMultigraph k).Isospectral (B □ cycleMultigraph k)) :
    A.Isospectral B := by
  rw [isospectral_iff_thetaSeries_eq] at hiso ⊢
  intro t
  have ht := hiso t
  rw [thetaSeries_boxProd A (cycleMultigraph k) t,
    thetaSeries_boxProd B (cycleMultigraph k) t] at ht
  have hne : Nonempty V(cycleMultigraph k) := ⟨⟨⟨0, by omega⟩, Set.mem_univ _⟩⟩
  have hpos : 0 < (cycleMultigraph k).thetaSeries t :=
    @Graph.thetaSeries_pos _ _ (cycleMultigraph k) _ hne t
  exact mul_right_cancel₀ hpos.ne' ht

private lemma prod_ge_two_of_two_le {p : ℕ} {m : Fin (p + 1) → ℕ} (hm : ∀ i, 2 ≤ m i) :
    2 ≤ ∏ i : Fin (p + 1), m i :=
  calc 2 ≤ m 0 := hm 0
    _ ≤ ∏ i : Fin (p + 1), m i :=
      Finset.single_le_prod (fun i _ ↦ Nat.one_le_of_lt (hm i)) (Finset.mem_univ 0)

private lemma monotone_init {p : ℕ} {m : Fin (p + 1) → ℕ} (hsort : Monotone m) :
    Monotone (Fin.init m) :=
  fun _ _ hij ↦ hsort (Fin.castSucc_le_castSucc_iff.mpr hij)

/-! ### 2. One Can Hear the Dimension of a Discrete Torus (Proposition 1) -/

/-- **Proposition 1 (`\label{dimprop}`, Section 2.6)**: Consider two isospectral sorted discrete
rectangular tori `T_{m₁,...,m_p}` (`1 < m₁ ≤ ... ≤ m_p`) and
`T_{\tilde{m}_1,...,\tilde{m}_{\tilde{p}}}` (`1 < \tilde{m}_1 ≤ ... ≤ \tilde{m}_{\tilde{p}}`).
Then `p = \tilde{p}`. -/
theorem dim_eq_of_isospectral_discreteTorus :
    ∀ {p₁ p₂ : ℕ} {m₁ : Fin p₁ → ℕ} {m₂ : Fin p₂ → ℕ},
      (∀ i, 2 ≤ m₁ i) → Monotone m₁ →
      (∀ j, 2 ≤ m₂ j) → Monotone m₂ →
      (discreteTorus m₁).Isospectral (discreteTorus m₂) →
      p₁ = p₂
  | 0, 0, _, _, _, _, _, _, _ => rfl
  | 0, q₂ + 1, m₁, m₂, _, _, hm₂, _, hiso => by
    exfalso
    have hcard := hiso.card_vertexSet_eq
    rw [fintype_card_vertexSet_discreteTorus, fintype_card_vertexSet_discreteTorus,
      Fin.prod_univ_zero] at hcard
    have hge := prod_ge_two_of_two_le hm₂
    omega
  | q₁ + 1, 0, m₁, m₂, hm₁, _, _, _, hiso => by
    exfalso
    have hcard := hiso.card_vertexSet_eq
    rw [fintype_card_vertexSet_discreteTorus, fintype_card_vertexSet_discreteTorus,
      Fin.prod_univ_zero] at hcard
    have hge := prod_ge_two_of_two_le hm₁
    omega
  | q₁ + 1, q₂ + 1, m₁, m₂, hm₁, hsort₁, hm₂, hsort₂, hiso => by
    have halg := hiso.algebraicConnectivity_eq
    rw [algebraicConnectivity_discreteTorus_succ hm₁ hsort₁,
      algebraicConnectivity_discreteTorus_succ hm₂ hsort₂] at halg
    have hlast : m₁ (Fin.last q₁) = m₂ (Fin.last q₂) :=
      eq_of_four_mul_sin_sq_pi_div_eq (hm₁ (Fin.last q₁)) (hm₂ (Fin.last q₂)) halg
    let k := m₁ (Fin.last q₁)
    have hk : 2 ≤ k := hm₁ (Fin.last q₁)
    have Φ₁ := discreteTorusSuccIso m₁
    have Φ₂ : discreteTorus m₂ ≃g discreteTorus (Fin.init m₂) □ cycleMultigraph k :=
      (discreteTorusSuccIso m₂).trans (Graph.Iso.boxProd (Graph.Iso.refl _)
        (hlast ▸ Graph.Iso.refl _))
    have hiso_prod :
        (discreteTorus (Fin.init m₁) □ cycleMultigraph k).Isospectral
          (discreteTorus (Fin.init m₂) □ cycleMultigraph k) :=
      (Φ₁.symm.isospectral.trans hiso).trans Φ₂.isospectral
    have hiso_init :
        (discreteTorus (Fin.init m₁)).Isospectral (discreteTorus (Fin.init m₂)) :=
      isospectral_cancel_cycleMultigraph_right
        (discreteTorus (Fin.init m₁)) (discreteTorus (Fin.init m₂)) hk hiso_prod
    have hdim := dim_eq_of_isospectral_discreteTorus
      (fun i ↦ hm₁ i.castSucc) (monotone_init hsort₁)
      (fun j ↦ hm₂ j.castSucc) (monotone_init hsort₂) hiso_init
    exact congrArg Nat.succ hdim

/-- Dimension invariance for arbitrary (not necessarily sorted) discrete rectangular tori. -/
theorem dim_eq_of_isospectral_discreteTorus_unsorted {p₁ p₂ : ℕ}
    {m₁ : Fin p₁ → ℕ} {m₂ : Fin p₂ → ℕ}
    (hm₁ : ∀ i, 2 ≤ m₁ i) (hm₂ : ∀ j, 2 ≤ m₂ j)
    (hiso : (discreteTorus m₁).Isospectral (discreteTorus m₂)) :
    p₁ = p₂ := by
  let σ₁ := Tuple.sort m₁
  let σ₂ := Tuple.sort m₂
  have hiso_sorted :
      (discreteTorus (m₁ ∘ σ₁)).Isospectral (discreteTorus (m₂ ∘ σ₂)) :=
    ((discreteTorusPermIso m₁ σ₁).symm.isospectral.trans hiso).trans
      (discreteTorusPermIso m₂ σ₂).isospectral
  exact dim_eq_of_isospectral_discreteTorus
    (fun i ↦ hm₁ (σ₁ i)) (Tuple.monotone_sort m₁)
    (fun j ↦ hm₂ (σ₂ j)) (Tuple.monotone_sort m₂) hiso_sorted

/-! ### 3. One Can Hear a Discrete Rectangular Torus (Theorem 2) -/

/-- Canonical sorted-parameter equality: if two sorted discrete rectangular tori of the same
dimension `p` are isospectral, then their factor tuples `m₁` and `m₂` coincide. -/
theorem eq_of_isospectral_sorted_discreteTorus :
    ∀ {p : ℕ} {m₁ m₂ : Fin p → ℕ},
      (∀ i, 2 ≤ m₁ i) → Monotone m₁ →
      (∀ i, 2 ≤ m₂ i) → Monotone m₂ →
      (discreteTorus m₁).Isospectral (discreteTorus m₂) →
      m₁ = m₂
  | 0, m₁, m₂, _, _, _, _, _ => funext fun i ↦ Fin.elim0 i
  | q + 1, m₁, m₂, hm₁, hsort₁, hm₂, hsort₂, hiso => by
    have halg := hiso.algebraicConnectivity_eq
    rw [algebraicConnectivity_discreteTorus_succ hm₁ hsort₁,
      algebraicConnectivity_discreteTorus_succ hm₂ hsort₂] at halg
    have hlast : m₁ (Fin.last q) = m₂ (Fin.last q) :=
      eq_of_four_mul_sin_sq_pi_div_eq (hm₁ (Fin.last q)) (hm₂ (Fin.last q)) halg
    let k := m₁ (Fin.last q)
    have hk : 2 ≤ k := hm₁ (Fin.last q)
    have Φ₁ := discreteTorusSuccIso m₁
    have Φ₂ : discreteTorus m₂ ≃g discreteTorus (Fin.init m₂) □ cycleMultigraph k :=
      (discreteTorusSuccIso m₂).trans (Graph.Iso.boxProd (Graph.Iso.refl _)
        (hlast ▸ Graph.Iso.refl _))
    have hiso_prod :
        (discreteTorus (Fin.init m₁) □ cycleMultigraph k).Isospectral
          (discreteTorus (Fin.init m₂) □ cycleMultigraph k) :=
      (Φ₁.symm.isospectral.trans hiso).trans Φ₂.isospectral
    have hiso_init :
        (discreteTorus (Fin.init m₁)).Isospectral (discreteTorus (Fin.init m₂)) :=
      isospectral_cancel_cycleMultigraph_right
        (discreteTorus (Fin.init m₁)) (discreteTorus (Fin.init m₂)) hk hiso_prod
    have hinit : Fin.init m₁ = Fin.init m₂ :=
      eq_of_isospectral_sorted_discreteTorus
        (fun i ↦ hm₁ i.castSucc) (monotone_init hsort₁)
        (fun i ↦ hm₂ i.castSucc) (monotone_init hsort₂) hiso_init
    ext i
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast j => exact congr_fun hinit j

/-- **Theorem 2 (`\label{mainth}`, Section 3, explicit parameter form)**: Two discrete rectangular
tori `discreteTorus m₁` and `discreteTorus m₂` (`m₁ᵢ, m₂ⱼ ≥ 2`) are isospectral if and only if
they are isomorphic. -/
theorem discreteTorus_isospectral_iff_iso {p₁ p₂ : ℕ}
    {m₁ : Fin p₁ → ℕ} {m₂ : Fin p₂ → ℕ}
    (hm₁ : ∀ i, 2 ≤ m₁ i) (hm₂ : ∀ j, 2 ≤ m₂ j) :
    (discreteTorus m₁).Isospectral (discreteTorus m₂) ↔
      Nonempty (discreteTorus m₁ ≃g discreteTorus m₂) := by
  refine ⟨fun hiso ↦ ?_, fun ⟨Φ⟩ ↦ Φ.isospectral⟩
  obtain rfl : p₁ = p₂ := dim_eq_of_isospectral_discreteTorus_unsorted hm₁ hm₂ hiso
  let σ₁ := Tuple.sort m₁
  let σ₂ := Tuple.sort m₂
  have hiso_sorted :
      (discreteTorus (m₁ ∘ σ₁)).Isospectral (discreteTorus (m₂ ∘ σ₂)) :=
    ((discreteTorusPermIso m₁ σ₁).symm.isospectral.trans hiso).trans
      (discreteTorusPermIso m₂ σ₂).isospectral
  have hparam : m₁ ∘ σ₁ = m₂ ∘ σ₂ :=
    eq_of_isospectral_sorted_discreteTorus
      (fun i ↦ hm₁ (σ₁ i)) (Tuple.monotone_sort m₁)
      (fun j ↦ hm₂ (σ₂ j)) (Tuple.monotone_sort m₂) hiso_sorted
  have Φeq : discreteTorus (m₁ ∘ σ₁) ≃g discreteTorus (m₂ ∘ σ₂) :=
    hparam ▸ Graph.Iso.refl _
  exact ⟨(discreteTorusPermIso m₁ σ₁).trans (Φeq.trans (discreteTorusPermIso m₂ σ₂).symm)⟩

/-- **Theorem 2 (`\label{mainth}`, Section 3, general multigraph form)**: Two finite multigraphs
`G₁` and `G₂` satisfying `IsDiscreteTorus` are isospectral if and only if they are isomorphic. -/
theorem isDiscreteTorus_isospectral_iff_iso {α₁ β₁ α₂ β₂ : Type*}
    {G₁ : Graph α₁ β₁} [Fintype V(G₁)] {G₂ : Graph α₂ β₂} [Fintype V(G₂)]
    (hG₁ : IsDiscreteTorus G₁) (hG₂ : IsDiscreteTorus G₂) :
    G₁.Isospectral G₂ ↔ Nonempty (G₁ ≃g G₂) := by
  rcases hG₁ with ⟨p₁, m₁, _, hm₁, ⟨Φ₁⟩⟩
  rcases hG₂ with ⟨p₂, m₂, _, hm₂, ⟨Φ₂⟩⟩
  refine ⟨fun hiso ↦ ?_, fun ⟨Φ⟩ ↦ Φ.isospectral⟩
  have hiso_torus : (discreteTorus m₁).Isospectral (discreteTorus m₂) :=
    (Φ₁.symm.isospectral.trans hiso).trans Φ₂.isospectral
  obtain ⟨Ψ⟩ := (discreteTorus_isospectral_iff_iso hm₁ hm₂).mp hiso_torus
  exact ⟨Φ₁.trans (Ψ.trans Φ₂.symm)⟩

/-! ### 4. Intended-Domain Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: the `2`-dimensional discrete tori `T_{2, 3}` and `T_{3, 2}` are
isomorphic and therefore isospectral. -/
theorem torus23_isospectral_torus32 :
    (discreteTorus ![2, 3]).Isospectral (discreteTorus ![3, 2]) := by
  rw [discreteTorus_isospectral_iff_iso (by decide) (by decide)]
  refine ⟨?_⟩
  have hfun : (![2, 3] : Fin 2 → ℕ) = (![3, 2] : Fin 2 → ℕ) ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i; fin_cases i <;> rfl
  rw [hfun]
  exact (discreteTorusPermIso ![3, 2] (Equiv.swap 0 1)).symm

/-- Sharpness witness: the `2`-dimensional discrete tori `T_{2, 6}` and `T_{3, 4}` both have `12`
vertices and dimension `2`, yet are not isomorphic and hence not isospectral. -/
theorem torus26_not_isospectral_torus34 :
    ¬ (discreteTorus ![2, 6]).Isospectral (discreteTorus ![3, 4]) := by
  intro hiso
  obtain ⟨Φ⟩ := (discreteTorus_isospectral_iff_iso (by decide) (by decide)).mp hiso
  have heq := unique_sorted_discreteTorus_params (by decide) (by decide) (by decide) (by decide) ⟨Φ⟩
  have h0 := congr_fun heq 0
  simp at h0

end Papers.arxiv_2411_18120
