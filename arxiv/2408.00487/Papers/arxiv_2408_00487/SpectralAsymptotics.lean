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

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Courant–Fischer Bounds and First-Order Spectral Asymptotics

This module formalizes the Courant–Fischer variational eigenvalue bounds for real Hermitian
matrices and the first-order $O(\varepsilon^2)$ near-zero eigenvalue asymptotics of Corollary 1
(`\label{cor:generic_pert}`, Eq. `\label{eq:matrix_first_order_perturbations}`) in Section 2.1
(`\label{sec:perturbations}`, `sections/definitions.tex`) of Riccardo Bonetto and Hildeberto
Jardón Kojakhmetov, *On the Eigenvalues of Graphs with Mixed Algebraic Structure*
(`arXiv:2408.00487`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `le_eigenvalues₀_of_subspace_ge`, `eigenvalues₀_le_of_subspace_le`: Courant–Fischer lower and
  upper bounds for the decreasingly sorted eigenvalues `hQ.eigenvalues₀` of a real Hermitian
  matrix `Q`.
* `nearZeroEigenvalues_mixedMatrix_asymptotic`: Corollary 1 $O(\varepsilon^2)$ perturbation bound
  `ε * θ_k - C * ε ^ 2 ≤ μ_k(ε) ≤ ε * θ_k` for the `r` near-zero sorted eigenvalues of
  `mixedMatrix G H ε` in terms of the sorted eigenvalues `θ_k` of
  `reducedPerturbationMatrix G H`.

## Source correspondence

- `arXiv:2408.00487`, Section 2.1 (`\label{sec:perturbations}`, `sections/definitions.tex`):
  - Corollary 1 (`\label{cor:generic_pert}`, Eq. `\label{eq:matrix_first_order_perturbations}`):
    `nearZeroEigenvalues_mixedMatrix_asymptotic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_00487

open Finset Matrix SimpleGraph

section SpectralAsymptotics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Courant–Fischer lower bound for `eigenvalues₀`: if `c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x)` for all
`x` in a subspace `W ≤ (V → ℝ)` of dimension at least `m + 1`, then
`c ≤ hQ.eigenvalues₀ ⟨m, hm⟩`. -/
theorem le_eigenvalues₀_of_subspace_ge {Q : Matrix V V ℝ} (hQ : Q.IsHermitian)
    {m : ℕ} (hm : m < Fintype.card V) (W : Submodule ℝ (V → ℝ))
    (hdim : m + 1 ≤ Module.finrank ℝ W) {c : ℝ}
    (hc : ∀ x ∈ W, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x)) :
    c ≤ hQ.eigenvalues₀ ⟨m, hm⟩ := by
  by_contra hlt
  have hgt : hQ.eigenvalues₀ ⟨m, hm⟩ < c := not_le.mp hlt
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let S := {j : Fin (Fintype.card V) // j.val < m}
  let proj : W →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x j ↦ ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ (x : V → ℝ)) (e j.1)
      map_add' := fun x y ↦ by ext j; simp [Matrix.mulVec_add]
      map_smul' := fun a x ↦ by ext j; simp [Matrix.mulVec_smul] }
  have hnotinj : ¬Function.Injective proj := by
    intro hinj
    have hrank := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi] at hrank
    have hcardS : Fintype.card S = m := by
      have hsub : Fintype.card S =
          (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j.val < m).card :=
        Fintype.card_subtype _
      have hIio : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j.val < m) =
          Finset.Iio (⟨m, hm⟩ : Fin (Fintype.card V)) := by
        ext j
        simp [Fin.lt_def]
      rw [hsub, hIio, Fin.card_Iio]
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨x, hxker, hxne⟩ := hnotinj
  have hxval : (x : V → ℝ) ≠ 0 := fun h ↦ hxne (Subtype.ext h)
  have hxx : 0 < (x : V → ℝ) ⬝ᵥ (x : V → ℝ) := dotProduct_self_pos hxval
  have hlow : c * ((x : V → ℝ) ⬝ᵥ (x : V → ℝ)) ≤ (x : V → ℝ) ⬝ᵥ (Q *ᵥ (x : V → ℝ)) := hc x x.2
  have hupp : (x : V → ℝ) ⬝ᵥ (Q *ᵥ (x : V → ℝ)) ≤
      hQ.eigenvalues₀ ⟨m, hm⟩ * ((x : V → ℝ) ⬝ᵥ (x : V → ℝ)) := by
    rw [quadraticForm_eq_sum_eigenvalues hQ, dotProduct_self_eq_sum_eigenCoords hQ,
      Finset.mul_sum, ← Equiv.sum_comp e, ← Equiv.sum_comp e]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hQ.eigenvalues_apply_equivOfCardEq j]
    by_cases hjm : j.val < m
    · have hzero : ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ (x : V → ℝ)) (e j) = 0 :=
        congr_fun hxker ⟨j, hjm⟩
      rw [hzero]
      simp
    · have hmj : (⟨m, hm⟩ : Fin (Fintype.card V)) ≤ j := Nat.le_of_not_lt hjm
      exact mul_le_mul_of_nonneg_right (hQ.eigenvalues₀_antitone hmj) (sq_nonneg _)
  have hstrict : hQ.eigenvalues₀ ⟨m, hm⟩ * ((x : V → ℝ) ⬝ᵥ (x : V → ℝ)) <
      c * ((x : V → ℝ) ⬝ᵥ (x : V → ℝ)) := mul_lt_mul_of_pos_right hgt hxx
  linarith

/-- Courant–Fischer upper bound for `eigenvalues₀`: if `x ⬝ᵥ (Q *ᵥ x) ≤ c * (x ⬝ᵥ x)` for all
`x` in a subspace `W ≤ (V → ℝ)` of dimension at least `Fintype.card V - m`, then
`hQ.eigenvalues₀ ⟨m, hm⟩ ≤ c`. -/
theorem eigenvalues₀_le_of_subspace_le {Q : Matrix V V ℝ} (hQ : Q.IsHermitian)
    {m : ℕ} (hm : m < Fintype.card V) (W : Submodule ℝ (V → ℝ))
    (hdim : Fintype.card V - m ≤ Module.finrank ℝ W) {c : ℝ}
    (hc : ∀ x ∈ W, x ⬝ᵥ (Q *ᵥ x) ≤ c * (x ⬝ᵥ x)) :
    hQ.eigenvalues₀ ⟨m, hm⟩ ≤ c := by
  by_contra hgt
  have hlt : c < hQ.eigenvalues₀ ⟨m, hm⟩ := not_le.mp hgt
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let S := {j : Fin (Fintype.card V) // m < j.val}
  let proj : W →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x j ↦ ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ (x : V → ℝ)) (e j.1)
      map_add' := fun x y ↦ by ext j; simp [Matrix.mulVec_add]
      map_smul' := fun a x ↦ by ext j; simp [Matrix.mulVec_smul] }
  have hnotinj : ¬Function.Injective proj := by
    intro hinj
    have hrank := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi] at hrank
    have hcardS : Fintype.card S = Fintype.card V - 1 - m := by
      have hsub : Fintype.card S =
          (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ m < j.val).card :=
        Fintype.card_subtype _
      have hIoi : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ m < j.val) =
          Finset.Ioi (⟨m, hm⟩ : Fin (Fintype.card V)) := by
        ext j
        simp [Fin.lt_def]
      rw [hsub, hIoi, Fin.card_Ioi]
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨x, hxker, hxne⟩ := hnotinj
  have hxval : (x : V → ℝ) ≠ 0 := fun h ↦ hxne (Subtype.ext h)
  have hxx : 0 < (x : V → ℝ) ⬝ᵥ (x : V → ℝ) := dotProduct_self_pos hxval
  have hupp : (x : V → ℝ) ⬝ᵥ (Q *ᵥ (x : V → ℝ)) ≤ c * ((x : V → ℝ) ⬝ᵥ (x : V → ℝ)) := hc x x.2
  have hlow : hQ.eigenvalues₀ ⟨m, hm⟩ * ((x : V → ℝ) ⬝ᵥ (x : V → ℝ)) ≤
      (x : V → ℝ) ⬝ᵥ (Q *ᵥ (x : V → ℝ)) := by
    rw [quadraticForm_eq_sum_eigenvalues hQ, dotProduct_self_eq_sum_eigenCoords hQ,
      Finset.mul_sum, ← Equiv.sum_comp e, ← Equiv.sum_comp e]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hQ.eigenvalues_apply_equivOfCardEq j]
    by_cases hmj : m < j.val
    · have hzero : ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ (x : V → ℝ)) (e j) = 0 :=
        congr_fun hxker ⟨j, hmj⟩
      rw [hzero]
      simp
    · have hjm : j ≤ (⟨m, hm⟩ : Fin (Fintype.card V)) := Nat.le_of_not_lt hmj
      exact mul_le_mul_of_nonneg_right (hQ.eigenvalues₀_antitone hjm) (sq_nonneg _)
  have hstrict : c * ((x : V → ℝ) ⬝ᵥ (x : V → ℝ)) <
      hQ.eigenvalues₀ ⟨m, hm⟩ * ((x : V → ℝ) ⬝ᵥ (x : V → ℝ)) := mul_lt_mul_of_pos_right hlt hxx
  linarith

private lemma two_mul_le_add_sq (a b : ℝ) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Corollary 1 (`\label{cor:generic_pert}`, Eq. `\label{eq:matrix_first_order_perturbations}`):
for a graph `G` with `r = Fintype.card G.ConnectedComponent` connected components, the `r`
near-zero sorted eigenvalues `(isHermitian_mixedMatrix G H ε).eigenvalues₀ ⟨n - r + k, _⟩`
(`k : Fin r`, ordered decreasingly after the `n - r` positive Laplacian eigenvalues) satisfy
`ε * θ_k - C * ε ^ 2 ≤ μ_k(ε) ≤ ε * θ_k` for all `0 < ε < ε₀`, where
`θ_k = (isHermitian_reducedPerturbationMatrix G H).eigenvalues₀ k` are the sorted eigenvalues of
`reducedPerturbationMatrix G H` (establishing $\mu_k(\varepsilon) = \varepsilon \theta_k +
O(\varepsilon^2)$). -/
theorem nearZeroEigenvalues_mixedMatrix_asymptotic
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq G.ConnectedComponent] :
    ∃ (C ε₀ : ℝ), 0 ≤ C ∧ 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        ∀ k : Fin (Fintype.card G.ConnectedComponent),
          ∀ hk : Fintype.card V - Fintype.card G.ConnectedComponent + k.val < Fintype.card V,
            ε * (isHermitian_reducedPerturbationMatrix G H).eigenvalues₀ k - C * ε ^ 2 ≤
              (isHermitian_mixedMatrix G H ε).eigenvalues₀
                ⟨Fintype.card V - Fintype.card G.ConnectedComponent + k.val, hk⟩ ∧
            (isHermitian_mixedMatrix G H ε).eigenvalues₀
                ⟨Fintype.card V - Fintype.card G.ConnectedComponent + k.val, hk⟩ ≤
              ε * (isHermitian_reducedPerturbationMatrix G H).eigenvalues₀ k := by
  let hK := isHermitian_reducedPerturbationMatrix G H
  let r := Fintype.card G.ConnectedComponent
  have hr_le : r ≤ Fintype.card V :=
    Fintype.card_le_of_surjective G.connectedComponentMk Quot.exists_rep
  obtain ⟨lamMin, WposL, hlamPos, hdimWposL, hLlower, horthL⟩ :=
    exists_pos_eigenspace_lower_bound G
  set n : ℝ := (Fintype.card V : ℝ)
  set C : ℝ := 2 * n ^ 2 / lamMin
  refine ⟨C, lamMin / (4 * (n + 1)), by positivity, by positivity, fun ε hεpos hεlt k hk ↦ ?_⟩
  let hM := isHermitian_mixedMatrix G H ε
  let eK := Fintype.equivOfCardEq (Fintype.card_fin r)
  let UK : Matrix G.ConnectedComponent G.ConnectedComponent ℝ :=
    (hK.eigenvectorUnitary : Matrix G.ConnectedComponent G.ConnectedComponent ℝ)
  let emb : (G.ConnectedComponent → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun u ↦ ∑ c, u c • normalizedComponentIndicator G c
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a u ↦ by simp [mul_smul, Finset.smul_sum] }
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    ext c
    have hdot : normalizedComponentIndicator G c ⬝ᵥ emb u = 0 := by rw [hu, dotProduct_zero]
    simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_sum, dotProduct_smul,
      dotProduct_normalizedComponentIndicator, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hdot
    exact hdot
  have hemb_norm : ∀ u, emb u ⬝ᵥ emb u = u ⬝ᵥ u := by
    intro u
    have hdot : ∀ c, normalizedComponentIndicator G c ⬝ᵥ emb u = u c := by
      intro c
      simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_sum, dotProduct_smul,
        dotProduct_normalizedComponentIndicator, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    calc
      emb u ⬝ᵥ emb u = ∑ c, u c * (normalizedComponentIndicator G c ⬝ᵥ emb u) := by
        simp [emb, sum_dotProduct, smul_dotProduct]
      _ = ∑ c, u c * u c := by simp [hdot]
      _ = u ⬝ᵥ u := rfl
  have hemb_ker : ∀ u, G.lapMatrix ℝ *ᵥ emb u = 0 := by
    intro u
    simp [emb, Matrix.mulVec_sum, Matrix.mulVec_smul,
      lapMatrix_mulVec_normalizedComponentIndicator]
  have hemb_quad : ∀ u, emb u ⬝ᵥ (H.adjMatrix ℝ *ᵥ emb u) =
      u ⬝ᵥ (reducedPerturbationMatrix G H *ᵥ u) := by
    intro u
    exact (reducedPerturbationMatrix_dotProduct_mulVec G H u).symm
  constructor
  · -- Lower bound: construct subspace of dimension `(n - r) + (k + 1)`
    let Ulow := eigenCoordSubmodule hK fun c ↦ (eK.symm c).val ≤ k.val
    have hdimUlow : Module.finrank ℝ Ulow = k.val + 1 := by
      rw [finrank_eigenCoordSubmodule, ← Fin.card_Iic k]
      refine Finset.card_bij (fun c _ ↦ eK.symm c)
        (fun c hc ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hc).2)
        (fun c₁ _ c₂ _ h ↦ eK.symm.injective h)
        (fun j hj ↦ ⟨eK j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [eK.symm_apply_apply] using Finset.mem_Iic.mp hj⟩, eK.symm_apply_apply j⟩)
    have hKlow : ∀ u ∈ Ulow, hK.eigenvalues₀ k * (u ⬝ᵥ u) ≤
        u ⬝ᵥ (reducedPerturbationMatrix G H *ᵥ u) := by
      intro u hu
      rw [quadraticForm_eigenCoordSubmodule hK _ hu,
        dotProduct_self_eigenCoordSubmodule hK _ hu, Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc ↦ ?_
      have hcle : eK.symm c ≤ k := (Finset.mem_filter.mp hc).2
      have heig : hK.eigenvalues₀ k ≤ hK.eigenvalues c := by
        rw [← eK.apply_symm_apply c, hK.eigenvalues_apply_equivOfCardEq]
        exact hK.eigenvalues₀_antitone hcle
      exact mul_le_mul_of_nonneg_right heig (sq_nonneg _)
    let Wemb : Submodule ℝ (V → ℝ) := Ulow.map emb
    have hdimWemb : Module.finrank ℝ Wemb = k.val + 1 := by
      rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective emb hemb_inj Ulow), hdimUlow]
    have hdisjW : Disjoint Wemb WposL := by
      rw [Submodule.disjoint_def]
      rintro x ⟨u, _, rfl⟩ hxWpos
      have h1 : emb u ⬝ᵥ (G.lapMatrix ℝ *ᵥ emb u) = 0 := by rw [hemb_ker u, dotProduct_zero]
      have h2 : lamMin * (emb u ⬝ᵥ emb u) ≤ emb u ⬝ᵥ (G.lapMatrix ℝ *ᵥ emb u) :=
        hLlower (emb u) hxWpos
      have hnonneg : 0 ≤ emb u ⬝ᵥ emb u :=
        Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (emb u v)
      have heq0 : emb u ⬝ᵥ emb u = 0 := by nlinarith
      by_contra hne
      exact (dotProduct_self_pos hne).ne' heq0
    let Wsum : Submodule ℝ (V → ℝ) := Wemb ⊔ WposL
    have hdimWsum : (Fintype.card V - r + k.val) + 1 ≤ Module.finrank ℝ Wsum := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq Wemb WposL
      rw [hdisjW.eq_bot, finrank_bot, add_zero, hdimWemb, hdimWposL] at hsup
      dsimp [Wsum]
      omega
    refine le_eigenvalues₀_of_subspace_ge hM hk Wsum hdimWsum fun x hxWsum ↦ ?_
    rcases Submodule.mem_sup.mp hxWsum with ⟨x₀, hx₀W, xOrth, hxOrthW, rfl⟩
    rcases hx₀W with ⟨u, huUlow, rfl⟩
    have hx₀_ker : G.lapMatrix ℝ *ᵥ emb u = 0 := hemb_ker u
    have hx₀_orth : emb u ⬝ᵥ xOrth = 0 := by
      rcases exists_ker_orth_decomp G xOrth with ⟨hy₀_ker, _, _, horth_y⟩
      set vc : G.ConnectedComponent → ℝ := fun c ↦ normalizedComponentIndicator G c ⬝ᵥ xOrth
      set y₀ : V → ℝ := ∑ c, vc c • normalizedComponentIndicator G c
      set yOrth : V → ℝ := xOrth - y₀
      have hyOrth_W : yOrth ∈ WposL := horthL yOrth horth_y
      have hy₀_eq : y₀ = xOrth - yOrth := by simp [yOrth]
      have hy₀_W : y₀ ∈ WposL := hy₀_eq ▸ WposL.sub_mem hxOrthW hyOrth_W
      have hy₀_L0 : y₀ ⬝ᵥ (G.lapMatrix ℝ *ᵥ y₀) = 0 := by rw [hy₀_ker, dotProduct_zero]
      have hy₀_low := hLlower y₀ hy₀_W
      have hy₀_nonneg : 0 ≤ y₀ ⬝ᵥ y₀ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y₀ i)
      have hy₀_zero : y₀ = 0 := by
        by_contra hne
        have hp := dotProduct_self_pos hne
        nlinarith
      have hxOrth_eq : xOrth = yOrth := by simp [yOrth, hy₀_zero]
      rw [hxOrth_eq]
      exact horth_y (emb u) hx₀_ker
    have hpyth : (emb u + xOrth) ⬝ᵥ (emb u + xOrth) = (u ⬝ᵥ u) + (xOrth ⬝ᵥ xOrth) := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, hx₀_orth,
        dotProduct_comm xOrth (emb u), hx₀_orth, hemb_norm u]
      ring
    have hLx : (emb u + xOrth) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (emb u + xOrth)) =
        xOrth ⬝ᵥ (G.lapMatrix ℝ *ᵥ xOrth) := by
      rw [Matrix.mulVec_add, hx₀_ker, zero_add, add_dotProduct,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (G.isSymm_lapMatrix ℝ).eq,
        hx₀_ker, zero_dotProduct, zero_add]
    have hAx : (emb u + xOrth) ⬝ᵥ (H.adjMatrix ℝ *ᵥ (emb u + xOrth)) =
        u ⬝ᵥ (reducedPerturbationMatrix G H *ᵥ u) +
          2 * (emb u ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth)) + xOrth ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth) := by
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hemb_quad u]
      have hsym : xOrth ⬝ᵥ (H.adjMatrix ℝ *ᵥ emb u) = emb u ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, H.isSymm_adjMatrix.eq,
          dotProduct_comm]
      linarith
    have hcross : |emb u ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth)| ≤
        n * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (xOrth ⬝ᵥ xOrth) := by
      simpa [n, hemb_norm u] using abs_dotProduct_adjMatrix_mulVec_bilin_le H (emb u) xOrth
    have hamgm : 2 * (ε * (n * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (xOrth ⬝ᵥ xOrth))) ≤
        C * ε ^ 2 * (u ⬝ᵥ u) + (lamMin / 2) * (xOrth ⬝ᵥ xOrth) := by
      have hu0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun c _ ↦ mul_self_nonneg (u c)
      have hp0 : 0 ≤ xOrth ⬝ᵥ xOrth := Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (xOrth v)
      have h1 : Real.sqrt (C * ε ^ 2) ^ 2 = C * ε ^ 2 := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (u ⬝ᵥ u) ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu0
      have h3 : Real.sqrt (lamMin / 2) ^ 2 = lamMin / 2 := Real.sq_sqrt (by positivity)
      have h4 : Real.sqrt (xOrth ⬝ᵥ xOrth) ^ 2 = xOrth ⬝ᵥ xOrth := Real.sq_sqrt hp0
      have hprod : Real.sqrt (C * ε ^ 2) * Real.sqrt (lamMin / 2) = ε * n := by
        rw [← Real.sqrt_mul (by positivity)]
        have heq : C * ε ^ 2 * (lamMin / 2) = (ε * n) ^ 2 := by
          dsimp [C]
          field_simp [hlamPos.ne']
        rw [heq, Real.sqrt_sq (by positivity)]
      have hsq := two_mul_le_add_sq (Real.sqrt (C * ε ^ 2) * Real.sqrt (u ⬝ᵥ u))
        (Real.sqrt (lamMin / 2) * Real.sqrt (xOrth ⬝ᵥ xOrth))
      rw [mul_pow, mul_pow, h1, h2, h3, h4] at hsq
      have hrew : (Real.sqrt (C * ε ^ 2) * Real.sqrt (u ⬝ᵥ u)) *
          (Real.sqrt (lamMin / 2) * Real.sqrt (xOrth ⬝ᵥ xOrth)) =
          ε * (n * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (xOrth ⬝ᵥ xOrth)) := by
        calc
          (Real.sqrt (C * ε ^ 2) * Real.sqrt (u ⬝ᵥ u)) *
              (Real.sqrt (lamMin / 2) * Real.sqrt (xOrth ⬝ᵥ xOrth))
              = (Real.sqrt (C * ε ^ 2) * Real.sqrt (lamMin / 2)) *
                  Real.sqrt (u ⬝ᵥ u) * Real.sqrt (xOrth ⬝ᵥ xOrth) := by ring
          _ = (ε * n) * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (xOrth ⬝ᵥ xOrth) := by rw [hprod]
          _ = ε * (n * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (xOrth ⬝ᵥ xOrth)) := by ring
      rwa [hrew] at hsq
    have hθ_bound : |hK.eigenvalues₀ k| ≤ n := by
      let vK := ⇑(hK.eigenvectorBasis (eK k))
      have hvK_norm : vK ⬝ᵥ vK = 1 := by
        have hUUK : UKᵀ * UK = 1 := by
          simpa [UK, Matrix.star_eq_conjTranspose] using
            Unitary.coe_star_mul_self hK.eigenvectorUnitary
        have hii := congr_fun (congr_fun hUUK (eK k)) (eK k)
        simpa [vK, UK, Matrix.mul_apply, dotProduct] using hii
      have hvK_eig : hK.eigenvalues₀ k = vK ⬝ᵥ (reducedPerturbationMatrix G H *ᵥ vK) := by
        rw [← hK.eigenvalues_apply_equivOfCardEq k]
        have hm := hK.mulVec_eigenvectorBasis (eK k)
        rw [hm, dotProduct_smul, hvK_norm, smul_eq_mul, mul_one]
      rw [hvK_eig, ← hemb_quad vK]
      calc
        |emb vK ⬝ᵥ (H.adjMatrix ℝ *ᵥ emb vK)|
            ≤ n * (emb vK ⬝ᵥ emb vK) := abs_dotProduct_adjMatrix_mulVec_le H (emb vK)
        _ = n := by rw [hemb_norm vK, hvK_norm, mul_one]
    have hε_small : ε * (n + hK.eigenvalues₀ k) ≤ lamMin / 2 := by
      have hθle : hK.eigenvalues₀ k ≤ n := le_of_max_le_left hθ_bound
      have hn0 : 0 ≤ n := Nat.cast_nonneg _
      have hlt1 : ε * (4 * (n + 1)) < lamMin := (lt_div_iff₀ (by positivity)).mp hεlt
      nlinarith
    have hM : (emb u + xOrth) ⬝ᵥ (mixedMatrix G H ε *ᵥ (emb u + xOrth)) =
        (emb u + xOrth) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (emb u + xOrth)) +
          ε * ((emb u + xOrth) ⬝ᵥ (H.adjMatrix ℝ *ᵥ (emb u + xOrth))) := by
      rw [mixedMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul]
    have hL := hLlower xOrth hxOrthW
    have hKu := hKlow u huUlow
    have hdiag := abs_dotProduct_adjMatrix_mulVec_le H xOrth
    have hc1 : -(n * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (xOrth ⬝ᵥ xOrth)) ≤
        emb u ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth) := (abs_le.mp hcross).1
    have hd1 : -(n * (xOrth ⬝ᵥ xOrth)) ≤ xOrth ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth) := (abs_le.mp hdiag).1
    have hp0 : 0 ≤ xOrth ⬝ᵥ xOrth := Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (xOrth v)
    have hC0 : 0 ≤ C := by positivity
    have hce_nonneg : 0 ≤ C * ε ^ 2 * (xOrth ⬝ᵥ xOrth) :=
      mul_nonneg (mul_nonneg hC0 (sq_nonneg ε)) hp0
    have hrem_nonneg : 0 ≤ (lamMin / 2 - ε * (n + hK.eigenvalues₀ k)) * (xOrth ⬝ᵥ xOrth) :=
      mul_nonneg (by linarith) hp0
    have hcross_eps : -(2 * (ε * (n * Real.sqrt (u ⬝ᵥ u) * Real.sqrt (xOrth ⬝ᵥ xOrth)))) ≤
        ε * (2 * (emb u ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth))) := by
      linarith [mul_le_mul_of_nonneg_left hc1 hεpos.le]
    have hdiag_eps : -(ε * n * (xOrth ⬝ᵥ xOrth)) ≤ ε * (xOrth ⬝ᵥ (H.adjMatrix ℝ *ᵥ xOrth)) := by
      linarith [mul_le_mul_of_nonneg_left hd1 hεpos.le]
    have hKu_eps : ε * (hK.eigenvalues₀ k * (u ⬝ᵥ u)) ≤
        ε * (u ⬝ᵥ (reducedPerturbationMatrix G H *ᵥ u)) :=
      mul_le_mul_of_nonneg_left hKu hεpos.le
    rw [hpyth, hM, hLx, hAx]
    linarith
  · -- Upper bound: construct subspace inside `ker L_G` of dimension `r - k`
    let Uupp := eigenCoordSubmodule hK fun c ↦ k.val ≤ (eK.symm c).val
    have hdimUupp : Module.finrank ℝ Uupp = r - k.val := by
      rw [finrank_eigenCoordSubmodule, ← Fin.card_Ici k]
      refine Finset.card_bij (fun c _ ↦ eK.symm c)
        (fun c hc ↦ Finset.mem_Ici.mpr (Finset.mem_filter.mp hc).2)
        (fun c₁ _ c₂ _ h ↦ eK.symm.injective h)
        (fun j hj ↦ ⟨eK j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [eK.symm_apply_apply] using Finset.mem_Ici.mp hj⟩, eK.symm_apply_apply j⟩)
    have hKupp : ∀ u ∈ Uupp, u ⬝ᵥ (reducedPerturbationMatrix G H *ᵥ u) ≤
        hK.eigenvalues₀ k * (u ⬝ᵥ u) := by
      intro u hu
      rw [quadraticForm_eigenCoordSubmodule hK _ hu,
        dotProduct_self_eigenCoordSubmodule hK _ hu, Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc ↦ ?_
      have hcle : k ≤ eK.symm c := (Finset.mem_filter.mp hc).2
      have heig : hK.eigenvalues c ≤ hK.eigenvalues₀ k := by
        rw [← eK.apply_symm_apply c, hK.eigenvalues_apply_equivOfCardEq]
        exact hK.eigenvalues₀_antitone hcle
      exact mul_le_mul_of_nonneg_right heig (sq_nonneg _)
    let Wupp : Submodule ℝ (V → ℝ) := Uupp.map emb
    have hdimWupp : Fintype.card V - (Fintype.card V - r + k.val) ≤ Module.finrank ℝ Wupp := by
      rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective emb hemb_inj Uupp), hdimUupp]
      have hklt : k.val < r := k.2
      omega
    refine eigenvalues₀_le_of_subspace_le hM hk Wupp hdimWupp fun x hxWupp ↦ ?_
    rcases hxWupp with ⟨u, huUupp, rfl⟩
    rw [mixedMatrix_def, Matrix.add_mulVec, hemb_ker u, zero_add, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, hemb_quad u, hemb_norm u, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hKupp u huUupp) hεpos.le

end SpectralAsymptotics

end Papers.arxiv_2408_00487
