/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Garetto, Bolys Sabitbek,
   "$C^\infty$ well-posedness of higher order hyperbolic pseudo-differential equations with
   multiplicities", arXiv:2405.04927 (v1), https://arxiv.org/abs/2405.04927. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04927.BackwardGauge

/-!
# Main Well-Posedness Theorem, Constant-Roots Corollary, and Explicit Low-Order Formulas

Formalizes Section 1.1, the Example at the end of Section 2.1, Section 3.1 (`Theorem 3.2` /
`\label{main_theo}` and `Corollary 3.3` / `\label{cor_roots}`), and Section 3.2 (`m = 3` model) of
Garetto and Sabitbek (`arXiv:2405.04927v1`):
- explicit entry formulas for the Schur transformation `T` and inverse `T⁻¹` for orders `m = 2, 3,
  4` (Section 2.1, Example lines 591–641);
- **`main_theo`** (`Theorem 3.2`, lines 305–320 and 818–835): existence, uniqueness on `[0, T]`,
  and spatial `C^∞(ℝⁿ, ℂ)` smoothness of solutions to the `m`-th order hyperbolic Cauchy problem
  under `IsHigherOrderHyperbolicOp` and `MeetsHyperbolicLevi`;
- vanishing and last-subdiagonal formulas for `E = T⁻¹ D_t T` when the first `m - 2` characteristic
  roots have zero time derivative, yielding the repaired **`cor_roots`** (`Corollary 3.3`, lines
  323–331 and 863–873, with `(D_t λ_{m-2}) ⟨ξ⟩⁻¹` in place of the printed `(D_t λ_{m-2}) ⟨ξ⟩`);
- explicit Section 3.2 entry formulas for `D`, `E`, and the exact Levi conditions for `m = 3`
  (lines 876–994).

## Source correspondence

- `higher-order-pseudos-final.tex` (`arXiv:2405.04927v1`):
  - Section 2.1 Example (lines 591–641): `schurMatrixSym_two_entries`, `schurInvSym_two_entries`,
    `schurMatrixSym_three_entries`, `schurInvSym_three_entries`, `schurMatrixSym_four_entries`,
    `schurInvSym_four_entries`.
  - Section 1.1 & Section 3.1, Theorem 3.2 (`\label{main_theo}`, lines 305–320, 658, 798, 818–835):
    `main_theo`, `main_theo_schwartz`, `main_theo_compactSupport`.
  - Section 1.1 & Section 3.1, Corollary 3.3 (`\label{cor_roots}`, lines 323–331, 658, 849–873):
    `eMatrixSym_eq_zero_of_dlam_zero`, `eMatrixSym_subdiag_last`,
    `meetsHyperbolicLevi_of_cor_roots`, `cor_roots`, `cor_roots_schwartz`,
    `cor_roots_compactSupport`.
  - Section 3.2 (`\label{eq-3HE}`, lines 876–994): `dLastRowSym_three_entries`,
    `eMatrixSym_three_entries`, `meetsHyperbolicLevi_three_iff`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti PseudodifferentialHyperbolic
open scoped BesselPotentialSpace ContDiff FourierTransform Real SchwartzMap TemperedDistribution

namespace Papers.arxiv_2405_04927

/-! ### Explicit Schur matrix `T` and inverse `T⁻¹` entries for `m = 2, 3, 4` (Section 2.1) -/

section LowOrderSchurExamples

variable {n : ℕ}

/-- Scalar power abbreviation `μ^2 = mulSym0 μ μ` for readability in explicit low-order formulas. -/
def sqSym0 (μ : Symbol n ℂ ℂ 0) : Symbol n ℂ ℂ 0 :=
  mulSym0 μ μ

/-- Scalar cube abbreviation `μ^3 = mulSym0 μ (mulSym0 μ μ)` for `m = 4` Schur formulas. -/
def cubeSym0 (μ : Symbol n ℂ ℂ 0) : Symbol n ℂ ℂ 0 :=
  mulSym0 μ (mulSym0 μ μ)

@[simp]
theorem coefficient_sqSym0_one (μ : Symbol n ℂ ℂ 0) (x ξ : CoordinateSpace n) :
    ((sqSym0 μ).coefficient (x, ξ)) 1 = ((μ.coefficient (x, ξ)) 1) ^ 2 := by
  simp [sqSym0, sq]

@[simp]
theorem coefficient_cubeSym0_one (μ : Symbol n ℂ ℂ 0) (x ξ : CoordinateSpace n) :
    ((cubeSym0 μ).coefficient (x, ξ)) 1 = ((μ.coefficient (x, ξ)) 1) ^ 3 := by
  simp only [cubeSym0, coefficient_mulSym0_one]
  ring

/-- **Example (Section 2.1, `m = 2`, lines 595–605)**: explicit entries of `T` (`schurMatrixSym`)
and `T⁻¹` (`schurInvSym`) in terms of `μ_0 = λ_0 ⟨ξ⟩⁻¹`. -/
theorem schurMatrixSym_two_entries (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (t : ℝ) :
    schurMatrixSym (m := 2) lam 0 0 t = oneSym0 n ∧
    schurMatrixSym (m := 2) lam 0 1 t = 0 ∧
    schurMatrixSym (m := 2) lam 1 0 t = normRootSym lam 0 t ∧
    schurMatrixSym (m := 2) lam 1 1 t = oneSym0 n ∧
    schurInvSym (m := 2) lam 0 0 t = oneSym0 n ∧
    schurInvSym (m := 2) lam 0 1 t = 0 ∧
    schurInvSym (m := 2) lam 1 0 t = -normRootSym lam 0 t ∧
    schurInvSym (m := 2) lam 1 1 t = oneSym0 n := by
  refine ⟨schurMatrixSym_diag lam 0 t, schurMatrixSym_of_lt lam (by decide) t, ?_,
    schurMatrixSym_diag lam 1 t, schurInvSym_diag lam 0 t,
    schurInvSym_of_lt lam (by decide) t, ?_, schurInvSym_diag lam 1 t⟩
  · apply symbol_scalar_ext; intro x ξ
    simp [schurMatrixSym_def]
  · apply symbol_scalar_ext; intro x ξ
    simp [schurInvSym_def]

/-- **Example (Section 2.1, `m = 3`, lines 606–621)**: explicit entries of `T` (`schurMatrixSym`)
for `m = 3` in terms of `μ_k = λ_k ⟨ξ⟩⁻¹`. -/
theorem schurMatrixSym_three_entries (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (t : ℝ) :
    (∀ i : Fin 3, schurMatrixSym (m := 3) lam i i t = oneSym0 n) ∧
    (∀ i j : Fin 3, i.1 < j.1 → schurMatrixSym (m := 3) lam i j t = 0) ∧
    schurMatrixSym (m := 3) lam 1 0 t = normRootSym lam 0 t ∧
    schurMatrixSym (m := 3) lam 2 0 t = sqSym0 (normRootSym lam 0 t) ∧
    schurMatrixSym (m := 3) lam 2 1 t = normRootSym lam 0 t + normRootSym lam 1 t := by
  refine ⟨fun i ↦ schurMatrixSym_diag lam i t, fun i j hij ↦ schurMatrixSym_of_lt lam hij t,
    ?_, ?_, ?_⟩
  · apply symbol_scalar_ext; intro x ξ; simp [schurMatrixSym_def]
  · apply symbol_scalar_ext; intro x ξ; simp [schurMatrixSym_def, sq]
  · apply symbol_scalar_ext; intro x ξ; simp [schurMatrixSym_def]

/-- **Example (Section 2.1, `m = 3`, lines 615–621)**: explicit entries of `T⁻¹` (`schurInvSym`)
for `m = 3` in terms of `μ_k = λ_k ⟨ξ⟩⁻¹`. -/
theorem schurInvSym_three_entries (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (t : ℝ) :
    (∀ i : Fin 3, schurInvSym (m := 3) lam i i t = oneSym0 n) ∧
    (∀ i j : Fin 3, i.1 < j.1 → schurInvSym (m := 3) lam i j t = 0) ∧
    schurInvSym (m := 3) lam 1 0 t = -normRootSym lam 0 t ∧
    schurInvSym (m := 3) lam 2 0 t = mulSym0 (normRootSym lam 0 t) (normRootSym lam 1 t) ∧
    schurInvSym (m := 3) lam 2 1 t = -(normRootSym lam 0 t + normRootSym lam 1 t) := by
  refine ⟨fun i ↦ schurInvSym_diag lam i t, fun i j hij ↦ schurInvSym_of_lt lam hij t,
    ?_, ?_, ?_⟩
  · apply symbol_scalar_ext; intro x ξ; simp [schurInvSym_def]
  · apply symbol_scalar_ext; intro x ξ; simp [schurInvSym_def, mul_comm]
  · apply symbol_scalar_ext; intro x ξ; simp [schurInvSym_def]; ring

/-- **Example (Section 2.1, `m = 4`, lines 622–630)**: explicit subdiagonal entries of `T`
(`schurMatrixSym`) for `m = 4` in terms of `μ_k = λ_k ⟨ξ⟩⁻¹`. -/
theorem schurMatrixSym_four_entries (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (t : ℝ) :
    (∀ i : Fin 4, schurMatrixSym (m := 4) lam i i t = oneSym0 n) ∧
    (∀ i j : Fin 4, i.1 < j.1 → schurMatrixSym (m := 4) lam i j t = 0) ∧
    schurMatrixSym (m := 4) lam 1 0 t = normRootSym lam 0 t ∧
    schurMatrixSym (m := 4) lam 2 0 t = sqSym0 (normRootSym lam 0 t) ∧
    schurMatrixSym (m := 4) lam 2 1 t = normRootSym lam 0 t + normRootSym lam 1 t ∧
    schurMatrixSym (m := 4) lam 3 0 t = cubeSym0 (normRootSym lam 0 t) ∧
    schurMatrixSym (m := 4) lam 3 1 t =
      sqSym0 (normRootSym lam 0 t) + sqSym0 (normRootSym lam 1 t) +
        mulSym0 (normRootSym lam 0 t) (normRootSym lam 1 t) ∧
    schurMatrixSym (m := 4) lam 3 2 t =
      normRootSym lam 0 t + normRootSym lam 1 t + normRootSym lam 2 t := by
  refine ⟨fun i ↦ schurMatrixSym_diag lam i t, fun i j hij ↦ schurMatrixSym_of_lt lam hij t,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply symbol_scalar_ext; intro x ξ; simp [schurMatrixSym_def]
  · apply symbol_scalar_ext; intro x ξ; simp [schurMatrixSym_def, sq]
  · apply symbol_scalar_ext; intro x ξ; simp [schurMatrixSym_def]
  · apply symbol_scalar_ext; intro x ξ; simp [schurMatrixSym_def]; ring
  · apply symbol_scalar_ext; intro x ξ; simp [schurMatrixSym_def]; ring
  · apply symbol_scalar_ext; intro x ξ; simp [schurMatrixSym_def]

/-- **Example (Section 2.1, `m = 4`, lines 632–640)**: explicit subdiagonal entries of `T⁻¹`
(`schurInvSym`) for `m = 4` in terms of `μ_k = λ_k ⟨ξ⟩⁻¹`. -/
theorem schurInvSym_four_entries (lam : ℕ → ℝ → Symbol n ℂ ℂ 1) (t : ℝ) :
    (∀ i : Fin 4, schurInvSym (m := 4) lam i i t = oneSym0 n) ∧
    (∀ i j : Fin 4, i.1 < j.1 → schurInvSym (m := 4) lam i j t = 0) ∧
    schurInvSym (m := 4) lam 1 0 t = -normRootSym lam 0 t ∧
    schurInvSym (m := 4) lam 2 0 t = mulSym0 (normRootSym lam 0 t) (normRootSym lam 1 t) ∧
    schurInvSym (m := 4) lam 2 1 t = -(normRootSym lam 0 t + normRootSym lam 1 t) ∧
    schurInvSym (m := 4) lam 3 0 t =
      -mulSym0 (normRootSym lam 0 t) (mulSym0 (normRootSym lam 1 t) (normRootSym lam 2 t)) ∧
    schurInvSym (m := 4) lam 3 1 t =
      mulSym0 (normRootSym lam 0 t) (normRootSym lam 1 t) +
        mulSym0 (normRootSym lam 0 t) (normRootSym lam 2 t) +
        mulSym0 (normRootSym lam 1 t) (normRootSym lam 2 t) ∧
    schurInvSym (m := 4) lam 3 2 t =
      -(normRootSym lam 0 t + normRootSym lam 1 t + normRootSym lam 2 t) := by
  refine ⟨fun i ↦ schurInvSym_diag lam i t, fun i j hij ↦ schurInvSym_of_lt lam hij t,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply symbol_scalar_ext; intro x ξ; simp [schurInvSym_def]
  · apply symbol_scalar_ext; intro x ξ; simp [schurInvSym_def]; ring
  · apply symbol_scalar_ext; intro x ξ; simp [schurInvSym_def]; ring
  · apply symbol_scalar_ext; intro x ξ; simp [schurInvSym_def]; ring
  · apply symbol_scalar_ext; intro x ξ; simp [schurInvSym_def]; ring
  · apply symbol_scalar_ext; intro x ξ; simp [schurInvSym_def]; ring

end LowOrderSchurExamples

/-! ### Main Theorem (`Theorem 3.2` / `\label{main_theo}`) -/

section MainWellPosedness

variable {n m : ℕ}

/-- **Main Theorem (`Theorem 3.2` / `\label{main_theo}`, Section 1.1 & Section 3.1)**:
Let `n ≥ 1`, `m ≥ 2`, and `0 < T`. Suppose the `m`-th order weakly hyperbolic pseudodifferential
operator `D_t^m u - ∑_{j=0}^{m-1} A_{m-j}(t, x, D_x) D_t^j u` satisfies
`IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam` and the Levi conditions
`MeetsHyperbolicLevi T Bdiff lam dlam`. Then for every smooth initial data tuple
`g : Fin m → 𝓢'(ℝⁿ, ℂ)` (`hg : ∀ k, MemSmoothSobolev (g k)`) and continuous-in-time smooth
right-hand side `f : ℝ → 𝓢'(ℝⁿ, ℂ)` (`hf : ∀ t, MemSmoothSobolev (f t)` with
`t ↦ (hf t).toBessel r` continuous on `[0, T]` for every `r ∈ ℝ`):
1. **Existence (`H^∞`)**: there exists a global smooth solution `u : ℝ → 𝓢'(ℝⁿ, ℂ)` on `[0, T]`
   solving `IsHigherOrderSmoothSol T A g hg f hf u` across all Sobolev scales `s ∈ ℝ`;
2. **Uniqueness on `[0, T]`**: any two smooth solutions `u₁, u₂` agree for every `t ∈ [0, T]`;
3. **Classical spatial smoothness (`C^∞(ℝⁿ, ℂ)`)**: for every smooth solution `u` and every
   `t ∈ [0, T]`, `u(t)` is represented almost everywhere by a `C^∞(ℝⁿ, ℂ)` function. -/
theorem main_theo {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0}
    {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (hLevi : MeetsHyperbolicLevi T Bdiff lam dlam)
    (g : Fin m → 𝓢'(CoordinateSpace n, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    (∃ u : ℝ → 𝓢'(CoordinateSpace n, ℂ), IsHigherOrderSmoothSol T A g hg f hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace n, ℂ),
      IsHigherOrderSmoothSol T A g hg f hf u₁ →
      IsHigherOrderSmoothSol T A g hg f hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T A g hg f hf u →
      ∀ t ∈ Icc 0 T,
        ∃ u_smooth : CoordinateSpace n → ℂ,
          ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth := by
  have hSys := isAnisotropicUpperTriangularSys_of_isHigherOrderHyperbolicOp hHyp hLevi
  let U₀ : Fin m → 𝓢'(CoordinateSpace n, ℂ) := companionInitSmooth g hg
  have hU₀ : ∀ k, MemSmoothSobolev (U₀ k) := memSmoothSobolev_companionInitSmooth g hg
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hHyp.1.le⟩
  have hlam0 : ∀ r, IsSpatialConst (lam r 0) :=
    fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r 0 h0_mem
  let hTinv0 : ∀ a b : Fin m, (schurInvSym lam a b 0).IsUniform :=
    fun a b ↦ (isSpatialConst_schurInvSym hlam0 a b).isUniform
  let V₀ : Fin m → 𝓢'(CoordinateSpace n, ℂ) :=
    applySym0Vec (fun a b ↦ schurInvSym lam a b 0) hTinv0 U₀ hU₀
  have hV₀ : ∀ k, MemSmoothSobolev (V₀ k) := memSmoothSobolev_applySym0Vec _ hTinv0 U₀ hU₀
  refine ⟨?_, ?_, fun u hu _ t _ ↦ (hu t).exists_contDiff_infty_ae_eq⟩
  · obtain ⟨V, hVSol⟩ := (garettoJahRuzhansky_smooth_wellPosed hSys V₀ hV₀
      (companionForceSmooth f) (memSmoothSobolev_companionForceSmooth f hf)
      (continuousOn_companionForceSmooth hf_cont)).1
    have hV : ∀ k t, MemSmoothSobolev (V k t) := hVSol.1
    have hUfwd := isSmoothCompanionSol_of_isSmoothUpperTriangularSol hHyp V₀ hV₀ f hf V hV hVSol
    let U : Fin m → ℝ → 𝓢'(CoordinateSpace n, ℂ) := fun i t ↦
      if ht : t ∈ Icc 0 T then
        applySym0Vec (fun a b ↦ schurMatrixSym lam a b t)
          (fun a b ↦ (isSpatialConst_schurMatrixSym
            (fun r ↦ hHyp.2.2.2.2.2.2.2.2.2.1 r t ht) a b).isUniform)
          (fun j ↦ V j t) (fun j ↦ hV j t) i
      else 0
    have hU : ∀ k t, MemSmoothSobolev (U k t) := hUfwd.1
    have hinit_eq : applySym0Vec (fun a b ↦ schurMatrixSym lam a b 0)
        (fun a b ↦ (isSpatialConst_schurMatrixSym hlam0 a b).isUniform) V₀ hV₀ = U₀ :=
      funext fun i ↦ applySym0Vec_schurMatrix_schurInv lam hlam0 U₀ hU₀ i
    have hUSol : IsSmoothUpperTriangularSol T (companionMatrixSym Aprin)
        (lowerOrderMatrixSym Bdiff) U₀ hU₀
        (companionForceSmooth f) (memSmoothSobolev_companionForceSmooth f hf) U := by
      refine ⟨hU, fun s ↦ ?_⟩
      have hs := hUfwd.2 s
      have h0_bessel : (fun k : Fin m ↦
          (memSmoothSobolev_applySym0Vec (fun a b ↦ schurMatrixSym lam a b 0)
            (fun a b ↦ (isSpatialConst_schurMatrixSym hlam0 a b).isUniform) V₀ hV₀ k).toBessel
            (s + (k.1 : ℝ))) =
          fun k ↦ (hU₀ k).toBessel (s + (k.1 : ℝ)) := funext fun k ↦ by
        apply BesselPotentialSpace.ext
        rw [MemSmoothSobolev.toDistr_toBessel, MemSmoothSobolev.toDistr_toBessel,
          congrFun hinit_eq k]
      rwa [h0_bessel] at hs
    have hm_pos : 0 < m := by have := hHyp.2.2.1; omega
    let k0 : Fin m := ⟨0, hm_pos⟩
    let u : ℝ → 𝓢'(CoordinateSpace n, ℂ) := fun t ↦
      shiftSmooth (-((m : ℝ) - 1 - (k0.1 : ℝ))) (U k0 t) (hU k0 t)
    have hu : ∀ t, MemSmoothSobolev (u t) := fun t ↦
      memSmoothSobolev_shiftSmooth _ (U k0 t) (hU k0 t)
    refine ⟨u, (isHigherOrderSmoothSol_iff_exists_smoothCompanionSol hHyp g hg f hf u).mpr
      ⟨hu, U, hU, hUSol, fun k hk0 t _ ↦ ?_⟩⟩
    have hkk0 : k = k0 := Fin.ext hk0
    subst hkk0; rfl
  · intro u₁ u₂ hSol₁ hSol₂ t ht
    obtain ⟨_, U₁, hU₁, hUSol₁, hrec₁⟩ :=
      (isHigherOrderSmoothSol_iff_exists_smoothCompanionSol hHyp g hg f hf u₁).mp hSol₁
    obtain ⟨_, U₂, hU₂, hUSol₂, hrec₂⟩ :=
      (isHigherOrderSmoothSol_iff_exists_smoothCompanionSol hHyp g hg f hf u₂).mp hSol₂
    have hU_eq := companion_smooth_unique_on_Icc hHyp hLevi hU₀ hf hf_cont hUSol₁ hUSol₂
    have hm_pos : 0 < m := by have := hHyp.2.2.1; omega
    let k0 : Fin m := ⟨0, hm_pos⟩
    rw [hrec₁ k0 rfl t ht, hrec₂ k0 rfl t ht]
    have hUk0 : U₁ k0 t = U₂ k0 t := hU_eq k0 t ht
    have hcongr : ∀ (v₁ v₂ : 𝓢'(CoordinateSpace n, ℂ))
        (hv₁ : MemSmoothSobolev v₁) (hv₂ : MemSmoothSobolev v₂),
        v₁ = v₂ →
        shiftSmooth (-((m : ℝ) - 1 - (k0.1 : ℝ))) v₁ hv₁ =
        shiftSmooth (-((m : ℝ) - 1 - (k0.1 : ℝ))) v₂ hv₂ := by
      rintro v₁ v₂ hv₁ hv₂ rfl
      rw [Subsingleton.elim hv₁ hv₂]
    exact hcongr _ _ (hU₁ k0 t) (hU₂ k0 t) hUk0

private theorem toBessel_schwartzMap_memSmoothSobolev (r : ℝ)
    (φ : 𝓢(CoordinateSpace n, ℂ)) :
    (schwartzMap_memSmoothSobolev φ).toBessel r = SchwartzMap.toBesselPotentialSpaceCLM r 2 φ := by
  apply BesselPotentialSpace.ext
  rw [MemSmoothSobolev.toDistr_toBessel, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]

/-- **Main Theorem (`Theorem 3.2` / `\label{main_theo}`) for Schwartz data**:
Direct specialization of `main_theo` to Schwartz initial data `g : Fin m → 𝓢(ℝⁿ, ℂ)` and
continuous-in-time Schwartz right-hand side `f : ℝ → 𝓢(ℝⁿ, ℂ)` (`ContinuousOn f (Icc 0 T)`). -/
theorem main_theo_schwartz {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0}
    {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (hLevi : MeetsHyperbolicLevi T Bdiff lam dlam)
    (g : Fin m → 𝓢(CoordinateSpace n, ℂ))
    (f : ℝ → 𝓢(CoordinateSpace n, ℂ))
    (hf_cont : ContinuousOn f (Icc 0 T)) :
    let gD : Fin m → 𝓢'(CoordinateSpace n, ℂ) := fun k ↦ (g k : 𝓢'(CoordinateSpace n, ℂ))
    let hg : ∀ k, MemSmoothSobolev (gD k) := fun k ↦ schwartzMap_memSmoothSobolev (g k)
    let fD : ℝ → 𝓢'(CoordinateSpace n, ℂ) := fun t ↦ (f t : 𝓢'(CoordinateSpace n, ℂ))
    let hf : ∀ t, MemSmoothSobolev (fD t) := fun t ↦ schwartzMap_memSmoothSobolev (f t)
    (∃ u : ℝ → 𝓢'(CoordinateSpace n, ℂ), IsHigherOrderSmoothSol T A gD hg fD hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace n, ℂ),
      IsHigherOrderSmoothSol T A gD hg fD hf u₁ →
      IsHigherOrderSmoothSol T A gD hg fD hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T A gD hg fD hf u →
      ∀ t ∈ Icc 0 T,
        ∃ u_smooth : CoordinateSpace n → ℂ,
          ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth := by
  refine main_theo hHyp hLevi (fun k ↦ (g k : 𝓢'(CoordinateSpace n, ℂ)))
    (fun k ↦ schwartzMap_memSmoothSobolev (g k))
    (fun t ↦ (f t : 𝓢'(CoordinateSpace n, ℂ)))
    (fun t ↦ schwartzMap_memSmoothSobolev (f t)) fun r ↦ ?_
  have hfun : (fun t ↦ (schwartzMap_memSmoothSobolev (f t)).toBessel r) =
      fun t ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (f t) :=
    funext fun t ↦ toBessel_schwartzMap_memSmoothSobolev r (f t)
  rw [hfun]
  exact (SchwartzMap.toBesselPotentialSpaceCLM r 2).continuous.comp_continuousOn hf_cont

/-- **Main Theorem (`Theorem 3.2` / `\label{main_theo}`) for compactly supported smooth data**
(`higher-order-pseudos-final.tex`, line 658: *"the Cauchy problem is `C^∞` well-posed when we choose
right-hand side and initial data that are smooth with respect to `x` and compactly supported"*):
Direct specialization of `main_theo` to classical `C_c^∞(ℝⁿ, ℂ)` initial data `g` and forcing `f`
(`ContDiff ℝ ∞` and `HasCompactSupport`). -/
theorem main_theo_compactSupport {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0}
    {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (hLevi : MeetsHyperbolicLevi T Bdiff lam dlam)
    (g : Fin m → CoordinateSpace n → ℂ)
    (hg_smooth : ∀ k, ContDiff ℝ ∞ (g k))
    (hg_supp : ∀ k, HasCompactSupport (g k))
    (f : ℝ → CoordinateSpace n → ℂ)
    (hf_smooth : ∀ t, ContDiff ℝ ∞ (f t))
    (hf_supp : ∀ t, HasCompactSupport (f t))
    (hf_cont : ContinuousOn (fun t ↦ (hf_supp t).toSchwartzMap (hf_smooth t)) (Icc 0 T)) :
    let gS : Fin m → 𝓢(CoordinateSpace n, ℂ) := fun k ↦ (hg_supp k).toSchwartzMap (hg_smooth k)
    let fS : ℝ → 𝓢(CoordinateSpace n, ℂ) := fun t ↦ (hf_supp t).toSchwartzMap (hf_smooth t)
    let gD : Fin m → 𝓢'(CoordinateSpace n, ℂ) := fun k ↦ (gS k : 𝓢'(CoordinateSpace n, ℂ))
    let hg : ∀ k, MemSmoothSobolev (gD k) := fun k ↦ schwartzMap_memSmoothSobolev (gS k)
    let fD : ℝ → 𝓢'(CoordinateSpace n, ℂ) := fun t ↦ (fS t : 𝓢'(CoordinateSpace n, ℂ))
    let hf : ∀ t, MemSmoothSobolev (fD t) := fun t ↦ schwartzMap_memSmoothSobolev (fS t)
    (∃ u : ℝ → 𝓢'(CoordinateSpace n, ℂ), IsHigherOrderSmoothSol T A gD hg fD hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace n, ℂ),
      IsHigherOrderSmoothSol T A gD hg fD hf u₁ →
      IsHigherOrderSmoothSol T A gD hg fD hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T A gD hg fD hf u →
      ∀ t ∈ Icc 0 T,
        ∃ u_smooth : CoordinateSpace n → ℂ,
          ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth :=
  main_theo_schwartz hHyp hLevi
    (fun k ↦ (hg_supp k).toSchwartzMap (hg_smooth k))
    (fun t ↦ (hf_supp t).toSchwartzMap (hf_smooth t))
    hf_cont

end MainWellPosedness

/-! ### Constant-roots Corollary (`Corollary 3.3` / `\label{cor_roots}`, repaired) -/

section ConstantRootsCorollary

variable {n m : ℕ}

/-- If `dmu r t = 0` for all `r < k`, then `completeHomogDerivSym mu dmu k d t = 0`. -/
private theorem completeHomogDerivSym_eq_zero_of_lt {mu dmu : ℕ → ℝ → Symbol n ℂ ℂ 0} {t : ℝ}
    {k : ℕ} (hd : ∀ r < k, dmu r t = 0) (d : ℕ) :
    completeHomogDerivSym mu dmu k d t = 0 := by
  induction k generalizing d with
  | zero => cases d <;> simp
  | succ k ihk =>
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [completeHomogDerivSym_succ_succ, ihk (fun r hr ↦ hd r (Nat.lt_succ_of_lt hr)) (d + 1),
        hd k (Nat.lt_succ_self k), zero_mulSym0, ihd, mulSym0_zero, zero_add, add_zero]

/-- Degree-`1` evaluation of `completeHomogSym`: `h_1(μ_0, ..., μ_{k-1}) = ∑_{r < k} μ_r`. -/
theorem completeHomogSym_one_deg (mu : ℕ → ℝ → Symbol n ℂ ℂ 0) (k : ℕ) (t : ℝ) :
    completeHomogSym mu k 1 t = ∑ r ∈ Finset.range k, mu r t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [completeHomogSym_succ_succ, ih, completeHomogSym_zero_deg, Finset.sum_range_succ]
    congr 1
    apply symbol_scalar_ext; intro x ξ; simp

/-- Degree-`1` evaluation of `completeHomogDerivSym`:
`∂_t h_1(μ_0, ..., μ_{k-1}) = ∑_{r < k} ∂_t μ_r`. -/
theorem completeHomogDerivSym_one_deg (mu dmu : ℕ → ℝ → Symbol n ℂ ℂ 0) (k : ℕ) (t : ℝ) :
    completeHomogDerivSym mu dmu k 1 t = ∑ r ∈ Finset.range k, dmu r t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [completeHomogDerivSym_succ_succ, ih, completeHomogSym_zero_deg,
      completeHomogDerivSym_zero_deg, mulSym0_zero, add_zero, Finset.sum_range_succ]
    congr 1
    apply symbol_scalar_ext; intro x ξ; simp

/-- If `dlam r t = 0` for all `r ≤ j.1`, then `schurMatrixDerivSym lam dlam k j t = 0` for every
row `k` and hence `eMatrixSym lam dlam i j t = 0` (`E = T⁻¹ D_t T`, Section 3.1 line 853). -/
theorem eMatrixSym_eq_zero_of_dlam_zero {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    {i j : Fin m} {t : ℝ} (hd : ∀ r ≤ j.1, dlam r t = 0) :
    eMatrixSym lam dlam i j t = 0 := by
  rw [eMatrixSym_def]
  suffices h0 : (∑ k : Fin m,
      mulSym0 (schurInvSym lam i k t) (schurMatrixDerivSym lam dlam k j t)) = 0 by
    rw [h0, smul_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hd_norm : ∀ r < j.1 + 1, normRootDerivSym dlam r t = 0 := by
    intro r hr
    have h0r : dlam r t = 0 := hd r (by omega)
    apply symbol_scalar_ext; intro x ξ
    simp [h0r]
  have hderiv0 : schurMatrixDerivSym lam dlam k j t = 0 := by
    rw [schurMatrixDerivSym_def]
    split_ifs with hjk
    · exact completeHomogDerivSym_eq_zero_of_lt hd_norm (k.1 - j.1)
    · rfl
  rw [hderiv0, mulSym0_zero]

/-- Exact subdiagonal formula `e_{i, i-1}(t, ξ) = ∑_{r < i} (D_t λ_r)(t, ξ) ⟨ξ⟩⁻¹`, and when the
first `i - 1` roots are time-independent (`dlam r t = 0` for `r < j.1` with `i.1 = j.1 + 1`),
`e_{i, j}(t) = (-I : ℂ) • normRootDerivSym dlam j.1 t = (D_t λ_j) ⟨ξ⟩⁻¹` (repaired line 855). -/
theorem eMatrixSym_subdiag {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    {i j : Fin m} (hij : i.1 = j.1 + 1) (t : ℝ) :
    eMatrixSym lam dlam i j t =
      (-I : ℂ) • ∑ r ∈ Finset.range (j.1 + 1), normRootDerivSym dlam r t := by
  rw [(prop_section3_1_eMatrix lam dlam t).2 i j (by omega)]
  congr 1
  have hfilt : Finset.univ.filter (fun k : Fin m ↦ j.1 < k.1 ∧ k.1 ≤ i.1) = {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk ↦ Fin.ext (by omega), fun hk ↦ by subst hk; omega⟩
  rw [hfilt, Finset.sum_singleton, schurInvSym_diag, schurMatrixDerivSym_def]
  simp only [show j.1 ≤ i.1 by omega, ↓reduceIte, show i.1 - j.1 = 1 by omega,
    completeHomogDerivSym_one_deg]
  apply symbol_scalar_ext; intro x ξ
  simp

/-- Specialization of `eMatrixSym_subdiag` to the last subdiagonal `(m - 1, m - 2)` when the first
`m - 2` characteristic roots are constant in time (`dlam r t = 0` for `r < m - 2`):
`e_{m-1, m-2}(t) = (-I : ℂ) • normRootDerivSym dlam (m - 2) t` (`= (D_t λ_{m-2}) ⟨ξ⟩⁻¹`). -/
theorem eMatrixSym_subdiag_last {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    {i j : Fin m} (hilast : i.1 + 1 = m) (hji : j.1 + 2 = m) {t : ℝ}
    (hd : ∀ r < m - 2, dlam r t = 0) :
    eMatrixSym lam dlam i j t = (-I : ℂ) • normRootDerivSym dlam (m - 2) t := by
  rw [eMatrixSym_subdiag (by omega : i.1 = j.1 + 1) t]
  congr 1
  have hj_eq : j.1 = m - 2 := by omega
  rw [hj_eq, Finset.sum_range_succ, Finset.sum_eq_zero fun r hr ↦ ?_, zero_add]
  have hr' : r < m - 2 := Finset.mem_range.mp hr
  apply symbol_scalar_ext; intro x ξ
  simp [hd r hr']

/-- Sufficient condition for `MeetsHyperbolicLevi` when `λ_0, ..., λ_{m - 3}` have zero time
derivative on `[0, T]` (repaired `Corollary 3.3` / `\label{cor_roots}`, lines 863–873). -/
theorem meetsHyperbolicLevi_of_cor_roots {T : ℝ}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0}
    {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hdlam_const : ∀ r < m - 2, ∀ t ∈ Icc 0 T, dlam r t = 0)
    (hd_low : ∀ i k : Fin m, ∀ hki : k.1 < i.1, i.1 + 1 = m → k.1 + 2 < m →
      ∃ lLow : ℝ → Symbol n ℂ ℂ ((k.1 : ℝ) - (i.1 : ℝ)), ContinuousOnUniform (Icc 0 T) lLow ∧
        ∀ t ∈ Icc 0 T, dLastRowSym lam Bdiff k t = Symbol.inclusion (by
          have hlt : (k.1 : ℝ) < (i.1 : ℝ) := Nat.cast_lt.mpr hki; linarith) (lLow t))
    (hd_sub : ∀ i k : Fin m, i.1 + 1 = m → k.1 + 2 = m →
      ∃ lSub : ℝ → Symbol n ℂ ℂ (-1), ContinuousOnUniform (Icc 0 T) lSub ∧
        ∀ t ∈ Icc 0 T,
          dLastRowSym lam Bdiff k t - (-I : ℂ) • normRootDerivSym dlam (m - 2) t =
            Symbol.inclusion (by norm_num : (-1 : ℝ) ≤ 0) (lSub t)) :
    MeetsHyperbolicLevi T Bdiff lam dlam := by
  rw [meetsHyperbolicLevi_iff]
  refine ⟨fun i j hji hi ↦ ?_, fun i k hki hilast ↦ ?_⟩
  · refine ⟨fun _ ↦ 0, continuousOnUniform_zero (Icc 0 T), fun t ht ↦ ?_⟩
    rw [eMatrixSym_eq_zero_of_dlam_zero fun r hr ↦ hdlam_const r (by omega) t ht]
    simp
  · by_cases hksub : k.1 + 2 < m
    · obtain ⟨lLow, hlLow_cont, hlLow_eq⟩ := hd_low i k hki hilast hksub
      refine ⟨lLow, hlLow_cont, fun t ht ↦ ?_⟩
      rw [eMatrixSym_eq_zero_of_dlam_zero fun r hr ↦ hdlam_const r (by omega) t ht,
        sub_zero, hlLow_eq t ht]
    · have hk_eq : k.1 + 2 = m := by omega
      obtain ⟨lSub, hlSub_cont, hlSub_eq⟩ := hd_sub i k hilast hk_eq
      have hord : (k.1 : ℝ) - (i.1 : ℝ) = -1 := by
        have hk' : (k.1 : ℝ) + 2 = (m : ℝ) := by exact_mod_cast hk_eq
        have hi' : (i.1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hilast
        linarith
      refine ⟨fun t ↦ Symbol.inclusion hord.symm.le (lSub t),
        hlSub_cont.inclusion hord.symm.le, fun t ht ↦ ?_⟩
      rw [eMatrixSym_subdiag_last hilast hk_eq (fun r hr ↦ hdlam_const r hr t ht),
        hlSub_eq t ht]
      apply symbol_scalar_ext; intro x ξ; simp

/-- **Corollary (`Corollary 3.3` / `\label{cor_roots}`, repaired, lines 323–331 & 863–873)**:
Under `IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam`, if the first `m - 2` characteristic
roots are time-independent (`dlam r t = 0` for `r < m - 2`), `d_{m, k} ∈ C([0, T], S^{k - (m-1)})`
for `0 ≤ k < m - 2`, and `d_{m, m-2} - (D_t λ_{m-2}) ⟨ξ⟩⁻¹ ∈ C([0, T], S^{-1})` (in 0-based
indexing, repairing the printed `⟨ξ⟩` factor to `⟨ξ⟩⁻¹`), then the `m`-th order Cauchy problem is
`C^∞` well-posed on `[0, T]`. -/
theorem cor_roots {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0}
    {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (hdlam_const : ∀ r < m - 2, ∀ t ∈ Icc 0 T, dlam r t = 0)
    (hd_low : ∀ i k : Fin m, ∀ hki : k.1 < i.1, i.1 + 1 = m → k.1 + 2 < m →
      ∃ lLow : ℝ → Symbol n ℂ ℂ ((k.1 : ℝ) - (i.1 : ℝ)), ContinuousOnUniform (Icc 0 T) lLow ∧
        ∀ t ∈ Icc 0 T, dLastRowSym lam Bdiff k t = Symbol.inclusion (by
          have hlt : (k.1 : ℝ) < (i.1 : ℝ) := Nat.cast_lt.mpr hki; linarith) (lLow t))
    (hd_sub : ∀ i k : Fin m, i.1 + 1 = m → k.1 + 2 = m →
      ∃ lSub : ℝ → Symbol n ℂ ℂ (-1), ContinuousOnUniform (Icc 0 T) lSub ∧
        ∀ t ∈ Icc 0 T,
          dLastRowSym lam Bdiff k t - (-I : ℂ) • normRootDerivSym dlam (m - 2) t =
            Symbol.inclusion (by norm_num : (-1 : ℝ) ≤ 0) (lSub t))
    (g : Fin m → 𝓢'(CoordinateSpace n, ℂ)) (hg : ∀ k, MemSmoothSobolev (g k))
    (f : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hf : ∀ t, MemSmoothSobolev (f t))
    (hf_cont : ∀ r : ℝ, ContinuousOn (fun t ↦ (hf t).toBessel r) (Icc 0 T)) :
    (∃ u : ℝ → 𝓢'(CoordinateSpace n, ℂ), IsHigherOrderSmoothSol T A g hg f hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace n, ℂ),
      IsHigherOrderSmoothSol T A g hg f hf u₁ →
      IsHigherOrderSmoothSol T A g hg f hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T A g hg f hf u →
      ∀ t ∈ Icc 0 T,
        ∃ u_smooth : CoordinateSpace n → ℂ,
          ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth :=
  main_theo hHyp (meetsHyperbolicLevi_of_cor_roots hdlam_const hd_low hd_sub) g hg f hf hf_cont

/-- **Corollary (`Corollary 3.3` / `\label{cor_roots}`, repaired) for Schwartz data**:
Direct specialization of `cor_roots` to Schwartz initial data `g : Fin m → 𝓢(ℝⁿ, ℂ)` and
continuous-in-time Schwartz right-hand side `f : ℝ → 𝓢(ℝⁿ, ℂ)`. -/
theorem cor_roots_schwartz {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0}
    {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (hdlam_const : ∀ r < m - 2, ∀ t ∈ Icc 0 T, dlam r t = 0)
    (hd_low : ∀ i k : Fin m, ∀ hki : k.1 < i.1, i.1 + 1 = m → k.1 + 2 < m →
      ∃ lLow : ℝ → Symbol n ℂ ℂ ((k.1 : ℝ) - (i.1 : ℝ)), ContinuousOnUniform (Icc 0 T) lLow ∧
        ∀ t ∈ Icc 0 T, dLastRowSym lam Bdiff k t = Symbol.inclusion (by
          have hlt : (k.1 : ℝ) < (i.1 : ℝ) := Nat.cast_lt.mpr hki; linarith) (lLow t))
    (hd_sub : ∀ i k : Fin m, i.1 + 1 = m → k.1 + 2 = m →
      ∃ lSub : ℝ → Symbol n ℂ ℂ (-1), ContinuousOnUniform (Icc 0 T) lSub ∧
        ∀ t ∈ Icc 0 T,
          dLastRowSym lam Bdiff k t - (-I : ℂ) • normRootDerivSym dlam (m - 2) t =
            Symbol.inclusion (by norm_num : (-1 : ℝ) ≤ 0) (lSub t))
    (g : Fin m → 𝓢(CoordinateSpace n, ℂ))
    (f : ℝ → 𝓢(CoordinateSpace n, ℂ))
    (hf_cont : ContinuousOn f (Icc 0 T)) :
    let gD : Fin m → 𝓢'(CoordinateSpace n, ℂ) := fun k ↦ (g k : 𝓢'(CoordinateSpace n, ℂ))
    let hg : ∀ k, MemSmoothSobolev (gD k) := fun k ↦ schwartzMap_memSmoothSobolev (g k)
    let fD : ℝ → 𝓢'(CoordinateSpace n, ℂ) := fun t ↦ (f t : 𝓢'(CoordinateSpace n, ℂ))
    let hf : ∀ t, MemSmoothSobolev (fD t) := fun t ↦ schwartzMap_memSmoothSobolev (f t)
    (∃ u : ℝ → 𝓢'(CoordinateSpace n, ℂ), IsHigherOrderSmoothSol T A gD hg fD hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace n, ℂ),
      IsHigherOrderSmoothSol T A gD hg fD hf u₁ →
      IsHigherOrderSmoothSol T A gD hg fD hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T A gD hg fD hf u →
      ∀ t ∈ Icc 0 T,
        ∃ u_smooth : CoordinateSpace n → ℂ,
          ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth :=
  main_theo_schwartz hHyp (meetsHyperbolicLevi_of_cor_roots hdlam_const hd_low hd_sub) g f hf_cont

/-- **Corollary (`Corollary 3.3` / `\label{cor_roots}`, repaired) for compactly supported smooth
data** (`higher-order-pseudos-final.tex`, line 658):
Direct specialization of `cor_roots` to classical `C_c^∞(ℝⁿ, ℂ)` initial data `g` and forcing `f`
(`ContDiff ℝ ∞` and `HasCompactSupport`). -/
theorem cor_roots_compactSupport {T : ℝ}
    {A Aprin : ∀ j : Fin m, ℝ → Symbol n ℂ ℂ ((m - j.1 : ℕ) : ℝ)}
    {Bdiff : Fin m → ℝ → Symbol n ℂ ℂ 0}
    {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1}
    (hHyp : IsHigherOrderHyperbolicOp T A Aprin Bdiff lam dlam)
    (hdlam_const : ∀ r < m - 2, ∀ t ∈ Icc 0 T, dlam r t = 0)
    (hd_low : ∀ i k : Fin m, ∀ hki : k.1 < i.1, i.1 + 1 = m → k.1 + 2 < m →
      ∃ lLow : ℝ → Symbol n ℂ ℂ ((k.1 : ℝ) - (i.1 : ℝ)), ContinuousOnUniform (Icc 0 T) lLow ∧
        ∀ t ∈ Icc 0 T, dLastRowSym lam Bdiff k t = Symbol.inclusion (by
          have hlt : (k.1 : ℝ) < (i.1 : ℝ) := Nat.cast_lt.mpr hki; linarith) (lLow t))
    (hd_sub : ∀ i k : Fin m, i.1 + 1 = m → k.1 + 2 = m →
      ∃ lSub : ℝ → Symbol n ℂ ℂ (-1), ContinuousOnUniform (Icc 0 T) lSub ∧
        ∀ t ∈ Icc 0 T,
          dLastRowSym lam Bdiff k t - (-I : ℂ) • normRootDerivSym dlam (m - 2) t =
            Symbol.inclusion (by norm_num : (-1 : ℝ) ≤ 0) (lSub t))
    (g : Fin m → CoordinateSpace n → ℂ)
    (hg_smooth : ∀ k, ContDiff ℝ ∞ (g k))
    (hg_supp : ∀ k, HasCompactSupport (g k))
    (f : ℝ → CoordinateSpace n → ℂ)
    (hf_smooth : ∀ t, ContDiff ℝ ∞ (f t))
    (hf_supp : ∀ t, HasCompactSupport (f t))
    (hf_cont : ContinuousOn (fun t ↦ (hf_supp t).toSchwartzMap (hf_smooth t)) (Icc 0 T)) :
    let gS : Fin m → 𝓢(CoordinateSpace n, ℂ) := fun k ↦ (hg_supp k).toSchwartzMap (hg_smooth k)
    let fS : ℝ → 𝓢(CoordinateSpace n, ℂ) := fun t ↦ (hf_supp t).toSchwartzMap (hf_smooth t)
    let gD : Fin m → 𝓢'(CoordinateSpace n, ℂ) := fun k ↦ (gS k : 𝓢'(CoordinateSpace n, ℂ))
    let hg : ∀ k, MemSmoothSobolev (gD k) := fun k ↦ schwartzMap_memSmoothSobolev (gS k)
    let fD : ℝ → 𝓢'(CoordinateSpace n, ℂ) := fun t ↦ (fS t : 𝓢'(CoordinateSpace n, ℂ))
    let hf : ∀ t, MemSmoothSobolev (fD t) := fun t ↦ schwartzMap_memSmoothSobolev (fS t)
    (∃ u : ℝ → 𝓢'(CoordinateSpace n, ℂ), IsHigherOrderSmoothSol T A gD hg fD hf u) ∧
    (∀ u₁ u₂ : ℝ → 𝓢'(CoordinateSpace n, ℂ),
      IsHigherOrderSmoothSol T A gD hg fD hf u₁ →
      IsHigherOrderSmoothSol T A gD hg fD hf u₂ →
      ∀ t ∈ Icc 0 T, u₁ t = u₂ t) ∧
    ∀ (u : ℝ → 𝓢'(CoordinateSpace n, ℂ)) (hu : ∀ t, MemSmoothSobolev (u t)),
      IsHigherOrderSmoothSol T A gD hg fD hf u →
      ∀ t ∈ Icc 0 T,
        ∃ u_smooth : CoordinateSpace n → ℂ,
          ContDiff ℝ ∞ u_smooth ∧ ((hu t).toBessel 0).toLp =ᵐ[volume] u_smooth :=
  main_theo_compactSupport hHyp (meetsHyperbolicLevi_of_cor_roots hdlam_const hd_low hd_sub)
    g hg_smooth hg_supp f hf_smooth hf_supp hf_cont

end ConstantRootsCorollary

/-! ### Section 3.2: Third-Order Hyperbolic Equations (`m = 3` Model, lines 876–994) -/

section ThirdOrderModel

variable {n : ℕ}

/-- **Section 3.2 explicit formulas for `d_{3, 1..3}` (lines 960–965)** in 0-based `Fin 3`
indexing (`dLastRowSym` for `m = 3`, with `μ_k = normRootSym lam k`). -/
theorem dLastRowSym_three_entries (lam : ℕ → ℝ → Symbol n ℂ ℂ 1)
    (Bdiff : Fin 3 → ℝ → Symbol n ℂ ℂ 0) (t : ℝ) :
    dLastRowSym lam Bdiff 0 t =
      Bdiff 0 t + mulSym0 (Bdiff 1 t) (normRootSym lam 0 t) +
        mulSym0 (Bdiff 2 t) (sqSym0 (normRootSym lam 0 t)) ∧
    dLastRowSym lam Bdiff 1 t =
      Bdiff 1 t + mulSym0 (Bdiff 2 t) (normRootSym lam 0 t + normRootSym lam 1 t) ∧
    dLastRowSym lam Bdiff 2 t = Bdiff 2 t := by
  have hT := schurMatrixSym_three_entries lam t
  refine ⟨?_, ?_, ?_⟩
  · apply symbol_scalar_ext; intro x ξ
    rw [dLastRowSym_def, Fin.sum_univ_three, (hT.1 0), hT.2.2.1, hT.2.2.2.1]
    simp
  · apply symbol_scalar_ext; intro x ξ
    rw [dLastRowSym_def, Fin.sum_univ_three, hT.2.1 0 1 (by decide), (hT.1 1), hT.2.2.2.2]
    simp
  · apply symbol_scalar_ext; intro x ξ
    rw [dLastRowSym_def, Fin.sum_univ_three, hT.2.1 0 2 (by decide), hT.2.1 1 2 (by decide),
      (hT.1 2)]
    simp

/-- **Section 3.2 explicit formulas for `E = T⁻¹ D_t T` when `m = 3` (lines 968–977)** in 0-based
`Fin 3` indexing:
- `e_{1, 0} = (D_t λ_0) ⟨ξ⟩⁻¹`;
- `e_{2, 1} = D_t(λ_0 + λ_1) ⟨ξ⟩⁻¹`;
- `e_{2, 0} = -(D_t λ_0) ⟨ξ⟩⁻² (λ_0 + λ_1) + 2 λ_0 (D_t λ_0) ⟨ξ⟩⁻²`
  (`= (D_t λ_0) (λ_0 - λ_1) ⟨ξ⟩⁻²`). -/
theorem eMatrixSym_three_entries (lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1) (t : ℝ) :
    eMatrixSym (m := 3) lam dlam 1 0 t = (-I : ℂ) • normRootDerivSym dlam 0 t ∧
    eMatrixSym (m := 3) lam dlam 2 1 t =
      (-I : ℂ) • (normRootDerivSym dlam 0 t + normRootDerivSym dlam 1 t) ∧
    eMatrixSym (m := 3) lam dlam 2 0 t =
      (-I : ℂ) • (-mulSym0 (normRootDerivSym dlam 0 t)
          (normRootSym lam 0 t + normRootSym lam 1 t) +
        (2 : ℂ) • mulSym0 (normRootSym lam 0 t) (normRootDerivSym dlam 0 t)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using eMatrixSym_subdiag (m := 3) (i := 1) (j := 0) rfl t
  · rw [eMatrixSym_subdiag (m := 3) (i := 2) (j := 1) rfl t]
    congr 1; simp [Finset.sum_range_succ]
  · apply symbol_scalar_ext; intro x ξ
    rw [eMatrixSym_def, Fin.sum_univ_three]
    have hTi := schurInvSym_three_entries lam t
    rw [hTi.2.2.2.1, hTi.2.2.2.2, hTi.1 2, schurMatrixDerivSym_of_le lam dlam (by decide) t]
    have hd10 : schurMatrixDerivSym (m := 3) lam dlam 1 0 t = normRootDerivSym dlam 0 t := by
      apply symbol_scalar_ext; intro y η
      simp [schurMatrixDerivSym_def]
    have hd20 : schurMatrixDerivSym (m := 3) lam dlam 2 0 t =
        (2 : ℂ) • mulSym0 (normRootSym lam 0 t) (normRootDerivSym dlam 0 t) := by
      apply symbol_scalar_ext; intro y η
      simp [schurMatrixDerivSym_def]; ring
    rw [hd10, hd20]
    simp only [mulSym0_zero, zero_add, Symbol.coefficient_smul, Symbol.coefficient_add,
      Symbol.coefficient_neg, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, FunLike.coe_smul,
      add_apply, neg_apply, smul_eq_mul, coefficient_mulSym0_one, coefficient_oneSym0,
      ContinuousLinearMap.id_apply]
    ring

/-- **Section 3.2 exact characterization of `MeetsHyperbolicLevi` for `m = 3` (lines 978–994)**:
`MeetsHyperbolicLevi T Bdiff lam dlam` for `m = 3` is equivalent to the three order-drop conditions
`e_{1, 0} ∈ C([0, T], S^{-1})`, `d_{2, 1} - e_{2, 1} ∈ C([0, T], S^{-1})`, and
`d_{2, 0} - e_{2, 0} ∈ C([0, T], S^{-2})` (in 0-based `Fin 3` indexing). -/
theorem meetsHyperbolicLevi_three_iff {T : ℝ}
    {Bdiff : Fin 3 → ℝ → Symbol n ℂ ℂ 0}
    {lam dlam : ℕ → ℝ → Symbol n ℂ ℂ 1} :
    MeetsHyperbolicLevi T Bdiff lam dlam ↔
      (∃ e10 : ℝ → Symbol n ℂ ℂ (-1), ContinuousOnUniform (Icc 0 T) e10 ∧
        ∀ t ∈ Icc 0 T, eMatrixSym (m := 3) lam dlam 1 0 t =
          Symbol.inclusion (by norm_num : (-1 : ℝ) ≤ 0) (e10 t)) ∧
      (∃ l21 : ℝ → Symbol n ℂ ℂ (-1), ContinuousOnUniform (Icc 0 T) l21 ∧
        ∀ t ∈ Icc 0 T,
          dLastRowSym lam Bdiff 1 t - eMatrixSym (m := 3) lam dlam 2 1 t =
            Symbol.inclusion (by norm_num : (-1 : ℝ) ≤ 0) (l21 t)) ∧
      ∃ l20 : ℝ → Symbol n ℂ ℂ (-2), ContinuousOnUniform (Icc 0 T) l20 ∧
        ∀ t ∈ Icc 0 T,
          dLastRowSym lam Bdiff 0 t - eMatrixSym (m := 3) lam dlam 2 0 t =
            Symbol.inclusion (by norm_num : (-2 : ℝ) ≤ 0) (l20 t) := by
  rw [meetsHyperbolicLevi_iff]
  constructor
  · rintro ⟨hE, hL⟩
    obtain ⟨e10, he10_c, he10⟩ := hE 1 0 (by decide) (by decide)
    obtain ⟨l21, hl21_c, hl21⟩ := hL 2 1 (by decide) rfl
    obtain ⟨l20, hl20_c, hl20⟩ := hL 2 0 (by decide) rfl
    refine ⟨⟨fun t ↦ Symbol.inclusion (by norm_num) (e10 t), he10_c.inclusion _, fun t ht ↦ ?_⟩,
      ⟨fun t ↦ Symbol.inclusion (by norm_num) (l21 t), hl21_c.inclusion _, fun t ht ↦ ?_⟩,
      ⟨fun t ↦ Symbol.inclusion (by norm_num) (l20 t), hl20_c.inclusion _, fun t ht ↦ ?_⟩⟩
    · rw [he10 t ht]; apply symbol_scalar_ext; intro x ξ; simp
    · rw [hl21 t ht]; apply symbol_scalar_ext; intro x ξ; simp
    · rw [hl20 t ht]; apply symbol_scalar_ext; intro x ξ; simp
  · rintro ⟨⟨e10, he10_c, he10⟩, ⟨l21, hl21_c, hl21⟩, ⟨l20, hl20_c, hl20⟩⟩
    refine ⟨fun i j hji hi ↦ ?_, fun i k hki hilast ↦ ?_⟩
    · have hi1 : i = 1 := Fin.ext (by omega)
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hi1; subst hj0
      refine ⟨fun t ↦ Symbol.inclusion (by norm_num) (e10 t), he10_c.inclusion _, fun t ht ↦ ?_⟩
      rw [he10 t ht]; apply symbol_scalar_ext; intro x ξ; simp
    · have hi2 : i = 2 := Fin.ext (by omega)
      subst hi2
      by_cases hk0 : k.1 = 0
      · have hk0' : k = 0 := Fin.ext hk0
        subst hk0'
        refine ⟨fun t ↦ Symbol.inclusion (by norm_num) (l20 t), hl20_c.inclusion _, fun t ht ↦ ?_⟩
        rw [hl20 t ht]; apply symbol_scalar_ext; intro x ξ; simp
      · have hk1 : k = 1 := Fin.ext (by change k.1 = 1; change k.1 < 2 at hki; omega)
        subst hk1
        refine ⟨fun t ↦ Symbol.inclusion (by norm_num) (l21 t), hl21_c.inclusion _, fun t ht ↦ ?_⟩
        rw [hl21 t ht]; apply symbol_scalar_ext; intro x ξ; simp

end ThirdOrderModel

end Papers.arxiv_2405_04927
