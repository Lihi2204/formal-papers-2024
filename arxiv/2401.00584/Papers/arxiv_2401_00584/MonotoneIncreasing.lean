/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hassi, H. S. V. de Snoo, "Representing
   maps for semibounded forms and their Lebesgue‐type decompositions", arXiv:2401.00584,
   https://arxiv.org/abs/2401.00584, DOI: https://doi.org/10.1112/jlms.70368. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00584.ResolventOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.PSeries

/-!
# Monotone Nondecreasing Sequences of Semibounded Forms

Formalizes Section 7a (`\label{mono}`, `main.tex:2112-2438`) of `arXiv:2401.00584`:

1. **Contractive limit of representing maps**: every sequence
   `Q_n : H →ₗ.[ℂ] K_n` with `Q_m ≺_c Q_n` (`m ≤ n`) admits a minimal limit `Q : H →ₗ.[ℂ] K`
   with `Q_n ≺_c Q` and `‖Q_n φ‖ ↗ ‖Q φ‖`.
2. **Nondecreasing monotone form limit (`Lemma garijp1`)**: constructs `limitFormInc` with domain
   `{φ ∈ ⋂ n, dom t_n | sup_n t_n[φ] < ∞}`, proves `t_n ≤ t`, `t_n[φ] ↗ t[φ]`, universality,
   uniqueness, preservation of closability `(a)` and closedness `(b)`, plus a genuine
   `lp (fun _ : ℕ ↦ ℂ) 2` counterexample showing that the trailing claim `main.tex:2216-2218`
   (everywhere-defined boundedness) requires an additional hypothesis such as `dom t = ⊤` or
   uniform boundedness, together with both sharp Case-1 repairs.
3. **Section 7a main convergence theorem** (`main.tex:2332-2438`): monotone limits `t_r` of
   regular parts `(t_n)_reg` (`(A)`), monotone limits `s_r` of closures `clos ((t_n)_reg)` with
   `clos t_r ⊂ s_r` (`(B)`), and strong graph / strong resolvent convergence
   `\tilde A_{t_n} → A_{s_r}` (`(C)`), proved under standard Lean axioms via Vigier's theorem and
   `ResolventOrder`.

## Main declarations

* `Papers.arxiv_2401_00584.exists_contractive_limit`: contractive limit of representing maps.
* `Papers.arxiv_2401_00584.limitFormInc`: monotone nondecreasing form limit `t` (`Lemma garijp1`).
* `Papers.arxiv_2401_00584.isBounded_limitFormInc_of_domain_eq_top`,
  `Papers.arxiv_2401_00584.isBounded_limitFormInc_of_uniformly_bounded`,
  `Papers.arxiv_2401_00584.not_limitFormInc_bounded_everywhere_literal`: Case-1 repairs and `ℓ²`
  counterexample to `main.tex:2216-2218`.
* `Papers.arxiv_2401_00584.monotoneIncreasing_theorem`: Section 7a convergence theorem `(A)-(C)`.

## Source correspondence

Corresponds to Section 7 of `arXiv:2401.00584` (`main.tex:2112-2438`).

## Formalization Notes

In `Lemma garijp1` (`main.tex:2216-2218`), the trailing sentence states *"If `t_n` is a bounded
everywhere defined form for all `n ∈ ℕ`, then `t` is a bounded everywhere defined form"* without
requiring `dom t = ⊤` or a uniform norm bound. `not_limitFormInc_bounded_everywhere_literal` refutes
the literal claim on `lp (fun _ : ℕ ↦ ℂ) 2`, and `isBounded_limitFormInc_of_domain_eq_top` /
`isBounded_limitFormInc_of_uniformly_bounded` provide the sharp repairs.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace ENNReal LinearPMap

namespace Papers.arxiv_2401_00584

section MonotoneIncreasing

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Contractive limit of contractively dominated operators (`[HS2023seq1]`) -/

private lemma four_mul_inner_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (a b : E) :
    (4 : ℂ) * ⟪a, b⟫_ℂ =
      (((‖a + b‖ ^ 2 : ℝ) : ℂ) - ((‖a - b‖ ^ 2 : ℝ) : ℂ)) -
        Complex.I * (((‖a + Complex.I • b‖ ^ 2 : ℝ) : ℂ) -
          ((‖a - Complex.I • b‖ ^ 2 : ℝ) : ℂ)) := by
  have hsq : ∀ x : E, ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := fun x ↦ by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp only [hsq, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The common boundedness domain `{φ ∈ ⋂ n, dom Q_n | sup_n ‖Q_n φ‖² < ∞}` of a sequence
of linear maps `Q_n : H →ₗ.[ℂ] K_n`. -/
def contractiveLimitDom {K : ℕ → Type v} [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] (Q : ∀ n : ℕ, H →ₗ.[ℂ] K n) : Submodule ℂ H where
  carrier :=
    {φ : H | ∃ h : ∀ n : ℕ, φ ∈ (Q n).domain, BddAbove (Set.range fun n ↦ ‖Q n ⟨φ, h n⟩‖ ^ 2)}
  zero_mem' := ⟨fun n ↦ (Q n).domain.zero_mem, 0, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    have h0 : (⟨0, (Q n).domain.zero_mem⟩ : (Q n).domain) = 0 := rfl
    rw [h0, (Q n).map_zero, norm_zero, zero_pow two_ne_zero]⟩
  add_mem' {φ ψ} hφ hψ := by
    obtain ⟨h1, M1, hM1⟩ := hφ
    obtain ⟨h2, M2, hM2⟩ := hψ
    refine ⟨fun n ↦ (Q n).domain.add_mem (h1 n) (h2 n), 2 * M1 + 2 * M2, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    have hadd : (⟨φ + ψ, (Q n).domain.add_mem (h1 n) (h2 n)⟩ : (Q n).domain) =
        ⟨φ, h1 n⟩ + ⟨ψ, h2 n⟩ := rfl
    rw [hadd, (Q n).map_add]
    have h1n : ‖Q n ⟨φ, h1 n⟩‖ ^ 2 ≤ M1 := hM1 ⟨n, rfl⟩
    have h2n : ‖Q n ⟨ψ, h2 n⟩‖ ^ 2 ≤ M2 := hM2 ⟨n, rfl⟩
    have htr : ‖Q n ⟨φ, h1 n⟩ + Q n ⟨ψ, h2 n⟩‖ ≤ ‖Q n ⟨φ, h1 n⟩‖ + ‖Q n ⟨ψ, h2 n⟩‖ :=
      norm_add_le _ _
    have hsq : ‖Q n ⟨φ, h1 n⟩ + Q n ⟨ψ, h2 n⟩‖ ^ 2 ≤
        (‖Q n ⟨φ, h1 n⟩‖ + ‖Q n ⟨ψ, h2 n⟩‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htr 2
    nlinarith [sq_nonneg (‖Q n ⟨φ, h1 n⟩‖ - ‖Q n ⟨ψ, h2 n⟩‖)]
  smul_mem' c {φ} hφ := by
    obtain ⟨h1, M1, hM1⟩ := hφ
    refine ⟨fun n ↦ (Q n).domain.smul_mem c (h1 n), ‖c‖ ^ 2 * M1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    have hsm : (⟨c • φ, (Q n).domain.smul_mem c (h1 n)⟩ : (Q n).domain) = c • ⟨φ, h1 n⟩ := rfl
    rw [hsm, (Q n).map_smul, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_left (hM1 ⟨n, rfl⟩) (sq_nonneg _)

theorem mem_contractiveLimitDom_iff {K : ℕ → Type v} [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] (Q : ∀ n : ℕ, H →ₗ.[ℂ] K n) (φ : H) :
    φ ∈ contractiveLimitDom Q ↔
      ∃ h : ∀ n : ℕ, φ ∈ (Q n).domain, BddAbove (Set.range fun n ↦ ‖Q n ⟨φ, h n⟩‖ ^ 2) :=
  Iff.rfl

private lemma contractiveLimit_norm_sq_tendsto {K : ℕ → Type v} [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] {Q : ∀ n : ℕ, H →ₗ.[ℂ] K n}
    (hcd : ∀ {m n : ℕ}, m ≤ n → IsContractivelyDominated (Q m) (Q n))
    (φ : contractiveLimitDom Q) :
    let h := φ.2.choose
    Monotone (fun n ↦ ‖Q n ⟨φ.1, h n⟩‖ ^ 2) ∧
      Tendsto (fun n ↦ ‖Q n ⟨φ.1, h n⟩‖ ^ 2) atTop
        (𝓝 (⨆ n : ℕ, ‖Q n ⟨φ.1, h n⟩‖ ^ 2)) := by
  intro h
  have hm : Monotone (fun n ↦ ‖Q n ⟨φ.1, h n⟩‖ ^ 2) := fun m n hmn ↦ by
    have hle := ((isContractivelyDominated_def (Q m) (Q n)).mp (hcd hmn)).2 ⟨φ.1, h n⟩
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  exact ⟨hm, tendsto_atTop_ciSup hm φ.2.choose_spec⟩

/-- Existence of a contractive limit `Q : H →ₗ.[ℂ] K` with `Q_n ≺_c Q` and `‖Q_n φ‖ ↗ ‖Q φ‖`
for any sequence `Q_n` with `Q_m ≺_c Q_n` (`m ≤ n`) (`[HS2023seq1, Theorem 5.1]`). -/
theorem exists_contractive_limit {K : ℕ → Type v} [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] (Q : ∀ n : ℕ, H →ₗ.[ℂ] K n)
    (hcd : ∀ {m n : ℕ}, m ≤ n → IsContractivelyDominated (Q m) (Q n)) :
    ∃ (K_lim : Type u) (_ : NormedAddCommGroup K_lim) (_ : InnerProductSpace ℂ K_lim)
      (_ : CompleteSpace K_lim) (Q_lim : H →ₗ.[ℂ] K_lim),
      Q_lim.domain = contractiveLimitDom Q ∧
        Dense (LinearMap.range Q_lim.toFun : Set K_lim) ∧
        (∀ n : ℕ, IsContractivelyDominated (Q n) Q_lim) ∧
        (∀ φ : Q_lim.domain, ∃ h : ∀ n : ℕ, (φ : H) ∈ (Q n).domain,
          Monotone (fun n ↦ ‖Q n ⟨φ.1, h n⟩‖) ∧
          Tendsto (fun n ↦ ‖Q n ⟨φ.1, h n⟩‖) atTop (𝓝 ‖Q_lim φ‖)) := by
  let s : contractiveLimitDom Q → ℝ := fun φ ↦ ⨆ n : ℕ, ‖Q n ⟨φ.1, φ.2.choose n⟩‖ ^ 2
  have hs_lim : ∀ φ : contractiveLimitDom Q,
      Tendsto (fun n ↦ ‖Q n ⟨φ.1, φ.2.choose n⟩‖ ^ 2) atTop (𝓝 (s φ)) :=
    fun φ ↦ (contractiveLimit_norm_sq_tendsto hcd φ).2
  let fval : contractiveLimitDom Q → contractiveLimitDom Q → ℂ := fun φ ψ ↦
    (1 / 4 : ℂ) * (((s (ψ + φ) : ℂ) - (s (ψ - φ) : ℂ)) -
      Complex.I * ((s (ψ + Complex.I • φ) : ℂ) - (s (ψ - Complex.I • φ) : ℂ)))
  have hf_lim : ∀ φ ψ : contractiveLimitDom Q,
      Tendsto (fun n ↦ ⟪Q n ⟨ψ.1, ψ.2.choose n⟩, Q n ⟨φ.1, φ.2.choose n⟩⟫_ℂ) atTop
        (𝓝 (fval φ ψ)) := fun φ ψ ↦ by
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    have hseq : (fun n ↦ ⟪Q n ⟨ψ.1, ψ.2.choose n⟩, Q n ⟨φ.1, φ.2.choose n⟩⟫_ℂ) =
        fun n ↦ (1 / 4 : ℂ) *
          (((‖Q n ⟨(ψ + φ).1, (ψ + φ).2.choose n⟩‖ ^ 2 : ℝ) : ℂ) -
            ((‖Q n ⟨(ψ - φ).1, (ψ - φ).2.choose n⟩‖ ^ 2 : ℝ) : ℂ) -
            Complex.I * (((‖Q n ⟨(ψ + Complex.I • φ).1,
              (ψ + Complex.I • φ).2.choose n⟩‖ ^ 2 : ℝ) : ℂ) -
              ((‖Q n ⟨(ψ - Complex.I • φ).1,
                (ψ - Complex.I • φ).2.choose n⟩‖ ^ 2 : ℝ) : ℂ))) := by
      ext n
      have hpol := four_mul_inner_eq_norm_sq
        (Q n ⟨ψ.1, ψ.2.choose n⟩) (Q n ⟨φ.1, φ.2.choose n⟩)
      have h1 : Q n ⟨ψ.1, ψ.2.choose n⟩ + Q n ⟨φ.1, φ.2.choose n⟩ =
          Q n ⟨(ψ + φ).1, (ψ + φ).2.choose n⟩ := by
        rw [← (Q n).map_add]; rfl
      have h2 : Q n ⟨ψ.1, ψ.2.choose n⟩ - Q n ⟨φ.1, φ.2.choose n⟩ =
          Q n ⟨(ψ - φ).1, (ψ - φ).2.choose n⟩ := by
        rw [← (Q n).map_sub]; rfl
      have h3 : Q n ⟨ψ.1, ψ.2.choose n⟩ + Complex.I • Q n ⟨φ.1, φ.2.choose n⟩ =
          Q n ⟨(ψ + Complex.I • φ).1, (ψ + Complex.I • φ).2.choose n⟩ := by
        rw [← (Q n).map_smul, ← (Q n).map_add]; rfl
      have h4' : Q n ⟨ψ.1, ψ.2.choose n⟩ - Complex.I • Q n ⟨φ.1, φ.2.choose n⟩ =
          Q n ⟨(ψ - Complex.I • φ).1, (ψ - Complex.I • φ).2.choose n⟩ := by
        rw [← (Q n).map_smul, ← (Q n).map_sub]; rfl
      rw [h1, h2, h3, h4'] at hpol
      calc ⟪Q n ⟨ψ.1, ψ.2.choose n⟩, Q n ⟨φ.1, φ.2.choose n⟩⟫_ℂ
          = (1 / 4 : ℂ) * ((4 : ℂ) * ⟪Q n ⟨ψ.1, ψ.2.choose n⟩, Q n ⟨φ.1, φ.2.choose n⟩⟫_ℂ) := by
            ring
        _ = _ := by rw [hpol]
    rw [hseq]
    have ht1 : Tendsto (fun n ↦ ((‖Q n ⟨(ψ + φ).1, (ψ + φ).2.choose n⟩‖ ^ 2 : ℝ) : ℂ))
        atTop (𝓝 (s (ψ + φ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hs_lim (ψ + φ))
    have ht2 : Tendsto (fun n ↦ ((‖Q n ⟨(ψ - φ).1, (ψ - φ).2.choose n⟩‖ ^ 2 : ℝ) : ℂ))
        atTop (𝓝 (s (ψ - φ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hs_lim (ψ - φ))
    have ht3 : Tendsto (fun n ↦
        ((‖Q n ⟨(ψ + Complex.I • φ).1, (ψ + Complex.I • φ).2.choose n⟩‖ ^ 2 : ℝ) : ℂ))
        atTop (𝓝 (s (ψ + Complex.I • φ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hs_lim (ψ + Complex.I • φ))
    have ht4 : Tendsto (fun n ↦
        ((‖Q n ⟨(ψ - Complex.I • φ).1, (ψ - Complex.I • φ).2.choose n⟩‖ ^ 2 : ℝ) : ℂ))
        atTop (𝓝 (s (ψ - Complex.I • φ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hs_lim (ψ - Complex.I • φ))
    exact tendsto_const_nhds.mul ((ht1.sub ht2).sub (tendsto_const_nhds.mul (ht3.sub ht4)))
  let u_lim : SesquilinearForm H :=
    { domain := contractiveLimitDom Q
      form :=
        { toFun := fun φ ↦
            { toFun := fun ψ ↦ fval φ ψ
              map_add' := fun ψ₁ ψ₂ ↦ by
                have hadd : ∀ n, ⟪Q n ⟨(ψ₁ + ψ₂).1, (ψ₁ + ψ₂).2.choose n⟩,
                    Q n ⟨φ.1, φ.2.choose n⟩⟫_ℂ =
                    ⟪Q n ⟨ψ₁.1, ψ₁.2.choose n⟩, Q n ⟨φ.1, φ.2.choose n⟩⟫_ℂ +
                      ⟪Q n ⟨ψ₂.1, ψ₂.2.choose n⟩, Q n ⟨φ.1, φ.2.choose n⟩⟫_ℂ := fun n ↦ by
                  have h : (⟨(ψ₁ + ψ₂).1, (ψ₁ + ψ₂).2.choose n⟩ : (Q n).domain) =
                      ⟨ψ₁.1, ψ₁.2.choose n⟩ + ⟨ψ₂.1, ψ₂.2.choose n⟩ := rfl
                  rw [h, (Q n).map_add, inner_add_left]
                exact tendsto_nhds_unique (hf_lim φ (ψ₁ + ψ₂))
                  (((hf_lim φ ψ₁).add (hf_lim φ ψ₂)).congr fun n ↦ (hadd n).symm)
              map_smul' := fun c ψ ↦ by
                have hsm : ∀ n, ⟪Q n ⟨(c • ψ).1, (c • ψ).2.choose n⟩,
                    Q n ⟨φ.1, φ.2.choose n⟩⟫_ℂ =
                    starRingEnd ℂ c * ⟪Q n ⟨ψ.1, ψ.2.choose n⟩, Q n ⟨φ.1, φ.2.choose n⟩⟫_ℂ :=
                  fun n ↦ by
                    have h : (⟨(c • ψ).1, (c • ψ).2.choose n⟩ : (Q n).domain) =
                        c • ⟨ψ.1, ψ.2.choose n⟩ := rfl
                    rw [h, (Q n).map_smul, inner_smul_left]
                exact tendsto_nhds_unique (hf_lim φ (c • ψ))
                  ((tendsto_const_nhds.mul (hf_lim φ ψ)).congr fun n ↦ (hsm n).symm) }
          map_add' := fun φ₁ φ₂ ↦ by
            ext ψ
            have hadd : ∀ n, ⟪Q n ⟨ψ.1, ψ.2.choose n⟩,
                Q n ⟨(φ₁ + φ₂).1, (φ₁ + φ₂).2.choose n⟩⟫_ℂ =
                ⟪Q n ⟨ψ.1, ψ.2.choose n⟩, Q n ⟨φ₁.1, φ₁.2.choose n⟩⟫_ℂ +
                  ⟪Q n ⟨ψ.1, ψ.2.choose n⟩, Q n ⟨φ₂.1, φ₂.2.choose n⟩⟫_ℂ := fun n ↦ by
              have h : (⟨(φ₁ + φ₂).1, (φ₁ + φ₂).2.choose n⟩ : (Q n).domain) =
                  ⟨φ₁.1, φ₁.2.choose n⟩ + ⟨φ₂.1, φ₂.2.choose n⟩ := rfl
              rw [h, (Q n).map_add, inner_add_right]
            exact tendsto_nhds_unique (hf_lim (φ₁ + φ₂) ψ)
              (((hf_lim φ₁ ψ).add (hf_lim φ₂ ψ)).congr fun n ↦ (hadd n).symm)
          map_smul' := fun c φ ↦ by
            ext ψ
            have hsm : ∀ n, ⟪Q n ⟨ψ.1, ψ.2.choose n⟩,
                Q n ⟨(c • φ).1, (c • φ).2.choose n⟩⟫_ℂ =
                c * ⟪Q n ⟨ψ.1, ψ.2.choose n⟩, Q n ⟨φ.1, φ.2.choose n⟩⟫_ℂ := fun n ↦ by
              have h : (⟨(c • φ).1, (c • φ).2.choose n⟩ : (Q n).domain) =
                  c • ⟨φ.1, φ.2.choose n⟩ := rfl
              rw [h, (Q n).map_smul, inner_smul_right]
            exact tendsto_nhds_unique (hf_lim (c • φ) ψ)
              ((tendsto_const_nhds.mul (hf_lim φ ψ)).congr fun n ↦ (hsm n).symm) } }
  have hdiag_eq : ∀ φ : contractiveLimitDom Q, u_lim.diag φ = (s φ : ℂ) := fun φ ↦ by
    change fval φ φ = (s φ : ℂ)
    have ht1 : Tendsto (fun n ↦ ⟪Q n ⟨φ.1, φ.2.choose n⟩, Q n ⟨φ.1, φ.2.choose n⟩⟫_ℂ)
        atTop (𝓝 (s φ : ℂ)) := by
      have hsq : (fun n ↦ ⟪Q n ⟨φ.1, φ.2.choose n⟩, Q n ⟨φ.1, φ.2.choose n⟩⟫_ℂ) =
          fun n ↦ ((‖Q n ⟨φ.1, φ.2.choose n⟩‖ ^ 2 : ℝ) : ℂ) := funext fun n ↦ by
        rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      rw [hsq]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hs_lim φ)
    exact tendsto_nhds_unique (hf_lim φ φ) ht1
  have hs_nonneg : ∀ φ : contractiveLimitDom Q, 0 ≤ s φ := fun φ ↦ by
    have h0 := le_ciSup φ.2.choose_spec 0
    exact le_trans (sq_nonneg _) h0
  have hlb_0 : u_lim.HasLowerBound 0 := (SesquilinearForm.hasLowerBound_def u_lim 0).mpr fun φ ↦ by
    rw [hdiag_eq φ, Complex.ofReal_im, Complex.ofReal_re, zero_mul]
    exact ⟨rfl, hs_nonneg φ⟩
  obtain ⟨K_lim, instN, instI, instC, Q_lim, hQ_lim⟩ := exists_minimalRepresentingMap u_lim hlb_0
  have hdom : Q_lim.domain = contractiveLimitDom Q := hQ_lim.isRepresentingMap.domain_eq
  refine ⟨K_lim, instN, instI, instC, Q_lim, hdom, hQ_lim.denseRange, fun n ↦ ?_, fun φ ↦ ?_⟩
  · rw [isContractivelyDominated_def]
    refine ⟨fun x hx ↦ ((hdom ▸ hx : x ∈ contractiveLimitDom Q).choose n), fun φ ↦ ?_⟩
    let φu : contractiveLimitDom Q := ⟨φ.1, (SetLike.ext_iff.mp hdom _).mp φ.2⟩
    have hQ_sq : ‖Q_lim φ‖ ^ 2 = s φu := by
      have hd := congrArg Complex.re (hQ_lim.isRepresentingMap.shiftSub_diag_eq φ)
      rw [Complex.ofReal_re] at hd
      have hs0 : ((u_lim.shiftSub 0).diag ⟨φ.1, (SetLike.ext_iff.mp hdom _).mp φ.2⟩).re =
          (u_lim.diag φu).re := by
        rw [SesquilinearForm.shiftSub_diag, zero_mul, Complex.ofReal_zero, sub_zero]
        rfl
      rw [hs0, hdiag_eq φu, Complex.ofReal_re] at hd
      exact hd.symm
    have hle_sq : ‖Q n ⟨φ.1, φu.2.choose n⟩‖ ^ 2 ≤ ‖Q_lim φ‖ ^ 2 := by
      rw [hQ_sq]
      exact le_ciSup φu.2.choose_spec n
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by convert hle_sq)
  · let φu : contractiveLimitDom Q := ⟨φ.1, (SetLike.ext_iff.mp hdom _).mp φ.2⟩
    refine ⟨φu.2.choose, fun m n hmn ↦ ?_, ?_⟩
    · exact ((isContractivelyDominated_def (Q m) (Q n)).mp (hcd hmn)).2 ⟨φ.1, φu.2.choose n⟩
    · have hQ_sq : s φu = ‖Q_lim φ‖ ^ 2 := by
        have hd := congrArg Complex.re (hQ_lim.isRepresentingMap.shiftSub_diag_eq φ)
        rw [Complex.ofReal_re] at hd
        have hs0 : ((u_lim.shiftSub 0).diag ⟨φ.1, (SetLike.ext_iff.mp hdom _).mp φ.2⟩).re =
            (u_lim.diag φu).re := by
          rw [SesquilinearForm.shiftSub_diag, zero_mul, Complex.ofReal_zero, sub_zero]
          rfl
        rw [hs0, hdiag_eq φu, Complex.ofReal_re] at hd
        exact hd
      have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp (hs_lim φu)).congr fun n ↦
        Real.sqrt_sq (norm_nonneg _)
      rw [hQ_sq, Real.sqrt_sq (norm_nonneg _)] at hsqrt
      exact hsqrt

/-! ### Nondecreasing monotone form limit (`Lemma garijp1`, `main.tex:2186-2219`) -/

private structure IncRepFamily (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c) where
  K : ℕ → Type u
  instN : ∀ n, NormedAddCommGroup (K n)
  instI : ∀ n, InnerProductSpace ℂ (K n)
  instC : ∀ n, CompleteSpace (K n)
  Q : ∀ n : ℕ, H →ₗ.[ℂ] K n
  hQ : ∀ n, IsMinimalRepresentingMap (t_n n) c (Q n)

private noncomputable def mkIncRepFamily (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c) : IncRepFamily t_n c hc_n :=
  ⟨fun n ↦ (exists_minimalRepresentingMap (t_n n) (hc_n n)).choose,
   fun n ↦ (exists_minimalRepresentingMap (t_n n) (hc_n n)).choose_spec.choose,
   fun n ↦ (exists_minimalRepresentingMap (t_n n) (hc_n n)).choose_spec.choose_spec.choose,
   fun n ↦
     (exists_minimalRepresentingMap (t_n n) (hc_n n)).choose_spec.choose_spec.choose_spec.choose,
   fun n ↦ (exists_minimalRepresentingMap (t_n n)
     (hc_n n)).choose_spec.choose_spec.choose_spec.choose_spec.choose,
   fun n ↦ (exists_minimalRepresentingMap (t_n n)
     (hc_n n)).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec⟩

/-- Helper showing `t_n.HasLowerBound c` follows for all `n` from `(t_n 0).HasLowerBound c`
and `t_m ≤ t_n` (`m ≤ n`). -/
theorem hasLowerBound_of_monotone {t_n : ℕ → SesquilinearForm H} {c : ℝ}
    (hc₀ : (t_n 0).HasLowerBound c) (hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)) :
    ∀ n : ℕ, (t_n n).HasLowerBound c := fun n ↦
  hc₀.of_formLe (hmono (Nat.zero_le n))

/-- The monotone nondecreasing form limit `t` of `Lemma garijp1` (`main.tex:2186-2219`). -/
def limitFormInc (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)) : SesquilinearForm H :=
  let fam := mkIncRepFamily t_n c hc_n
  let : ∀ n, NormedAddCommGroup (fam.K n) := fam.instN
  let : ∀ n, InnerProductSpace ℂ (fam.K n) := fam.instI
  let Q := fam.Q
  have hQ := fam.hQ
  have hcd : ∀ {m n : ℕ}, m ≤ n → IsContractivelyDominated (Q m) (Q n) := fun hmn ↦
    (formLe_iff_isContractivelyDominated (hQ _).isRepresentingMap
      (hQ _).isRepresentingMap).mp (hmono hmn)
  let clim := exists_contractive_limit Q hcd
  let := clim.choose_spec.choose
  let := clim.choose_spec.choose_spec.choose
  formOfRep c clim.choose_spec.choose_spec.choose_spec.choose_spec.choose

private theorem limitFormInc_exists_rep_seq (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)) :
    ∃ (K_n : ℕ → Type u) (_ : ∀ n, NormedAddCommGroup (K_n n))
      (_ : ∀ n, InnerProductSpace ℂ (K_n n)) (_ : ∀ n, CompleteSpace (K_n n))
      (Q_n : ∀ n : ℕ, H →ₗ.[ℂ] K_n n)
      (K_lim : Type u) (_ : NormedAddCommGroup K_lim) (_ : InnerProductSpace ℂ K_lim)
      (_ : CompleteSpace K_lim) (Q_lim : H →ₗ.[ℂ] K_lim),
      (∀ n, IsMinimalRepresentingMap (t_n n) c (Q_n n)) ∧
        IsMinimalRepresentingMap (limitFormInc t_n c hc_n hmono) c Q_lim ∧
        (∀ n, IsContractivelyDominated (Q_n n) Q_lim) ∧
        (∀ φ : Q_lim.domain, ∃ h : ∀ n : ℕ, (φ : H) ∈ (Q_n n).domain,
          Monotone (fun n ↦ ‖Q_n n ⟨φ.1, h n⟩‖) ∧
          Tendsto (fun n ↦ ‖Q_n n ⟨φ.1, h n⟩‖) atTop (𝓝 ‖Q_lim φ‖)) := by
  let fam := mkIncRepFamily t_n c hc_n
  let : ∀ n, NormedAddCommGroup (fam.K n) := fam.instN
  let : ∀ n, InnerProductSpace ℂ (fam.K n) := fam.instI
  let : ∀ n, CompleteSpace (fam.K n) := fam.instC
  let Q := fam.Q
  have hQ := fam.hQ
  have hcd : ∀ {m n : ℕ}, m ≤ n → IsContractivelyDominated (Q m) (Q n) := fun hmn ↦
    (formLe_iff_isContractivelyDominated (hQ _).isRepresentingMap
      (hQ _).isRepresentingMap).mp (hmono hmn)
  let clim := exists_contractive_limit Q hcd
  let := clim.choose_spec.choose
  let := clim.choose_spec.choose_spec.choose
  let := clim.choose_spec.choose_spec.choose_spec.choose
  let Q_lim := clim.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hclim := clim.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  refine ⟨fam.K, fam.instN, fam.instI, fam.instC, Q,
    clim.choose, clim.choose_spec.choose, clim.choose_spec.choose_spec.choose,
    clim.choose_spec.choose_spec.choose_spec.choose, Q_lim, hQ, ?_, hclim.2.2.1, hclim.2.2.2⟩
  exact isMinimalRepresentingMap_formOfRep c Q_lim hclim.2.1

theorem hasLowerBound_limitFormInc (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)) :
    (limitFormInc t_n c hc_n hmono).HasLowerBound c := by
  obtain ⟨_, _, _, _, _, _, _, _, _, Q_lim, _, hQ_lim, _, _⟩ :=
    limitFormInc_exists_rep_seq t_n c hc_n hmono
  exact hQ_lim.isRepresentingMap.hasLowerBound

theorem isSemibounded_limitFormInc (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)) :
    (limitFormInc t_n c hc_n hmono).IsSemibounded :=
  (SesquilinearForm.isSemibounded_def _).mpr ⟨c, hasLowerBound_limitFormInc t_n c hc_n hmono⟩

theorem mem_domain_limitFormInc_iff (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)) (φ : H) :
    φ ∈ (limitFormInc t_n c hc_n hmono).domain ↔
      ∃ h : ∀ n : ℕ, φ ∈ (t_n n).domain,
        BddAbove (Set.range fun n ↦ ((t_n n).diag ⟨φ, h n⟩).re) := by
  let fam := mkIncRepFamily t_n c hc_n
  let : ∀ n, NormedAddCommGroup (fam.K n) := fam.instN
  let : ∀ n, InnerProductSpace ℂ (fam.K n) := fam.instI
  let Q := fam.Q
  have hQ := fam.hQ
  have hcd : ∀ {m n : ℕ}, m ≤ n → IsContractivelyDominated (Q m) (Q n) := fun hmn ↦
    (formLe_iff_isContractivelyDominated (hQ _).isRepresentingMap
      (hQ _).isRepresentingMap).mp (hmono hmn)
  let clim := exists_contractive_limit Q hcd
  let := clim.choose_spec.choose
  let := clim.choose_spec.choose_spec.choose
  let Q_lim := clim.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hclim := clim.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hdom_eq : (limitFormInc t_n c hc_n hmono).domain = contractiveLimitDom Q := by
    change (formOfRep c Q_lim).domain = contractiveLimitDom Q
    rw [formOfRep_domain, hclim.1]
  rw [hdom_eq, mem_contractiveLimitDom_iff]
  constructor
  · rintro ⟨h, M, hM⟩
    refine ⟨fun n ↦ (SetLike.ext_iff.mp (hQ n).isRepresentingMap.domain_eq _).mp (h n),
      c * ‖φ‖ ^ 2 + M, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hd := congrArg Complex.re ((hQ n).isRepresentingMap.diag_eq ⟨φ, h n⟩)
    rw [Complex.ofReal_re] at hd
    change ((t_n n).diag ⟨φ, _⟩).re = c * ‖φ‖ ^ 2 + ‖Q n ⟨φ, h n⟩‖ ^ 2 at hd
    have hM' : ‖Q n ⟨φ, h n⟩‖ ^ 2 ≤ M := hM ⟨n, rfl⟩
    linarith
  · rintro ⟨h, M, hM⟩
    refine ⟨fun n ↦ (SetLike.ext_iff.mp (hQ n).isRepresentingMap.domain_eq _).mpr (h n),
      M - c * ‖φ‖ ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hd := congrArg Complex.re ((hQ n).isRepresentingMap.diag_eq
      ⟨φ, (SetLike.ext_iff.mp (hQ n).isRepresentingMap.domain_eq _).mpr (h n)⟩)
    rw [Complex.ofReal_re] at hd
    change ((t_n n).diag ⟨φ, h n⟩).re = _ at hd
    have hM' : ((t_n n).diag ⟨φ, h n⟩).re ≤ M := hM ⟨n, rfl⟩
    linarith

theorem formLe_limitFormInc (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)) (n : ℕ) :
    FormLe (t_n n) (limitFormInc t_n c hc_n hmono) := by
  obtain ⟨_, _, _, _, Q_n, _, _, _, _, Q_lim, hQ_n, hQ_lim, hcd, _⟩ :=
    limitFormInc_exists_rep_seq t_n c hc_n hmono
  exact (formLe_iff_isContractivelyDominated (hQ_n n).isRepresentingMap
    hQ_lim.isRepresentingMap).mpr (hcd n)

theorem tendsto_diag_limitFormInc (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n))
    (φ : (limitFormInc t_n c hc_n hmono).domain) :
    ∃ h : ∀ n : ℕ, (φ : H) ∈ (t_n n).domain,
      Monotone (fun n ↦ ((t_n n).diag ⟨φ.1, h n⟩).re) ∧
      Tendsto (fun n ↦ ((t_n n).diag ⟨φ.1, h n⟩).re) atTop
        (𝓝 ((limitFormInc t_n c hc_n hmono).diag φ).re) ∧
      Tendsto (fun n ↦ (t_n n).diag ⟨φ.1, h n⟩) atTop
        (𝓝 ((limitFormInc t_n c hc_n hmono).diag φ)) := by
  obtain ⟨_, _, _, _, Q_n, _, _, _, _, Q_lim, hQ_n, hQ_lim, _, hQ_lim_norm⟩ :=
    limitFormInc_exists_rep_seq t_n c hc_n hmono
  let φQ : Q_lim.domain := ⟨φ.1, (SetLike.ext_iff.mp hQ_lim.isRepresentingMap.domain_eq _).mpr φ.2⟩
  obtain ⟨hQ_dom, hQ_mono, hQ_tend⟩ := hQ_lim_norm φQ
  let h : ∀ n : ℕ, (φ : H) ∈ (t_n n).domain := fun n ↦
    (SetLike.ext_iff.mp (hQ_n n).isRepresentingMap.domain_eq _).mp (hQ_dom n)
  have hdiag_n : ∀ n, ((t_n n).diag ⟨φ.1, h n⟩).re =
      c * ‖(φ : H)‖ ^ 2 + ‖Q_n n ⟨φ.1, hQ_dom n⟩‖ ^ 2 := fun n ↦ by
    have hd := congrArg Complex.re ((hQ_n n).isRepresentingMap.diag_eq ⟨φ.1, hQ_dom n⟩)
    rw [Complex.ofReal_re] at hd
    exact hd
  have hdiag_lim : ((limitFormInc t_n c hc_n hmono).diag φ).re =
      c * ‖(φ : H)‖ ^ 2 + ‖Q_lim φQ‖ ^ 2 := by
    have hd := congrArg Complex.re (hQ_lim.isRepresentingMap.diag_eq φQ)
    rw [Complex.ofReal_re] at hd
    have hsub : (⟨φQ.1, (SetLike.ext_iff.mp hQ_lim.isRepresentingMap.domain_eq _).mp φQ.2⟩ :
        (limitFormInc t_n c hc_n hmono).domain) = φ := Subtype.ext rfl
    change ((limitFormInc t_n c hc_n hmono).diag ⟨φQ.1, _⟩).re = _ at hd
    rwa [hsub] at hd
  have hre_tend : Tendsto (fun n ↦ ((t_n n).diag ⟨φ.1, h n⟩).re) atTop
      (𝓝 ((limitFormInc t_n c hc_n hmono).diag φ).re) := by
    simp_rw [hdiag_n, hdiag_lim]
    exact tendsto_const_nhds.add (hQ_tend.pow 2)
  have hc_tend : Tendsto (fun n ↦ (t_n n).diag ⟨φ.1, h n⟩) atTop
      (𝓝 ((limitFormInc t_n c hc_n hmono).diag φ)) := by
    have hre_c := Complex.continuous_ofReal.continuousAt.tendsto.comp hre_tend
    have him_t : ((limitFormInc t_n c hc_n hmono).diag φ).im = 0 :=
      ((SesquilinearForm.hasLowerBound_def _ _).mp
        (hasLowerBound_limitFormInc t_n c hc_n hmono) φ).1
    have hseq : (fun n ↦ (t_n n).diag ⟨φ.1, h n⟩) =
        fun n ↦ (((((t_n n).diag ⟨φ.1, h n⟩).re : ℝ) : ℂ)) := funext fun n ↦
      Complex.ext rfl (((SesquilinearForm.hasLowerBound_def _ _).mp (hc_n n) ⟨φ.1, h n⟩).1)
    have hlim_eq : ((limitFormInc t_n c hc_n hmono).diag φ) =
        ((((limitFormInc t_n c hc_n hmono).diag φ).re : ℝ) : ℂ) := Complex.ext rfl him_t
    rw [hseq, hlim_eq]
    exact hre_c
  refine ⟨h, fun m n hmn ↦ ?_, hre_tend, hc_tend⟩
  dsimp only
  rw [hdiag_n m, hdiag_n n]
  exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (hQ_mono hmn) 2) _

/-- Universality (`\label{grijpd}`, `main.tex:2207`): if `t_n ≤ u` for all `n`, then `t ≤ u`. -/
theorem limitFormInc_le_of_forall_formLe {t_n : ℕ → SesquilinearForm H} {c : ℝ}
    {hc_n : ∀ n, (t_n n).HasLowerBound c}
    {hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)} {u : SesquilinearForm H}
    (hle : ∀ n : ℕ, FormLe (t_n n) u) :
    FormLe (limitFormInc t_n c hc_n hmono) u := by
  have hdom : u.domain ≤ (limitFormInc t_n c hc_n hmono).domain := by
    intro φ hφ
    rw [mem_domain_limitFormInc_iff]
    refine ⟨fun n ↦ ((formLe_def _ _).mp (hle n)).1 hφ, (u.diag ⟨φ, hφ⟩).re, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (((formLe_def _ _).mp (hle n)).2 ⟨φ, hφ⟩).2.2
  rw [formLe_def]
  refine ⟨hdom, fun φ ↦ ?_⟩
  have hφ_t : (φ : H) ∈ (limitFormInc t_n c hc_n hmono).domain := hdom φ.2
  obtain ⟨h_dom, _, hre_tend, _⟩ :=
    tendsto_diag_limitFormInc t_n c hc_n hmono ⟨φ.1, hφ_t⟩
  have him_t : ((limitFormInc t_n c hc_n hmono).diag ⟨φ.1, hφ_t⟩).im = 0 :=
    ((SesquilinearForm.hasLowerBound_def _ _).mp
      (hasLowerBound_limitFormInc t_n c hc_n hmono) ⟨φ.1, hφ_t⟩).1
  have him_u : (u.diag φ).im = 0 := (((formLe_def _ _).mp (hle 0)).2 φ).2.1
  refine ⟨him_t, him_u, le_of_tendsto hre_tend (Filter.Eventually.of_forall fun n ↦ ?_)⟩
  exact (((formLe_def _ _).mp (hle n)).2 φ).2.2

/-- Uniqueness of the monotone increasing form limit (`main.tex:2193`): any symmetric form `u`
with the limit domain and `t_n[φ] → u[φ]` equals `limitFormInc`. -/
theorem eq_limitFormInc {t_n : ℕ → SesquilinearForm H} {c : ℝ}
    {hc_n : ∀ n, (t_n n).HasLowerBound c}
    {hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)} {u : SesquilinearForm H}
    (hsym : u.IsSymmetric)
    (hdom : u.domain = (limitFormInc t_n c hc_n hmono).domain)
    (htend : ∀ φ : u.domain, ∃ h : ∀ n : ℕ, (φ : H) ∈ (t_n n).domain,
      Tendsto (fun n ↦ ((t_n n).diag ⟨φ.1, h n⟩).re) atTop (𝓝 (u.diag φ).re)) :
    u = limitFormInc t_n c hc_n hmono := by
  refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq hsym
    (isSemibounded_limitFormInc t_n c hc_n hmono).isSymmetric hdom fun φ ↦ ?_
  have hφ_u : (φ : H) ∈ u.domain := by rw [hdom]; exact φ.2
  obtain ⟨h1, ht1⟩ := htend ⟨φ.1, hφ_u⟩
  obtain ⟨h2, _, ht2, _⟩ := tendsto_diag_limitFormInc t_n c hc_n hmono φ
  have hre : (u.diag ⟨φ.1, hφ_u⟩).re = ((limitFormInc t_n c hc_n hmono).diag φ).re :=
    tendsto_nhds_unique ht1 ht2
  have him1 : (u.diag ⟨φ.1, hφ_u⟩).im = 0 :=
    (SesquilinearForm.isSymmetric_iff_forall_im_eq_zero u).mp hsym ⟨φ.1, hφ_u⟩
  have him2 : ((limitFormInc t_n c hc_n hmono).diag φ).im = 0 :=
    ((SesquilinearForm.hasLowerBound_def _ _).mp
      (hasLowerBound_limitFormInc t_n c hc_n hmono) φ).1
  exact Complex.ext hre (him1.trans him2.symm)

theorem isRepresentingMap_limitFormInc_of_contractiveLimit {t_n : ℕ → SesquilinearForm H} {c : ℝ}
    {hc_n : ∀ n, (t_n n).HasLowerBound c}
    {hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)}
    {K_n : ℕ → Type*} [∀ n, NormedAddCommGroup (K_n n)] [∀ n, InnerProductSpace ℂ (K_n n)]
    {Q_n : ∀ n : ℕ, H →ₗ.[ℂ] K_n n} (hQ_n : ∀ n, IsRepresentingMap (t_n n) c (Q_n n))
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {Q : H →ₗ.[ℂ] K} (hdom : Q.domain = contractiveLimitDom Q_n)
    (htend : ∀ φ : Q.domain, ∃ h : ∀ n : ℕ, (φ : H) ∈ (Q_n n).domain,
      Tendsto (fun n ↦ ‖Q_n n ⟨φ.1, h n⟩‖) atTop (𝓝 ‖Q φ‖)) :
    IsRepresentingMap (limitFormInc t_n c hc_n hmono) c Q := by
  let t := limitFormInc t_n c hc_n hmono
  have hdom_t : Q.domain = t.domain := by
    ext x
    rw [hdom, mem_contractiveLimitDom_iff, mem_domain_limitFormInc_iff]
    constructor
    · rintro ⟨h, M, hM⟩
      refine ⟨fun n ↦ (SetLike.ext_iff.mp (hQ_n n).domain_eq _).mp (h n), c * ‖x‖ ^ 2 + M, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hd := congrArg Complex.re ((hQ_n n).diag_eq ⟨x, h n⟩)
      rw [Complex.ofReal_re] at hd
      have hM' : ‖Q_n n ⟨x, h n⟩‖ ^ 2 ≤ M := hM ⟨n, rfl⟩
      change ((t_n n).diag ⟨x, _⟩).re = c * ‖x‖ ^ 2 + ‖Q_n n ⟨x, h n⟩‖ ^ 2 at hd
      linarith
    · rintro ⟨h, M, hM⟩
      refine ⟨fun n ↦ (SetLike.ext_iff.mp (hQ_n n).domain_eq _).mpr (h n), M - c * ‖x‖ ^ 2, ?_⟩
      rintro _ ⟨n, rfl⟩
      have hd := congrArg Complex.re ((hQ_n n).diag_eq
        ⟨x, (SetLike.ext_iff.mp (hQ_n n).domain_eq _).mpr (h n)⟩)
      rw [Complex.ofReal_re] at hd
      have hM' : ((t_n n).diag ⟨x, h n⟩).re ≤ M := hM ⟨n, rfl⟩
      change ((t_n n).diag ⟨x, _⟩).re = _ at hd
      linarith
  refine isRepresentingMap_of_diag_eq hdom_t fun φ ↦ ?_
  let φt : t.domain := ⟨φ.1, hdom_t ▸ φ.2⟩
  obtain ⟨hQ, hQ_tend⟩ := htend φ
  obtain ⟨ht_dom, _, ht_tend, _⟩ := tendsto_diag_limitFormInc t_n c hc_n hmono φt
  have hdiag_eq : ∀ n, ((t_n n).diag ⟨φ.1, ht_dom n⟩).re - c * ‖(φ : H)‖ ^ 2 =
      ‖Q_n n ⟨φ.1, hQ n⟩‖ ^ 2 := fun n ↦ by
    have hd := congrArg Complex.re ((hQ_n n).diag_eq ⟨φ.1, hQ n⟩)
    rw [Complex.ofReal_re] at hd
    change ((t_n n).diag ⟨φ.1, _⟩).re = c * ‖(φ : H)‖ ^ 2 + ‖Q_n n ⟨φ.1, hQ n⟩‖ ^ 2 at hd
    linarith
  have hlim1 : Tendsto (fun n ↦ ((t_n n).diag ⟨φ.1, ht_dom n⟩).re - c * ‖(φ : H)‖ ^ 2) atTop
      (𝓝 ((t.diag φt).re - c * ‖(φ : H)‖ ^ 2)) :=
    ht_tend.sub tendsto_const_nhds
  have hlim2 : Tendsto (fun n ↦ ‖Q_n n ⟨φ.1, hQ n⟩‖ ^ 2) atTop (𝓝 (‖Q φ‖ ^ 2)) :=
    hQ_tend.pow 2
  have hre : (t.diag φt).re - c * ‖(φ : H)‖ ^ 2 = ‖Q φ‖ ^ 2 :=
    tendsto_nhds_unique hlim1 (hlim2.congr fun n ↦ (hdiag_eq n).symm)
  have him : (t.diag φt).im = 0 :=
    ((SesquilinearForm.hasLowerBound_def _ _).mp
      (hasLowerBound_limitFormInc t_n c hc_n hmono) φt).1
  have hd_eq : t.diag φt = ((t.diag φt).re : ℂ) := Complex.ext rfl him
  rw [SesquilinearForm.shiftSub_diag]
  change t.diag φt - ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) = ((‖Q φ‖ ^ 2 : ℝ) : ℂ)
  rw [hd_eq, ← Complex.ofReal_sub, Complex.ofReal_inj]
  exact hre

private lemma eq_zero_of_forall_contraction_eq_zero
    {K_n : ℕ → Type u} [∀ n, NormedAddCommGroup (K_n n)] [∀ n, InnerProductSpace ℂ (K_n n)]
    {K_lim : Type u} [NormedAddCommGroup K_lim] [InnerProductSpace ℂ K_lim]
    {Q_n : ∀ n : ℕ, H →ₗ.[ℂ] K_n n} {Q_lim : H →ₗ.[ℂ] K_lim}
    (hdense : Dense (LinearMap.range Q_lim.toFun : Set K_lim))
    (hQ_lim_norm : ∀ φ : Q_lim.domain, ∃ h : ∀ n : ℕ, (φ : H) ∈ (Q_n n).domain,
      Monotone (fun n ↦ ‖Q_n n ⟨φ.1, h n⟩‖) ∧
      Tendsto (fun n ↦ ‖Q_n n ⟨φ.1, h n⟩‖) atTop (𝓝 ‖Q_lim φ‖))
    (V : ∀ n : ℕ, K_lim →L[ℂ] K_n n) (hV_norm : ∀ n, ‖V n‖ ≤ 1)
    (hV_eq : ∀ n (ψ : Q_lim.domain) (hψ : (ψ : H) ∈ (Q_n n).domain),
      V n (Q_lim ψ) = Q_n n ⟨ψ.1, hψ⟩)
    {g : K_lim} (hg : ∀ n : ℕ, V n g = 0) : g = 0 := by
  have hle : ∀ ψ : Q_lim.domain, ‖Q_lim ψ‖ ≤ ‖g - Q_lim ψ‖ := fun ψ ↦ by
    obtain ⟨hψ, _, hψ_lim⟩ := hQ_lim_norm ψ
    have hbd : ∀ n, ‖Q_n n ⟨ψ.1, hψ n⟩‖ ≤ ‖g - Q_lim ψ‖ := fun n ↦ by
      have h1 : V n (g - Q_lim ψ) = -Q_n n ⟨ψ.1, hψ n⟩ := by
        rw [map_sub, hg n, hV_eq n ψ (hψ n), zero_sub]
      calc ‖Q_n n ⟨ψ.1, hψ n⟩‖ = ‖-Q_n n ⟨ψ.1, hψ n⟩‖ := (norm_neg _).symm
        _ = ‖V n (g - Q_lim ψ)‖ := by rw [h1]
        _ ≤ ‖V n‖ * ‖g - Q_lim ψ‖ := (V n).le_opNorm _
        _ ≤ 1 * ‖g - Q_lim ψ‖ := mul_le_mul_of_nonneg_right (hV_norm n) (norm_nonneg _)
        _ = ‖g - Q_lim ψ‖ := one_mul _
    exact le_of_tendsto hψ_lim (Filter.Eventually.of_forall hbd)
  have hg_mem : g ∈ closure (LinearMap.range Q_lim.toFun : Set K_lim) :=
    hdense.closure_eq.symm ▸ Set.mem_univ g
  obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.mp hg_mem
  choose ψ hψ using fun m ↦ hu m
  have hψ' : ∀ m, Q_lim (ψ m) = u m := hψ
  have h1 : Tendsto (fun m ↦ ‖Q_lim (ψ m)‖) atTop (𝓝 ‖g‖) :=
    (continuous_norm.continuousAt.tendsto.comp hulim).congr fun m ↦ by
      dsimp only [Function.comp_def]
      rw [hψ' m]
  have h2 : Tendsto (fun m ↦ ‖g - Q_lim (ψ m)‖) atTop (𝓝 0) := by
    have hd : Tendsto (fun m ↦ g - Q_lim (ψ m)) atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := g)).sub (hulim.congr fun m ↦ (hψ' m).symm)
      rwa [sub_self] at hsub
    simpa only [Function.comp_def, norm_zero] using continuous_norm.continuousAt.tendsto.comp hd
  have hnorm0 : ‖g‖ ≤ 0 :=
    le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun m ↦ hle (ψ m))
  exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg g))

/-- `Lemma garijp1 (a)` (`main.tex:2211-2212`): if every `t_n` is closable, then `limitFormInc`
is closable. -/
theorem isClosableForm_limitFormInc {t_n : ℕ → SesquilinearForm H} {c : ℝ}
    {hc_n : ∀ n, (t_n n).HasLowerBound c}
    {hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)}
    (hclos_n : ∀ n : ℕ, IsClosableForm (t_n n)) :
    IsClosableForm (limitFormInc t_n c hc_n hmono) := by
  obtain ⟨K_n, _, _, _, Q_n, K_lim, _, _, _, Q_lim, hQ_n, hQ_lim, hcd, hQ_lim_norm⟩ :=
    limitFormInc_exists_rep_seq t_n c hc_n hmono
  choose V hV_norm hVQ _ using fun n ↦ exists_contraction_of_isContractivelyDominated (hcd n)
  rw [isClosableForm_iff_isClosable hQ_lim.isRepresentingMap,
    LinearPMap.isClosable_iff_isRelClosable_graph]
  have hgr : Q_lim.graph = Submodule.ofOperatorPair Q_lim.domain.subtype Q_lim.toFun := by
    ext ⟨x, y⟩
    simp only [LinearPMap.mem_graph_iff, Submodule.mem_ofOperatorPair, Submodule.coe_subtype,
      LinearPMap.toFun_eq_coe]
  rw [hgr, Submodule.isRelClosable_ofOperatorPair_iff_cauchySeq]
  intro η hη_lim hη_cau
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hη_cau
  have hVg0 : ∀ n : ℕ, V n g = 0 := fun n ↦ by
    have hclos_Q : (Q_n n).IsClosable :=
      (isClosableForm_iff_isClosable (hQ_n n).isRepresentingMap).mp (hclos_n n)
    have hmem_gr : ((0 : H), V n g) ∈ (Q_n n).graph.topologicalClosure := by
      have hdom_n : Q_lim.domain ≤ (Q_n n).domain := ((isContractivelyDominated_def _ _).mp
        (hcd n)).1
      have hlim_V : Tendsto (fun k ↦ Q_n n ⟨(η k).1, hdom_n (η k).2⟩) atTop (𝓝 (V n g)) :=
        ((V n).continuous.continuousAt.tendsto.comp hg).congr fun k ↦ hVQ n (η k)
      exact (Q_n n).graph.isClosed_topologicalClosure.mem_of_tendsto (hη_lim.prodMk_nhds hlim_V)
        (Filter.Eventually.of_forall fun k ↦ Submodule.le_topologicalClosure _
          ((Q_n n).mem_graph ⟨(η k).1, hdom_n (η k).2⟩))
    exact (Submodule.mem_bot ℂ).mp ((LinearPMap.isClosable_iff_isRelClosable_graph _).mp hclos_Q ▸
      Submodule.mem_relIndet.mpr hmem_gr)
  have hg0 : g = 0 := eq_zero_of_forall_contraction_eq_zero hQ_lim.denseRange hQ_lim_norm V hV_norm
    (fun n ψ hψ ↦ hVQ n ψ) hVg0
  rwa [hg0] at hg

/-- `Lemma garijp1 (b)` (`main.tex:2213-2214`): if every `t_n` is closed, then `limitFormInc` is
closed. -/
theorem isClosedForm_limitFormInc {t_n : ℕ → SesquilinearForm H} {c : ℝ}
    {hc_n : ∀ n, (t_n n).HasLowerBound c}
    {hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)}
    (hcl_n : ∀ n : ℕ, IsClosedForm (t_n n)) :
    IsClosedForm (limitFormInc t_n c hc_n hmono) := by
  let t := limitFormInc t_n c hc_n hmono
  obtain ⟨K_n, _, _, _, Q_n, K_lim, _, _, _, Q_lim, hQ_n, hQ_lim, hcd, hQ_lim_norm⟩ :=
    limitFormInc_exists_rep_seq t_n c hc_n hmono
  choose V hV_norm hVQ _ using fun n ↦ exists_contraction_of_isContractivelyDominated (hcd n)
  rw [isClosedForm_iff_isClosed hQ_lim.isRepresentingMap, LinearPMap.IsClosed,
    ← isSeqClosed_iff_isClosed]
  rintro u ⟨φ, g⟩ hu hlim
  choose η hη1 hη2 using fun k ↦ (LinearPMap.mem_graph_iff Q_lim).mp (hu k)
  have hη_lim : Tendsto (fun k ↦ ((η k : Q_lim.domain) : H)) atTop (𝓝 φ) :=
    (continuous_fst.continuousAt.tendsto.comp hlim).congr fun k ↦ (hη1 k).symm
  have hQ_lim_k : Tendsto (fun k ↦ Q_lim (η k)) atTop (𝓝 g) :=
    (continuous_snd.continuousAt.tendsto.comp hlim).congr fun k ↦ (hη2 k).symm
  have hmem_n : ∀ n : ℕ, ∃ h : φ ∈ (Q_n n).domain, Q_n n ⟨φ, h⟩ = V n g := fun n ↦ by
    have hcl_Q : (Q_n n).IsClosed :=
      (isClosedForm_iff_isClosed (hQ_n n).isRepresentingMap).mp (hcl_n n)
    have hdom_n : Q_lim.domain ≤ (Q_n n).domain := ((isContractivelyDominated_def _ _).mp
      (hcd n)).1
    have hlim_V : Tendsto (fun k ↦ Q_n n ⟨(η k).1, hdom_n (η k).2⟩) atTop (𝓝 (V n g)) :=
      ((V n).continuous.continuousAt.tendsto.comp hQ_lim_k).congr fun k ↦ hVQ n (η k)
    have hmem_gr : (φ, V n g) ∈ (Q_n n).graph :=
      (hcl_Q : IsClosed ((Q_n n).graph : Set (H × K_n n))).mem_of_tendsto
        (hη_lim.prodMk_nhds hlim_V)
        (Filter.Eventually.of_forall fun k ↦ (Q_n n).mem_graph ⟨(η k).1, hdom_n (η k).2⟩)
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff (Q_n n)).mp hmem_gr
    have hz1' : (z : H) = φ := hz1
    have hz2' : Q_n n z = V n g := hz2
    have hφ_Q : φ ∈ (Q_n n).domain := hz1' ▸ z.2
    refine ⟨hφ_Q, ?_⟩
    rw [← hz2']
    congr 1
    exact Subtype.ext hz1'.symm
  choose hφ_n hQφ_n using hmem_n
  have hφ_t : φ ∈ t.domain := by
    rw [mem_domain_limitFormInc_iff]
    refine ⟨fun n ↦ (SetLike.ext_iff.mp (hQ_n n).isRepresentingMap.domain_eq _).mp (hφ_n n),
      c * ‖φ‖ ^ 2 + ‖g‖ ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hd := congrArg Complex.re ((hQ_n n).isRepresentingMap.diag_eq ⟨φ, hφ_n n⟩)
    rw [Complex.ofReal_re] at hd
    have hle : ‖Q_n n ⟨φ, hφ_n n⟩‖ ≤ ‖g‖ := by
      rw [hQφ_n n]
      exact ((V n).le_opNorm g).trans
        ((mul_le_mul_of_nonneg_right (hV_norm n) (norm_nonneg g)).trans_eq (one_mul _))
    have hsq : ‖Q_n n ⟨φ, hφ_n n⟩‖ ^ 2 ≤ ‖g‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    change ((t_n n).diag ⟨φ, _⟩).re = c * ‖φ‖ ^ 2 + ‖Q_n n ⟨φ, hφ_n n⟩‖ ^ 2 at hd
    linarith
  have hφ_Qlim : φ ∈ Q_lim.domain :=
    (SetLike.ext_iff.mp hQ_lim.isRepresentingMap.domain_eq _).mpr hφ_t
  have hdiff0 : ∀ n : ℕ, V n (g - Q_lim ⟨φ, hφ_Qlim⟩) = 0 := fun n ↦ by
    have hdom_n : Q_lim.domain ≤ (Q_n n).domain := ((isContractivelyDominated_def _ _).mp
      (hcd n)).1
    have hsub : (⟨φ, hdom_n hφ_Qlim⟩ : (Q_n n).domain) = ⟨φ, hφ_n n⟩ := Subtype.ext rfl
    rw [map_sub, hVQ n ⟨φ, hφ_Qlim⟩, ← hQφ_n n, hsub, sub_self]
  have hg_eq : g - Q_lim ⟨φ, hφ_Qlim⟩ = 0 := eq_zero_of_forall_contraction_eq_zero
    hQ_lim.denseRange hQ_lim_norm V hV_norm (fun n ψ hψ ↦ hVQ n ψ) hdiff0
  exact (LinearPMap.mem_graph_iff Q_lim).mpr ⟨⟨φ, hφ_Qlim⟩, rfl, (sub_eq_zero.mp hg_eq).symm⟩

/-! ### Boundedness repair and counterexample (`main.tex:2216-2218`) -/

/-- Any closed semibounded form with `t.domain = ⊤` on a Hilbert space is bounded. -/
theorem isBounded_of_isClosedForm_of_domain_eq_top [CompleteSpace H] {t : SesquilinearForm H}
    (hsem : t.IsSemibounded) (hcl : IsClosedForm t) (hdom : t.domain = ⊤) : t.IsBounded := by
  obtain ⟨c, hc⟩ := (SesquilinearForm.isSemibounded_def t).mp hsem
  obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hc
  have hQ_cl : Q.IsClosed := (isClosedForm_iff_isClosed hQ.isRepresentingMap).mp hcl
  have hQ_dom : Q.domain = ⊤ := hQ.isRepresentingMap.domain_eq.trans hdom
  have hgr_dom : Q.graph.relDom = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Q.domain := by rw [hQ_dom]; trivial
    exact Submodule.mem_relDom.mpr ⟨Q ⟨x, hx⟩, Q.mem_graph ⟨x, hx⟩⟩
  have hgr_ind : Q.graph.relIndet = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff Q).mp (Submodule.mem_relIndet.mp hy)
    have hz1' : (z : H) = 0 := hz1
    have hz2' : Q z = y := hz2
    have hz0 : z = 0 := Subtype.ext hz1'
    rw [hz0, Q.map_zero] at hz2'
    change y ∈ (⊥ : Submodule ℂ K)
    rw [← hz2']
    exact zero_mem _
  obtain ⟨B, hB⟩ := Submodule.exists_clm_graph_eq_of_isClosed_of_relDom_eq_top hQ_cl hgr_dom hgr_ind
  rw [SesquilinearForm.isBounded_def]
  refine ⟨|c| + ‖B‖ ^ 2, by positivity, fun φ ↦ ?_⟩
  have hφ_Q : (φ : H) ∈ Q.domain := (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr φ.2
  have hQ_B : Q ⟨φ.1, hφ_Q⟩ = B (φ : H) := by
    have hm : ((φ : H), Q ⟨φ.1, hφ_Q⟩) ∈ Q.graph := Q.mem_graph ⟨φ.1, hφ_Q⟩
    rw [hB, LinearMap.mem_graph_iff] at hm
    dsimp only at hm
    exact hm
  have hd := hQ.isRepresentingMap.diag_eq ⟨φ.1, hφ_Q⟩
  have hsub : (⟨φ.1, (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mp hφ_Q⟩ :
      t.domain) = φ := Subtype.ext rfl
  change t.diag ⟨φ.1, _⟩ = _ at hd
  rw [hsub, hQ_B] at hd
  rw [hd, Complex.norm_real, Real.norm_eq_abs]
  have hBnorm : ‖B (φ : H)‖ ≤ ‖B‖ * ‖(φ : H)‖ := B.le_opNorm _
  have hBsq : ‖B (φ : H)‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖(φ : H)‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hBnorm 2
  calc |c * ‖(φ : H)‖ ^ 2 + ‖B (φ : H)‖ ^ 2|
      ≤ |c * ‖(φ : H)‖ ^ 2| + |‖B (φ : H)‖ ^ 2| := abs_add_le _ _
    _ = |c| * ‖(φ : H)‖ ^ 2 + ‖B (φ : H)‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(φ : H)‖),
          abs_of_nonneg (sq_nonneg ‖B (φ : H)‖)]
    _ ≤ |c| * ‖(φ : H)‖ ^ 2 + ‖B‖ ^ 2 * ‖(φ : H)‖ ^ 2 := add_le_add_right hBsq _
    _ = (|c| + ‖B‖ ^ 2) * ‖(φ : H)‖ ^ 2 := by ring

/-- Case-1 repair 1 of `main.tex:2216-2218`: if each `t_n` is bounded and everywhere defined, and
`limitFormInc` is everywhere defined (`dom t = ⊤`), then `limitFormInc` is bounded. -/
theorem isBounded_limitFormInc_of_domain_eq_top [CompleteSpace H]
    {t_n : ℕ → SesquilinearForm H} {c : ℝ} {hc_n : ∀ n, (t_n n).HasLowerBound c}
    {hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)}
    (hdom_n : ∀ n : ℕ, (t_n n).domain = ⊤) (hbd_n : ∀ n : ℕ, (t_n n).IsBounded)
    (hdom_t : (limitFormInc t_n c hc_n hmono).domain = ⊤) :
    (limitFormInc t_n c hc_n hmono).IsBounded ∧
      (limitFormInc t_n c hc_n hmono).domain = ⊤ := by
  have hcl_n : ∀ n : ℕ, IsClosedForm (t_n n) := fun n ↦ by
    obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap (t_n n) (hc_n n)
    have hQ_dom : Q.domain = ⊤ := hQ.isRepresentingMap.domain_eq.trans (hdom_n n)
    obtain ⟨a, ha, hbd⟩ := (SesquilinearForm.isBounded_def _).mp (hbd_n n)
    let L : H →ₗ[ℂ] K :=
      { toFun := fun x ↦ Q ⟨x, by rw [hQ_dom]; trivial⟩
        map_add' := fun x y ↦ Q.map_add ⟨x, by rw [hQ_dom]; trivial⟩ ⟨y, by rw [hQ_dom]; trivial⟩
        map_smul' := fun r x ↦ Q.map_smul r ⟨x, by rw [hQ_dom]; trivial⟩ }
    let C := √(a + |c|)
    let B : H →L[ℂ] K := L.mkContinuous C fun x ↦ by
      have hx_t : x ∈ (t_n n).domain := by rw [hdom_n n]; trivial
      have hx_Q : x ∈ Q.domain := by rw [hQ_dom]; trivial
      have hd := congrArg Complex.re ((hQ.isRepresentingMap).diag_eq ⟨x, hx_Q⟩)
      rw [Complex.ofReal_re] at hd
      have h1 : ‖(t_n n).diag ⟨x, hx_t⟩‖ ≤ a * ‖x‖ ^ 2 := hbd ⟨x, hx_t⟩
      have hre : ((t_n n).diag ⟨x, hx_t⟩).re ≤ a * ‖x‖ ^ 2 :=
        ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans h1
      have hneg : -c * ‖x‖ ^ 2 ≤ |c| * ‖x‖ ^ 2 := by
        nlinarith [neg_le_abs c, sq_nonneg ‖x‖]
      have hsq : ‖L x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        change ‖Q ⟨x, hx_Q⟩‖ ^ 2 ≤ _
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        change ((t_n n).diag ⟨x, _⟩).re = c * ‖x‖ ^ 2 + ‖Q ⟨x, hx_Q⟩‖ ^ 2 at hd
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq
    have hQ_cl : Q.IsClosed := by
      have hgr : (Q.graph : Set (H × K)) = {p : H × K | B p.1 = p.2} := by
        ext ⟨x, y⟩
        simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨z, hz1, hz2⟩
          rw [← hz1, ← hz2]
          dsimp only [B]
          rw [LinearMap.mkContinuous_apply]
          change Q ⟨(z : H), _⟩ = Q z
          congr 1
        · intro hy
          refine ⟨⟨x, by rw [hQ_dom]; trivial⟩, rfl, ?_⟩
          rw [← hy]
          dsimp only [B]
          rw [LinearMap.mkContinuous_apply]
          rfl
      rw [LinearPMap.IsClosed, hgr]
      exact isClosed_eq (B.continuous.comp continuous_fst) continuous_snd
    exact (isClosedForm_iff_isClosed hQ.isRepresentingMap).mpr hQ_cl
  have hcl_t : IsClosedForm (limitFormInc t_n c hc_n hmono) :=
    isClosedForm_limitFormInc (c := c) (hc_n := hc_n) (hmono := hmono) hcl_n
  exact ⟨isBounded_of_isClosedForm_of_domain_eq_top
    (isSemibounded_limitFormInc t_n c hc_n hmono) hcl_t hdom_t, hdom_t⟩

/-- Case-1 repair 2 of `main.tex:2216-2218`: if each `t_n` is everywhere defined and the sequence
is uniformly bounded (`‖t_n[φ]‖ ≤ M ‖φ‖²`), then `limitFormInc` is bounded and everywhere
defined. -/
theorem isBounded_limitFormInc_of_uniformly_bounded
    {t_n : ℕ → SesquilinearForm H} {c : ℝ} {hc_n : ∀ n, (t_n n).HasLowerBound c}
    {hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)}
    (hdom_n : ∀ n : ℕ, (t_n n).domain = ⊤)
    {M : ℝ} (hM0 : 0 ≤ M) (hbd : ∀ n (φ : (t_n n).domain), ‖(t_n n).diag φ‖ ≤ M * ‖(φ : H)‖ ^ 2) :
    (limitFormInc t_n c hc_n hmono).IsBounded ∧
      (limitFormInc t_n c hc_n hmono).domain = ⊤ := by
  let t := limitFormInc t_n c hc_n hmono
  have hdom_t : t.domain = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    rw [mem_domain_limitFormInc_iff]
    refine ⟨fun n ↦ by rw [hdom_n n]; trivial, M * ‖φ‖ ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
      (hbd n ⟨φ, by rw [hdom_n n]; trivial⟩)
  rw [SesquilinearForm.isBounded_def]
  refine ⟨⟨max M (-c), le_max_of_le_left hM0, fun φ ↦ ?_⟩, hdom_t⟩
  obtain ⟨h_dom, _, ht_tend, _⟩ := tendsto_diag_limitFormInc t_n c hc_n hmono φ
  have hre_le : (t.diag φ).re ≤ M * ‖(φ : H)‖ ^ 2 := by
    refine le_of_tendsto ht_tend (Filter.Eventually.of_forall fun n ↦ ?_)
    exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (hbd n ⟨φ.1, h_dom n⟩)
  have hre_ge : -(max M (-c) * ‖(φ : H)‖ ^ 2) ≤ (t.diag φ).re := by
    have hlb := ((SesquilinearForm.hasLowerBound_def _ _).mp
      (hasLowerBound_limitFormInc t_n c hc_n hmono) φ).2
    nlinarith [le_max_right M (-c), sq_nonneg ‖(φ : H)‖]
  have him : (t.diag φ).im = 0 :=
    ((SesquilinearForm.hasLowerBound_def _ _).mp
      (hasLowerBound_limitFormInc t_n c hc_n hmono) φ).1
  have hd_eq : t.diag φ = ((t.diag φ).re : ℂ) := Complex.ext rfl him
  rw [hd_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
  refine ⟨hre_ge, hre_le.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-- Counterexample to the literal statement `main.tex:2216-2218` in `Lemma garijp1` on
`H = lp (fun _ : ℕ ↦ ℂ) 2`: even when every `t_n` is bounded and everywhere defined with
`0 ≤ t_m ≤ t_n`, the monotone limit `t` need be neither bounded nor everywhere defined. -/
theorem not_limitFormInc_bounded_everywhere_literal :
    ∃ (t_n : ℕ → SesquilinearForm (lp (fun _ : ℕ ↦ ℂ) 2))
      (hc_n : ∀ n, (t_n n).HasLowerBound 0)
      (hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)),
      (∀ n, (t_n n).domain = ⊤ ∧ (t_n n).IsBounded) ∧
        ¬ (limitFormInc t_n 0 hc_n hmono).IsBounded ∧
        (limitFormInc t_n 0 hc_n hmono).domain ≠ ⊤ := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let t_n : ℕ → SesquilinearForm H := fun n ↦
    { domain := ⊤
      form :=
        { toFun := fun φ ↦
            { toFun := fun ψ ↦
                ∑ k ∈ Finset.range (n + 1),
                  ((k + 1 : ℕ) : ℂ) * starRingEnd ℂ ((ψ : H) k) * (φ : H) k
              map_add' := fun ψ₁ ψ₂ ↦ by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have h : ((ψ₁ + ψ₂ : (⊤ : Submodule ℂ H)) : H) k = (ψ₁ : H) k + (ψ₂ : H) k := rfl
                rw [h, map_add]
                ring
              map_smul' := fun a ψ ↦ by
                rw [smul_eq_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have h : ((a • ψ : (⊤ : Submodule ℂ H)) : H) k = a * (ψ : H) k := rfl
                rw [h, map_mul]
                ring }
          map_add' := fun φ₁ φ₂ ↦ by
            ext ψ
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have h : ((φ₁ + φ₂ : (⊤ : Submodule ℂ H)) : H) k = (φ₁ : H) k + (φ₂ : H) k := rfl
            rw [h]
            ring
          map_smul' := fun a φ ↦ by
            ext ψ
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
              RingHom.id_apply]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have h : ((a • φ : (⊤ : Submodule ℂ H)) : H) k = a * (φ : H) k := rfl
            rw [h]
            ring } }
  have hdiag_n : ∀ n (φ : (t_n n).domain),
      (t_n n).diag φ =
        ((∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) * ‖(φ : H) k‖ ^ 2 : ℝ) : ℂ) :=
    fun n φ ↦ by
      change ∑ k ∈ Finset.range (n + 1),
        ((k + 1 : ℕ) : ℂ) * starRingEnd ℂ ((φ : H) k) * (φ : H) k = _
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq : starRingEnd ℂ ((φ : H) k) * (φ : H) k = ((‖(φ : H) k‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [mul_assoc, hsq, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hc_n : ∀ n, (t_n n).HasLowerBound 0 := fun n ↦ by
    rw [SesquilinearForm.hasLowerBound_def]
    intro φ
    rw [hdiag_n n φ, Complex.ofReal_im, Complex.ofReal_re, zero_mul]
    refine ⟨rfl, Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)⟩
  have hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n) := fun {m n} hmn ↦ by
    rw [formLe_def]
    refine ⟨le_rfl, fun φ ↦ ?_⟩
    rw [hdiag_n m ⟨φ.1, φ.2⟩, hdiag_n n φ, Complex.ofReal_im, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_re]
    refine ⟨rfl, rfl, Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ hmn)) fun k _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)⟩
  have hlp_norm_sq : ∀ v : H, ‖v‖ ^ 2 = ∑' k : ℕ, ‖v k‖ ^ 2 := fun v ↦ by
    have h1 : ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm
    rw [h1, lp.inner_eq_tsum]
    change Complex.reCLM (∑' k : ℕ, ⟪v k, v k⟫_ℂ) = _
    rw [Complex.reCLM.map_tsum (lp.summable_inner v v)]
    exact tsum_congr fun k ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (v k)
  have hlp_summable : ∀ v : H, Summable (fun k : ℕ ↦ ‖v k‖ ^ 2) := fun v ↦
    (Complex.reCLM.summable (lp.summable_inner v v)).congr fun k ↦
      inner_self_eq_norm_sq (𝕜 := ℂ) (v k)
  have hbd_n : ∀ n, (t_n n).domain = ⊤ ∧ (t_n n).IsBounded := fun n ↦ by
    rw [SesquilinearForm.isBounded_def]
    refine ⟨rfl, ⟨(n + 1 : ℝ), by positivity, fun φ ↦ ?_⟩⟩
    rw [hdiag_n n φ, Complex.norm_real, Real.norm_of_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
    have h1 : ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) * ‖(φ : H) k‖ ^ 2 ≤
        ((n + 1 : ℝ)) * ∑ k ∈ Finset.range (n + 1), ‖(φ : H) k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact_mod_cast hk
    have h2 : ∑ k ∈ Finset.range (n + 1), ‖(φ : H) k‖ ^ 2 ≤ ‖(φ : H)‖ ^ 2 := by
      rw [hlp_norm_sq (φ : H)]
      exact (hlp_summable (φ : H)).sum_le_tsum (Finset.range (n + 1)) fun k _ ↦ sq_nonneg _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine ⟨t_n, hc_n, hmono, hbd_n, fun hbd ↦ ?_, fun htop ↦ ?_⟩
  · obtain ⟨a, _, ha⟩ := (SesquilinearForm.isBounded_def _).mp hbd
    let m : ℕ := Nat.ceil a + 1
    let e : H := lp.single (E := fun _ : ℕ ↦ ℂ) 2 m 1
    have he_mem : e ∈ (limitFormInc t_n 0 hc_n hmono).domain := by
      rw [mem_domain_limitFormInc_iff]
      refine ⟨fun _ ↦ trivial, ((m + 1 : ℕ) : ℝ), ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [hdiag_n n ⟨e, trivial⟩, Complex.ofReal_re]
      by_cases hmn : m < n + 1
      · have hsum : ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) * ‖e k‖ ^ 2 =
            ((m + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_eq_single m]
          · simp [e, lp.single_apply]
          · intro k _ hkm; simp [e, lp.single_apply, hkm]
          · intro hm; exact absurd (Finset.mem_range.mpr hmn) hm
        rw [hsum]
      · have hsum : ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) * ‖e k‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have hkm : k ≠ m := by omega
          simp [e, lp.single_apply, hkm]
        rw [hsum]
        exact Nat.cast_nonneg _
    obtain ⟨_, _, ht_tend, _⟩ := tendsto_diag_limitFormInc t_n 0 hc_n hmono ⟨e, he_mem⟩
    have hdiag_tail : ∀ n ≥ m, ((t_n n).diag ⟨e, trivial⟩).re = ((m + 1 : ℕ) : ℝ) :=
      fun n hn ↦ by
        rw [hdiag_n n ⟨e, trivial⟩, Complex.ofReal_re, Finset.sum_eq_single m]
        · simp [e, lp.single_apply]
        · intro k _ hkm; simp [e, lp.single_apply, hkm]
        · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
    have hval : ((limitFormInc t_n 0 hc_n hmono).diag ⟨e, he_mem⟩).re = ((m + 1 : ℕ) : ℝ) := by
      refine tendsto_nhds_unique ht_tend (tendsto_const_nhds.congr' ?_)
      filter_upwards [Filter.eventually_ge_atTop m] with n hn
      exact (hdiag_tail n hn).symm
    have he_norm : ‖e‖ = 1 := by
      dsimp [e]
      rw [lp.norm_single (by norm_num), norm_one]
    have hbd_e := ha ⟨e, he_mem⟩
    have hre_e : ((limitFormInc t_n 0 hc_n hmono).diag ⟨e, he_mem⟩).re ≤
        ‖(limitFormInc t_n 0 hc_n hmono).diag ⟨e, he_mem⟩‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    rw [hval] at hre_e
    change _ ≤ a * ‖e‖ ^ 2 at hbd_e
    rw [he_norm, one_pow, mul_one] at hbd_e
    have hm_gt : a < ((m + 1 : ℕ) : ℝ) := by
      have hceil : a ≤ (Nat.ceil a : ℝ) := Nat.le_ceil a
      have hm_eq : ((m + 1 : ℕ) : ℝ) = (Nat.ceil a : ℝ) + 2 := by
        dsimp [m]; push_cast; ring
      linarith
    linarith
  · have hmem_l2 : Memℓp (fun k : ℕ ↦ (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ)) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      have hs : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
        have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
        rw [← summable_nat_add_iff 1] at h
        exact h.congr fun k ↦ by simp [Nat.cast_add, Nat.cast_one]
      refine hs.congr fun k ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, one_div, inv_pow]
      congr 1
      rw [abs_of_pos (by positivity)]
    let φ₀ : H := ⟨fun k ↦ (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ), hmem_l2⟩
    have hφ₀_dom : φ₀ ∈ (limitFormInc t_n 0 hc_n hmono).domain := by
      rw [htop]; trivial
    rw [mem_domain_limitFormInc_iff] at hφ₀_dom
    obtain ⟨_, M, hM⟩ := hφ₀_dom
    have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop
    rw [Filter.tendsto_atTop_atTop] at hdiv
    obtain ⟨N, hN⟩ := hdiv (M + 1)
    have hvalN : ((t_n N).diag ⟨φ₀, trivial⟩).re =
        ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k + 1) := by
      rw [hdiag_n N ⟨φ₀, trivial⟩, Complex.ofReal_re]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ((k + 1 : ℕ) : ℝ) * ‖(((k + 1 : ℝ)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 : ℝ) / (k + 1)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow]
      have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
    have hleM : ((t_n N).diag ⟨φ₀, trivial⟩).re ≤ M := hM ⟨N, rfl⟩
    have hgeM : M + 1 ≤ ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k + 1) :=
      hN (N + 1) (Nat.le_succ N)
    linarith

/-! ### Section 7a main theorem (`main.tex:2332-2438`) -/

/-- If `t` has lower bound `c`, then its Friedrichs-type self-adjoint extension relation
`\tilde A_t = extFormRel t ht` also has lower bound `c`. -/
theorem extFormRel_relHasLowerBound_of_hasLowerBound [CompleteSpace H]
    {t : SesquilinearForm H} {c : ℝ} (hc : t.HasLowerBound c) :
    RelHasLowerBound (extFormRel t ((SesquilinearForm.isSemibounded_def t).mpr ⟨c, hc⟩)) c := by
  let hsem : t.IsSemibounded := (SesquilinearForm.isSemibounded_def t).mpr ⟨c, hc⟩
  have hlb_v := (thm1_partB t hsem).2.2.1
  by_cases hne : t.domain = ⊥
  · obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hc
    change RelHasLowerBound (extFormRel t hsem) c
    rw [extFormRel_eq_relShiftAdd hsem hQ.isRepresentingMap,
      relHasLowerBound_relShiftAdd_iff, sub_self]
    exact (relIsNonneg_def _).mp (relIsNonneg_topologicalClosure_relComp_adjoint Q)
  · exact hlb_v.mono (SesquilinearForm.le_lowerBound_of_hasLowerBound hc hne)

/-- The monotone convergence theorem for regular parts and closures of nondecreasing forms
(`main.tex:2332-2438`), parts `(A)`, `(B)`, and `(C)`. -/
theorem monotoneIncreasing_theorem [CompleteSpace H]
    (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n)) :
    have hsem_n : ∀ n, (t_n n).IsSemibounded :=
      fun n ↦ (SesquilinearForm.isSemibounded_def _).mpr ⟨c, hc_n n⟩
    let t : SesquilinearForm H := limitFormInc t_n c hc_n hmono
    have hsem_t : t.IsSemibounded := isSemibounded_limitFormInc t_n c hc_n hmono
    let sr_n : ℕ → SesquilinearForm H := fun n ↦ formRegPart (t_n n) (hsem_n n)
    let tr : SesquilinearForm H := formRegPart t hsem_t
    have hsr_lb : ∀ n, (sr_n n).HasLowerBound c :=
      fun n ↦ hasLowerBound_formRegPart_of_hasLowerBound (hc_n n)
    have hsr_mono : ∀ {m n : ℕ}, m ≤ n → FormLe (sr_n m) (sr_n n) :=
      fun hmn ↦ formRegPart_mono (hsem_n _) (hsem_n _) (hmono hmn)
    let t_r : SesquilinearForm H := limitFormInc sr_n c hsr_lb hsr_mono
    have hsem_tr : t_r.IsSemibounded := isSemibounded_limitFormInc sr_n c hsr_lb hsr_mono
    have hclos_tr : IsClosableForm t_r :=
      isClosableForm_limitFormInc (c := c) (hc_n := hsr_lb) (hmono := hsr_mono)
        fun n ↦ isClosableForm_formRegPart (t_n n) (hsem_n n)
    let trbar : SesquilinearForm H := formClosure t_r hsem_tr hclos_tr
    let srbar_n : ℕ → SesquilinearForm H := fun n ↦
      formClosure (sr_n n) (isSemibounded_formRegPart (t_n n) (hsem_n n))
        (isClosableForm_formRegPart (t_n n) (hsem_n n))
    have hsrbar_lb : ∀ n, (srbar_n n).HasLowerBound c :=
      fun n ↦ (hasLowerBound_formClosure_iff _ _ c).mpr (hsr_lb n)
    have hsrbar_mono : ∀ {m n : ℕ}, m ≤ n → FormLe (srbar_n m) (srbar_n n) :=
      fun hmn ↦ formLe_formClosure _ _ _ _ (hsr_mono hmn)
    let s_r : SesquilinearForm H := limitFormInc srbar_n c hsrbar_lb hsrbar_mono
    have hsem_sr : s_r.IsSemibounded := isSemibounded_limitFormInc srbar_n c hsrbar_lb hsrbar_mono
    have hcl_sr : IsClosedForm s_r :=
      isClosedForm_limitFormInc (c := c) (hc_n := hsrbar_lb) (hmono := hsrbar_mono)
        fun _ ↦ isClosedForm_formClosure _ _ _
    let A_n : ℕ → Submodule ℂ (H × H) := fun n ↦ extFormRel (t_n n) (hsem_n n)
    let A_s : Submodule ℂ (H × H) := symFormRel s_r
    have hA_n : ∀ n, IsSelfAdjointRel (A_n n) := fun n ↦ (thm1_partB (t_n n) (hsem_n n)).1
    have hcA_n : ∀ n, RelHasLowerBound (A_n n) c := fun n ↦
      extFormRel_relHasLowerBound_of_hasLowerBound (hc_n n)
    have hA_s : IsSelfAdjointRel A_s := (friedrichs_rep_theorem.{u, u} s_r hsem_sr hcl_sr).1
    have hcA_s : RelHasLowerBound A_s c :=
      relHasLowerBound_symFormRel (hasLowerBound_limitFormInc srbar_n c hsrbar_lb hsrbar_mono)
    -- (A) Regular parts convergence
    ((∀ {m n}, m ≤ n → FormLe (sr_n m) (sr_n n)) ∧
      (∀ n, FormLe (sr_n n) tr) ∧
      IsClosableForm t_r ∧ t_r.HasLowerBound c ∧
      (∀ φ, φ ∈ t_r.domain ↔ ∃ h : ∀ n, φ ∈ (t_n n).domain,
        BddAbove (Set.range fun n ↦
          ((sr_n n).diag ⟨φ, (formRegPart_domain (t_n n) (hsem_n n)).symm ▸ h n⟩).re)) ∧
      (∀ n, FormLe (sr_n n) t_r) ∧ FormLe t_r tr ∧
      (∀ φ : t_r.domain, ∃ h : ∀ n, (φ : H) ∈ (sr_n n).domain,
        Monotone (fun n ↦ ((sr_n n).diag ⟨φ.1, h n⟩).re) ∧
        Tendsto (fun n ↦ ((sr_n n).diag ⟨φ.1, h n⟩).re) atTop (𝓝 (t_r.diag φ).re))) ∧
    -- (B) Closures of regular parts convergence
    ((∀ {m n}, m ≤ n → FormLe (srbar_n m) (srbar_n n)) ∧
      (∀ n, FormLe (srbar_n n) trbar) ∧
      IsClosedForm s_r ∧ s_r.HasLowerBound c ∧
      (∀ φ, φ ∈ s_r.domain ↔ ∃ h : ∀ n, φ ∈ (srbar_n n).domain,
        BddAbove (Set.range fun n ↦ ((srbar_n n).diag ⟨φ, h n⟩).re)) ∧
      (∀ n, FormLe (srbar_n n) s_r) ∧ FormLe s_r trbar ∧
      (∀ φ : s_r.domain, ∃ h : ∀ n, (φ : H) ∈ (srbar_n n).domain,
        Monotone (fun n ↦ ((srbar_n n).diag ⟨φ.1, h n⟩).re) ∧
        Tendsto (fun n ↦ ((srbar_n n).diag ⟨φ.1, h n⟩).re) atTop (𝓝 (s_r.diag φ).re)) ∧
      FormExtends trbar s_r) ∧
    -- (C) Strong graph & strong resolvent convergence
    (TendstoStrongGraph A_n A_s ∧
      TendstoStrongResolvent A_n A_s hA_n hA_s c hcA_n hcA_s) := by
  intro hsem_n t hsem_t sr_n tr hsr_lb hsr_mono t_r hsem_tr hclos_tr trbar srbar_n
    hsrbar_lb hsrbar_mono s_r hsem_sr hcl_sr A_n A_s hA_n hcA_n hA_s hcA_s
  have hsr_le_tr : ∀ n, FormLe (sr_n n) tr := fun n ↦
    formRegPart_mono (hsem_n n) hsem_t (formLe_limitFormInc t_n c hc_n hmono n)
  have htr_le : FormLe t_r tr := limitFormInc_le_of_forall_formLe hsr_le_tr
  have hsrbar_le_trbar : ∀ n, FormLe (srbar_n n) trbar := fun n ↦
    formLe_formClosure _ _ _ _ (formLe_limitFormInc sr_n c hsr_lb hsr_mono n)
  have hsr_le_trbar : FormLe s_r trbar := limitFormInc_le_of_forall_formLe hsrbar_le_trbar
  have htr_ext_sr : FormExtends t_r s_r := by
    have hdom_tr : t_r.domain ≤ trbar.domain :=
      ((formExtends_def _ _).mp (formExtends_formClosure t_r hsem_tr hclos_tr)).1
    have hdom_sr : trbar.domain ≤ s_r.domain := ((formLe_def s_r trbar).mp hsr_le_trbar).1
    have hdom : t_r.domain ≤ s_r.domain := hdom_tr.trans hdom_sr
    have hdiag : ∀ φ : t_r.domain, s_r.diag ⟨φ.1, hdom φ.2⟩ = t_r.diag φ := fun φ ↦ by
      obtain ⟨h1, _, ht1, hc1⟩ := tendsto_diag_limitFormInc sr_n c hsr_lb hsr_mono φ
      obtain ⟨h2, _, ht2, hc2⟩ :=
        tendsto_diag_limitFormInc srbar_n c hsrbar_lb hsrbar_mono ⟨φ.1, hdom φ.2⟩
      have heq_n : ∀ n, (srbar_n n).diag ⟨φ.1, h2 n⟩ = (sr_n n).diag ⟨φ.1, h1 n⟩ := fun n ↦ by
        have hext := (formExtends_def (sr_n n) (srbar_n n)).mp
          (formExtends_formClosure (sr_n n) _ _)
        exact hext.2 ⟨φ.1, h1 n⟩ ⟨φ.1, h1 n⟩
      exact tendsto_nhds_unique hc2 (hc1.congr fun n ↦ (heq_n n).symm)
    rw [formExtends_def]
    refine ⟨hdom, fun φ ψ ↦ ?_⟩
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h4
    have hp1 := SesquilinearForm.four_mul_form_eq_polarization s_r ⟨φ.1, hdom φ.2⟩ ⟨ψ.1, hdom ψ.2⟩
    have hp2 := SesquilinearForm.four_mul_form_eq_polarization t_r φ ψ
    change 4 * s_r.form ⟨φ.1, hdom φ.2⟩ ⟨ψ.1, hdom ψ.2⟩ = 4 * t_r.form φ ψ
    rw [hp1, hp2]
    have ha : s_r.diag (⟨φ.1, hdom φ.2⟩ + ⟨ψ.1, hdom ψ.2⟩) = t_r.diag (φ + ψ) := hdiag (φ + ψ)
    have hb : s_r.diag (⟨φ.1, hdom φ.2⟩ - ⟨ψ.1, hdom ψ.2⟩) = t_r.diag (φ - ψ) := hdiag (φ - ψ)
    have hc : s_r.diag (⟨φ.1, hdom φ.2⟩ + Complex.I • ⟨ψ.1, hdom ψ.2⟩) =
        t_r.diag (φ + Complex.I • ψ) := hdiag (φ + Complex.I • ψ)
    have hd : s_r.diag (⟨φ.1, hdom φ.2⟩ - Complex.I • ⟨ψ.1, hdom ψ.2⟩) =
        t_r.diag (φ - Complex.I • ψ) := hdiag (φ - Complex.I • ψ)
    rw [ha, hb, hc, hd]
  have htrbar_ext_sr : FormExtends trbar s_r :=
    formExtends_formClosure_of_isClosedForm hsem_tr hclos_tr htr_ext_sr hsem_sr hcl_sr
  have hpartA : (∀ {m n}, m ≤ n → FormLe (sr_n m) (sr_n n)) ∧
      (∀ n, FormLe (sr_n n) tr) ∧
      IsClosableForm t_r ∧ t_r.HasLowerBound c ∧
      (∀ φ, φ ∈ t_r.domain ↔ ∃ h : ∀ n, φ ∈ (t_n n).domain,
        BddAbove (Set.range fun n ↦
          ((sr_n n).diag ⟨φ, (formRegPart_domain (t_n n) (hsem_n n)).symm ▸ h n⟩).re)) ∧
      (∀ n, FormLe (sr_n n) t_r) ∧ FormLe t_r tr ∧
      (∀ φ : t_r.domain, ∃ h : ∀ n, (φ : H) ∈ (sr_n n).domain,
        Monotone (fun n ↦ ((sr_n n).diag ⟨φ.1, h n⟩).re) ∧
        Tendsto (fun n ↦ ((sr_n n).diag ⟨φ.1, h n⟩).re) atTop (𝓝 (t_r.diag φ).re)) := by
    refine ⟨hsr_mono, hsr_le_tr, hclos_tr, hasLowerBound_limitFormInc sr_n c hsr_lb hsr_mono,
      fun φ ↦ ?_, formLe_limitFormInc sr_n c hsr_lb hsr_mono, htr_le, fun φ ↦ ?_⟩
    · rw [mem_domain_limitFormInc_iff]
      constructor
      · rintro ⟨h, M, hM⟩
        refine ⟨fun n ↦ (SetLike.ext_iff.mp (formRegPart_domain (t_n n) (hsem_n n)) _).mp (h n),
          M, ?_⟩
        rintro _ ⟨n, rfl⟩
        simpa using hM ⟨n, rfl⟩
      · rintro ⟨h, M, hM⟩
        refine ⟨fun n ↦ (SetLike.ext_iff.mp (formRegPart_domain (t_n n) (hsem_n n)) _).mpr (h n),
          M, ?_⟩
        rintro _ ⟨n, rfl⟩
        simpa using hM ⟨n, rfl⟩
    · obtain ⟨h, hm, ht, _⟩ := tendsto_diag_limitFormInc sr_n c hsr_lb hsr_mono φ
      exact ⟨h, hm, ht⟩
  have hpartB : (∀ {m n}, m ≤ n → FormLe (srbar_n m) (srbar_n n)) ∧
      (∀ n, FormLe (srbar_n n) trbar) ∧
      IsClosedForm s_r ∧ s_r.HasLowerBound c ∧
      (∀ φ, φ ∈ s_r.domain ↔ ∃ h : ∀ n, φ ∈ (srbar_n n).domain,
        BddAbove (Set.range fun n ↦ ((srbar_n n).diag ⟨φ, h n⟩).re)) ∧
      (∀ n, FormLe (srbar_n n) s_r) ∧ FormLe s_r trbar ∧
      (∀ φ : s_r.domain, ∃ h : ∀ n, (φ : H) ∈ (srbar_n n).domain,
        Monotone (fun n ↦ ((srbar_n n).diag ⟨φ.1, h n⟩).re) ∧
        Tendsto (fun n ↦ ((srbar_n n).diag ⟨φ.1, h n⟩).re) atTop (𝓝 (s_r.diag φ).re)) ∧
      FormExtends trbar s_r := by
    refine ⟨hsrbar_mono, hsrbar_le_trbar, hcl_sr,
      hasLowerBound_limitFormInc srbar_n c hsrbar_lb hsrbar_mono,
      mem_domain_limitFormInc_iff srbar_n c hsrbar_lb hsrbar_mono,
      formLe_limitFormInc srbar_n c hsrbar_lb hsrbar_mono, hsr_le_trbar, fun φ ↦ ?_,
      htrbar_ext_sr⟩
    obtain ⟨h, hm, ht, _⟩ := tendsto_diag_limitFormInc srbar_n c hsrbar_lb hsrbar_mono φ
    exact ⟨h, hm, ht⟩
  have hpartC : TendstoStrongGraph A_n A_s ∧
      TendstoStrongResolvent A_n A_s hA_n hA_s c hcA_n hcA_s := by
    have hA_eq : ∀ n, A_n n = symFormRel (srbar_n n) := fun n ↦ by
      obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap (t_n n) (hc_n n)
      have hter := terelst_rep (t_n n) (hsem_n n) hQ.isRepresentingMap
      exact hter.2.2.2.1.trans hter.2.2.2.2
    have hsem_srbar : ∀ n, (srbar_n n).IsSemibounded :=
      fun n ↦ (SesquilinearForm.isSemibounded_def _).mpr ⟨c, hsrbar_lb n⟩
    have hcl_srbar : ∀ n, IsClosedForm (srbar_n n) := fun n ↦ isClosedForm_formClosure _ _ _
    let R_n : ℕ → H →L[ℂ] H := fun n ↦
      relResolventSub (symFormRel (srbar_n n))
        (friedrichs_rep_theorem.{u, u} (srbar_n n) (hsem_srbar n) (hcl_srbar n)).1
        (relHasLowerBound_symFormRel (hsrbar_lb n)) (by linarith : c - 1 < c)
    let R_s : H →L[ℂ] H :=
      relResolventSub A_s hA_s hcA_s (by linarith : c - 1 < c)
    have hR_anti : Antitone R_n := fun m n hmn ↦
      (formLe_iff_relResolventSub_le (hsem_srbar m) (hcl_srbar m) (hsem_srbar n) (hcl_srbar n)
        (hsrbar_lb m) (hsrbar_lb n)).mp (hsrbar_mono hmn)
    have hR_bdd : ∀ n, R_s ≤ R_n n := fun n ↦
      (formLe_iff_relResolventSub_le (hsem_srbar n) (hcl_srbar n) hsem_sr hcl_sr
        (hsrbar_lb n) (hasLowerBound_limitFormInc srbar_n c hsrbar_lb hsrbar_mono)).mp
        (formLe_limitFormInc srbar_n c hsrbar_lb hsrbar_mono n)
    have hR_s_sa : IsSelfAdjoint R_s := isSelfAdjoint_relResolventSub A_s hA_s hcA_s _
    obtain ⟨L, _, hL_lim, hL_le, hRs_le⟩ :=
      ContinuousLinearMap.exists_sotLimit_of_antitone_bddBelow hR_s_sa hR_anti hR_bdd
    have hL0 : 0 ≤ L := (zero_le_relResolventSub A_s hA_s hcA_s _).trans hRs_le
    have hL1 : L ≤ 1 := by
      have hRn0_le : R_n 0 ≤ 1 := by
        dsimp only [R_n]
        rw [relResolventSub_c_sub_one]
        exact relResolventAddOne_le_one _ _ _
      exact (hL_le 0).trans hRn0_le
    let B_L := relOfContraction L
    have hB_sa : IsSelfAdjointRel B_L := isSelfAdjointRel_relOfContraction hL0 hL1
    have hB_nn : RelIsNonneg B_L := relIsNonneg_relOfContraction hL0 hL1
    let A_L := relShiftAdd B_L c
    have hAL_sa : IsSelfAdjointRel A_L := (isSelfAdjointRel_relShiftAdd_iff B_L c).mpr hB_sa
    have hAL_lb : RelHasLowerBound A_L c :=
      (relHasLowerBound_relShiftAdd_iff B_L c c).mpr
        (by simpa using (relIsNonneg_def _).mp hB_nn)
    let u_L := formOfRel A_L hAL_sa hAL_lb c le_rfl
    have huL_rep := isRepresentingMap_formOfRel A_L hAL_sa hAL_lb c le_rfl
    have huL_sem : u_L.IsSemibounded := huL_rep.isSemibounded
    have huL_cl : IsClosedForm u_L := isClosedForm_formOfRel A_L hAL_sa hAL_lb c le_rfl
    have huL_lb : u_L.HasLowerBound c := hasLowerBound_formOfRel A_L hAL_sa hAL_lb c le_rfl
    have hsym_uL : symFormRel u_L = A_L := symFormRel_formOfRel A_L hAL_sa hAL_lb c le_rfl
    have hRL_eq : relResolventSub (symFormRel u_L)
        (friedrichs_rep_theorem.{u, u} u_L huL_sem huL_cl).1
        (relHasLowerBound_symFormRel huL_lb) (by linarith : c - 1 < c) = L := by
      have hcongr : ∀ {X Y : Submodule ℂ (H × H)} (_h : X = Y)
          (hX : IsSelfAdjointRel X) (hcX : RelHasLowerBound X c)
          (hY : IsSelfAdjointRel Y) (hcY : RelHasLowerBound Y c),
          relResolventSub X hX hcX (by linarith : c - 1 < c) =
            relResolventSub Y hY hcY (by linarith : c - 1 < c) := by
        rintro X Y rfl _ _ _ _; rfl
      rw [hcongr hsym_uL _ _ hAL_sa hAL_lb, relResolventSub_c_sub_one]
      have hcongr1 : ∀ {X Y : Submodule ℂ (H × H)} (_h : X = Y)
          (hX : IsSelfAdjointRel X) (hnnX : RelIsNonneg X)
          (hY : IsSelfAdjointRel Y) (hnnY : RelIsNonneg Y),
          relResolventAddOne X hX hnnX = relResolventAddOne Y hY hnnY := by
        rintro X Y rfl _ _ _ _; rfl
      rw [hcongr1 (relShiftSub_relShiftAdd B_L c) _ _ hB_sa hB_nn,
        relResolventAddOne_relOfContraction hL0 hL1]
    have hsrbar_le_uL : ∀ n, FormLe (srbar_n n) u_L := fun n ↦
      (formLe_iff_relResolventSub_le (hsem_srbar n) (hcl_srbar n) huL_sem huL_cl
        (hsrbar_lb n) huL_lb).mpr (by rw [hRL_eq]; exact hL_le n)
    have hsr_le_uL : FormLe s_r u_L := limitFormInc_le_of_forall_formLe hsrbar_le_uL
    have huL_le_sr : FormLe u_L s_r :=
      (formLe_iff_relResolventSub_le huL_sem huL_cl hsem_sr hcl_sr huL_lb
        (hasLowerBound_limitFormInc srbar_n c hsrbar_lb hsrbar_mono)).mpr
        (by rw [hRL_eq]; exact hRs_le)
    have huL_eq_sr : u_L = s_r :=
      formLe_antisymm_of_isSymmetric huL_sem.isSymmetric hsem_sr.isSymmetric huL_le_sr hsr_le_uL
    have hL_eq_Rs : L = R_s := by
      have hcongr_R : ∀ {x y : SesquilinearForm H} (_h : x = y)
          (hx : x.IsSemibounded) (hclx : IsClosedForm x) (hcx : x.HasLowerBound c)
          (hy : y.IsSemibounded) (hcly : IsClosedForm y) (hcy : y.HasLowerBound c),
          relResolventSub (symFormRel x) (friedrichs_rep_theorem.{u, u} x hx hclx).1
            (relHasLowerBound_symFormRel hcx) (by linarith : c - 1 < c) =
            relResolventSub (symFormRel y) (friedrichs_rep_theorem.{u, u} y hy hcly).1
              (relHasLowerBound_symFormRel hcy) (by linarith : c - 1 < c) := by
        rintro x y rfl _ _ _ _ _ _; rfl
      rw [← hRL_eq]
      exact hcongr_R huL_eq_sr huL_sem huL_cl huL_lb hsem_sr hcl_sr
        (hasLowerBound_limitFormInc srbar_n c hsrbar_lb hsrbar_mono)
    have hAn_lim : ∀ x : H,
        Tendsto (fun n ↦ relResolventSub (A_n n) (hA_n n) (hcA_n n) (by linarith : c - 1 < c) x)
          atTop (𝓝 (R_s x)) := fun x ↦ by
      have heq_n : ∀ n, relResolventSub (A_n n) (hA_n n) (hcA_n n) (by linarith : c - 1 < c) x =
          R_n n x := fun n ↦ by
        have hcongr : ∀ {X Y : Submodule ℂ (H × H)} (_h : X = Y)
            (hX : IsSelfAdjointRel X) (hcX : RelHasLowerBound X c)
            (hY : IsSelfAdjointRel Y) (hcY : RelHasLowerBound Y c),
            relResolventSub X hX hcX (by linarith : c - 1 < c) x =
              relResolventSub Y hY hcY (by linarith : c - 1 < c) x := by
          rintro X Y rfl _ _ _ _; rfl
        exact hcongr (hA_eq n) _ _ _ _
      simp_rw [heq_n, ← hL_eq_Rs]
      exact hL_lim x
    exact tendstoStrongResolvent_of_tendsto_pointwise_sub_one hA_n hA_s hcA_n hcA_s hAn_lim
  exact ⟨hpartA, hpartB, hpartC⟩

/-- Companion representing-map chain (`\eqref{aap0}`, `\eqref{aapp0}`, `\eqref{Grijpqs}`,
`\eqref{Grijpqss}`, `main.tex:2236-2324`) for a given sequence of representing maps `Q_n` of
`t_n - c`: produces `Q`, `Q_r`, and `S_r` satisfying `Q_{n,reg} ≺_c Q_r ≺_c Q_reg` and
`Q_{n,reg}^{**} ≺_c S_r ≺_c Q_reg^{**}` and representing `t`, `t_r`, `s_r`, and `t_reg`. -/
theorem monotoneIncreasing_rep_chains [CompleteSpace H]
    (t_n : ℕ → SesquilinearForm H) (c : ℝ)
    (hc_n : ∀ n, (t_n n).HasLowerBound c)
    (hmono : ∀ {m n : ℕ}, m ≤ n → FormLe (t_n m) (t_n n))
    {K_n : ℕ → Type u} [∀ n, NormedAddCommGroup (K_n n)] [∀ n, InnerProductSpace ℂ (K_n n)]
    [∀ n, CompleteSpace (K_n n)]
    {Q_n : ∀ n : ℕ, H →ₗ.[ℂ] K_n n} (hQ_n : ∀ n, IsRepresentingMap (t_n n) c (Q_n n)) :
    let hsem_n : ∀ n, (t_n n).IsSemibounded :=
      fun n ↦ (SesquilinearForm.isSemibounded_def _).mpr ⟨c, hc_n n⟩
    let t := limitFormInc t_n c hc_n hmono
    let sr_n : ℕ → SesquilinearForm H := fun n ↦ formRegPart (t_n n) (hsem_n n)
    have hsr_lb : ∀ n, (sr_n n).HasLowerBound c :=
      fun n ↦ hasLowerBound_formRegPart_of_hasLowerBound (hc_n n)
    have hsr_mono : ∀ {m n : ℕ}, m ≤ n → FormLe (sr_n m) (sr_n n) :=
      fun hmn ↦ formRegPart_mono (hsem_n _) (hsem_n _) (hmono hmn)
    let t_r := limitFormInc sr_n c hsr_lb hsr_mono
    let srbar_n : ℕ → SesquilinearForm H := fun n ↦
      formClosure (sr_n n) (isSemibounded_formRegPart (t_n n) (hsem_n n))
        (isClosableForm_formRegPart (t_n n) (hsem_n n))
    have hsrbar_lb : ∀ n, (srbar_n n).HasLowerBound c :=
      fun n ↦ (hasLowerBound_formClosure_iff _ _ c).mpr (hsr_lb n)
    have hsrbar_mono : ∀ {m n : ℕ}, m ≤ n → FormLe (srbar_n m) (srbar_n n) :=
      fun hmn ↦ formLe_formClosure _ _ _ _ (hsr_mono hmn)
    let s_r := limitFormInc srbar_n c hsrbar_lb hsrbar_mono
    ∃ (K K' K'' : Type u)
      (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : NormedAddCommGroup K') (_ : InnerProductSpace ℂ K') (_ : CompleteSpace K')
      (_ : NormedAddCommGroup K'') (_ : InnerProductSpace ℂ K'') (_ : CompleteSpace K'')
      (Q : H →ₗ.[ℂ] K) (Q_r : H →ₗ.[ℂ] K') (S_r : H →ₗ.[ℂ] K''),
      IsRepresentingMap t c Q ∧ IsRepresentingMap t_r c Q_r ∧
        IsRepresentingMap s_r c S_r ∧
        Q_r.IsClosable ∧ S_r.IsClosed ∧
        (∀ n, IsContractivelyDominated (regRepMap (Q_n n)) Q_r) ∧
        IsContractivelyDominated Q_r (regRepMap Q) ∧
        (∀ n, IsContractivelyDominated (regRepMap (Q_n n)).closure S_r) ∧
        IsContractivelyDominated S_r (regRepMap Q).closure := by
  intro hsem_n t sr_n hsr_lb hsr_mono t_r srbar_n hsrbar_lb hsrbar_mono s_r
  have hsem_t := isSemibounded_limitFormInc t_n c hc_n hmono
  have hcd_Q : ∀ {m n : ℕ}, m ≤ n → IsContractivelyDominated (Q_n m) (Q_n n) := fun hmn ↦
    (formLe_iff_isContractivelyDominated (hQ_n _) (hQ_n _)).mp (hmono hmn)
  obtain ⟨K, iN, iI, iC, Q, hQ_dom, _, _, hQ_tend⟩ := exists_contractive_limit Q_n hcd_Q
  have hQ_rep : IsRepresentingMap t c Q :=
    isRepresentingMap_limitFormInc_of_contractiveLimit hQ_n hQ_dom fun φ ↦ by
      obtain ⟨h, _, ht⟩ := hQ_tend φ
      exact ⟨h, ht⟩
  have hQ_reg_rep : ∀ n, IsRepresentingMap (sr_n n) c (regRepMap (Q_n n)) := fun n ↦ by
    change IsRepresentingMap (formRegPart (t_n n) (hsem_n n)) c (regRepMap (Q_n n))
    rw [formRegPart_eq_formOfRep (hsem_n n) (hQ_n n)]
    exact isRepresentingMap_formOfRep c (regRepMap (Q_n n))
  have hcd_Qr : ∀ {m n : ℕ}, m ≤ n →
      IsContractivelyDominated (regRepMap (Q_n m)) (regRepMap (Q_n n)) := fun hmn ↦
    (formLe_iff_isContractivelyDominated (hQ_reg_rep _) (hQ_reg_rep _)).mp (hsr_mono hmn)
  obtain ⟨K', iN', iI', iC', Q_r, hQr_dom, _, hQr_cd, hQr_tend⟩ :=
    exists_contractive_limit (fun n ↦ regRepMap (Q_n n)) hcd_Qr
  have hQr_rep : IsRepresentingMap t_r c Q_r :=
    isRepresentingMap_limitFormInc_of_contractiveLimit hQ_reg_rep hQr_dom fun φ ↦ by
      obtain ⟨h, _, ht⟩ := hQr_tend φ
      exact ⟨h, ht⟩
  have htr_rep : IsRepresentingMap (formRegPart t hsem_t) c (regRepMap Q) := by
    rw [formRegPart_eq_formOfRep hsem_t hQ_rep]
    exact isRepresentingMap_formOfRep c (regRepMap Q)
  have hQr_le_reg : IsContractivelyDominated Q_r (regRepMap Q) :=
    (formLe_iff_isContractivelyDominated hQr_rep htr_rep).mp
      (limitFormInc_le_of_forall_formLe fun n ↦
        formRegPart_mono (hsem_n n) hsem_t (formLe_limitFormInc t_n c hc_n hmono n))
  have hQr_clos : Q_r.IsClosable :=
    (isClosableForm_iff_isClosable hQr_rep).mp
      (isClosableForm_limitFormInc fun n ↦ isClosableForm_formRegPart (t_n n) (hsem_n n))
  have hQ_reg_cl_rep : ∀ n, IsRepresentingMap (srbar_n n) c (regRepMap (Q_n n)).closure :=
    fun n ↦
      (isRepresentingMap_formClosure_closure (isSemibounded_formRegPart (t_n n) (hsem_n n))
        (isClosableForm_formRegPart (t_n n) (hsem_n n)) (hQ_reg_rep n)).2
  have hcd_Sr : ∀ {m n : ℕ}, m ≤ n →
      IsContractivelyDominated (regRepMap (Q_n m)).closure (regRepMap (Q_n n)).closure :=
    fun hmn ↦ (formLe_iff_isContractivelyDominated (hQ_reg_cl_rep _) (hQ_reg_cl_rep _)).mp
      (hsrbar_mono hmn)
  obtain ⟨K'', iN'', iI'', iC'', S_r, hSr_dom, _, hSr_cd, hSr_tend⟩ :=
    exists_contractive_limit (fun n ↦ (regRepMap (Q_n n)).closure) hcd_Sr
  have hSr_rep : IsRepresentingMap s_r c S_r :=
    isRepresentingMap_limitFormInc_of_contractiveLimit hQ_reg_cl_rep hSr_dom fun φ ↦ by
      obtain ⟨h, _, ht⟩ := hSr_tend φ
      exact ⟨h, ht⟩
  have hSr_cl : S_r.IsClosed :=
    (isClosedForm_iff_isClosed hSr_rep).mp
      (isClosedForm_limitFormInc fun n ↦ isClosedForm_formClosure _ _ _)
  have htr_cl_rep : IsRepresentingMap
      (formClosure (formRegPart t hsem_t) (isSemibounded_formRegPart t hsem_t)
        (isClosableForm_formRegPart t hsem_t)) c (regRepMap Q).closure :=
    (isRepresentingMap_formClosure_formRegPart hsem_t hQ_rep).1
  have hSr_le_reg_cl : IsContractivelyDominated S_r (regRepMap Q).closure := by
    refine (formLe_iff_isContractivelyDominated hSr_rep htr_cl_rep).mp ?_
    refine limitFormInc_le_of_forall_formLe fun n ↦ formLe_formClosure _ _ _ _ ?_
    exact formRegPart_mono (hsem_n n) hsem_t (formLe_limitFormInc t_n c hc_n hmono n)
  exact ⟨K, K', K'', iN, iI, iC, iN', iI', iC', iN'', iI'', iC'', Q, Q_r, S_r,
    hQ_rep, hQr_rep, hSr_rep, hQr_clos, hSr_cl, hQr_cd, hQr_le_reg, hSr_cd, hSr_le_reg_cl⟩

end MonotoneIncreasing

end Papers.arxiv_2401_00584
